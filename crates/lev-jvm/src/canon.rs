//! Normaliza las clases antes de decompilar lo que otro compilador (Kotlin, D8) o un ofuscador escribe de otra
//! forma que `javac`: capturas de clases locales, constructores de reenvío, puentes y clases anónimas que Java
//! no puede expresar como tales.
use crate::ir::*;
use crate::metodo::{a_ir, es_this};
use crate::modelo::*;
use crate::tipos::*;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

const MARCA: &str = "kotlin/jvm/internal/DefaultConstructorMarker";

/// Cambios que se aplican a la representación intermedia de todos los métodos.
#[derive(Debug, Default)]
pub struct Canon {
    campos: HashMap<(Nom, Nom), Nom>,
    /// Métodos que en Java chocan con otro del mismo nombre y parámetros: nombre y descriptor → nombre nuevo.
    metodos: HashMap<(Nom, Nom), Nom>,
    propias: HashSet<Nom>,
    /// Constructor de reenvío → raíz de su clase y constructor al que llama con un argumento menos.
    ctors: HashMap<(Nom, Nom), (Nom, Arc<RefM>)>,
}

impl Canon {
    pub fn aplicar(&self, ir: &mut Ir, raiz: &Nom) {
        for i in ir.bloques.iter_mut().flat_map(|b| &mut b.insts) {
            match &mut i.op {
                Op::CampoLee(f, _) | Op::CampoEsc(f, _) => {
                    if let Some(n) = self.campos.get(&(f.clase.clone(), f.nombre.clone())) {
                        *f = Arc::new(RefC { nombre: n.clone(), ..(**f).clone() });
                    }
                }
                Op::NuevoObj(m) | Op::Llamar(KLl::Especial, m) if &*m.nombre == "<init>" => {
                    let Some(n) = m.clase.nombre_clase() else { continue };
                    if let Some((_, d)) = self.ctors.get(&(n.clone(), m.desc.clone())).filter(|x| x.0 == *raiz) {
                        *m = d.clone();
                        i.args.pop();
                    }
                }
                Op::Llamar(_, m) if !self.metodos.is_empty() && m.clase.nombre_clase().is_some_and(|n| self.propias.contains(n)) => {
                    if let Some(n) = self.metodos.get(&(m.nombre.clone(), m.desc.clone())) {
                        *m = Arc::new(RefM { nombre: n.clone(), ..(**m).clone() });
                    }
                }
                Op::Din(d) if !self.metodos.is_empty() => self.asas(d),
                _ => {}
            }
        }
    }

    fn asas(&self, d: &mut Arc<Dinamica>) {
        let nuevo = |m: &Arc<RefM>| {
            let n = self.metodos.get(&(m.nombre.clone(), m.desc.clone()))?;
            m.clase.nombre_clase().filter(|c| self.propias.contains(*c))?;
            Some(Arc::new(RefM { nombre: n.clone(), ..(**m).clone() }))
        };
        for k in 0..d.args.len() {
            if let Constante::Asa(Asa::Metodo(t, m)) = &d.args[k] {
                if let Some(m) = nuevo(m) {
                    let t = *t;
                    Arc::make_mut(d).args[k] = Constante::Asa(Asa::Metodo(t, m));
                }
            }
        }
    }
}

/// Lo que se ve de una clase local desde el resto del grupo.
#[derive(Default)]
struct Usos {
    /// Clase, método y si el primer argumento es `this`.
    creada: Vec<(Nom, Nom, Nom, bool)>,
    /// Se menciona como tipo o se usan sus miembros.
    nombrada: bool,
}

struct Captura {
    param: u32,
    campo: Nom,
    tipo: Tipo,
}

fn anonima(c: &Clase) -> bool {
    c.encierra.is_some() && c.info_interna().is_none_or(|i| i.simple.is_none())
}

/// Registros que solo contienen `this`.
fn estes(ir: &Ir) -> HashSet<Reg> {
    let mut v: HashSet<Reg> = HashSet::new();
    let insts = || ir.bloques.iter().flat_map(|b| &b.insts);
    for _ in 0..4 {
        let n = v.len();
        v.extend(insts().filter(|i| i.op == Op::Este || i.op == Op::Mover && v.contains(&i.args[0])).filter_map(|i| i.dst).collect::<Vec<_>>());
        if v.len() == n {
            break;
        }
    }
    let malos: HashSet<Reg> = insts().filter(|i| i.op != Op::Este && !(i.op == Op::Mover && v.contains(&i.args[0]))).filter_map(|i| i.dst).collect();
    // Los registros temporales de la JVM se reutilizan: basta con que lo sean donde se leen.
    v.retain(|r| *r >= ir.nloc || !malos.contains(r));
    v
}

/// ¿El registro contiene `this` justo antes de la instrucción `k`?
fn es_este(b: &BloqueIr, k: usize, r: Reg, estes: &HashSet<Reg>) -> bool {
    let o = crate::zonas::origen(b, k, r);
    match b.insts[..k].iter().rev().find(|i| i.dst == Some(o)) {
        Some(i) => i.op == Op::Este,
        None => estes.contains(&o),
    }
}

/// Campos propios que un constructor llena con sus parámetros antes de llamar al de la superclase.
/// `None` si el constructor reenvía a otro de la misma clase.
fn capturas(c: &Clase, m: &Metodo) -> Option<Vec<Captura>> {
    let ir = a_ir(m).ok()?;
    let mut v: Vec<Captura> = vec![];
    let mut de: HashMap<Reg, u32> = HashMap::new();
    for b in ir.bloques.iter().take(3) {
        for i in &b.insts {
            let origen = match &i.op {
                Op::Param(k) => Some(*k),
                Op::Mover => de.get(&i.args[0]).copied(),
                Op::CampoEsc(f, false) if f.clase == c.nombre.0 => {
                    if let Some(k) = i.args.get(1).and_then(|a| de.get(a)) {
                        v.push(Captura { param: *k, campo: f.nombre.clone(), tipo: f.tipo.clone() });
                    }
                    continue;
                }
                Op::Llamar(KLl::Especial, m) if &*m.nombre == "<init>" => {
                    return (m.clase.nombre_clase() != Some(&c.nombre.0)).then_some(v);
                }
                _ => None,
            };
            if let Some(d) = i.dst {
                match origen {
                    Some(k) => de.insert(d, k),
                    None => de.remove(&d),
                };
            }
        }
    }
    Some(vec![])
}

/// Constructor de la misma clase al que `m` reenvía todos sus parámetros menos el último.
fn reenvio(c: &Clase, m: &Metodo) -> Option<Arc<RefM>> {
    let ir = a_ir(m).ok()?;
    let n = m.tipo.args.len();
    let mut de: HashMap<Reg, u32> = HashMap::new();
    let mut r = None;
    for b in ir.bloques.iter().filter(|b| !b.insts.is_empty()) {
        for i in &b.insts {
            match (&i.op, i.dst) {
                (Op::Este, Some(d)) => {
                    de.insert(d, u32::MAX);
                }
                (Op::Param(k), Some(d)) => {
                    de.insert(d, *k);
                }
                (Op::Mover, Some(d)) => {
                    let k = *de.get(&i.args[0])?;
                    de.insert(d, k);
                }
                (Op::Llamar(KLl::Especial, k), None) if r.is_none() && &*k.nombre == "<init>" && k.clase.nombre_clase() == Some(&c.nombre.0) => {
                    let v: Vec<Option<u32>> = i.args.iter().map(|a| de.get(a).copied()).collect();
                    let bien: Vec<Option<u32>> = std::iter::once(u32::MAX).chain(0..n as u32 - 1).map(Some).collect();
                    if v != bien {
                        return None;
                    }
                    r = Some(k.clone());
                }
                _ => return None,
            }
        }
        if !matches!(b.term, Term::Ir(_) | Term::Ret(None)) {
            return None;
        }
    }
    r
}

/// Firma con que hay que escribir un puente que `javac` no generaría; `None` si sí lo generaría.
fn puente(c: &Clase, m: &Metodo) -> Option<Option<String>> {
    let ir = a_ir(m).ok()?;
    let insts = || ir.bloques.iter().flat_map(|b| &b.insts);
    let k = insts().filter_map(|i| if let Op::Llamar(t, k) = &i.op { Some((t, k)) } else { None }).filter(|x| *x.0 != KLl::Estatica && x.1.clase.nombre_clase() == Some(&c.nombre.0)).last()?.1;
    let distinto = |a: &Tipo, b: &Tipo| a != b && (a.es_prim() || b.es_prim() || *a == Tipo::Void || *b == Tipo::Void);
    let filtra = insts().any(|i| matches!(i.op, Op::Es(_)));
    let cambia = k.tipo.args.len() == m.tipo.args.len() && (k.tipo.args.iter().zip(&m.tipo.args).any(|(a, b)| distinto(a, b)) || distinto(&k.tipo.ret, &m.tipo.ret));
    if k.nombre == m.nombre && !filtra && !cambia {
        return None;
    }
    if c.firma.is_none() || filtra || !cambia {
        return Some(None);
    }
    let caja = |t: &Tipo| -> String {
        let mut s = String::new();
        match t.caja() {
            Some(n) => s = format!("L{n};"),
            None => a_desc(t, &mut s),
        }
        s
    };
    let mut s = String::from("(");
    k.tipo.args.iter().zip(&m.tipo.args).for_each(|(a, b)| if a == b { a_desc(a, &mut s) } else { s.push_str(&caja(a)) });
    s.push(')');
    s.push_str(&if k.tipo.ret == Tipo::Void { "Lkotlin/Unit;".to_string() } else if k.tipo.ret == m.tipo.ret { let mut x = String::new(); a_desc(&k.tipo.ret, &mut x); x } else { caja(&k.tipo.ret) });
    Some(Some(s))
}

/// Usos de las clases locales `de` en el código de `c`.
fn usos(c: &Clase, de: &HashSet<Nom>, o: &mut HashMap<Nom, Usos>) {
    for m in &c.metodos {
        let Ok(ir) = a_ir(m) else { continue };
        let este = estes(&ir);
        for b in &ir.bloques {
            for (k, i) in b.insts.iter().enumerate() {
                let mut nombra = |n: Option<&Nom>| {
                    if let Some(n) = n.filter(|n| **n != c.nombre.0 && de.contains(*n)) {
                        o.entry(n.clone()).or_default().nombrada = true;
                    }
                };
                match &i.op {
                    Op::NuevoObj(x) => {
                        if let Some(n) = x.clase.nombre_clase().filter(|n| de.contains(*n)) {
                            let con_este = i.args.first().is_some_and(|r| es_este(b, k, *r, &este));
                            o.entry(n.clone()).or_default().creada.push((c.nombre.0.clone(), m.nombre.clone(), m.desc.clone(), con_este));
                        }
                    }
                    Op::Llamar(_, x) => nombra(x.clase.nombre_clase()),
                    Op::CampoLee(f, _) | Op::CampoEsc(f, _) => nombra(Some(&f.clase)),
                    Op::Cast(t) | Op::Es(t) | Op::Const(Lit::Clase(t)) => nombra(t.nombre_clase()),
                    _ => {}
                }
            }
        }
    }
}

pub fn preparar(clases: &mut [Clase], mundo: &dyn Fn(&str, &str) -> bool) {
    for c in clases.iter_mut() {
        c.kotlin = c.anots.iter().any(|a| a.tipo.es_clase("kotlin/Metadata"));
    }
    // Antes de tocar nada: los metadatos nombran los métodos como están en el archivo.
    clases.par_iter_mut().filter(|c| c.kotlin).for_each(|c| {
        if crate::metadatos::aplicar(c).is_none() {
            c.avisos.push("metadatos de Kotlin ilegibles".into());
        }
    });
    let mut canon = Canon::default();
    let raices = raices(clases);
    let raiz = |c: &Clase| raices.get(&c.nombre.0).cloned().unwrap_or_else(|| c.nombre.0.clone());

    // Una referencia a función de Kotlin hereda `Function` crudo: Java no deja precisar su interfaz.
    for c in clases.iter_mut().filter(|c| c.superc.as_deref().is_some_and(|s| s.starts_with("kotlin/jvm/internal/") && s.contains("Reference"))) {
        c.firma = None;
    }

    // Puentes que en Java son métodos de pleno derecho.
    clases.par_iter_mut().for_each(|c| {
        for j in 0..c.metodos.len() {
            let m = &c.metodos[j];
            if !m.es(acc::BRIDGE) || !m.es(acc::SYNTHETIC) || m.es(acc::STATIC | acc::ABSTRACT) {
                continue;
            }
            if let Some(f) = puente(c, m) {
                let m = &mut c.metodos[j];
                m.acceso &= !(acc::BRIDGE | acc::SYNTHETIC);
                m.firma = f.map(|s| s.into());
            }
        }
    });

    chocan(clases, mundo, &mut canon);

    // Constructores de reenvío de Kotlin; los de valores por defecto se quedan como constructores normales.
    let heredadas: HashSet<Nom> = clases.iter().filter_map(|c| c.superc.clone().filter(|s| raices.get(s).is_some_and(|r| *r != raiz(c)))).collect();
    for c in clases.iter_mut() {
        for j in 0..c.metodos.len() {
            let m = &c.metodos[j];
            if &*m.nombre != "<init>" || !m.es(acc::SYNTHETIC) {
                continue;
            }
            if !m.tipo.args.last().is_some_and(|t| t.es_clase(MARCA)) {
                if c.kotlin {
                    c.metodos[j].acceso &= !acc::SYNTHETIC;
                }
                continue;
            }
            let destino = reenvio(c, m);
            if destino.is_none() || heredadas.contains(&c.nombre.0) {
                c.metodos[j].acceso &= !acc::SYNTHETIC;
            }
            if let Some(d) = destino {
                let k = (c.nombre.0.clone(), c.metodos[j].desc.clone());
                canon.ctors.insert(k, (raiz(c), d));
            }
        }
        // Las lambdas de Kotlin no llevan la marca de sintéticas.
        if c.kotlin {
            for m in c.metodos.iter_mut().filter(|m| m.es(acc::PRIVATE) && m.es(acc::STATIC) && m.nombre.contains("$lambda$")) {
                m.acceso |= acc::SYNTHETIC;
            }
        }
    }

    // Cuerpos de constantes de enumeración, que Kotlin declara como clases miembro.
    let enums: HashSet<Nom> = clases.iter().filter(|c| c.es_enum()).map(|c| c.nombre.0.clone()).collect();
    let cuerpos: HashSet<Nom> = clases
        .iter()
        .filter(|c| c.superc.as_ref().is_some_and(|s| enums.contains(s)) && c.info_interna().is_some_and(|i| i.simple.is_some() && i.externa == c.superc))
        .map(|c| c.nombre.0.clone())
        .collect();
    if !cuerpos.is_empty() {
        for c in clases.iter_mut() {
            for i in c.internas.iter_mut().filter(|i| cuerpos.contains(&i.nombre)) {
                (i.externa, i.simple) = (None, None);
            }
            if cuerpos.contains(&c.nombre.0) {
                c.encierra = c.superc.clone().map(|s| (s, None));
            }
        }
    }

    locales(clases, &cuerpos, &raices, &mut canon);

    if canon.campos.is_empty() && canon.ctors.is_empty() && canon.metodos.is_empty() {
        return;
    }
    let canon = Arc::new(canon);
    for c in clases.iter_mut() {
        let r = raiz(c);
        c.metodos.iter_mut().for_each(|m| m.canon = Some((canon.clone(), r.clone())));
    }
}

/// Clase de primer nivel que contiene a cada una.
fn raices(clases: &[Clase]) -> HashMap<Nom, Nom> {
    let mut sube: HashMap<Nom, Nom> = HashMap::new();
    for i in clases.iter().flat_map(|c| &c.internas) {
        if let Some(x) = i.externa.as_ref().filter(|x| **x != i.nombre) {
            sube.entry(i.nombre.clone()).or_insert_with(|| x.clone());
        }
    }
    sube.extend(clases.iter().filter_map(|c| Some((c.nombre.0.clone(), c.encierra.as_ref()?.0.clone()))));
    let hay: HashSet<&Nom> = clases.iter().map(|c| &c.nombre.0).collect();
    clases
        .iter()
        .map(|c| {
            let mut n = &c.nombre.0;
            for _ in 0..64 {
                match sube.get(n) {
                    Some(x) if hay.contains(x) && x != n => n = x,
                    _ => break,
                }
            }
            (c.nombre.0.clone(), n.clone())
        })
        .collect()
}

/// Clases anónimas y locales: capturas con los nombres de `javac` y paso a clase miembro de las que no caben en Java.
fn locales(clases: &mut [Clase], cuerpos: &HashSet<Nom>, raices: &HashMap<Nom, Nom>, canon: &mut Canon) {
    let candidatas: HashSet<Nom> = clases.iter().filter(|c| c.encierra.is_some() && !cuerpos.contains(&c.nombre.0)).map(|c| c.nombre.0.clone()).collect();
    if candidatas.is_empty() {
        return;
    }
    // En lo que no es Kotlin solo importa si la clase se crea a sí misma.
    let grupos: HashSet<&Nom> = clases.iter().filter(|c| c.kotlin && candidatas.contains(&c.nombre.0)).filter_map(|c| raices.get(&c.nombre.0)).collect();
    let vistos: HashMap<Nom, Usos> = clases
        .par_iter()
        .filter(|c| candidatas.contains(&c.nombre.0) || raices.get(&c.nombre.0).is_some_and(|r| grupos.contains(r)))
        .map(|c| {
            let mut o = HashMap::new();
            usos(c, &candidatas, &mut o);
            o
        })
        .reduce(HashMap::new, |mut a, b| {
            for (n, u) in b {
                let x: &mut Usos = a.entry(n).or_default();
                x.nombrada |= u.nombrada;
                x.creada.extend(u.creada);
            }
            a
        });
    let estatico: HashMap<(Nom, Nom, Nom), bool> = clases
        .iter()
        .filter(|c| !c.internas.is_empty())
        .flat_map(|c| c.metodos.iter().map(|m| ((c.nombre.0.clone(), m.nombre.clone(), m.desc.clone()), m.es(acc::STATIC))))
        .collect();
    let sin_uso = Usos::default();
    let mut miembros: Vec<Nom> = vec![];
    for c in clases.iter_mut() {
        let Some((ext, met)) = c.encierra.clone().filter(|_| candidatas.contains(&c.nombre.0)) else {
            interna(c, canon);
            continue;
        };
        let u = vistos.get(&c.nombre.0).unwrap_or(&sin_uso);
        let anon = anonima(c);
        let capt: Vec<Captura> = c.metodos.iter().filter(|m| &*m.nombre == "<init>").filter_map(|m| capturas(c, m)).flatten().collect();
        let capt: Vec<Captura> = capt.into_iter().filter(|k| anon || c.campos.iter().any(|f| f.nombre == k.campo && f.es(acc::SYNTHETIC))).collect();
        let en_instancia = match &met {
            Some((n, d)) => estatico.get(&(ext.clone(), n.clone(), d.clone())) == Some(&false),
            None => true,
        };
        let externo = |k: &Captura| k.param == 0 && k.tipo.es_clase(&ext) && (if c.kotlin { u.creada.iter().all(|x| x.3) && es_this(&k.campo) } else { en_instancia });
        // Una clase local con nombre sí puede crearse a sí misma; una anónima, no.
        let mut fuera = anon && (u.creada.iter().any(|x| x.0 == c.nombre.0) || c.interfaces.len() + (c.superc.as_deref() != Some("java/lang/Object")) as usize > 1);
        if c.kotlin {
            let sitio = |x: &(Nom, Nom, Nom, bool)| {
                x.0 == ext
                    && match &met {
                        Some((n, d)) => x.1 == *n && x.2 == *d || x.1.contains("$lambda$"),
                        None => &*x.1 == "<init>" || &*x.1 == "<clinit>" || x.1.contains("$lambda$"),
                    }
            };
            fuera |= u.nombrada
                || u.creada.is_empty()
                || !u.creada.iter().all(sitio)
                || c.superc.as_deref().is_some_and(|s| s.starts_with("kotlin/coroutines/jvm/internal/"))
                || c.campos.iter().any(|f| f.es(acc::STATIC))
                || c.metodos.iter().any(|m| &*m.nombre == "<clinit>")
                || capt.iter().any(|k| es_this(&k.campo) && !externo(k));
        }
        if fuera {
            miembros.push(c.nombre.0.clone());
            continue;
        }
        let mut usados: HashSet<Nom> = c.campos.iter().map(|f| f.nombre.clone()).collect();
        for k in &capt {
            let Some(f) = c.campos.iter_mut().find(|f| f.nombre == k.campo && !f.es(acc::STATIC)) else { continue };
            let bien = f.es(acc::SYNTHETIC) && (es_this(&f.nombre) || f.nombre.starts_with("val$"));
            if bien || canon.campos.contains_key(&(c.nombre.0.clone(), k.campo.clone())) {
                continue;
            }
            let base = if externo(k) { "this$0".to_string() } else { format!("val${}", f.nombre.trim_start_matches('$')) };
            let mut n: Nom = base.as_str().into();
            for j in 1..1000 {
                if usados.insert(n.clone()) {
                    break;
                }
                n = format!("{base}_{j}").into();
            }
            canon.campos.insert((c.nombre.0.clone(), f.nombre.clone()), n.clone());
            f.nombre = n;
            f.acceso |= acc::SYNTHETIC;
        }
    }
    a_miembro(clases, &miembros, raices, canon);
}

/// Clase interna normal cuyo campo del contenedor perdió el nombre o la marca.
fn interna(c: &mut Clase, canon: &mut Canon) {
    let Some(i) = c.info_interna() else { return };
    let Some(ext) = i.externa.clone().filter(|_| i.acceso & (acc::STATIC | acc::INTERFACE) == 0) else { return };
    if c.es(acc::INTERFACE | acc::ENUM) || c.es_registro() || c.campos.iter().any(|f| f.es(acc::SYNTHETIC) && es_this(&f.nombre)) {
        return;
    }
    let v: Vec<Vec<Captura>> = c.metodos.iter().filter(|m| &*m.nombre == "<init>").filter_map(|m| capturas(c, m)).collect();
    let Some(n) = v.first().and_then(|v| v.iter().find(|k| k.param == 0 && k.tipo.es_clase(&ext))).map(|k| k.campo.clone()) else { return };
    if !v.iter().all(|v| v.iter().any(|k| k.param == 0 && k.campo == n)) {
        return;
    }
    if let Some(f) = c.campos.iter_mut().find(|f| f.nombre == n && f.es(acc::FINAL)) {
        canon.campos.insert((c.nombre.0.clone(), n), "this$0".into());
        f.nombre = "this$0".into();
        f.acceso |= acc::SYNTHETIC;
    }
}

/// Convierte clases locales en miembros estáticos de su raíz, con sus campos y constructores a la vista.
fn a_miembro(clases: &mut [Clase], cuales: &[Nom], raices: &HashMap<Nom, Nom>, canon: &mut Canon) {
    if cuales.is_empty() {
        return;
    }
    let cuales: HashSet<&Nom> = cuales.iter().collect();
    clases.iter_mut().for_each(|c| c.internas.retain(|i| !cuales.contains(&i.nombre)));
    let mut nuevas: HashMap<Nom, Vec<Interna>> = HashMap::new();
    for c in clases.iter_mut().filter(|c| cuales.contains(&c.nombre.0)) {
        c.encierra = None;
        for f in &mut c.campos {
            f.acceso &= !acc::SYNTHETIC;
            // `this$0` ya no es el contenedor implícito de Java.
            if es_this(&f.nombre) {
                let n: Nom = format!("externo${}", &f.nombre[5..]).into();
                canon.campos.insert((c.nombre.0.clone(), f.nombre.clone()), n.clone());
                f.nombre = n;
            }
        }
        let Some(r) = raices.get(&c.nombre.0) else { continue };
        let Some(s) = c.nombre.strip_prefix(&**r).and_then(|s| s.strip_prefix('$')).filter(|s| !s.is_empty()) else { continue };
        let simple: Nom = if s.starts_with(|c: char| c.is_ascii_digit()) { format!("Anonima{s}").into() } else { s.into() };
        let i = Interna { nombre: c.nombre.0.clone(), externa: Some(r.clone()), simple: Some(simple), acceso: acc::STATIC | c.acceso & (acc::FINAL | acc::ABSTRACT) };
        c.internas.push(i.clone());
        nuevas.entry(r.clone()).or_default().push(i);
    }
    for c in clases.iter_mut() {
        c.internas.extend(nuevas.remove(&c.nombre.0).into_iter().flatten());
    }
}

/// En el bytecode dos métodos pueden diferir solo en lo que devuelven; en Java no. Se cambia de nombre, en todas
/// las clases a la vez, el que no redefine nada de una biblioteca.
fn chocan(clases: &mut [Clase], de_biblioteca: &dyn Fn(&str, &str) -> bool, canon: &mut Canon) {
    let mut pares: Vec<((Nom, Nom), Vec<(Nom, Nom)>)> = vec![];
    for c in clases.iter() {
        let mut v: HashMap<(&Nom, &str), Vec<&Metodo>> = HashMap::new();
        for m in c.metodos.iter().filter(|m| !(m.es(acc::BRIDGE) && m.es(acc::SYNTHETIC)) && !m.nombre.starts_with('<')) {
            v.entry((&m.nombre, m.desc.split(')').next().unwrap_or(""))).or_default().push(m);
        }
        let mut v: Vec<_> = v.into_values().filter(|v| v.len() > 1).collect();
        v.sort_by(|a, b| (&a[0].nombre, &a[0].desc).cmp(&(&b[0].nombre, &b[0].desc)));
        for g in v {
            pares.extend(g.iter().map(|m| ((m.nombre.clone(), m.desc.clone()), g.iter().filter(|x| x.desc != m.desc).map(|x| (x.nombre.clone(), x.desc.clone())).collect())));
        }
    }
    if pares.is_empty() {
        return;
    }
    let mut fijo: HashMap<(Nom, Nom), bool> = HashMap::new();
    let mut es_fijo = |k: &(Nom, Nom), clases: &[Clase]| {
        *fijo.entry(k.clone()).or_insert_with(|| {
            de_biblioteca(&k.0, &k.1) || clases.iter().any(|c| c.metodos.iter().any(|m| m.nombre == k.0 && m.desc == k.1 && (m.es(acc::NATIVE) || c.es(acc::ANNOTATION))))
        })
    };
    for (yo, otros) in pares {
        if canon.metodos.contains_key(&yo) || es_fijo(&yo, clases) || otros.iter().all(|o| canon.metodos.contains_key(o)) {
            continue;
        }
        let ret = yo.1.rsplit(')').next().unwrap_or("").trim_start_matches('[').trim_end_matches(';').rsplit(['/', '$']).next().unwrap_or("").to_string();
        let ret = match ret.as_str() {
            "V" => "void",
            "Z" => "boolean",
            "I" => "int",
            "J" => "long",
            "B" => "byte",
            "C" => "char",
            "S" => "short",
            "F" => "float",
            "D" => "double",
            r => r.trim_start_matches('L'),
        }
        .to_string();
        let lista = "$lista".repeat(yo.1.rsplit(')').next().unwrap_or("").matches('[').count());
        let n: Nom = format!("{}${ret}{lista}", yo.0).into();
        canon.metodos.insert(yo, n);
    }
    canon.propias = clases.iter().map(|c| c.nombre.0.clone()).collect();
    for m in clases.iter_mut().flat_map(|c| &mut c.metodos) {
        if let Some(n) = canon.metodos.get(&(m.nombre.clone(), m.desc.clone())) {
            m.nombre = n.clone();
        }
    }
}
