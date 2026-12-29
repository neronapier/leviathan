//! Lo que dicen las clases tal como llegan, antes de tocarlas: qué hay, quién llama a quién y quién usa qué.
use crate::clase::CodigoJvm;
use crate::jvm::largo;
use crate::modelo::*;
use crate::tipos::*;
use lev_comun::grafo::{lugares::{declaraciones, Buscado}, Certeza, Clase as Que, Frontera, Fuente, Obra, Relacion, NADA};
use lev_comun::Archivo;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use crate::renombrar::Mapa;
use std::sync::Arc;

/// Algo que nombra una instrucción.
pub enum Cita {
    /// `fija`: se sabe qué método es sin mirar el objeto.
    Llama { m: RefM, fija: bool },
    Campo { c: RefC, escribe: bool },
    Tipo(Tipo),
    Texto(String),
    Din(Dinamica),
}
impl Cita {
    fn de_constante(c: Constante) -> Option<Cita> {
        match c {
            Constante::Lit(Lit::Cadena(s)) => Some(Cita::Texto(String::from_utf16_lossy(&s))),
            Constante::Lit(Lit::Clase(t)) => Some(Cita::Tipo(t)),
            Constante::Dinamica(d) => Some(Cita::Din(Arc::unwrap_or_clone(d))),
            _ => None,
        }
    }
}
impl CodigoJvm {
    fn citas(&self) -> Vec<Cita> {
        let (c, k, mut v, mut p) = (&self.codigo, &self.cons, vec![], 0);
        // Un código ilegible da lo que se haya leído hasta ahí.
        while p < c.len() && let Ok(n) = largo(c, p) && p + n <= c.len() {
            let i = || u16::from_be_bytes([c[p + 1], c[p + 2]]);
            let x = match c[p] {
                0x12 => k.constante(c[p + 1] as u16, 0).ok().and_then(Cita::de_constante),
                0x13 | 0x14 => k.constante(i(), 0).ok().and_then(Cita::de_constante),
                op @ 0xb2..=0xb5 => k.campo(i()).ok().map(|c| Cita::Campo { c, escribe: op & 1 == 1 }),
                op @ 0xb6..=0xb9 => k.metodo(i()).ok().map(|m| Cita::Llama { m, fija: matches!(op, 0xb7 | 0xb8) }),
                0xba => k.dinamica(i(), 0).ok().map(Cita::Din),
                0xbb | 0xbd | 0xc0 | 0xc1 | 0xc5 => k.clase(i()).ok().and_then(|n| tipo_de_ref(&n)).map(Cita::Tipo),
                _ => None,
            };
            v.extend(x);
            p += n;
        }
        v.extend(self.tabla.iter().filter_map(|t| t.3.as_deref()).map(|n| Cita::Tipo(Tipo::clase(n))));
        v
    }
}

fn punto(n: &str) -> String {
    n.replace('/', ".")
}
fn base(t: &Tipo) -> Option<&Nom> {
    match t { Tipo::Arreglo(e) => base(e), t => t.nombre_clase() }
}
/// Nombre del símbolo que busca la máquina virtual para un método nativo.
fn jni(t: &str) -> String {
    let mut o = String::new();
    for c in t.encode_utf16() {
        match char::from_u32(c as u32) {
            Some('/') => o.push('_'),
            Some('_') => o.push_str("_1"),
            Some(';') => o.push_str("_2"),
            Some('[') => o.push_str("_3"),
            Some(c) if c.is_ascii_alphanumeric() => o.push(c),
            _ => o.push_str(&format!("_0{c:04x}")),
        }
    }
    o
}

struct Vista<'a> {
    cs: &'a [Clase],
    clase: HashMap<&'a str, usize>,
    /// (clase, nombre, descriptor) → método, por su número.
    metodo: HashMap<(usize, &'a str, &'a str), u32>,
    campo: HashMap<(usize, &'a str), u32>,
}
impl<'a> Vista<'a> {
    fn padres(&self, c: usize) -> impl Iterator<Item = &'a Nom> + use<'a> {
        self.cs[c].superc.iter().chain(&self.cs[c].interfaces)
    }
    /// La clase y las que tiene por encima, por orden de cercanía. Las que no están en la entrada, aparte.
    fn linaje(&self, c: usize) -> (Vec<usize>, Vec<&'a Nom>) {
        let (mut v, mut fuera, mut k) = (vec![c], vec![], 0);
        while k < v.len() && v.len() < 1000 {
            for n in self.padres(v[k]) {
                match self.clase.get(&**n) { Some(p) if !v.contains(p) => v.push(*p), None => fuera.push(n), _ => {} }
            }
            k += 1;
        }
        (v, fuera)
    }
}

/// `raiz_de`: la clase cuyo archivo contiene a otra.
///
/// Las identidades salen de los nombres que trae el programa; lo que se lee, de los que haya puesto el usuario.
pub fn grafo(cs: &[Clase], nuevos: &Mapa) -> (Obra, HashMap<Nom, Vec<Buscado>>) {
    let mut o = Obra::default();
    let mut vista = Vista { cs, clase: HashMap::with_capacity(cs.len()), metodo: HashMap::new(), campo: HashMap::new() };
    for (k, c) in cs.iter().enumerate() { vista.clase.entry(&c.nombre.0).or_insert(k); }
    let segura = Certeza::Segura;

    // Clases: la que rodea a cada una, y su nombre como se lee en Java.
    let fuera = |c: &Clase| -> Option<Nom> { c.encierra.as_ref().map(|e| e.0.clone()).or_else(|| c.info_interna().and_then(|i| i.externa.clone())) };
    let mut leido: Vec<(String, usize)> = Vec::with_capacity(cs.len());
    for (k, c) in cs.iter().enumerate() {
        let (mut partes, mut x, mut y) = (vec![], c, k);
        for _ in 0..64 {
            let Some((p, n)) = fuera(x).and_then(|n| vista.clase.get(&*n).copied()).filter(|p| *p != y).zip(Some(x.info_interna().and_then(|i| i.simple.clone()))) else { break };
            let otro = nuevos.clase(&x.nombre);
            partes.push(match n {
                Some(n) if otro == x.nombre.0 => n.to_string(),
                _ => otro.rsplit('$').next().unwrap_or("").to_string(),
            });
            (x, y) = (&cs[p], p);
        }
        partes.push(nuevos.clase(&x.nombre).rsplit('/').next().unwrap_or("").into());
        partes.reverse();
        leido.push((partes.join("."), y));
    }
    let paquete = |c: &str| c.rfind('/').map(|k| punto(&c[..k]));
    let nc: Vec<u32> = cs.iter().enumerate().map(|(k, c)| {
        let p = paquete(&c.nombre);
        o.nodo(Que::Clase, &format!("t@{}", punto(&c.nombre)), &p.map_or_else(|| leido[k].0.clone(), |p| format!("{p}.{}", leido[k].0)))
    }).collect();
    let mut buscados: HashMap<Nom, Vec<Buscado>> = HashMap::new();
    let (mut ms, mut fs): (Vec<(usize, &Metodo, u32)>, Vec<(usize, &Campo, u32)>) = (vec![], vec![]);
    for (k, c) in cs.iter().enumerate() {
        if vista.clase.get(&*c.nombre.0) != Some(&k) { continue }
        let nom = o.ver(nc[k]).map_or(String::new(), |n| n.nombre.clone());
        match fuera(c).and_then(|n| vista.clase.get(&*n).copied()).filter(|p| *p != k) {
            Some(p) => o.contiene(nc[p], nc[k], Fuente::Formato),
            None => if let Some(p) = paquete(&c.nombre) { let m = o.nodo(Que::Modulo, &format!("m@{p}"), &p); o.contiene(m, nc[k], Fuente::Formato) },
        }
        let mios = buscados.entry(cs[leido[k].1].nombre.0.clone()).or_default();
        let simple = leido[k].0.rsplit('.').next().unwrap_or("").to_string();
        let rodea = leido[k].0.strip_suffix(&simple).map_or("", |s| s.trim_end_matches('.')).to_string();
        mios.push(Buscado { clase: rodea, nombre: simple.clone(), params: NADA, nodo: nc[k] });
        for f in &c.campos {
            let nuevo = nuevos.campo(&c.nombre, &f.nombre);
            let n = o.nodo(Que::Campo, &format!("k@{}.{}", punto(&c.nombre), f.nombre), &format!("{nom}.{nuevo}"));
            o.contiene(nc[k], n, Fuente::Formato);
            vista.campo.entry((k, &f.nombre)).or_insert(fs.len() as u32);
            mios.push(Buscado { clase: leido[k].0.clone(), nombre: nuevo.to_string(), params: NADA, nodo: n });
            fs.push((k, f, n));
        }
        for m in &c.metodos {
            let nuevo = nuevos.metodo(&c.nombre, &m.nombre, &m.desc);
            let n = o.nodo(Que::Funcion, &format!("f@{}.{}{}", punto(&c.nombre), m.nombre, m.desc), &format!("{nom}.{nuevo}"));
            o.contiene(nc[k], n, Fuente::Formato);
            vista.metodo.entry((k, &m.nombre, &m.desc)).or_insert(ms.len() as u32);
            mios.push(Buscado { clase: leido[k].0.clone(), nombre: if &*m.nombre == "<init>" { simple.clone() } else { nuevo.to_string() }, params: m.tipo.args.len() as u32, nodo: n });
            if m.es(acc::NATIVE) {
                let corto = format!("Java_{}_{}", jni(&c.nombre), jni(&m.nombre));
                let largo = format!("{corto}__{}", jni(m.desc.trim_start_matches('(').split(')').next().unwrap_or("")));
                o.fronteras.push(Frontera { nodo: n, biblioteca: String::new(), nombres: vec![corto, largo], java: Some((m.nombre.to_string(), m.desc.to_string())) });
            }
            ms.push((k, m, n));
        }
    }

    let linajes: Vec<(Vec<usize>, Vec<&Nom>)> = (0..cs.len()).into_par_iter().map(|k| vista.linaje(k)).collect();
    let de_fuera = |o: &mut Obra, n: &str| o.nodo(Que::Importacion, &format!("i@{}", punto(n)), &punto(n));
    // Un tipo del programa o, si dice algo, de fuera.
    let tipo = |o: &mut Obra, t: &Tipo| -> Option<u32> {
        let n = base(t)?;
        match vista.clase.get(&**n) { Some(k) => Some(nc[*k]), None if matches!(&**n, "java/lang/Object" | "java/lang/String") => None, None => Some(de_fuera(o, n)) }
    };
    for (k, c) in cs.iter().enumerate() {
        for n in vista.padres(k).filter(|n| &***n != "java/lang/Object") {
            let p = vista.clase.get(&**n).map(|p| nc[*p]);
            let p = p.unwrap_or_else(|| de_fuera(&mut o, n));
            if p != nc[k] { o.une(nc[k], Relacion::Hereda, p, segura, Fuente::Formato) }
        }
        for a in c.anots.iter().filter_map(|a| base(&a.tipo)?.contains('/').then_some(&a.tipo)) {
            if let Some(t) = base(a).and_then(|n| vista.clase.get(&**n)) { o.une(nc[k], Relacion::Usa, nc[*t], segura, Fuente::Formato) }
        }
    }
    for (_, f, n) in &fs { if let Some(t) = tipo(&mut o, &f.desc) { o.une(*n, Relacion::Usa, t, segura, Fuente::Formato) } }
    // Un método redefine al más cercano que encuentra por encima en cada rama.
    let mut redefinido: HashSet<u32> = HashSet::new();
    for (k, m, n) in ms.iter().filter(|(_, m, _)| !m.es(acc::STATIC | acc::PRIVATE) && !m.nombre.starts_with('<')) {
        for p in &linajes[*k].0[1..] {
            let Some(x) = vista.metodo.get(&(*p, &*m.nombre, &*m.desc)) else { continue };
            let (_, y, ny) = ms[*x as usize];
            if y.es(acc::STATIC | acc::PRIVATE) || ny == *n { continue }
            redefinido.insert(*x);
            // Los de más arriba se alcanzan a través de este.
            let ya = linajes[*k].0[1..].iter().take_while(|q| *q != p).any(|q| vista.metodo.contains_key(&(*q, &*m.nombre, &*m.desc)) && linajes[*q].0.contains(p));
            if !ya { o.une(*n, Relacion::Hereda, ny, segura, Fuente::Formato) }
        }
    }

    let citas: Vec<Vec<Cita>> = ms.par_iter().map(|(_, m, _)| match &m.cuerpo {
        Cuerpo::Jvm(c) => c.citas(),
        Cuerpo::Dex(c) => c.citas(),
        _ => vec![],
    }).collect();
    let resuelve = |m: &RefM| -> Option<u32> {
        let k = vista.clase.get(&**m.clase.nombre_clase()?)?;
        linajes[*k].0.iter().find_map(|p| vista.metodo.get(&(*p, &*m.nombre, &*m.desc)).copied())
    };
    // Las lambdas son métodos aparte, y en Android clases aparte, pero su código está escrito dentro de quien las crea.
    let auxiliares: Vec<bool> = cs.iter().map(|c| c.dex && c.es(acc::SYNTHETIC) && c.superc.as_deref() == Some("java/lang/Object") && !c.interfaces.is_empty()
        && c.metodos.iter().filter(|m| !m.es(acc::BRIDGE) && !m.nombre.starts_with('<')).count() == 1 && c.metodos.iter().filter(|m| &*m.nombre == "<init>").count() == 1).collect();
    let auxiliar = |k: usize| auxiliares[k];
    let lambda = |x: u32| { let (k, m, _) = ms[x as usize]; m.es(acc::SYNTHETIC) && m.nombre.starts_with("lambda$") || auxiliar(k) };
    let mut dueno: Vec<Option<u32>> = vec![None; ms.len()];
    let mut crea: HashMap<usize, u32> = HashMap::new();
    for (x, v) in citas.iter().enumerate() {
        for c in v {
            match c {
                Cita::Din(d) => for a in &d.args {
                    if let Constante::Asa(Asa::Metodo(_, m)) = a && let Some(y) = resuelve(m).filter(|y| lambda(*y) && *y != x as u32) { dueno[y as usize].get_or_insert(x as u32); }
                },
                Cita::Llama { m, .. } => if let Some(y) = resuelve(m).filter(|y| lambda(*y) && *y != x as u32) {
                    let k = ms[y as usize].0;
                    if auxiliar(k) { if k != ms[x].0 { crea.entry(k).or_insert(x as u32); } } else if auxiliar(ms[x].0) { dueno[y as usize].get_or_insert(x as u32); }
                },
                Cita::Campo { c, .. } => if let Some(k) = vista.clase.get(&*c.clase).filter(|k| auxiliar(**k) && **k != ms[x].0) { crea.entry(*k).or_insert(x as u32); },
                _ => {}
            }
        }
    }
    for (y, (k, ..)) in ms.iter().enumerate() { if auxiliar(*k) { dueno[y] = crea.get(k).copied() } }
    let quien = |mut x: u32| {
        for _ in 0..32 { match dueno[x as usize] { Some(d) => x = d, None => break } }
        x
    };
    for (x, v) in citas.iter().enumerate() {
        let d = quien(x as u32);
        let de = ms[d as usize].2;
        let (_, m, _) = ms[x];
        if d == x as u32 { for t in m.tipo.args.iter().chain([&m.tipo.ret]) { if let Some(t) = tipo(&mut o, t) { o.une(de, Relacion::Usa, t, segura, Fuente::Formato) } } }
        // En Android `Clase::metodo` es una clase auxiliar que solo lo llama: se cita, como en la máquina virtual.
        let caja = |m: &RefM| matches!(&*m.nombre, "valueOf" | "intValue" | "longValue" | "booleanValue" | "doubleValue" | "floatValue" | "byteValue" | "charValue" | "shortValue");
        let reenvia = auxiliar(ms[x].0) && v.iter().filter(|c| matches!(c, Cita::Llama { m, .. } if !caja(m))).count() == 1;
        if auxiliar(ms[x].0) && (&*ms[x].1.nombre == "<init>" || ms[x].1.es(acc::BRIDGE)) { continue }
        for c in v {
            let mut asas: Vec<(&RefM, bool, Relacion)> = vec![];
            match c {
                Cita::Llama { m, fija } => asas.push((m, *fija, if reenvia { Relacion::Cita } else { Relacion::Llama })),
                Cita::Campo { c, escribe } => {
                    let que = if *escribe { Relacion::Escribe } else { Relacion::Lee };
                    let k = vista.clase.get(&*c.clase);
                    if k.is_some_and(|k| auxiliar(*k)) { continue }
                    let a = match k.and_then(|k| linajes[*k].0.iter().find_map(|p| vista.campo.get(&(*p, &*c.nombre)))) {
                        Some(f) => fs[*f as usize].2,
                        None => de_fuera(&mut o, &format!("{}.{}", c.clase, c.nombre)),
                    };
                    o.une(de, que, a, segura, Fuente::Codigo);
                }
                Cita::Tipo(t) => if base(t).and_then(|n| vista.clase.get(&**n)).is_none_or(|k| !auxiliar(*k)) && let Some(t) = tipo(&mut o, t) { o.une(de, Relacion::Usa, t, segura, Fuente::Codigo) },
                Cita::Texto(t) => if !t.is_empty() { let s = o.cadena(t); o.une(de, Relacion::Cita, s, segura, Fuente::Codigo) },
                Cita::Din(d) => for a in &d.args {
                    match a {
                        Constante::Asa(Asa::Metodo(_, m)) => asas.push((m, false, Relacion::Cita)),
                        Constante::Lit(Lit::Cadena(s)) if &*d.nombre == "makeConcatWithConstants" => {
                            // \u{1} y \u{2} marcan los huecos.
                            for t in String::from_utf16_lossy(s).split(['\u{1}', '\u{2}']).filter(|t| !t.is_empty()) { let s = o.cadena(t); o.une(de, Relacion::Cita, s, segura, Fuente::Codigo) }
                        }
                        _ => {}
                    }
                },
            }
            for (m, fija, que) in asas {
                match resuelve(m) {
                    Some(y) if dueno[y as usize].is_some() || auxiliar(ms[y as usize].0) => {}
                    Some(y) => {
                        let (k, t, a) = ms[y as usize];
                        let abierta = !fija && que == Relacion::Llama && (redefinido.contains(&y) || t.es(acc::ABSTRACT)) && !t.es(acc::FINAL | acc::PRIVATE | acc::STATIC) && !cs[k].es(acc::FINAL);
                        o.une(de, que, a, if abierta { Certeza::Deducida } else { segura }, Fuente::Codigo);
                    }
                    None => {
                        // Lo declara algún ascendiente que no está en la entrada: no se sabe cuál.
                        let propia = m.clase.nombre_clase().and_then(|n| vista.clase.get(&**n));
                        let c = match propia { Some(k) => linajes[*k].1.first().map_or("java/lang/Object", |n| &***n), None => m.clase.nombre_clase().map_or("java/lang/Object", |n| &**n) };
                        let a = de_fuera(&mut o, &format!("{c}.{}", m.nombre));
                        o.une(de, que, a, if propia.is_some() { Certeza::Deducida } else { segura }, Fuente::Codigo);
                    }
                }
            }
        }
    }
    // El código de una lambda está en el archivo de quien la crea; ella no tiene línea propia.
    for (y, d) in dueno.iter().enumerate() { if d.is_some() { o.une(ms[quien(y as u32) as usize].2, Relacion::Contiene, ms[y].2, segura, Fuente::Codigo) } }
    (o, buscados)
}

/// Sitúa cada cosa en el archivo donde ha quedado escrita.
pub fn situar(o: &mut Obra, archivos: &[Archivo], mut buscados: HashMap<Nom, Vec<Buscado>>, ruta: impl Fn(&str) -> String + Sync) {
    let mut por_ruta: HashMap<String, Vec<Buscado>> = HashMap::new();
    let mut raices: Vec<Nom> = buscados.keys().cloned().collect();
    raices.sort();
    for n in raices { por_ruta.entry(ruta(&n)).or_default().extend(buscados.remove(&n).unwrap_or_default()) }
    let vs: Vec<_> = archivos.par_iter().map(|a| if por_ruta.contains_key(&a.ruta) { declaraciones(&a.texto) } else { vec![] }).collect();
    for (a, l) in archivos.iter().zip(vs) {
        let n = o.archivo(&a.ruta);
        if let Some(b) = por_ruta.get(&a.ruta) {
            o.situar_en(n, &l, b);
        }
    }
}
