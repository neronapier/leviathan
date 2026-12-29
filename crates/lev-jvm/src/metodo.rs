//! Recorrido completo de un método: bytecode → IR → SSA → expresiones → estructura → Java.
use crate::pasos::gastar;
use crate::ast::*;
use crate::azucar::*;
use crate::ir::*;
use crate::modelo::*;
use crate::mundo::Mundo;
use crate::ssa::{self, Var};
use crate::tipos::*;
use crate::{decl, dex, estruct, jvm, limpieza, lineal, zonas};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Mutex;

type Clave = (Nom, Nom, Nom);

/// Lo compartido al decompilar una clase de nivel superior.
pub struct Ctx<'b> {
    pub mundo: &'b Mundo,
    pub clases: &'b HashMap<Nom, &'b Clase>,
    /// Métodos sintéticos ya integrados y clases auxiliares resueltas.
    pub usados: Mutex<HashSet<Clave>>,
    pub notas: Mutex<BTreeSet<String>>,
    pub lambdas: &'b dex::Lambdas,
}

pub fn a_ir(m: &Metodo) -> Result<Ir, String> {
    let mut ir = match &m.cuerpo {
        Cuerpo::Jvm(c) => jvm::a_ir(c, m)?,
        Cuerpo::Dex(c) => dex::a_ir(c, m)?,
        Cuerpo::Malo(e) => return Err(e.clone()),
        Cuerpo::Nada => return Err("sin código".into()),
    };
    if let Some((k, raiz)) = &m.canon {
        k.aplicar(&mut ir, raiz);
    }
    Ok(ir)
}

/// Campo sintético que apunta al objeto contenedor.
pub fn es_this(n: &str) -> bool {
    n.strip_prefix("this$").is_some_and(|r| r.starts_with(|c: char| c.is_ascii_digit()))
}

/// Última comprobación: ningún salto sin destino ni excepción fuera de su `catch`.
fn verificar(v: &[S], et: &mut Vec<(Et, bool)>) -> Result<(), String> {
    for s in v {
        let mut mal = false;
        s.exprs(&mut |e| e.todo(&mut |x| mal |= *x == E::Excepcion));
        if mal {
            return Err("excepción usada fuera de su manejador".into());
        }
        let e = match s {
            S::Break(e) if !et.iter().any(|x| x.0 == *e) => return Err("salto a una etiqueta inexistente".into()),
            S::Continue(e) if !et.contains(&(*e, true)) => return Err("continuación de un bucle inexistente".into()),
            S::MonEnt(_) | S::MonSal(_) => return Err("monitorenter/monitorexit sin estructura de synchronized".into()),
            S::Bucle(e, _) | S::Mientras(e, _, _) | S::Hacer(e, _, _) | S::Para(e, ..) | S::ParaCada(e, ..) => Some((*e, true)),
            S::Etiq(e, _) | S::Switch(e, _, _) => Some((*e, false)),
            _ => None,
        };
        et.extend(e);
        let mut r = Ok(());
        s.bloques(&mut |b| {
            if r.is_ok() {
                r = verificar(b, et);
            }
        });
        r?;
        if e.is_some() {
            et.pop();
        }
    }
    Ok(())
}

impl Ctx<'_> {
    pub fn usar(&self, c: &str, m: &str, d: &str) {
        if let Ok(mut u) = self.usados.lock() {
            u.insert((c.into(), m.into(), d.into()));
        }
    }
    pub fn usado(&self, c: &str, m: &str, d: &str) -> bool {
        self.usados.lock().is_ok_and(|u| u.contains(&(c.into(), m.into(), d.into())))
    }
    pub fn nota(&self, s: String) {
        if let Ok(mut n) = self.notas.lock() {
            n.insert(s);
        }
    }

    /// Cuerpo estructurado, aún sin declaraciones ni comprobación de tipos.
    pub fn cuerpo(&self, c: &Clase, m: &Metodo, prof: u32) -> Result<(Vec<S>, Vec<Var>), String> {
        let mut base = a_ir(m)?;
        dex::restaurar_lambdas(&mut base, &self.lambdas.din);
        self.sin_marcas(&mut base);
        let mut error = String::new();
        for nivel in 0..2 {
            match self.intento(c, m, base.clone(), nivel, prof) {
                Ok(r) => return Ok(r),
                Err(e) => {
                    if nivel == 0 {
                        error = e;
                    }
                }
            }
        }
        Err(error)
    }

    /// `InlineMarker` de Kotlin son métodos vacíos que solo señalan tramos al compilador: se quitan, salvo que la
    /// entrada traiga una clase con ese nombre que haga algo.
    fn sin_marcas(&self, ir: &mut Ir) {
        const MARCA: &str = "kotlin/jvm/internal/InlineMarker";
        let es = |i: &Inst| i.dst.is_none() && matches!(&i.op, Op::Llamar(KLl::Estatica, m) if m.clase.es_clase(MARCA));
        if !ir.bloques.iter().any(|b| b.insts.iter().any(es)) {
            return;
        }
        let vacio = |m: &Metodo| &*m.nombre == "<init>" || a_ir(m).is_ok_and(|r| r.zonas.is_empty() && r.bloques.iter().all(|b| b.insts.iter().all(|i| matches!(i.op, Op::Param(_))) && matches!(b.term, Term::Ret(None) | Term::Ir(_))));
        if self.clases.get(MARCA).is_some_and(|k| !k.metodos.iter().all(vacio)) {
            return;
        }
        ir.bloques.iter_mut().for_each(|b| b.insts.retain(|i| !es(i)));
        self.nota("Kotlin: se omiten las llamadas a InlineMarker, métodos vacíos que solo sirven al compilador".into());
    }

    fn intento(&self, c: &Clase, m: &Metodo, mut ir: Ir, nivel: u32, prof: u32) -> Result<(Vec<S>, Vec<Var>), String> {
        gastar(ir.bloques.iter().map(|b| 1 + b.insts.len()).sum())?;
        zonas::normalizar(&mut ir, nivel);
        crate::irreducible::reducir(&mut ir)?;
        let mut s = ssa::construir(&mut ir)?;
        if ir.dex {
            ssa::repartir_constantes(&mut ir, &mut s);
            ssa::apartar_parametros(&mut ir, &mut s, self.mundo, &c.nombre, &m.tipo.args);
        }
        let (mut vars, zv) = ssa::a_variables(&mut ir, &s, self.mundo, &c.nombre, &m.tipo.args);
        ssa::tipar(&ir, &mut vars, m, &c.nombre, self.mundo)?;
        let mut cu = lineal::construir(&mut ir, &mut vars, &zv)?;
        gastar(0)?;
        let mut v = estruct::estructurar(&mut cu)?;
        gastar(0)?;
        limpieza::limpiar(&mut v);
        limpieza::unir_ambitos(&mut v)?;
        for _ in 0..3 {
            limpieza::copias_captura(&mut v);
        }
        limpieza::limpiar(&mut v);
        if &*m.nombre == "<init>" {
            self.parametros_sinteticos(c, m, &mut v, &vars);
        }
        Az { cx: self, c, vars: &mut vars, prof, error: None }.aplicar(&mut v)?;
        gastar(0)?;
        expandir_type_switch(&mut v, &mut vars)?;
        verificar(&v, &mut vec![])?;
        self.sin_lanzar(c, m, &mut v);
        Ok((v, vars))
    }

    /// ¿Puede lanzar `v` una excepción comprobada de tipo `t`? Ante la duda, sí.
    fn puede_lanzar(&self, v: &[S], t: &Tipo) -> bool {
        let roza = |x: &Tipo| self.mundo.asignable(x, t) != Some(false) || self.mundo.asignable(t, x) != Some(false);
        v.iter().any(|s| {
            if let S::Try(r, ..) = s {
                if !r.is_empty() {
                    return true;
                }
            }
            // Lo relanzado puede ser cualquier cosa; un `new` solo lanza su clase.
            if let S::Lanzar(e) = s {
                if !matches!(e, E::Nuevo(m, _) if self.mundo.asignable(&m.clase, t) == Some(false)) {
                    return true;
                }
            }
            let mut si = false;
            s.exprs(&mut |e| {
                e.todo(&mut |e| {
                    let m = match e {
                        E::Llamar(_, _, m, _) | E::Nuevo(m, _) => m,
                        E::Crear(k) => &k.m,
                        E::Din(..) => {
                            si = true;
                            return;
                        }
                        _ => return,
                    };
                    let Some(n) = m.clase.nombre_clase() else { return };
                    let (c, completo) = self.mundo.metodos(n, &m.nombre);
                    match c.iter().find(|x| x.desc.args == m.tipo.args) {
                        Some(x) => si |= x.lanza.iter().any(|x| roza(&Tipo::clase(x))) || x.firma.as_ref().is_some_and(|f| f.lanza.iter().any(|x| matches!(x, Tipo::Var(_)))),
                        None => si |= !completo || !c.is_empty() || &*m.nombre == "<init>",
                    }
                })
            });
            s.bloques(&mut |b| si |= self.puede_lanzar(b, t));
            si
        })
    }

    /// Java rechaza un `catch` de una excepción comprobada que el cuerpo no declara lanzar. Aparece al partir una zona en
    /// trozos y en Kotlin, que no las comprueba. Si el cuerpo no llama a nada, sobra; si llama, podría llegar sin
    /// declararse y el `catch` se conserva con un `throw` inalcanzable que lo hace admisible.
    fn sin_lanzar(&self, c: &Clase, m: &Metodo, v: &mut Vec<S>) {
        let base = |n: &Nom| matches!(&**n, "java/lang/Throwable" | "java/lang/Exception");
        let sin_comprobar = |n: &Nom| ["java/lang/RuntimeException", "java/lang/Error"].iter().any(|b| self.mundo.subclase(n, b) != Some(false));
        let mut i = 0;
        while i < v.len() {
            v[i].bloques_mut(&mut |b| self.sin_lanzar(c, m, b));
            if let S::Try(r, cuerpo, caps, fin) = &mut v[i] {
                if r.is_empty() {
                    // Sin tipos equivale a `Throwable`; no hay que confundirlo con una cláusula que se quedó sin ellos.
                    let mut sin_declarar = vec![];
                    let vacias: Vec<bool> = caps.iter().map(|k| k.tipos.is_empty()).collect();
                    for k in caps.iter_mut().filter(|k| !k.tipos.is_empty()) {
                        k.tipos.retain(|t| {
                            let mut ok = base(t) || sin_comprobar(t) || self.puede_lanzar(cuerpo, &Tipo::clase(t));
                            if !ok && llama(cuerpo) {
                                sin_declarar.push(Tipo::clase(t));
                                ok = true;
                            }
                            if !ok {
                                self.nota(format!("{}.{}{}: se omite un catch de {t} en un tramo que no puede lanzarla", c.nombre.0, m.nombre, m.desc));
                            }
                            ok
                        });
                    }
                    for t in sin_declarar.into_iter().rev() {
                        self.nota(format!("{}.{}{}: el catch de una excepción que nadie declara se conserva con un `throw` inalcanzable", c.nombre.0, m.nombre, m.desc));
                        cuerpo.insert(0, S::Si(E::bool(false), vec![S::Lanzar(E::Cast(t, Box::new(E::Lit(Lit::Nulo))))], vec![]));
                    }
                    let mut j = 0;
                    caps.retain(|k| {
                        j += 1;
                        !k.tipos.is_empty() || vacias[j - 1]
                    });
                    if caps.is_empty() && fin.is_none() {
                        let cuerpo = std::mem::take(cuerpo);
                        let n = cuerpo.len();
                        v.splice(i..=i, cuerpo);
                        i += n;
                        continue;
                    }
                }
            }
            i += 1;
        }
    }

    /// Método completo: con declaraciones y nombres.
    pub fn metodo_con(&self, c: &Clase, m: &Metodo, reservados: &HashSet<String>, nombres: &[Option<Nom>]) -> Result<(Vec<S>, Vec<Var>), String> {
        crate::pasos::iniciar();
        let (mut v, mut vars) = self.cuerpo(c, m, 0)?;
        let registro = c.es_registro();
        for x in &mut vars {
            if let Some(n) = x.param.and_then(|p| nombres.get(p as usize)).cloned().flatten() {
                if x.nombre.is_none() || registro {
                    x.nombre = Some(n);
                }
            }
        }
        capturas(&mut v, &mut vars)?;
        decl::declarar(&mut v, &mut vars, reservados);
        Ok((v, vars))
    }

    /// En constructores de clases internas, los parámetros sintéticos equivalen a los campos que inicializan.
    fn parametros_sinteticos(&self, c: &Clase, m: &Metodo, v: &mut Vec<S>, vars: &[Var]) {
        let mut mapa: HashMap<u32, E> = HashMap::new();
        for (i, p) in vars.iter().enumerate() {
            let Some(k) = p.param else { continue };
            for (idx, f, t) in self.captura_ctor(c, m) {
                if idx == k {
                    let e = if es_this(&f) {
                        match t.nombre_clase() {
                            Some(n) => E::EsteDe(n.clone()),
                            None => continue,
                        }
                    } else {
                        E::Campo(Some(b(E::Este)), std::sync::Arc::new(RefC { clase: c.nombre.0.clone(), nombre: f, tipo: t }))
                    };
                    mapa.insert(i as u32, e);
                }
            }
            if k == 0 && !mapa.contains_key(&(i as u32)) && self.param_externo(c, m) {
                if let Some(n) = m.tipo.args[0].nombre_clase() {
                    mapa.insert(i as u32, E::EsteDe(n.clone()));
                }
            }
        }
        if mapa.is_empty() {
            return;
        }
        v.iter_mut().for_each(|s| {
            s.todo_e_mut(&mut |e| {
                if let E::Var(x) = e {
                    if let Some(n) = mapa.get(x) {
                        *e = n.clone();
                    }
                }
            })
        });
        // `this.val$x = val$x;` y `this.this$0 = this$0;` sobran.
        v.retain(|s| {
            !matches!(s, S::Expr(E::Llamar(_, None, m, a)) if &*m.nombre == "requireNonNull" && matches!(a[..], [E::EsteDe(_)]))
                && !matches!(s, S::Expr(E::Asig(l, _)) if matches!(&**l, E::Campo(Some(o), f) if **o == E::Este && (es_this(&f.nombre) || f.nombre.starts_with("val$")) && c.campos.iter().any(|x| x.nombre == f.nombre && x.es(acc::SYNTHETIC))))
        });
    }

    /// ¿El primer parámetro del constructor es el objeto contenedor?
    pub fn param_externo(&self, c: &Clase, m: &Metodo) -> bool {
        let Some(t0) = m.tipo.args.first() else { return false };
        if let Some(i) = c.info_interna() {
            if let Some(e) = &i.externa {
                return i.acceso & (acc::STATIC | acc::INTERFACE) == 0 && t0.nombre_clase() == Some(e) && !c.es(acc::INTERFACE) && !c.es_registro() && !c.es_enum();
            }
        }
        if let Some((e, me)) = &c.encierra {
            if t0.nombre_clase() != Some(e) || c.es_registro() || c.es_enum() {
                return false;
            }
            match self.captura_ctor(c, m).iter().find(|x| x.0 == 0) {
                Some(k) => return es_this(&k.1),
                // Kotlin solo pasa el contenedor si lo guarda.
                None if c.kotlin => return false,
                None => {}
            }
            if let Some((n, d)) = me {
                return self.clases.get(e).and_then(|k| k.metodo(n, d)).is_some_and(|m| !m.es(acc::STATIC));
            }
        }
        false
    }

    /// Parámetros de constructor guardados en campos sintéticos: (índice, campo, tipo).
    pub fn captura_ctor(&self, c: &Clase, m: &Metodo) -> Vec<(u32, Nom, Tipo)> {
        if !c.campos.iter().any(|f| f.es(acc::SYNTHETIC)) {
            return vec![];
        }
        let Ok(ir) = a_ir(m) else { return vec![] };
        let mut r = vec![];
        let mut de: HashMap<Reg, u32> = HashMap::new();
        for b in ir.bloques.iter().take(3) {
            for i in &b.insts {
                match &i.op {
                    Op::Param(k) => {
                        if let Some(d) = i.dst {
                            de.insert(d, *k);
                        }
                    }
                    Op::Mover => {
                        if let (Some(d), Some(k)) = (i.dst, de.get(&i.args[0]).copied()) {
                            de.insert(d, k);
                        }
                    }
                    Op::CampoEsc(f, false) if (es_this(&f.nombre) || f.nombre.starts_with("val$")) && f.clase == c.nombre.0 && c.campos.iter().any(|x| x.nombre == f.nombre && x.es(acc::SYNTHETIC)) => {
                        if let Some(k) = i.args.get(1).and_then(|a| de.get(a)) {
                            r.push((*k, f.nombre.clone(), f.tipo.clone()));
                        }
                    }
                    _ => {}
                }
            }
        }
        r
    }

    /// Creación de clases internas: separa el objeto contenedor y las capturas.
    pub fn crear(&self, desde: &Clase, m: &std::sync::Arc<RefM>, a: &[E]) -> Option<Result<Crear, String>> {
        let n = m.clase.nombre_clase()?;
        let mut c = Crear { externo: None, m: m.clone(), args: a.to_vec(), tipos: m.tipo.args.clone(), capt: vec![], tcapt: vec![] };
        // Constructor de acceso sintético: el último parámetro es de una clase auxiliar `X$1` y siempre nulo.
        let auxiliar = |t: Option<&Tipo>| t.and_then(|t| t.nombre_clase()).and_then(|n| n.rsplit('$').next().map(|s| n.ends_with("-IA") || !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))).unwrap_or(false);
        let de_acceso = a.last() == Some(&E::Lit(Lit::Nulo)) && auxiliar(m.tipo.args.last()) && self.clases.get(n).and_then(|k| k.metodo("<init>", &m.desc)).is_some_and(|m| m.es(acc::SYNTHETIC));
        let Some(k) = self.clases.get(n) else {
            let i = self.mundo.clase(n)?;
            if i.estatica || i.externa.is_none() || c.args.is_empty() {
                return None;
            }
            c.tipos.remove(0);
            let mut o = c.args.remove(0);
            lineal::sin_no_nulo(&mut o);
            c.externo = Some(o);
            return Some(Ok(c));
        };
        let mm = k.metodo("<init>", &m.desc)?;
        let local = k.encierra.is_some();
        if !local && k.info_interna().is_none_or(|i| i.externa.is_none()) {
            if de_acceso {
                c.args.pop();
                c.tipos.pop();
                return Some(Ok(c));
            }
            return None;
        }
        let mut quitar: Vec<usize> = vec![];
        for (i, f, t) in self.captura_ctor(k, mm) {
            if !es_this(&f) {
                quitar.push(i as usize);
                c.capt.push((f, a.get(i as usize)?.clone()));
                c.tcapt.push(t);
            }
        }
        let externo = self.param_externo(k, mm) || local && !k.kotlin && k.encierra.as_ref().is_some_and(|e| e.1.is_none() && Some(&e.0) == m.tipo.args.first().and_then(|t| t.nombre_clase())) && a.first() == Some(&E::Este);
        if externo {
            quitar.push(0);
            let mut o = a.first()?.clone();
            lineal::sin_no_nulo(&mut o);
            if !local {
                c.externo = Some(o);
            } else if o != E::Este && !matches!(o, E::EsteDe(_)) && !matches!(&o, E::Campo(_, f) if es_this(&f.nombre)) {
                return Some(Err("clase local creada con otro objeto contenedor".into()));
            }
        }
        if de_acceso {
            quitar.push(a.len() - 1);
        }
        let _ = desde;
        quitar.sort_unstable();
        quitar.dedup();
        for i in quitar.into_iter().rev() {
            if i < c.args.len() {
                c.args.remove(i);
                c.tipos.remove(i);
            }
        }
        Some(Ok(c))
    }

    pub fn mapa_enum(&self, clase: &str, campo: &str) -> Option<HashMap<i32, (Nom, Nom)>> {
        mapa_enum(self.clases.get(clase)?, campo)
    }
}

/// ¿Ejecuta código ajeno?
fn llama(v: &[S]) -> bool {
    v.iter().any(|s| {
        let mut si = false;
        s.exprs(&mut |e| e.todo(&mut |e| si |= matches!(e, E::Llamar(..) | E::Nuevo(..) | E::Crear(_) | E::Din(..))));
        s.bloques(&mut |b| si |= llama(b));
        si
    })
}
