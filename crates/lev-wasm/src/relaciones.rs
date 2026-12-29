//! Quién llama, lee y escribe qué, según el código ya traducido.
use crate::ir::{Ex, S};
use crate::modulo::{Cte, Modulo};
use lev_comun::grafo::{Certeza, Clase, Frontera, Fuente, Obra, Relacion};
use std::collections::{BTreeMap, HashMap};
use wasmparser::ExternalKind;

#[derive(Clone, Debug, PartialEq)]
pub enum Uso {
    Llama(u32),
    /// Tabla y tipo de la función.
    Indirecta(u32, u32),
    Glob(u32, bool),
    /// Dirección fija de la memoria.
    Mem(u64, bool),
    Texto(String),
}

pub fn usos(m: &Modulo, c: &[S]) -> Vec<Uso> {
    fn ex(m: &Modulo, x: &Ex, v: &mut Vec<Uso>) {
        match x {
            Ex::I32(k) => if let Some(t) = m.texto(*k as u32) { v.push(Uso::Texto(t.into())) },
            Ex::Llama(f, ..) => v.push(Uso::Llama(*f)),
            Ex::Indirecta(t, ty, ..) => v.push(Uso::Indirecta(*t, *ty)),
            Ex::Glob(g, _) => v.push(Uso::Glob(*g, false)),
            Ex::Carga(_, d, o, _) => if let Ex::I32(d) = **d { return v.push(Uso::Mem(d as u32 as u64 + o, false)) },
            _ => {}
        }
        x.hijos().into_iter().for_each(|h| ex(m, h, v));
    }
    fn st(m: &Modulo, c: &[S], v: &mut Vec<Uso>) {
        for s in c {
            match s {
                S::Pon(_, x) | S::Ex(x) | S::Varios(_, x, _) => ex(m, x, v),
                S::PonGlob(g, x) => { ex(m, x, v); v.push(Uso::Glob(*g, true)) }
                S::Guarda(_, d, o, x) => { if let Ex::I32(d) = d { v.push(Uso::Mem(*d as u32 as u64 + o, true)) } else { ex(m, d, v) } ex(m, x, v) }
                S::Si(x, a, b) => { ex(m, x, v); st(m, a, v); st(m, b, v) }
                S::Bloque(_, a) | S::Bucle(_, a) | S::Siempre(a) => st(m, a, v),
                S::Mientras(x, a) | S::Hasta(a, x) => { ex(m, x, v); st(m, a, v) }
                S::Conmuta(x, cs) => { ex(m, x, v); cs.iter().for_each(|c| st(m, &c.cuerpo, v)) }
                S::Retorna(xs) => xs.iter().for_each(|x| ex(m, x, v)),
                S::Salta(_) | S::Trampa | S::Rompe | S::Continua | S::Etiqueta(_) => {}
            }
        }
    }
    let mut v = vec![];
    st(m, c, &mut v);
    v
}

/// Línea en que se define cada función.
fn lineas(t: &str) -> HashMap<&str, u32> {
    t.lines().enumerate().filter_map(|(k, l)| {
        let c = l.strip_prefix("static ")?.strip_suffix(" {")?;
        let c = &c[..c.find('(')?];
        Some((c.rsplit([' ', '*']).next()?, k as u32 + 1))
    }).collect()
}

pub fn grafo(m: &Modulo, nombre: &str, ruta: &str, texto: &str, usos: Vec<(u32, Vec<Uso>)>) -> Obra {
    use Certeza::*;
    let mut o = Obra::default();
    let archivo = o.archivo(ruta);
    let de = ruta.strip_suffix(".c").unwrap_or(ruta);
    let modulo = o.nodo(Clase::Modulo, &format!("m@{de}"), nombre);
    o.situar(modulo, archivo, 0);
    let donde = lineas(texto);
    let fuera = |o: &mut Obra, i: &crate::modulo::Imp| {
        let k = o.de_fuera(&format!("{}.{}", i.modulo, i.campo));
        o.une(modulo, Relacion::Importa, k, Segura, Fuente::Formato);
        k
    };
    let f: Vec<u32> = m.c_func.iter().enumerate().map(|(i, n)| match m.imp_funcs.get(i) {
        Some(x) => { let k = fuera(&mut o, x); o.fronteras.push(Frontera { nodo: k, biblioteca: x.modulo.clone(), nombres: vec![x.campo.clone()], java: None }); k }
        None => { let k = o.nodo(Clase::Funcion, &format!("f@{de}:{i}"), n); o.situar(k, archivo, donde.get(&n[..]).copied().unwrap_or(0)); o.contiene(modulo, k, Fuente::Formato); k }
    }).collect();
    let g: Vec<u32> = m.c_glob.iter().enumerate().map(|(i, n)| match m.imp_globs.get(i) {
        Some(x) => fuera(&mut o, x),
        None => { let k = o.nodo(Clase::Dato, &format!("d@{de}:g{i}"), n); o.situar(k, archivo, 0); o.contiene(modulo, k, Fuente::Formato); k }
    }).collect();
    for (n, k, i) in &m.exportes { if let (ExternalKind::Func | ExternalKind::FuncExact, Some(x)) = (*k, f.get(*i as usize)) { o.exporta.push((n.clone(), *x)) } }
    // Lo que contiene cada tabla: a eso puede llamar quien llama a través de ella.
    let mut tablas: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for e in &m.elems { if let Some((t, _)) = &e.donde { tablas.entry(*t).or_default().extend(e.items.iter().filter_map(|c| if let Cte::Func(x) = c { Some(*x) } else { None })) } }
    let mut nt: HashMap<u32, u32> = HashMap::new();
    for (t, v) in &mut tablas {
        v.sort_unstable();
        v.dedup();
        let k = o.nodo(Clase::Dato, &format!("d@{de}:t{t}"), &format!("tabla{t}"));
        o.situar(k, archivo, 0);
        o.contiene(modulo, k, Fuente::Formato);
        nt.insert(*t, k);
        for x in v { if let Some(x) = f.get(*x as usize) { o.une(k, Relacion::Cita, *x, Segura, Fuente::Datos) } }
    }
    for (i, v) in usos {
        let Some(de_f) = f.get(i as usize).copied() else { continue };
        for u in v {
            match u {
                Uso::Llama(x) => if let Some(x) = f.get(x as usize) { o.une(de_f, Relacion::Llama, *x, Segura, Fuente::Codigo) },
                Uso::Indirecta(t, ty) => {
                    if let Some(k) = nt.get(&t) { o.une(de_f, Relacion::Lee, *k, Segura, Fuente::Codigo) }
                    // Si solo una función de la tabla tiene esa firma, es esa, salvo que el programa cambie la tabla.
                    let valen: Vec<u32> = tablas.get(&t).into_iter().flatten().copied().filter(|x| m.funcs.get(*x as usize).is_some_and(|y| m.canon(*y) == m.canon(ty))).collect();
                    if let [x] = valen[..] && let Some(x) = f.get(x as usize) { o.une(de_f, Relacion::Llama, *x, Deducida, Fuente::Datos) }
                }
                Uso::Glob(x, w) => if let Some(x) = g.get(x as usize) { o.une(de_f, if w { Relacion::Escribe } else { Relacion::Lee }, *x, Segura, Fuente::Codigo) },
                Uso::Mem(d, w) => {
                    let id = format!("d@{de}:m{d:x}");
                    let k = match o.hay(&id) { Some(k) => k, None => { let k = o.nodo(Clase::Dato, &id, &format!("memoria_{d:x}")); o.situar(k, archivo, 0); o.contiene(modulo, k, Fuente::Codigo); k } };
                    o.une(de_f, if w { Relacion::Escribe } else { Relacion::Lee }, k, Segura, Fuente::Codigo)
                }
                // Un número que coincide con la dirección de un texto.
                Uso::Texto(t) => { let s = o.cadena(&t); o.une(de_f, Relacion::Cita, s, Deducida, Fuente::Codigo) }
            }
        }
    }
    o
}
