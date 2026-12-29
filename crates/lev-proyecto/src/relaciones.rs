//! Lo que se sabe de un programa nativo, como nodos y relaciones. Las identidades son direcciones: no cambian al corregir
//! un nombre ni al repetir el análisis.
use crate::ancla::Ancla;
use crate::grafo::Indice;
use crate::material::*;
use crate::proyecto::{self as p, Papel, Tipo, TipoCampo};
use crate::tipos::UsoCampo;
use lev_comun::grafo::{Certeza, Clase, Frontera, Fuente, Obra, Relacion, NADA};
use rustc_hash::FxHashMap;

fn certeza(c: p::Certeza) -> Certeza {
    if c == p::Certeza::Hecho { Certeza::Segura } else { Certeza::Deducida }
}

pub fn obra(i: &Indice, tipos: &[Tipo], campos: &[UsoCampo], modulos: &[p::Modulo]) -> Obra {
    use Certeza::*;
    let u = i.u;
    let mut o = Obra::default();
    if i.f.is_empty() { return o }
    let f: Vec<u32> = i.f.iter().map(|f| o.nodo(Clase::Funcion, &format!("f@{:x}", f.dir), &f.nombre)).collect();
    let de = |d: u64| i.pos.get(&d).map(|k| f[*k as usize]);
    // Datos con nombre, por dirección, para saber en cuál cae cada acceso.
    let mut ds: Vec<&Dato> = u.datos.iter().collect();
    ds.sort_by_key(|d| d.dir);
    let nd: Vec<u32> = ds.iter().map(|d| o.nodo(Clase::Dato, &format!("d@{:x}", d.dir), &d.nombre)).collect();
    let ns: FxHashMap<u64, u32> = u.cadenas.iter().map(|c| (c.dir, o.nodo(Clase::Cadena, &format!("s@{:x}", c.dir), &c.texto))).collect();
    let en = |d: u64| -> Option<u32> {
        let k = ds.partition_point(|x| x.dir <= d).checked_sub(1)?;
        (d - ds[k].dir < ds[k].tam.max(1)).then(|| nd[k])
    };
    let ni: Vec<u32> = u.importaciones.iter().map(|x| {
        let k = o.de_fuera(&x.nombre);
        o.fronteras.push(Frontera { nodo: k, biblioteca: x.biblioteca.clone(), nombres: vec![x.nombre.clone()], java: None });
        k
    }).collect();
    for x in &u.exportaciones { if let Some(k) = de(x.dir) { o.exporta.push((x.nombre.clone(), k)) } }

    for m in modulos {
        let Some(d) = m.funciones.first() else { continue };
        let k = o.nodo(Clase::Modulo, &format!("m@{d:x}"), &m.nombre);
        for x in m.funciones.iter().filter_map(|d| de(*d)) { o.une(k, Relacion::Contiene, x, certeza(m.certeza), Fuente::Agrupacion) }
    }
    for (k, x) in i.f.iter().enumerate() {
        let yo = f[k];
        if let Some(r) = x.fuente.as_deref().filter(|r| !r.is_empty()) { let a = o.archivo(r); o.une(a, Relacion::Contiene, yo, Segura, Fuente::Formato) }
        for (a, n) in &i.llama[k] { o.une_veces(yo, Relacion::Llama, f[*a as usize], Segura, Fuente::Codigo, *n) }
        for (a, n) in &i.cita[k] { o.une_veces(yo, Relacion::Cita, f[*a as usize], Segura, Fuente::Codigo, *n) }
        for l in &x.llamadas { if let Destino::Importacion(n) = l.a && let Some(n) = ni.get(n as usize) { o.une(yo, Relacion::Llama, *n, Segura, Fuente::Codigo) } }
        for c in &x.cadenas { if let Some(s) = ns.get(c) { o.une(yo, Relacion::Cita, *s, Segura, Fuente::Codigo) } }
        for d in x.datos.iter().filter(|d| !i.pos.contains_key(&d.dir)) {
            let que = match d.uso { Uso::Lee => Relacion::Lee, Uso::Escribe => Relacion::Escribe, Uso::Direccion => Relacion::Cita };
            if let Some(s) = ns.get(&d.dir) { if !x.cadenas.contains(&d.dir) { o.une(yo, Relacion::Cita, *s, Segura, Fuente::Codigo) } continue }
            let k = en(d.dir).unwrap_or_else(|| o.nodo(Clase::Dato, &format!("d@{:x}", d.dir), &format!("dato_{:x}", d.dir)));
            o.une(yo, que, k, Segura, Fuente::Codigo)
        }
    }
    punteros(i, &mut o, &de, &en, &ns);

    // ---------- Tipos ----------
    let mut veces: FxHashMap<u64, u32> = FxHashMap::default();
    let id: Vec<String> = tipos.iter().map(|t| match Ancla::de(t) {
        Some(a) => a.texto(),
        None => { let d = campos.iter().find(|c| std::ptr::eq(&tipos[c.tipo as usize], t)).map_or(0, |c| i.f[c.f as usize].dir); let n = veces.entry(d).or_default(); *n += 1; format!("?{d:x}.{n}") }
    }).collect();
    let nt: Vec<u32> = tipos.iter().zip(&id).map(|(t, i)| o.nodo(Clase::Tipo, &format!("t@{i}"), &t.nombre)).collect();
    let mut nc: Vec<Vec<u32>> = Vec::with_capacity(tipos.len());
    for (k, t) in tipos.iter().enumerate() {
        let propia = matches!(t.clase, p::ClaseTipo::Propia { .. });
        nc.push(t.campos.iter().map(|c| {
            let x = o.nodo(Clase::Campo, &format!("k@{}+{:x}", id[k], c.desp), &format!("{}.{}", t.nombre, c.nombre));
            let de_quien = if propia { Fuente::Usuario } else { Fuente::Accesos };
            o.une(nt[k], Relacion::Contiene, x, Deducida, de_quien);
            if let TipoCampo::Puntero(Some(a)) = c.tipo && let Some(a) = nt.get(a as usize) { o.une(x, Relacion::Usa, *a, Deducida, de_quien) }
            x
        }).collect());
        let cz = certeza(t.certeza);
        if let Some(b) = t.base.and_then(|b| nt.get(b as usize)) { o.une(nt[k], Relacion::Hereda, *b, cz, Fuente::Datos) }
        // Lo que dice la tabla virtual.
        if !t.tablas().is_empty() { for m in t.metodos.iter().filter_map(|m| de(*m)) { o.une(nt[k], Relacion::Contiene, m, cz, Fuente::Datos) } }
        for (r, papel) in &t.usos {
            let suyo = u.correccion.apuntan.iter().any(|a| a.0 == r.dir && a.1 == *papel);
            if let Some(x) = de(r.dir) { o.une(x, Relacion::Usa, nt[k], Deducida, if suyo { Fuente::Usuario } else { Fuente::Accesos }) }
        }
        for (d, c) in &t.globales { if let Some(x) = en(*d) { o.une(x, Relacion::Usa, nt[k], Deducida, if u.correccion.datos.iter().any(|a| (a.0, a.1) == (*d, *c)) { Fuente::Usuario } else { Fuente::Accesos }) } }
    }
    for c in campos {
        let t = c.tipo as usize;
        let Some(k) = tipos[t].campos.iter().position(|x| x.desp <= c.desp && c.desp < x.desp + x.ancho as u64 * x.elementos.max(1) as u64) else { continue };
        o.une_veces(f[c.f as usize], if c.escribe { Relacion::Escribe } else { Relacion::Lee }, nc[t][k], Deducida, Fuente::Accesos, c.n);
    }
    // Quien usa un campo usa el tipo, aunque no lo reciba ni lo devuelva.
    let mut vistos: Vec<(u32, u32)> = campos.iter().map(|c| (c.f, c.tipo)).collect();
    vistos.sort_unstable();
    vistos.dedup();
    for (x, t) in vistos { if !tipos[t as usize].usos.iter().any(|(r, p)| r.dir == i.f[x as usize].dir && matches!(p, Papel::Parametro(_) | Papel::Retorno)) { o.une(f[x as usize], Relacion::Usa, nt[t as usize], Deducida, Fuente::Accesos) } }
    o
}

/// Direcciones escritas en los datos: tablas de funciones, listas de textos y métodos que se registran en Java.
fn punteros(i: &Indice, o: &mut Obra, de: &dyn Fn(u64) -> Option<u32>, en: &dyn Fn(u64) -> Option<u32>, ns: &FxHashMap<u64, u32>) {
    let mut v = i.u.punteros.clone();
    v.sort_unstable();
    v.dedup();
    let p: FxHashMap<u64, u64> = v.iter().copied().collect();
    // Una serie seguida de direcciones de función sin nombre propio es una sola tabla.
    let (mut fin, mut tabla) = (u64::MAX, NADA);
    for (d, a) in v {
        let fun = de(a);
        let origen = match en(d) {
            Some(k) => k,
            None if fun.is_none() => continue,
            None => {
                if d != fin { tabla = o.nodo(Clase::Dato, &format!("d@{d:x}"), &format!("tabla_{d:x}")) }
                fin = d.wrapping_add(8);
                tabla
            }
        };
        let Some(destino) = fun.or_else(|| ns.get(&a).copied()).or_else(|| en(a)) else { continue };
        if destino != origen { o.une(origen, Relacion::Cita, destino, Certeza::Deducida, Fuente::Datos) }
        // `{"nombre", "(I)V", funcion}`: lo que se pasa a `RegisterNatives`.
        let texto = |d: u64| i.cadena.get(p.get(&d)?).copied();
        if let Some(k) = fun && let (Some(s), Some(n)) = (texto(d.wrapping_sub(8)), texto(d.wrapping_sub(16))) && s.starts_with('(') && s.contains(')') && !n.is_empty() && n.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '$') {
            o.registra.push((n.into(), s.into(), k))
        }
    }
}
