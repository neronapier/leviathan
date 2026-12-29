//! Comprobación independiente: ninguna función se pierde, se repite ni cambia salvo en los nombres anotados.
use crate::material::*;
use crate::proyecto::*;
use crate::texto::{piezas, Pieza};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Problemas hallados; vacío si el proyecto es fiel al material.
pub fn comprobar(m: &Material, p: &Proyecto) -> Vec<String> {
    let mut r = vec![];
    let mut func: FxHashMap<Ref, &Funcion> = FxHashMap::default();
    for (n, u) in m.unidades.iter().enumerate() {
        for f in &u.funciones { func.entry(Ref { unidad: n as u32, dir: f.dir }).or_insert(f); }
    }
    let mut visto: FxHashSet<Ref> = FxHashSet::default();
    for x in &p.modulos {
        for d in &x.funciones {
            let q = Ref { unidad: x.unidad, dir: *d };
            if !func.contains_key(&q) { r.push(format!("El módulo {} contiene {d:#x}, que no está en el material.", x.nombre)) }
            if !visto.insert(q) { r.push(format!("La función {d:#x} está en más de un módulo.")) }
        }
    }
    if visto.len() < func.len() { r.push(format!("{} funciones no están en ningún módulo.", func.len() - visto.len())) }
    if p.archivos.is_empty() { return r }

    let mut sitio: FxHashMap<Ref, &Sitio> = FxHashMap::default();
    let mut por_arch: Vec<&Sitio> = p.sitios.iter().collect();
    por_arch.sort_by_key(|s| (s.archivo, s.ini));
    for w in por_arch.windows(2) {
        if w[0].archivo == w[1].archivo && w[0].fin > w[1].ini { r.push(format!("Las funciones {:#x} y {:#x} se solapan en su archivo.", w[0].de.dir, w[1].de.dir)) }
    }
    for s in &p.sitios {
        if sitio.insert(s.de, s).is_some() { r.push(format!("La función {:#x} está escrita más de una vez.", s.de.dir)) }
    }
    // Un nombre nuevo solo vale por los anteriores que se anotaron en su unidad.
    let mut antes: FxHashMap<(u32, &str), Vec<&str>> = FxHashMap::default();
    p.renombres.iter().filter(|x| x.aplicado).for_each(|x| antes.entry((x.de.unidad, &x.ahora)).or_default().push(&x.antes));
    let mut mal: Vec<String> = func.par_iter().filter_map(|(q, f)| {
        let Some(s) = sitio.get(q) else { return Some(format!("La función {:#x} no está escrita en ningún archivo.", q.dir)) };
        let Some(Contenido::Texto(t)) = p.archivos.get(s.archivo as usize).map(|a| &a.contenido) else { return Some(format!("La función {:#x} apunta a un archivo sin texto.", q.dir)) };
        let Some(t) = t.get(s.ini as usize..s.fin as usize) else { return Some(format!("La función {:#x} tiene un sitio imposible.", q.dir)) };
        let igual = if s.comentada {
            t.lines().count() == f.texto.lines().count() && t.lines().zip(f.texto.lines()).all(|(a, b)| a.strip_prefix("// ").is_some_and(|a| a.starts_with(b.trim_end_matches('\r'))))
        } else {
            let (a, b) = (piezas(&f.texto), piezas(t));
            a.len() == b.len() && a.into_iter().zip(b).all(|(x, y)| {
                let (v, n) = (&f.texto[x.1], &t[y.1]);
                x.0 == y.0 && (v == n || x.0 == Pieza::Nombre && antes.get(&(q.unidad, n)).is_some_and(|l| l.contains(&v)))
            })
        };
        (!igual).then(|| format!("El texto de la función {:#x} cambió en algo más que los nombres anotados.", q.dir))
    }).collect();
    mal.sort();
    r.extend(mal);
    r
}
