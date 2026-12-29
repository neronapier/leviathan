//! Etapa 1: índice de cada unidad y relaciones entre funciones.
use crate::material::*;
use crate::proyecto::*;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Vista ordenada de una unidad: las funciones se citan por su posición en orden de dirección.
pub struct Indice<'a> {
    pub u: &'a Unidad,
    pub n: u32,
    pub f: Vec<&'a Funcion>,
    pub pos: FxHashMap<u64, u32>,
    pub cadena: FxHashMap<u64, &'a str>,
    /// Funciones a las que llama, sin repetir y ordenadas, con las veces.
    pub llama: Vec<Vec<(u32, u32)>>,
    pub llamada_por: Vec<Vec<u32>>,
    /// Funciones cuya dirección toma.
    pub cita: Vec<Vec<(u32, u32)>>,
    pub citada_por: Vec<Vec<u32>>,
    /// Su dirección está en una palabra de datos: dónde (la primera).
    pub en_datos: Vec<Option<u64>>,
    secc: Vec<&'a Seccion>,
    /// Posiciones en `u.funciones` con una dirección ya vista.
    pub repetidas: Vec<u32>,
}

impl<'a> Indice<'a> {
    pub fn nuevo(u: &'a Unidad, n: u32) -> Self {
        let mut ord: Vec<u32> = (0..u.funciones.len() as u32).collect();
        ord.par_sort_by_key(|k| (u.funciones[*k as usize].dir, *k));
        let mut repetidas = vec![];
        let mut f: Vec<&Funcion> = Vec::with_capacity(ord.len());
        for k in ord {
            let x = &u.funciones[k as usize];
            if f.last().is_some_and(|y| y.dir == x.dir) { repetidas.push(k) } else { f.push(x) }
        }
        let pos: FxHashMap<u64, u32> = f.iter().enumerate().map(|(k, x)| (x.dir, k as u32)).collect();
        let cuenta = |v: Vec<u32>| {
            let mut v = v;
            v.sort_unstable();
            let mut r: Vec<(u32, u32)> = vec![];
            for x in v {
                match r.last_mut() { Some(y) if y.0 == x => y.1 += 1, _ => r.push((x, 1)) }
            }
            r
        };
        let llama: Vec<_> = f.par_iter().map(|x| cuenta(x.llamadas.iter().filter_map(|l| match l.a { Destino::Funcion(d) => pos.get(&d).copied(), _ => None }).collect())).collect();
        let cita: Vec<_> = f.par_iter().map(|x| {
            let args = x.llamadas.iter().flat_map(|l| &l.args).chain(x.accesos.iter().map(|a| &a.guarda)).filter_map(|v| match v { Valor::Funcion(d) => Some(*d), _ => None });
            // El mismo dato puede llegar por los dos caminos; las veces cuentan solo el más completo.
            let datos: Vec<u32> = x.datos.iter().map(|d| d.dir).filter_map(|d| pos.get(&d).copied()).collect();
            let args: Vec<u32> = args.filter_map(|d| pos.get(&d).copied()).collect();
            let mut r = cuenta(datos);
            for (a, n) in cuenta(args) {
                match r.binary_search_by_key(&a, |y| y.0) { Ok(i) => r[i].1 = r[i].1.max(n), Err(i) => r.insert(i, (a, n)) }
            }
            r
        }).collect();
        let inverso = |g: &Vec<Vec<(u32, u32)>>| {
            let mut r = vec![vec![]; f.len()];
            for (k, v) in g.iter().enumerate() {
                v.iter().for_each(|x| r[x.0 as usize].push(k as u32));
            }
            r
        };
        let mut en_datos = vec![None; f.len()];
        for (d, a) in &u.punteros {
            if let Some(k) = pos.get(a) {
                let e: &mut Option<u64> = &mut en_datos[*k as usize];
                *e = Some(e.map_or(*d, |x| x.min(*d)));
            }
        }
        let mut secc: Vec<&Seccion> = u.secciones.iter().filter(|s| s.tam > 0).collect();
        secc.sort_by_key(|s| s.dir);
        Indice { llamada_por: inverso(&llama), citada_por: inverso(&cita), llama, cita, en_datos, secc, repetidas, u, n, cadena: u.cadenas.iter().map(|c| (c.dir, c.texto.as_str())).collect(), pos, f }
    }
    pub fn seccion(&self, d: u64) -> Option<&'a Seccion> {
        let k = self.secc.partition_point(|s| s.dir <= d);
        self.secc[..k].last().copied().filter(|s| d - s.dir < s.tam)
    }
    pub fn refe(&self, k: u32) -> Ref {
        Ref { unidad: self.n, dir: self.f[k as usize].dir }
    }
    /// Función externa a la que llama: importada, o enlazada dentro y reconocida por su firma.
    pub fn importa(&self, l: &Llamada) -> Option<&'a str> {
        match l.a {
            Destino::Importacion(k) => self.u.importaciones.get(k as usize).map(|i| i.nombre.as_str()),
            Destino::Funcion(d) => self.pos.get(&d).map(|k| self.f[*k as usize]).filter(|f| f.origen_nombre == OrigenNombre::Firma || f.origen_nombre == OrigenNombre::Real && f.biblioteca.is_some()).map(|f| f.nombre.as_str()),
            Destino::Indirecta => None,
        }
    }
    pub fn posicion(&self, d: Option<u64>) -> Option<u32> {
        d.and_then(|d| self.pos.get(&d).copied())
    }
}

/// Componentes fuertes (Tarjan sin recursión): número de componente de cada nodo y cuántas hay.
pub fn componentes(g: &[Vec<(u32, u32)>]) -> (Vec<u32>, u32) {
    let n = g.len();
    let (mut ind, mut bajo, mut comp) = (vec![u32::MAX; n], vec![0u32; n], vec![u32::MAX; n]);
    let (mut cont, mut nc) = (0, 0);
    let (mut pila, mut trabajo): (Vec<u32>, Vec<(u32, usize)>) = (vec![], vec![]);
    for r in 0..n as u32 {
        if ind[r as usize] != u32::MAX { continue }
        trabajo.push((r, 0));
        while let Some(&mut (v, ref mut j)) = trabajo.last_mut() {
            let vi = v as usize;
            if *j == 0 {
                ind[vi] = cont;
                bajo[vi] = cont;
                cont += 1;
                pila.push(v);
            }
            if let Some(&(w, _)) = g[vi].get(*j) {
                *j += 1;
                if ind[w as usize] == u32::MAX { trabajo.push((w, 0)) } else if comp[w as usize] == u32::MAX { bajo[vi] = bajo[vi].min(ind[w as usize]) }
                continue;
            }
            // Un nodo sin sucesores entra aquí con j = 0 una sola vez, porque se retira enseguida.
            trabajo.pop();
            if let Some(p) = trabajo.last() { bajo[p.0 as usize] = bajo[p.0 as usize].min(bajo[vi]) }
            if bajo[vi] == ind[vi] {
                while let Some(w) = pila.pop() {
                    comp[w as usize] = nc;
                    if w == v { break }
                }
                nc += 1;
            }
        }
    }
    (comp, nc)
}

pub fn relacionar(ix: &[Indice], r: &mut Relaciones) {
    for i in ix {
        for k in 0..i.f.len() as u32 {
            let de = i.refe(k);
            r.aristas.extend(i.llama[k as usize].iter().map(|(a, n)| Relacion { clase: ClaseRelacion::Llama, de, a: i.refe(*a), veces: *n }));
            r.aristas.extend(i.cita[k as usize].iter().map(|(a, n)| Relacion { clase: ClaseRelacion::Referencia, de, a: i.refe(*a), veces: *n }));
        }
        let (c, nc) = componentes(&i.llama);
        let mut g = vec![vec![]; nc as usize];
        c.iter().enumerate().for_each(|(k, c)| g[*c as usize].push(i.refe(k as u32)));
        let mut g: Vec<_> = g.into_iter().filter(|x| x.len() > 1).collect();
        g.sort();
        r.ciclos.extend(g);
        let mut ent: Vec<u32> = [i.u.entrada, i.u.principal].into_iter().chain(i.u.exportaciones.iter().map(|e| Some(e.dir))).filter_map(|d| i.posicion(d)).collect();
        ent.sort_unstable();
        ent.dedup();
        r.entradas.extend(ent.iter().map(|k| i.refe(*k)));
        // Sin ninguna entrada conocida no se puede afirmar que algo sobre.
        if !ent.is_empty() {
            let mut visto = vec![false; i.f.len()];
            ent.extend((0..i.f.len() as u32).filter(|k| i.en_datos[*k as usize].is_some()));
            while let Some(k) = ent.pop() {
                if std::mem::replace(&mut visto[k as usize], true) { continue }
                ent.extend(i.llama[k as usize].iter().chain(&i.cita[k as usize]).map(|x| x.0));
            }
            r.sin_uso_conocido.extend((0..i.f.len() as u32).filter(|k| !visto[*k as usize]).map(|k| i.refe(k)));
        }
    }
    // Entre unidades: lo que una importa y otra exporta.
    let mut exp: FxHashMap<&str, Vec<(u32, u64)>> = FxHashMap::default();
    for i in ix {
        i.u.exportaciones.iter().for_each(|e| exp.entry(&e.nombre).or_default().push((i.n, e.dir)));
    }
    let mut visto = FxHashSet::default();
    for i in ix {
        for m in &i.u.importaciones {
            let c = exp.get(m.nombre.as_str()).map_or(&[][..], |v| v);
            let ok: Vec<_> = c.iter().filter(|x| x.0 != i.n && (m.biblioteca.is_empty() || m.biblioteca.eq_ignore_ascii_case(&ix[x.0 as usize].u.nombre))).collect();
            // Con varias candidatas no se elige ninguna.
            if let [(u, d)] = ok[..] && visto.insert((i.n, *u, *d)) {
                r.aristas.push(Relacion { clase: ClaseRelacion::Importa, de: Ref { unidad: i.n, dir: 0 }, a: Ref { unidad: *u, dir: *d }, veces: 1 });
            }
        }
    }
    r.aristas.par_sort_unstable();
}
