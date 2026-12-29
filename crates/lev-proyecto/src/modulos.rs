//! Etapa 3: repartir las funciones en módulos.
//!
//! El enlazador coloca seguidos el código, las variables y las constantes de cada objeto. Recuperar los
//! módulos es, pues, decidir dónde cortar la lista de funciones ordenada por dirección. Cada dato compartido
//! une a las funciones que lo usan, tanto más cuanto más raro sea ver ese lazo entre módulos distintos
//! (`PESOS`, medido con programas de ajuste). La partición más verosímil se halla por programación dinámica.
use crate::grafo::Indice;
use crate::material::*;
use crate::origen::{es_ruta_fuente, Origenes};
use crate::proyecto::*;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

pub const CLASES: usize = 14;
pub const TRAMOS: usize = 8;
pub const NOMBRES: [&str; CLASES] = [
    "función llamada solo por una", "función con 2 a 4 llamadores", "función con 5 o más llamadores", "función citada por su dirección", "variable de 2 o 3 funciones",
    "variable de 4 a 8 funciones", "variable de 9 o más funciones", "constante de 2 o 3 funciones", "constante de 4 o más funciones", "cadena común", "variables contiguas",
    "constantes contiguas", "importación poco usada", "misma tabla de punteros",
];

#[derive(Clone)]
pub struct Pesos {
    /// De los lazos de cada clase y tramo de distancia (1, 2, 3-4, 5-8, 9-16, 17-32, 33-64, 65+), parte que
    /// une funciones del mismo módulo.
    pub junto: [[f32; TRAMOS]; CLASES],
    /// Lo mismo para dos funciones cualesquiera a esa distancia.
    pub base: [f32; TRAMOS],
    /// Ventaja de cortar donde los datos de un lado preceden a los del otro.
    pub orden: f32,
    pub escala: f32,
    /// Media y desviación del logaritmo del tamaño de un módulo.
    pub media: f32,
    pub desv: f32,
}

pub fn tramo(d: u32) -> usize {
    (32 - d.max(1).saturating_sub(1).leading_zeros()).min(TRAMOS as u32 - 1) as usize
}

/// Lazo entre dos posiciones (a < b) de la lista de funciones propias.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Lazo {
    pub a: u32,
    pub b: u32,
    pub clase: u8,
}

/// Quién usa cada dato, ordenado por dirección.
type Usos = Vec<(u64, Vec<u32>)>;

fn usos(i: &Indice, prop: &[u32]) -> (Usos, Usos) {
    let mut v: Vec<(u64, u32, bool)> = prop.par_iter().enumerate().flat_map_iter(|(p, k)| {
        i.f[*k as usize].datos.iter().filter_map(move |d| {
            let c = match i.seccion(d.dir)?.clase { ClaseSeccion::Datos => true, ClaseSeccion::Constantes => false, _ => return None };
            Some((d.dir, p as u32, c))
        })
    }).collect();
    v.par_sort_unstable();
    v.dedup();
    let (mut var, mut con): (Usos, Usos) = (vec![], vec![]);
    for (d, p, c) in v {
        let t = if c { &mut var } else { &mut con };
        match t.last_mut() { Some(x) if x.0 == d => x.1.push(p), _ => t.push((d, vec![p])) }
    }
    (var, con)
}

/// `prop`: posiciones del índice que se reparten, en orden de dirección.
pub fn lazos(i: &Indice, prop: &[u32]) -> (Vec<Lazo>, Vec<f32>) {
    let mut en: Vec<u32> = vec![u32::MAX; i.f.len()];
    prop.iter().enumerate().for_each(|(p, k)| en[*k as usize] = p as u32);
    let mut r: Vec<Lazo> = vec![];
    fn cadena(r: &mut Vec<Lazo>, v: &[u32], clase: u8) {
        r.extend(v.windows(2).filter(|w| w[0] != w[1]).map(|w| Lazo { a: w[0], b: w[1], clase }));
    }
    let mut con_propias = |k: u32, otras: &[u32], cl: &dyn Fn(usize) -> u8| {
        let mut v: Vec<u32> = otras.iter().chain([&k]).map(|x| en[*x as usize]).filter(|x| *x != u32::MAX).collect();
        v.sort_unstable();
        v.dedup();
        cadena(&mut r, &v, cl(v.len()));
    };
    for k in prop {
        con_propias(*k, &i.llamada_por[*k as usize], &|n| if n <= 2 { 0 } else if n <= 5 { 1 } else { 2 });
        con_propias(*k, &i.citada_por[*k as usize], &|_| 3);
    }
    let (var, con) = usos(i, prop);
    for (t, es_var) in [(&var, true), (&con, false)] {
        for (_, v) in t {
            cadena(&mut r, v, match (es_var, v.len()) { (true, ..=3) => 4, (true, ..=8) => 5, (true, _) => 6, (_, ..=3) => 7, _ => 8 });
        }
        for w in t.windows(2) {
            if w[1].0 - w[0].0 > 256 { continue }
            // La pareja más próxima, si no comparten ya una función.
            let (mut x, mut y, mut m) = (0, 0, (u32::MAX, 0, 0));
            while let (Some(a), Some(b)) = (w[0].1.get(x), w[1].1.get(y)) {
                m = m.min((a.abs_diff(*b), *a.min(b), *a.max(b)));
                if a < b { x += 1 } else { y += 1 }
            }
            if m.0 > 0 { r.push(Lazo { a: m.1, b: m.2, clase: if es_var { 10 } else { 11 } }) }
        }
    }
    // Tablas de punteros a función: cada puntero es de la última variable citada que lo precede.
    let mut tabla: FxHashMap<u64, Vec<u32>> = FxHashMap::default();
    for (d, a) in &i.u.punteros {
        let Some(p) = i.pos.get(a).map(|k| en[*k as usize]).filter(|p| *p != u32::MAX) else { continue };
        for t in [&var, &con] {
            let k = t.partition_point(|x| x.0 <= *d);
            if k == 0 || *d - t[k - 1].0 > 8192 || i.seccion(*d).map(|s| s.dir) != i.seccion(t[k - 1].0).map(|s| s.dir) { continue }
            let v = tabla.entry(t[k - 1].0).or_insert_with(|| if t[k - 1].1.len() <= 4 { t[k - 1].1.clone() } else { vec![] });
            v.push(p);
        }
    }
    for mut v in tabla.into_values() {
        v.sort_unstable();
        v.dedup();
        cadena(&mut r, &v, 13);
    }
    let mut otros: Vec<(u64, u32)> = vec![];
    let mut imp: Vec<(u32, u32)> = vec![];
    for (p, k) in prop.iter().enumerate() {
        otros.extend(i.f[*k as usize].cadenas.iter().map(|c| (*c, p as u32)));
        imp.extend(i.f[*k as usize].llamadas.iter().filter_map(|l| match l.a { Destino::Importacion(x) => Some((x, p as u32)), _ => None }));
    }
    fn grupos<T: Ord + Copy>(v: &mut Vec<(T, u32)>, mut f: impl FnMut(&[u32])) {
        v.sort_unstable();
        v.dedup();
        for g in v.chunk_by(|a, b| a.0 == b.0) {
            f(&g.iter().map(|x| x.1).collect::<Vec<_>>());
        }
    }
    grupos(&mut otros, |g| if g.len() <= 6 { cadena(&mut r, g, 9) });
    grupos(&mut imp, |g| if g.len() <= 4 { cadena(&mut r, g, 12) });
    // Las sumas en coma flotante dependen del orden.
    r.par_sort_unstable();
    (r, orden(prop.len(), &var, &con))
}

/// Para cada hueco p|p+1: cuánto respaldan los datos que ahí cambie el objeto (0 a 1).
/// Se miran las 12 funciones de cada lado y solo los datos de uso local.
fn orden(n: usize, var: &Usos, con: &Usos) -> Vec<f32> {
    const W: usize = 12;
    let mut r = vec![0f32; n.saturating_sub(1)];
    for t in [var, con] {
        let mut de: Vec<Vec<u64>> = vec![vec![]; n];
        for (d, v) in t {
            if v.last().zip(v.first()).is_some_and(|(b, a)| b - a <= 2 * W as u32) {
                v.iter().for_each(|p| de[*p as usize].push(*d));
            }
        }
        let x: Vec<f32> = (0..r.len()).into_par_iter().map(|p| {
            let iz: Vec<u64> = de[(p + 1).saturating_sub(W)..=p].iter().flatten().copied().collect();
            let dr: Vec<u64> = de[p + 1..(p + 1 + W).min(n)].iter().flatten().copied().collect();
            if iz.is_empty() || dr.is_empty() || iz.len() > 2000 || dr.len() > 2000 { return 0.0 }
            let m = *dr.iter().min().unwrap_or(&0);
            let mal = iz.iter().filter(|d| **d >= m).count();
            if mal > 0 { return 0.0 }
            // Cuanto más cerca está el salto de este hueco, más señala a este y no a sus vecinos.
            let (a, b) = (de[p].is_empty() as u32 as f32, de[p + 1].is_empty() as u32 as f32);
            (1.0 - 0.3 * a - 0.3 * b) * (iz.len().min(dr.len()) as f32 / 4.0).min(1.0)
        }).collect();
        r.iter_mut().zip(x).for_each(|(r, x)| *r += x / 2.0);
    }
    r
}

const MAXIMO: usize = 4000;

/// Partición más verosímil: posiciones donde empieza cada módulo. `ancla`: archivo conocido.
///
/// Un módulo gana por cada lazo interno el logaritmo de lo que ese lazo favorece «mismo módulo», y pierde
/// por los que cabría esperar entre sus parejas según la densidad de lazos del propio programa.
pub fn cortar(n: usize, l: &[Lazo], ord: &[f32], ancla: &[Option<u32>], w: &Pesos) -> Vec<usize> {
    if n == 0 { return vec![] }
    let tope = MAXIMO.min(n);
    let mut hay = [[0f64; TRAMOS]; CLASES];
    l.iter().for_each(|x| hay[x.clase as usize][tramo(x.b - x.a)] += 1.0);
    let mut parejas = [0f64; TRAMOS];
    (1..n).for_each(|d| parejas[tramo(d as u32)] += (n - d) as f64);
    let razon = |s: f32, b: f32| (s / b, (1.0 - s) / (1.0 - b));
    let mut peso = [[0f32; TRAMOS]; CLASES];
    let mut falta = [0f64; TRAMOS];
    for c in 0..CLASES {
        for t in 0..TRAMOS {
            let (a, b) = razon(w.junto[c][t], w.base[t]);
            peso[c][t] = (a / b).ln() * w.escala;
            if parejas[t] > 0.0 { falta[t] += hay[c][t] / parejas[t] * (a - b) as f64 * w.escala as f64 }
        }
    }
    // Coste fijo de un módulo de k funciones.
    let mut tam = vec![0f32; tope + 1];
    let (mut fila, mut suma) = (0f64, 0f64);
    for (k, t) in tam.iter_mut().enumerate().skip(1) {
        if k > 1 { fila += falta[tramo(k as u32 - 1)] }
        suma += fila;
        let x = (k as f32).ln();
        *t = x + (x - w.media).powi(2) / (2.0 * w.desv * w.desv) + suma as f32;
    }
    // Lazos por su extremo final.
    let mut ini = vec![0u32; n + 1];
    l.iter().for_each(|x| ini[x.b as usize + 1] += 1);
    (0..n).for_each(|k| ini[k + 1] += ini[k]);
    let mut sig = ini.clone();
    let mut lz = vec![(0u32, 0f32); l.len()];
    for x in l {
        let k = &mut sig[x.b as usize];
        lz[*k as usize] = (x.a, peso[x.clase as usize][tramo(x.b - x.a)]);
        *k += 1;
    }
    // Dos anclas distintas no pueden quedar juntas: el módulo no empieza antes de `lim`.
    let mut lim = vec![0usize; n + 1];
    let (mut ult, mut cambio): (Option<(usize, u32)>, usize) = (None, 0);
    for p in 0..n {
        if let Some(a) = ancla[p] {
            if let Some((q, b)) = ult && b != a { cambio = q + 1 }
            ult = Some((p, a));
        }
        lim[p + 1] = cambio;
    }
    // abre[p]: mejor coste de lo anterior a p menos lo ganado por un módulo que empieza en p y sigue abierto.
    let mut abre = vec![0f32; n + 1];
    let mut mejor = vec![0f32; n + 1];
    let mut de = vec![0usize; n + 1];
    let mut suma = vec![0f32; n];
    for q in 1..=n {
        let ini_q = q.saturating_sub(tope);
        let v = &lz[ini[q - 1] as usize..ini[q] as usize];
        if let Some(hasta) = v.iter().map(|x| x.0 as usize).max().filter(|h| *h >= ini_q) {
            v.iter().for_each(|x| suma[x.0 as usize] += x.1);
            let mut s = 0.0;
            for p in (ini_q..=hasta).rev() {
                s += suma[p];
                abre[p] -= s;
            }
            v.iter().for_each(|x| suma[x.0 as usize] = 0.0);
        }
        let desde = lim[q].max(ini_q);
        let (mut m, mut mp) = (f32::INFINITY, desde);
        for (p, (a, t)) in abre[desde..q].iter().zip(tam[..=q - desde].iter().rev()).enumerate() {
            let c = a + t;
            if c < m { m = c; mp = desde + p }
        }
        mejor[q] = m;
        de[q] = mp;
        if q < n { abre[q] = m - w.orden * ord[q - 1] }
    }
    let mut r = vec![];
    let mut q = n;
    while q > 0 {
        r.push(de[q]);
        q = de[q];
    }
    r.reverse();
    r
}

/// Módulo antes de recibir nombre.
pub struct Grupo {
    pub funciones: Vec<u32>,
    pub origen: Origen,
    pub ruta: Option<String>,
    pub certeza: Certeza,
    pub evidencia: Vec<Evidencia>,
}

pub fn agrupar(i: &Indice, o: &Origenes, w: &Pesos) -> Vec<Grupo> {
    let mut r: Vec<Grupo> = vec![];
    // Con ruta de depuración no hay nada que deducir.
    let mut por_ruta: FxHashMap<&str, Vec<u32>> = FxHashMap::default();
    let mut ajenas: FxHashMap<(Origen, String), Vec<u32>> = FxHashMap::default();
    let mut prop: Vec<u32> = vec![];
    for k in 0..i.f.len() as u32 {
        let f = i.f[k as usize];
        match o.de[k as usize] {
            q @ (Origen::Arranque | Origen::Biblioteca) => ajenas.entry((q, f.biblioteca.clone().unwrap_or_default())).or_default().push(k),
            _ => match &f.fuente { Some(s) => por_ruta.entry(s).or_default().push(k), None => prop.push(k) },
        }
    }
    for (s, v) in por_ruta {
        let e = Evidencia::en(i.f[v[0] as usize].dir, format!("la depuración sitúa sus {} funciones en {s}", v.len()));
        r.push(Grupo { funciones: v, origen: Origen::Propio, ruta: Some(s.into()), certeza: Certeza::Hecho, evidencia: vec![e] });
    }
    for ((q, b), v) in ajenas {
        let e = Evidencia::de(match (q, b.as_str()) { (Origen::Arranque, _) => "código de arranque".into(), (_, "") => "funciones de biblioteca sin identificar".into(), (_, b) => format!("funciones de {b}") });
        r.push(Grupo { funciones: v, origen: q, ruta: (!b.is_empty()).then_some(b), certeza: Certeza::Deducido, evidencia: vec![e] });
    }
    // Rutas citadas por aserciones: anclas.
    let mut rutas: Vec<&str> = vec![];
    let mut num: FxHashMap<&str, u32> = FxHashMap::default();
    let ancla: Vec<Option<u32>> = prop.iter().map(|k| {
        let mut s = i.f[*k as usize].cadenas.iter().filter_map(|c| i.cadena.get(c).copied()).filter(|s| es_ruta_fuente(s));
        let a = s.next()?;
        s.all(|x| x == a).then(|| *num.entry(a).or_insert_with(|| { rutas.push(a); rutas.len() as u32 - 1 }))
    }).collect();
    // Una ruta que solo cita una función puede ser un mensaje cualquiera; con dos o más, seguidas, es un ancla.
    let mut veces = vec![0u32; rutas.len()];
    ancla.iter().flatten().for_each(|a| veces[*a as usize] += 1);
    let ancla: Vec<Option<u32>> = ancla.into_iter().map(|a| a.filter(|a| veces[*a as usize] > 1)).collect();

    // El código anterior al arranque son secciones aparte (`main` y trozos poco usados): su sitio no informa.
    let previas = i.posicion(i.u.entrada).filter(|e| o.de[*e as usize] == Origen::Arranque).map_or(0, |e| prop.partition_point(|k| *k < e));
    let previas = if previas * 4 > prop.len() { 0 } else { previas };
    let (l, ord) = lazos(i, &prop);
    let q = previas as u32;
    let l2: Vec<Lazo> = l.iter().filter(|x| x.a >= q).map(|x| Lazo { a: x.a - q, b: x.b - q, clase: x.clase }).collect();
    let n = prop.len() - previas;
    let cortes = cortar(n, &l2, ord.get(previas..).unwrap_or(&[]), &ancla[previas..], w);
    let mut de = vec![u32::MAX; prop.len()];
    let mut gs: Vec<Vec<usize>> = vec![];
    for (c, p) in cortes.iter().enumerate() {
        let fin = cortes.get(c + 1).copied().unwrap_or(n);
        de[p + previas..fin + previas].fill(c as u32);
        gs.push((p + previas..fin + previas).collect());
    }
    // Cada función previa va al módulo con el que comparte más, si destaca.
    let mut vec_: Vec<Vec<(u32, f32)>> = vec![vec![]; previas];
    if previas > 0 {
        let (var, con) = usos(i, &prop);
        let mut vota = |v: &[u32], p: f32| for a in v.iter().filter(|a| **a < q) {
            v.iter().filter(|b| **b >= q).for_each(|b| vec_[*a as usize].push((de[*b as usize], p / v.len() as f32)));
        };
        for (_, v) in var.iter().chain(&con).filter(|x| x.1.len() < 40) { vota(v, 4.0) }
        let mut en = vec![u32::MAX; i.f.len()];
        prop.iter().enumerate().for_each(|(p, k)| en[*k as usize] = p as u32);
        for (p, k) in prop.iter().enumerate() {
            let mut v: Vec<u32> = i.llamada_por[*k as usize].iter().map(|x| en[*x as usize]).filter(|x| *x != u32::MAX).chain([p as u32]).collect();
            v.sort_unstable();
            v.dedup();
            if v.len() < 40 && v[0] < q { vota(&v, if v.len() == 2 { 2.0 } else { 1.0 }) }
        }
    }
    let mut sueltas = vec![];
    for (p, mut v) in vec_.into_iter().enumerate() {
        v.sort_by_key(|x| x.0);
        let mut t: Vec<(u32, f32)> = vec![];
        v.into_iter().for_each(|x| match t.last_mut() { Some(y) if y.0 == x.0 => y.1 += x.1, _ => t.push(x) });
        t.sort_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
        match t[..] {
            [a, ..] if a.1 >= 1.0 && t.get(1).is_none_or(|b| a.1 >= 1.5 * b.1) => { de[p] = a.0; gs[a.0 as usize].push(p) }
            _ => sueltas.push(p),
        }
    }
    gs.extend(sueltas.into_iter().map(|p| vec![p]));
    // Grupos con la misma ancla son el mismo archivo.
    let mut con_ancla: FxHashMap<u32, usize> = FxHashMap::default();
    let mut fin: Vec<(Vec<usize>, Option<u32>)> = vec![];
    for g in gs {
        let a = g.iter().find_map(|p| ancla[*p]);
        match a.and_then(|a| con_ancla.get(&a).copied()) {
            Some(k) => fin[k].0.extend(g),
            None => { if let Some(a) = a { con_ancla.insert(a, fin.len()); } fin.push((g, a)) }
        }
    }
    let mut grupo_de = vec![u32::MAX; prop.len()];
    fin.iter().enumerate().for_each(|(k, g)| g.0.iter().for_each(|p| grupo_de[*p] = k as u32));
    let mut cuenta = vec![[0u32; CLASES]; fin.len()];
    l.iter().filter(|x| grupo_de[x.a as usize] == grupo_de[x.b as usize]).for_each(|x| cuenta[grupo_de[x.a as usize] as usize][x.clase as usize] += 1);
    for ((mut g, a), c) in fin.into_iter().zip(cuenta) {
        g.sort_unstable();
        let f0 = i.f[prop[g[0]] as usize].dir;
        let mut e = vec![];
        if let Some(a) = a {
            let x = g.iter().filter(|p| ancla[**p] == Some(a)).count();
            let p = g.iter().find(|p| ancla[**p] == Some(a)).map_or(0, |p| i.f[prop[*p] as usize].dir);
            e.push(Evidencia::en(p, format!("{x} de sus {} funciones citan la ruta «{}»", g.len(), rutas[a as usize])));
        }
        if g.len() > 1 { e.push(Evidencia::en(f0, format!("{} funciones vecinas en el binario", g.len()))) }
        let mut c: Vec<(u32, usize)> = c.into_iter().enumerate().filter(|x| x.1 > 0).map(|(k, n)| (n, k)).collect();
        c.sort_by(|a, b| b.cmp(a));
        e.extend(c.iter().take(3).map(|(n, k)| Evidencia::de(format!("{n} lazos internos: {}", NOMBRES[*k]))));
        if e.is_empty() { e.push(Evidencia::en(f0, "sin lazos suficientes con ningún módulo")) }
        r.push(Grupo { funciones: g.iter().map(|p| prop[*p]).collect(), origen: Origen::Propio, ruta: a.map(|a| rutas[a as usize].to_string()), certeza: if a.is_some() { Certeza::Deducido } else { Certeza::Propuesto }, evidencia: e });
    }
    r.par_sort_by_key(|g| g.funciones[0]);
    r
}

/// Medidos con lua, zlib, bzip2, chibicc y ninja (gcc y clang): `medir --ajustar`.
pub static PESOS: Pesos = Pesos {
    junto: [
        [0.990, 0.977, 0.883, 0.843, 0.707, 0.698, 0.575, 0.226], // función llamada solo por una
        [0.990, 0.983, 0.960, 0.943, 0.762, 0.556, 0.463, 0.151], // función con 2 a 4 llamadores
        [0.984, 0.963, 0.954, 0.881, 0.747, 0.487, 0.179, 0.035], // función con 5 o más llamadores
        [0.964, 0.941, 0.938, 0.802, 0.708, 0.666, 0.421, 0.156], // función citada por su dirección
        [0.990, 0.961, 0.937, 0.904, 0.706, 0.668, 0.789, 0.232], // variable de 2 o 3 funciones
        [0.990, 0.981, 0.941, 0.882, 0.871, 0.737, 0.690, 0.150], // variable de 4 a 8 funciones
        [0.965, 0.920, 0.941, 0.802, 0.665, 0.438, 0.527, 0.078], // variable de 9 o más funciones
        [0.988, 0.479, 0.885, 0.630, 0.695, 0.406, 0.078, 0.063], // constante de 2 o 3 funciones
        [0.990, 0.979, 0.969, 0.938, 0.768, 0.560, 0.381, 0.013], // constante de 4 o más funciones
        [0.990, 0.933, 0.904, 0.893, 0.557, 0.746, 0.405, 0.067], // cadena común
        [0.935, 0.848, 0.819, 0.677, 0.370, 0.363, 0.116, 0.017], // variables contiguas
        [0.899, 0.770, 0.802, 0.721, 0.509, 0.281, 0.175, 0.086], // constantes contiguas
        [0.987, 0.920, 0.918, 0.889, 0.442, 0.302, 0.134, 0.134], // importación poco usada
        [0.990, 0.938, 0.895, 0.806, 0.729, 0.529, 0.205, 0.071], // misma tabla de punteros
    ],
    base: [0.915, 0.855, 0.780, 0.664, 0.484, 0.274, 0.130, 0.050],
    orden: 3.0, escala: 0.8, media: 2.8, desv: 1.1,
};
