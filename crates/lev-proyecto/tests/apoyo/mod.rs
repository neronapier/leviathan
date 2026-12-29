#![allow(dead_code)]
pub mod extraer;
pub mod verdad;

/// Índice de Rand ajustado entre dos particiones de los mismos elementos.
pub fn rand_ajustado(a: &[u32], b: &[u32]) -> f64 {
    use std::collections::HashMap;
    let c2 = |n: u64| (n * n.saturating_sub(1) / 2) as f64;
    let (mut t, mut x, mut y): (HashMap<(u32, u32), u64>, HashMap<u32, u64>, HashMap<u32, u64>) = Default::default();
    for (i, j) in a.iter().zip(b) {
        *t.entry((*i, *j)).or_default() += 1;
        *x.entry(*i).or_default() += 1;
        *y.entry(*j).or_default() += 1;
    }
    let s: f64 = t.values().map(|n| c2(*n)).sum();
    let (sx, sy): (f64, f64) = (x.values().map(|n| c2(*n)).sum(), y.values().map(|n| c2(*n)).sum());
    let e = sx * sy / c2(a.len() as u64).max(1.0);
    let m = (sx + sy) / 2.0;
    if (m - e).abs() < 1e-12 { 1.0 } else { (s - e) / (m - e) }
}
