//! Mide la detección de funciones: `medir [-v] <con símbolos> <sin símbolos> [...]` por pares, o `medir -t <archivo>` para tiempos.
//! La verdad sale de la tabla de símbolos del primero, leída con `object` y no con este crate.

use lev_binario::{Confianza, Origen, cargar};
use object::{Object, ObjectSection, ObjectSymbol, SymbolKind};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

fn verdad(b: &[u8]) -> BTreeMap<u64, String> {
    let f = object::File::parse(b).expect("archivo con símbolos ilegible");
    let codigo: Vec<(u64, u64)> = f.sections().filter(|s| s.kind() == object::SectionKind::Text && !s.name().unwrap_or("").contains("stub")).map(|s| (s.address(), s.address() + s.size())).collect();
    let mut v = BTreeMap::new();
    for s in f.symbols().filter(|s| s.is_definition() && s.kind() == SymbolKind::Text) {
        let n = s.name().unwrap_or("");
        let trozo = n.contains(".cold");
        if !trozo && !n.is_empty() && !n.starts_with("ltmp") && !matches!(n, "runtime.etext" | "_runtime.etext" | "runtime.text" | "_runtime.text") && !n.starts_with("GCC_except") && codigo.iter().any(|c| s.address() >= c.0 && s.address() < c.1) {
            v.insert(s.address(), n.to_string());
        }
    }
    v
}

/// Direcciones con algún símbolo que no declara ser función: ensamblador sin tipo. Ni aciertos ni errores.
fn neutros(b: &[u8]) -> BTreeSet<u64> {
    let f = object::File::parse(b).expect("archivo con símbolos ilegible");
    f.symbols().filter(|s| s.is_definition() && !matches!(s.kind(), SymbolKind::Section | SymbolKind::File) && !s.name().unwrap_or("").contains(".cold")).map(|s| s.address()).collect()
}

fn main() {
    let mut a: Vec<String> = std::env::args().skip(1).collect();
    let detalle = a.first().is_some_and(|x| x == "-v");
    let tiempo = a.first().is_some_and(|x| x == "-t");
    a.retain(|x| x != "-v" && x != "-t");
    if tiempo {
        for r in &a {
            let b = std::fs::read(r).unwrap();
            let t = Instant::now();
            match cargar(&b) {
                Ok(x) => println!("{:>6.1} MB {:>7.3} s  {:>7} funciones {:>7} cadenas {:>6} importaciones  {}  {:?}", b.len() as f64 / 1e6, t.elapsed().as_secs_f64(), x.funciones.len(), x.cadenas.len(), x.importaciones.len(), r, x.notas),
                Err(e) => println!("{r}: {e}"),
            }
        }
        return;
    }
    println!("{:<26} {:>7} {:>7} {:>6} {:>6} {:>7} {:>7} | {:>7} {:>6} | {:>7}", "muestra", "reales", "acierto", "omite", "falsos", "exhau.", "precis.", "seguras", "falsas", "ms");
    let (mut tr, mut ta, mut tf) = (0, 0, 0);
    for par in a.as_chunks::<2>().0 {
        let original = std::fs::read(&par[0]).unwrap();
        let (v, neutros) = (verdad(&original), neutros(&original));
        if v.is_empty() {
            println!("{}: sin símbolos con que comparar", par[0]);
            continue;
        }
        let b = std::fs::read(&par[1]).unwrap();
        let t = Instant::now();
        let x = cargar(&b).expect("no carga");
        let ms = t.elapsed().as_secs_f64() * 1e3;
        let plt: BTreeSet<u64> = x.importaciones.iter().filter_map(|i| i.trampolin).collect();
        // Un trampolín suelto que la tabla de símbolos no nombra no es un error: está identificado como importación.
        let h: Vec<_> = x.funciones.iter().filter(|f| v.contains_key(&f.dir) || (!plt.contains(&f.dir) && !neutros.contains(&f.dir))).collect();
        let hallados: BTreeSet<u64> = h.iter().map(|f| f.dir).collect();
        let acierto = v.keys().filter(|d| hallados.contains(d)).count();
        let falsos: Vec<_> = h.iter().filter(|f| !v.contains_key(&f.dir)).collect();
        let seguras = h.iter().filter(|f| f.confianza == Confianza::Segura).count();
        let falsas = falsos.iter().filter(|f| f.confianza == Confianza::Segura).count();
        let nombre = par[1].rsplit('/').next().unwrap();
        println!(
            "{:<26} {:>7} {:>7} {:>6} {:>6} {:>6.2}% {:>6.2}% | {:>7} {:>6} | {:>7.1}",
            nombre, v.len(), acierto, v.len() - acierto, falsos.len(), 100.0 * acierto as f64 / v.len().max(1) as f64,
            100.0 * acierto as f64 / h.len().max(1) as f64, seguras, falsas, ms
        );
        (tr, ta, tf) = (tr + v.len(), ta + acierto, tf + falsos.len());
        if detalle {
            let mut por: BTreeMap<Origen, (usize, usize)> = BTreeMap::new();
            for f in &h {
                let e = por.entry(f.origen).or_default();
                e.0 += 1;
                e.1 += usize::from(!v.contains_key(&f.dir));
            }
            println!("   por origen (total, falsos): {por:?}");
            for f in falsos.iter().take(std::env::var("N").map_or(25, |n| n.parse().unwrap())) {
                let cerca = v.range(..f.dir).next_back().map(|(d, n)| format!("{n}+{:#x}", f.dir - d)).unwrap_or_default();
                println!("   falso {:#x} {:?} {cerca}", f.dir, f.origen);
            }
            for (d, n) in v.iter().filter(|(d, _)| !hallados.contains(d)).take(std::env::var("N").map_or(25, |n| n.parse().unwrap())) {
                let frag = x.fragmentos.iter().any(|f| f.dir == *d);
                println!("   omite {d:#x} {n}{}", if frag { " (fragmento)" } else { "" });
            }
            println!("   notas: {:?}", x.notas);
        }
    }
    println!("{:<26} {:>7} {:>7} {:>6} {:>6} {:>6.2}% {:>6.2}%", "TOTAL", tr, ta, tr - ta, tf, 100.0 * ta as f64 / tr.max(1) as f64, 100.0 * ta as f64 / (ta + tf).max(1) as f64);
}
