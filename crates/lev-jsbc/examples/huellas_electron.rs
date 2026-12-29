//! Genera `src/v8/tablas/huellas.txt` con el índice oficial de publicaciones de Electron:
//! `curl -o releases.json https://releases.electronjs.org/releases.json`
//! `cargo run --release --example huellas_electron -- releases.json <día de la descarga> src/v8/tablas/huellas.txt [versiones que no se cuentan]`
//!
//! El índice crece con cada publicación: para repetir un archivo antiguo, detrás van las versiones que aún no estaban.
use std::collections::BTreeMap;

/// Valor de `"clave":"valor"` en un objeto sin anidar.
fn campo<'a>(o: &'a str, k: &str) -> Option<&'a str> {
    let r = o.split_once(&format!("\"{k}\":"))?.1.trim_start().strip_prefix('"')?;
    r.split_once('"').map(|x| x.0)
}
fn numeros(v: &str) -> Vec<u64> {
    v.split(|c: char| !c.is_ascii_digit()).filter_map(|x| x.parse().ok()).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = std::fs::read_to_string(&a[1]).unwrap();
    let mut d: BTreeMap<([u64; 4], &str), Vec<&str>> = BTreeMap::new();
    let mut n = 0;
    for o in t.split('{') {
        let (Some(v), Some(m)) = (campo(o, "version"), campo(o, "v8")) else { continue };
        n += 1;
        // `15.6.75.113-electron.c7ba4130c1049e77`; las antiguas acaban en `-electron.0`.
        let Some((num, h)) = m.split_once("-electron.") else { continue };
        if h.len() != 16 || !h.bytes().all(|c| c.is_ascii_hexdigit()) || a[4..].iter().any(|x| x == v) { continue }
        let mut k = numeros(num);
        k.resize(4, 0);
        d.entry((k.try_into().unwrap(), &m[num.len()..])).or_default().push(v);
    }
    let mut o = format!("# Versiones de V8 cuya cadena lleva la huella de los parches de Electron, y publicaciones que la usan (índice oficial de publicaciones de Electron, {}).\n", a[2]);
    for ((v, h), mut p) in d {
        p.sort_by_key(|x| numeros(x));
        o += &format!("{}\t{h}\t{}\n", v.map(|x| x.to_string()).join("."), p.join(" "));
    }
    println!("{n} publicaciones, {} con huella", o.lines().count() - 1);
    std::fs::write(&a[3], o).unwrap();
}
