//! Genera los índices de firmas a partir de clases extraídas:
//! `cargo run --release --example indice_jdk -- <módulos del JDK> src/jdk25.idx java/ javax/ org/w3c/ org/xml/ org/ietf/ com/sun/net/httpserver/ sun/misc/`
//! `cargo run --release --example indice_jdk -- <kotlin-stdlib> src/kotlin.idx kotlin/`
use lev_jvm::{indice, interno::leer};
use std::io::Write;

fn recorrer(d: &std::path::Path, v: &mut Vec<std::path::PathBuf>) {
    for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            recorrer(&p, v);
        } else if p.extension().is_some_and(|x| x == "class") {
            v.push(p);
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut v = vec![];
    recorrer(a[1].as_ref(), &mut v);
    let prefijos: Vec<&str> = a[3..].iter().map(String::as_str).collect();
    let (n, o) = indice::texto(v.into_iter().filter_map(|p| leer(&std::fs::read(&p).unwrap()).ok()), &prefijos);
    let mut e = flate2::write::DeflateEncoder::new(vec![], flate2::Compression::best());
    e.write_all(o.as_bytes()).unwrap();
    let b = e.finish().unwrap();
    println!("{} clases, {} bytes, {} comprimidos", n, o.len(), b.len());
    std::fs::write(&a[2], b).unwrap();
}
