//! gml archivo [carpeta]: decompila el GML y cuenta lo que no se pudo traducir.
use lev_juegos::gamemaker::{Datos, guiones};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let b = std::fs::read(&a[0]).unwrap();
    let d = Datos::abrir(&b).unwrap();
    let g = d.general().unwrap();
    let t = std::time::Instant::now();
    let (v, r) = guiones(&d, &g).unwrap();
    println!("{}: {} archivos, {} funciones, {} sin traducir, {:?}", g.version, v.len(), r.total, r.malas, t.elapsed());
    r.fallos.iter().for_each(|f| println!("  {f}"));
    if let Some(c) = a.get(1) {
        for (n, t) in v {
            let p = std::path::Path::new(c).join(n);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, t).unwrap();
        }
    }
}
