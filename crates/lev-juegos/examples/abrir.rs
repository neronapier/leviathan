//! abrir carpeta [salida_nueva]
use std::path::Path;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let c = lev_juegos::Carpeta::abrir(Path::new(&a[0])).expect("no se pudo abrir la carpeta");
    for d in lev_juegos::detectar(&c) { println!("motor: {d:?}") }
    let d = a.get(1).map(|d| {
        std::fs::create_dir(d).expect("la carpeta de salida debe ser nueva");
        Path::new(d)
    });
    let (mut n, mut b) = (0, 0);
    let i = lev_juegos::extraer(&c, &mut |x| {
        n += 1;
        b += x.datos.len();
        if let Some(d) = d {
            let p = d.join(&x.ruta);
            assert!(!x.ruta.split('/').any(|c| c == ".." || c.is_empty()), "ruta insegura: {}", x.ruta);
            _ = std::fs::create_dir_all(p.parent().unwrap());
            if let Err(e) = std::fs::write(&p, &x.datos) { eprintln!("{}: {e}", x.ruta) }
        }
    });
    i.notas.iter().for_each(|t| println!("nota: {t}"));
    println!("{n} archivos, {b} bytes");
}
