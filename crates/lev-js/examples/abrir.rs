//! Recupera los archivos dados; con `LEV_SALIDA`, escribe el resultado en esa carpeta.
fn main() {
    for f in std::env::args().skip(1) {
        let b = std::fs::read(&f).unwrap();
        let t = std::time::Instant::now();
        let r = lev_js::reconocer(&b);
        let t1 = t.elapsed();
        match lev_js::decompilar(&b) {
            Ok(s) => {
                println!("{f}: {r:?} en {t1:?}; {} KB, {} archivos en {:?} {:?}", b.len() >> 10, s.archivos.len(), t.elapsed() - t1, s.notas);
                if let Ok(d) = std::env::var("LEV_SALIDA") {
                    for a in s.archivos {
                        let p = std::path::Path::new(&d).join(a.ruta);
                        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
                        std::fs::write(p, a.texto).unwrap();
                    }
                }
            }
            Err(e) => println!("{f}: {r:?}; ERROR {e}"),
        }
    }
}
