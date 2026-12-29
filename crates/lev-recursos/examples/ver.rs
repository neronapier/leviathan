//! Interpreta archivos: `ver [-x carpeta_nueva] archivo...`.
fn main() {
    let mut a: Vec<String> = std::env::args().skip(1).collect();
    let salida = (a.first().is_some_and(|x| x == "-x")).then(|| a.drain(..2).nth(1)).flatten();
    for p in a {
        let b = std::fs::read(&p).expect("no se pudo leer");
        let t = std::time::Instant::now();
        match lev_recursos::interpretar_con(&b, &|n| std::path::Path::new(&p).parent().filter(|_| !n.contains("..")).and_then(|d| std::fs::read(d.join(n)).ok())) {
            Err(e) => println!("{p}: ERROR {e}"),
            Ok(r) => {
                println!("{p}: {} ({:?}), {} derivados, {} ms", r.formato, r.clase, r.abiertos.len(), t.elapsed().as_millis());
                r.metadatos.iter().for_each(|(k, v)| println!("  {k}: {}", v.replace('\n', "\n    ")));
                r.notas.iter().for_each(|n| println!("  nota: {n}"));
                for d in &r.abiertos {
                    if let Some(c) = &salida {
                        let q = std::path::Path::new(c).join(&d.ruta);
                        std::fs::create_dir_all(q.parent().unwrap()).unwrap();
                        std::fs::write(q, &d.datos).unwrap();
                    }
                }
            }
        }
    }
}
