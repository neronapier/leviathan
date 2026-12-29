//! Lista (o extrae en una carpeta nueva) el contenido de un paquete: `abrir archivo [carpeta]`.
//! `DESDE=n` salta los primeros n bytes, para lo pegado detrás de un ejecutable; `LEVIATHAN_NOMBRES` da nombres para los MPQ.
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut b = std::fs::read(&a[1]).expect("no se pudo leer");
    if let Some(n) = std::env::var("DESDE").ok().and_then(|n| n.parse::<usize>().ok()) { b.drain(..n); }
    if let Some(n) = std::env::var_os("LEVIATHAN_NOMBRES") { let _ = lev_paquetes::NOMBRES_MPQ.set(std::fs::read(n).expect("no se pudo leer la lista")); }
    let t = std::time::Instant::now();
    match lev_paquetes::abrir_con(&b, Default::default()) {
        Err(e) => {
            eprintln!("{}: {:?}: {e}", a[1], lev_paquetes::reconocer(&b));
            std::process::exit(1)
        }
        Ok(r) => {
            let total: usize = r.entradas.iter().map(|e| e.datos.len()).sum();
            println!("{}: {}: {} entradas, {total} bytes, {} ms", a[1], r.formato, r.entradas.len(), t.elapsed().as_millis());
            r.avisos.iter().for_each(|x| println!("  aviso: {x}"));
            if let Some(d) = a.get(2) {
                std::fs::create_dir(d).expect("la carpeta de destino debe ser nueva");
                for e in r.entradas {
                    let p = std::path::Path::new(d).join(&e.ruta);
                    let ok = p.parent().is_some_and(|x| std::fs::create_dir_all(x).is_ok()) && std::fs::write(&p, &e.datos).is_ok();
                    if !ok {
                        eprintln!("  no se pudo escribir {}", e.ruta);
                    }
                }
            }
        }
    }
}
