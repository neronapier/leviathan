//! Uso: levwasm <salida> <módulo.wasm>… — decompila y resume cada módulo.
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    for (i, f) in a.iter().skip(1).enumerate() {
        let Ok(b) = std::fs::read(f) else { continue };
        let t = std::time::Instant::now();
        let r = lev_wasm::decompilar_con_recuento(&b);
        let ms = t.elapsed().as_millis();
        match r {
            Ok((s, k)) => {
                println!("{f}\t{}\t{}\t{}\t{}\t{ms}", b.len(), k.recuperadas, k.fallidas, k.saltos);
                for n in &s.notas {
                    println!("    {n}");
                }
                let d = std::path::Path::new(&a[0]).join(i.to_string());
                for x in s.archivos {
                    let p = d.join(x.ruta);
                    let _ = std::fs::create_dir_all(p.parent().unwrap_or(&d));
                    let _ = std::fs::write(p, x.texto);
                }
            }
            Err(e) => println!("{f}\tERROR {e}"),
        }
    }
}
