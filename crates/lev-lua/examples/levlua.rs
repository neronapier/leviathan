//! Uso: levlua <salida> <archivo.luac>… — decompila y resume cada archivo. Con salida «-», lo escribe en pantalla.
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    for (i, f) in a.iter().skip(1).enumerate() {
        let Ok(b) = std::fs::read(f) else { continue };
        let t = std::time::Instant::now();
        let r = lev_lua::decompilar_con_recuento(&b);
        let us = t.elapsed().as_micros();
        match r {
            Ok((s, _)) if a[0] == "-" => {
                s.archivos.iter().for_each(|x| print!("{}", x.texto));
                s.notas.iter().for_each(|n| eprintln!("nota: {n}"));
            }
            Ok((s, k)) => {
                println!("{f}\t{}\t{}\t{}\t{us}", b.len(), k.recuperadas, k.fallidas);
                s.notas.iter().for_each(|n| println!("    {n}"));
                let _ = std::fs::write(std::path::Path::new(&a[0]).join(format!("{i}.lua")), &s.archivos[0].texto);
            }
            Err(e) => println!("{f}\tERROR {e}"),
        }
    }
}
