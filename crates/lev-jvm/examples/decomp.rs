//! Uso: decomp <entrada> [carpeta de salida]. Sin carpeta escribe en la salida estándar.
use std::path::Path;

fn main() -> Result<(), String> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let e = a.first().ok_or("falta la entrada")?;
    let b = std::fs::read(e).map_err(|x| x.to_string())?;
    let t = std::time::Instant::now();
    let (s, c) = lev_jvm::decompilar_con_cifras(&b)?;
    let t = t.elapsed();
    for f in &s.archivos {
        match a.get(1) {
            Some(d) => {
                let p = Path::new(d).join(&f.ruta);
                std::fs::create_dir_all(p.parent().unwrap_or(Path::new(d))).map_err(|x| x.to_string())?;
                std::fs::write(p, &f.texto).map_err(|x| x.to_string())?;
            }
            None => println!("// ==== {}\n{}", f.ruta, f.texto),
        }
    }
    for n in &s.notas {
        eprintln!("nota: {n}");
    }
    eprintln!("cifras: {} clases, {} métodos, {} fallidos, {:.2} s", c.clases, c.metodos, c.fallidos, t.as_secs_f64());
    Ok(())
}
