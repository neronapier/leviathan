//! Uso: decompilar <ensamblado> <carpeta de salida>   (con «-» como salida solo muestra las cifras)
use std::path::Path;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let d = std::fs::read(&a[0]).unwrap();
    let t = std::time::Instant::now();
    match lev_dotnet::decompilar_con_cifras(&d) {
        Err(e) => {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
        Ok((s, c)) => {
            eprintln!("{} archivos, {} métodos, {} sin traducir, {} goto, {:?}", s.archivos.len(), c.metodos, c.fallidos, c.gotos, t.elapsed());
            if a.get(1).is_none_or(|x| x == "-") {
                s.notas.iter().for_each(|n| println!("{n}"));
                return;
            }
            for f in &s.archivos {
                let p = Path::new(&a[1]).join(&f.ruta);
                std::fs::create_dir_all(p.parent().unwrap()).unwrap();
                std::fs::write(p, &f.texto).unwrap();
            }
            std::fs::write(Path::new(&a[1]).join("notas.txt"), s.notas.join("\n")).unwrap();
        }
    }
}
