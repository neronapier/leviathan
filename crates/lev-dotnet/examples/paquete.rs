//! Lista lo que contiene un ejecutable de archivo único, o la DLL que carga un lanzador: `paquete archivo [carpeta]`.
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let d = std::fs::read(&a[0]).unwrap();
    let t = std::time::Instant::now();
    match lev_dotnet::paquete(&d) {
        Some(Ok(v)) => {
            println!("{} archivos, {} bytes, {:.1?}", v.len(), v.iter().map(|x| x.1.len()).sum::<usize>(), t.elapsed());
            for (n, b) in &v {
                if let Some(c) = a.get(1) {
                    let p = std::path::Path::new(c).join(n);
                    std::fs::create_dir_all(p.parent().unwrap()).unwrap();
                    std::fs::write(p, b).unwrap();
                } else if v.len() < 9 {
                    println!("  {n} {}", b.len());
                }
            }
        }
        Some(Err(e)) => println!("paquete dañado: {e}"),
        None => println!("no es un paquete; lanzador de {:?}; {:.1?}", lev_dotnet::lanzador(&d), t.elapsed()),
    }
}
