//! il2cpp ejecutable global-metadata.dat [imagen]
use lev_juegos::unity::{binario::Binario, il2cpp::*};
fn main() -> Result<(), String> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let m = Metadatos::abrir(std::fs::read(&a[1]).unwrap())?;
    let p = Programa::nuevo(m, Binario::abrir(&std::fs::read(&a[0]).unwrap())?)?;
    match a.get(2).map(String::as_str) {
        Some("csv") => p.metodos().iter().for_each(|m| println!("{:x}\t{}\t{}\t{}", m.direccion, m.imagen, m.tipo, m.firma)),
        Some(n) => println!("{}", p.declaraciones(p.imagenes.iter().position(|i| i.nombre == n).ok_or("no está")?)),
        None => println!("versión {} {} · {} imágenes, {} tipos, {} métodos con dirección, {} literales", p.md.version, p.bin.maquina, p.imagenes.len(), p.md.n_tipos(), p.metodos().len(), p.md.literales().len()),
    }
    Ok(())
}
