//! gm archivo [nombre]: desensambla el código intermedio de GameMaker.
use lev_juegos::gamemaker::{Datos, bytecode};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let b = std::fs::read(&a[0]).unwrap();
    let d = Datos::abrir(&b).unwrap();
    let g = d.general().unwrap();
    let p = bytecode::Programa::abrir(&d, g.codigo).unwrap();
    println!("versión {} código {}", g.version, g.codigo);
    let mut mal = 0;
    for c in &p.codigos {
        match p.instrucciones(c) {
            Ok(v) => if a.get(1).is_none_or(|n| c.nombre.contains(n.as_str())) {
                println!("== {} argumentos {} inicio {}", c.nombre, c.argumentos, c.inicio);
                v.iter().for_each(|i| println!("{}", bytecode::texto(i)));
            },
            Err(e) => { mal += 1; println!("MAL {}: {e}", c.nombre) }
        }
    }
    println!("{} códigos, {mal} sin leer", p.codigos.len());
}
