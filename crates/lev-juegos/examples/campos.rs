//! Muestra las descripciones de campos de una clase: campos clase paquete...
fn main() {
    let mut a = std::env::args().skip(1);
    let c: i32 = a.next().unwrap().parse().unwrap();
    for p in a {
        let Ok(p) = lev_juegos::unity::paquete::abrir(&std::fs::read(&p).unwrap()) else { continue };
        for (n, r) in &p.nodos {
            let Ok(s) = lev_juegos::unity::serie::abrir(&p.datos[r.clone()]) else { continue };
            for t in s.tipos.iter().filter(|t| t.clase == c) {
                println!("== {n} {}", s.version);
                t.arbol.iter().for_each(|n| println!("{}{} {}{}", "  ".repeat(n.nivel as usize), n.tipo, n.nombre, if n.alinea { " |" } else { "" }));
            }
        }
    }
}
