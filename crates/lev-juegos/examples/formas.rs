//! formas versión…: los campos de cada clase de `campos.txt` en esas versiones, uno por línea, para compararlos con otra fuente.
fn main() {
    for v in std::env::args().skip(1) {
        let mut c: Vec<_> = lev_juegos::unity::formas::de(lev_juegos::unity::formas::revision(&v)).into_iter().collect();
        c.sort_by_key(|x| x.0);
        for (k, a) in c {
            println!("= {v} {k}");
            a.iter().for_each(|n| println!("{} {}{}", n.nivel, n.tipo, if n.alinea { "|" } else { "" }));
        }
    }
}
