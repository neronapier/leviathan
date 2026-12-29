//! arboles CLASE,CLASE… ORIGEN=CARPETA…: hace `src/unity/campos-propios.txt` con los árboles de tipos que Unity escribió en los
//! paquetes de cada carpeta. Una línea por campo: nivel, tipo y nombre; «|» si alinea y «*» si es una lista. «~» es un espacio.
use lev_juegos::unity::{es, formas, paquete, serie};
use lev_juegos::{Arbol, Carpeta};
use std::collections::BTreeMap;
fn main() {
    let mut a = std::env::args().skip(1);
    let clases: Vec<i32> = a.next().unwrap().split(',').map(|x| x.parse().unwrap()).collect();
    let mut hay: BTreeMap<(i32, formas::Revision), String> = BTreeMap::new();
    for p in a {
        let (origen, dir) = p.split_once('=').unwrap();
        let c = Carpeta::abrir(std::path::Path::new(dir)).unwrap();
        for r in c.rutas() {
            let Some(b) = c.leer(r).filter(|b| es(b)) else { continue };
            let series: Vec<serie::Serie> = match paquete::abrir(&b) {
                Ok(p) => p.nodos.iter().filter_map(|n| serie::abrir(&p.datos[n.1.clone()]).ok()).collect(),
                Err(_) => serie::abrir(&b).into_iter().collect(),
            };
            for s in series {
                for t in s.tipos.iter().filter(|t| clases.contains(&t.clase) && !t.arbol.is_empty()) {
                    let mut o = format!("clase {} {} {origen}\n", t.clase, s.version);
                    for n in &t.arbol {
                        o += &format!("{} {} {}{}{}\n", n.nivel, n.tipo.replace(' ', "~"), n.nombre.replace(' ', "~"), if n.alinea { "|" } else { "" }, if n.vector { "*" } else { "" });
                    }
                    hay.entry((t.clase, formas::revision(&s.version))).or_insert(o);
                }
            }
        }
    }
    // Una versión que no cambia nada respecto a la anterior no aporta.
    let mut previo = (0, String::new());
    for ((k, _), t) in hay {
        let cuerpo = t.split_once('\n').unwrap().1.to_string();
        if previo != (k, cuerpo.clone()) { print!("{t}"); }
        previo = (k, cuerpo);
    }
}
