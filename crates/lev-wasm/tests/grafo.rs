//! Lo que dice el grafo de un programa en C del que se conoce la verdad: ni falta ni sobra ninguna llamada.
use lev_comun::grafo::{Certeza, Clase, Relacion};
use std::collections::BTreeSet;
use std::process::Command;

const LLAMADAS: [&str; 8] = ["anota llama env.avisa", "limpia escribe total", "anota lee total", "anota escribe total", "principal llama anota", "principal llama aplica", "principal llama recursiva", "principal llama suma"];

#[test]
fn verdad_conocida() {
    let w = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    let c = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programas/grafo.c");
    for o in ["-O0", "-O1", "-O2"] {
        let sal = w.join(format!("grafo{o}.wasm"));
        let r = Command::new("timeout").args(["30", "clang", "--target=wasm32", o, "-nostdlib", "-Wl,--no-entry", "-Wl,--allow-undefined", "-Wl,--export=principal", c, "-o"]).arg(&sal).output().expect("hace falta clang");
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        let s = lev_wasm::decompilar(&std::fs::read(&sal).unwrap()).unwrap();
        let g = s.grafo.clone().acabar();
        let mem: Vec<String> = g.nodos.iter().filter(|n| n.nombre.starts_with("memoria_")).map(|n| n.nombre.clone()).collect();
        // `total` es la única variable que `limpia` escribe.
        let limpia = g.nodos.iter().position(|n| n.nombre == "limpia").unwrap() as u32;
        let total = g.salen(limpia).iter().find(|a| a.que == Relacion::Escribe && g.nodos[a.a as usize].nombre.starts_with("memoria_")).map(|a| g.nodos[a.a as usize].nombre.clone()).unwrap_or_else(|| panic!("{o}: {mem:?}\n{}", s.archivos[0].texto));
        let n = |k: u32| { let x = &g.nodos[k as usize].nombre; if *x == total { "total".to_string() } else { x.clone() } };
        let hay: BTreeSet<String> = g.aristas.iter().filter(|a| g.nodos[a.de as usize].clase == Clase::Funcion && (a.que == Relacion::Llama || n(a.a) == "total")).map(|a| format!("{} {}{} {}", n(a.de), a.que.clave(), if a.certeza == Certeza::Segura { "" } else { "?" }, n(a.a))).collect();
        // `borra` es la única función sin parámetros de la tabla; `ops` tiene dos y no se elige ninguna.
        let mut v: BTreeSet<String> = LLAMADAS.iter().map(|x| x.to_string()).collect();
        v.insert("principal llama? limpia".into());
        v.insert("recursiva llama recursiva".into());
        assert!(v == hay, "{o}\nfaltan: {:#?}\nsobran: {:#?}\n{}", v.difference(&hay).collect::<Vec<_>>(), hay.difference(&v).collect::<Vec<_>>(), s.archivos[0].texto);
        let en_tabla: BTreeSet<String> = g.aristas.iter().filter(|a| a.que == Relacion::Cita && a.fuente == lev_comun::grafo::Fuente::Datos).map(|a| n(a.a)).collect();
        assert_eq!(en_tabla, ["limpia", "resta", "suma"].map(String::from).into(), "{o}");
        assert_eq!(g.quien_usa(g.buscar("anotado")[0]).iter().map(|u| n(u.quien)).collect::<Vec<_>>(), ["anota"]);
        let t: Vec<&str> = s.archivos[0].texto.lines().collect();
        for x in g.nodos.iter().filter(|x| x.clase == Clase::Funcion) { assert!(x.linea > 0 && t[x.linea as usize - 1].contains(&x.nombre), "{} {}", x.nombre, x.linea) }
    }
}
