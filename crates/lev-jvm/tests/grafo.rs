//! Lo que dice el grafo de un programa del que se conoce la verdad: ni falta ni sobra ninguna relación.
mod comun;
use comun::*;
use lev_comun::grafo::{Certeza, Clase, Grafo, Relacion};
use std::collections::BTreeSet;

/// `quién relación qué`, con «?» si es deducida, entre lo que el programa define.
fn propias(g: &Grafo, que: &[Relacion]) -> BTreeSet<String> {
    let n = |k: u32| g.nodos[k as usize].nombre.trim_start_matches("tienda.Tienda.").to_string();
    let suyo = |k: u32| !matches!(g.nodos[k as usize].clase, Clase::Importacion | Clase::Cadena | Clase::Programa);
    g.aristas.iter().filter(|a| que.contains(&a.que) && suyo(a.a)).map(|a| format!("{} {}{} {}", n(a.de), a.que.clave(), if a.certeza == Certeza::Segura { "" } else { "?" }, n(a.a))).collect()
}
fn conjunto(t: &str) -> BTreeSet<String> {
    t.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect()
}
const VERDAD: &str = "
    Articulo.ver llama? Precio.valor
    Libro.<init> llama Articulo.<init>
    Libro.ver llama Articulo.ver
    Pan.<init> llama Articulo.<init>
    Pan.valor llama redondear
    sumar llama? Precio.valor
    recursiva llama recursiva
    main llama Libro.<init>
    main llama Pan.<init>
    main llama? Articulo.ver
    main llama sumar
    main llama Pan.valor
    main llama doble
    main llama redondear
    main llama recursiva
    main cita redondear
    Articulo.<init> escribe Articulo.base
    Libro.valor lee Articulo.base
    Pan.valor lee Articulo.base
    Libro.ver lee Libro.vendidos
    Libro.ver escribe Libro.vendidos
    sumar lee total
    sumar escribe total
    Articulo hereda Precio
    Libro hereda Articulo
    Pan hereda Articulo
    Libro.valor hereda Precio.valor
    Pan.valor hereda Precio.valor
    Libro.ver hereda Articulo.ver
";
fn comprobar(g: &Grafo, caso: &str) {
    use Relacion::*;
    let (v, hay) = (conjunto(VERDAD), propias(g, &[Llama, Cita, Lee, Escribe, Hereda]));
    assert!(v == hay, "{caso}\nfaltan: {:#?}\nsobran: {:#?}", v.difference(&hay).collect::<Vec<_>>(), hay.difference(&v).collect::<Vec<_>>());
    let uno = |t: &str| { let v = g.buscar(t); assert_eq!(v.len(), 1, "{caso} {t}"); v[0] };
    // A `Libro.valor` solo se llega a través de la interfaz, y se dice.
    let q = g.quien_llama(uno("tienda.Tienda.Libro.valor"));
    assert_eq!(q.iter().map(|u| (g.nodos[u.quien as usize].nombre.as_str(), u.certeza, u.por.is_some())).collect::<BTreeSet<_>>(), [("tienda.Tienda.Articulo.ver", Certeza::Deducida, true), ("tienda.Tienda.sumar", Certeza::Deducida, true)].into(), "{caso}");
    let usa: BTreeSet<_> = g.quien_usa(uno("tienda.Tienda.Pan")).iter().filter(|u| u.que == Usa).map(|u| g.nodos[u.quien as usize].nombre.clone()).collect();
    assert_eq!(usa, ["tienda.Tienda.main".to_string()].into(), "{caso}");
    let s = uno("articulo ");
    assert_eq!(g.nodos[g.quien_usa(s)[0].quien as usize].nombre, "tienda.Tienda.Articulo.ver");
    assert!(!g.quien_llama(uno("java.io.PrintStream.println")).is_empty());
}

#[test]
fn verdad_conocida() {
    if !hay(&jdk("javac")) { return }
    let d = carpeta("grafo");
    let f = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programas/grafo/Tienda.java");
    for v in ["8", "25"] {
        let c = d.join(v);
        javac(&["--release", v], &c, &[f.clone()]).unwrap();
        let s = lev_jvm::decompilar(&jar_de(&c)).unwrap();
        // Cada cosa, en la línea donde se declara.
        let t: Vec<&str> = s.archivos.iter().find(|a| a.ruta == "tienda/Tienda.java").unwrap().texto.lines().collect();
        let g = s.grafo.clone().acabar();
        comprobar(&g, v);
        for n in g.nodos.iter().filter(|n| matches!(n.clase, Clase::Clase | Clase::Funcion | Clase::Campo) && !n.nombre.contains("lambda$") && !n.nombre.contains("<clinit>") && n.nombre != "tienda.Tienda.<init>") {
            let simple = n.nombre.strip_suffix(".<init>").unwrap_or(&n.nombre).rsplit('.').next().unwrap();
            assert!(n.linea > 0 && t[n.linea as usize - 1].contains(simple), "{v}: {} en la línea {}", n.nombre, n.linea);
        }
        assert_eq!(s.grafo.fronteras.len(), 1);
        assert_eq!(s.grafo.fronteras[0].nombres, ["Java_tienda_Tienda_cobrar", "Java_tienda_Tienda_cobrar__ILjava_lang_String_2"]);
        if hay(&d8()) {
            for modo in ["--debug", "--release"] {
                let s = lev_jvm::decompilar(&dex_de(&c, &d.join(format!("dex{v}{modo}")), "26", modo).unwrap()).unwrap();
                comprobar(&s.grafo.acabar(), &format!("dex {v} {modo}"));
            }
        }
    }
}
