//! Lo que dice el grafo de un programa del que se conoce la verdad: ni falta ni sobra ninguna relación.
use lev_comun::grafo::{Certeza, Clase, Grafo, Relacion};
use lev_comun::Archivo;
use std::collections::BTreeSet;

const FUENTE: &str = include_str!("programas_grafo/tienda.js");
/// `total` y `IVA` son del módulo; `tapada` tiene su propia `redondear`, que no es la de fuera.
const VERDAD: &str = "
    Articulo escribe Articulo.#oculto
    Articulo.constructor escribe Articulo.base
    Articulo.valor lee Articulo.base
    Articulo.valor lee Articulo.#oculto
    Articulo.valor lee IVA
    Articulo.ver llama? Articulo.valor
    Libro hereda Articulo
    Libro.constructor llama Articulo.constructor
    Libro.constructor escribe Libro.leido
    Libro.valor hereda Articulo.valor
    Libro.valor lee Articulo.base
    Libro.ver hereda Articulo.ver
    Libro.ver llama Articulo.ver
    Pan.constructor escribe Pan.base
    Pan.valor lee Pan.base
    Pan.valor llama redondear
    sumar lee total
    sumar escribe total
    recursiva llama recursiva
    utiles.doble llama utiles.vuelta
    utiles.vuelta llama redondear
    tapada llama tapada.redondear
    principal usa Libro
    principal usa Pan
    principal usa utiles
    principal llama Libro.constructor
    principal llama Pan.constructor
    principal llama Libro.ver
    principal llama Pan.valor
    principal llama utiles.doble
    principal llama tapada
    principal llama recursiva
    principal llama sumar
    programa escribe total
    programa escribe IVA
    programa llama principal
";

fn propias(g: &Grafo, quita: &str) -> BTreeSet<String> {
    let n = |k: u32| g.nodos[k as usize].nombre.trim_start_matches(quita).to_string();
    let suyo = |k: u32| !matches!(g.nodos[k as usize].clase, Clase::Importacion | Clase::Cadena | Clase::Programa);
    g.aristas.iter().filter(|a| a.que != Relacion::Contiene && suyo(a.a) && suyo(a.de)).map(|a| format!("{} {}{} {}", n(a.de), a.que.clave(), if a.certeza == Certeza::Segura { "" } else { "?" }, n(a.a))).collect()
}
fn compara(v: &str, hay: BTreeSet<String>) {
    let v: BTreeSet<String> = v.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
    assert!(v == hay, "faltan: {:#?}\nsobran: {:#?}", v.difference(&hay).collect::<Vec<_>>(), hay.difference(&v).collect::<Vec<_>>());
}

#[test]
fn verdad_conocida() {
    let s = lev_js::decompilar(FUENTE.as_bytes()).unwrap();
    let g = s.grafo.acabar();
    compara(VERDAD, propias(&g, "programa."));
    let t: Vec<&str> = FUENTE.lines().collect();
    for x in g.nodos.iter().filter(|x| matches!(x.clase, Clase::Funcion | Clase::Clase)) {
        let n = x.nombre.rsplit('.').next().unwrap();
        assert!(x.linea > 0 && (t[x.linea as usize - 1].contains(n) || t[x.linea as usize - 1].contains("function Pan")), "{} en la línea {}", x.nombre, x.linea);
    }
    let quien = |t: &str| g.quien_usa(g.por_id(t).unwrap_or_else(|| panic!("{t}"))).iter().map(|u| g.nodos[u.quien as usize].nombre.clone()).collect::<BTreeSet<_>>();
    for x in ["i@./caja.cobrar", "i@./caja.Caja", "i@fs.readFileSync"] { assert_eq!(quien(x), ["programa.principal".to_string()].into(), "{x}") }
}

#[test]
fn entre_archivos() {
    let a = |r: &str, t: &str| Archivo { ruta: r.into(), texto: t.into() };
    let v = [
        a("src/app.ts", "import Tienda, { leer as l } from './datos/index';\nimport { suma } from './todo';\nexport function abre(x: number) { l(); suma(x, 1); return new Tienda(x).ver(); }\n"),
        a("src/datos/index.ts", "export function leer(): void {}\nexport default class Tienda { constructor(private n: number) {} ver() { return this.n; } }\n"),
        a("src/todo.ts", "export { sumar as suma } from './mates';\n"),
        a("src/mates.js", "function interna(a, b) { return a + b }\nmodule.exports = { sumar: interna };\n"),
        a("leeme.txt", "function no() {}"),
    ];
    let g = lev_js::grafo(&v).acabar();
    compara("
        app importa datos
        app importa todo
        todo importa mates
        app.abre llama datos.leer
        app.abre llama mates.interna
        app.abre usa datos.Tienda
        app.abre llama datos.Tienda.constructor
        app.abre llama? datos.Tienda.ver
        datos.Tienda.ver lee? datos.Tienda.n
    ", propias(&g, "src/"));
}

#[test]
fn paquetes() {
    let relleno = "/**/".repeat(1);
    let w = format!("(()=>{{var e={{12:(e,t,n)=>{{var r=n(345);t.suma=(e,t)=>r.f(e)+t}},345:(e,t)=>{{t.f=e=>2*e}}}},t={{}};function n(r){{var o=t[r];if(void 0!==o)return o.exports;var i=t[r]={{exports:{{}}}};return e[r](i,i.exports,n),i.exports}}console.log(n(12).suma(3,4))}})();{relleno}");
    let s = lev_js::decompilar(w.as_bytes()).unwrap();
    let g = s.grafo.clone().acabar();
    compara("
        12 importa 345
        12.suma llama 345.f
    ", propias(&g, "modulos/"));
    for n in g.nodos.iter().filter(|n| n.clase == Clase::Funcion) {
        let t = &s.archivos.iter().find(|a| a.ruta == g.nodos[n.archivo as usize].nombre).unwrap().texto;
        assert!(t.lines().nth(n.linea as usize - 1).unwrap().contains(n.nombre.rsplit('.').next().unwrap()), "{} {}", n.nombre, n.linea);
    }
}
