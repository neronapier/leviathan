//! Con todos los nombres cambiados, el programa hace lo mismo; y lo que no se puede cambiar se dice.
use lev_comun::grafo::{renombrar::{local, Pedidos}, Clase, Obra};
use lev_comun::{Archivo, Salida};
use std::process::Command;

fn node(t: &str, nombre: &str) -> String {
    let d = std::env::temp_dir().join(format!("lev_js_r{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join(format!("{nombre}.js"));
    std::fs::write(&f, t).unwrap();
    let s = Command::new("timeout").arg("20").arg("node").arg(&f).output().expect("hace falta node");
    assert!(s.status.success(), "{nombre}:\n{}\n{t}", String::from_utf8_lossy(&s.stderr));
    String::from_utf8(s.stdout).unwrap()
}
fn todos(o: &Obra) -> Pedidos {
    o.nodos().iter().enumerate().filter_map(|(k, n)| {
        let priv_ = n.nombre.rsplit('.').next().is_some_and(|x| x.starts_with('#'));
        let p = match n.clase { Clase::Clase => "Zc", Clase::Funcion => "zm", Clase::Campo => "zk", Clase::Dato => "zd", _ => return None };
        // Los que se llaman igual no se distinguen: a todos se les da el mismo.
        let corto: String = n.nombre.rsplit('.').next().unwrap().chars().filter(|c| c.is_alphanumeric()).collect();
        let miembro = o.padres()[k] != u32::MAX && o.nodos()[o.padres()[k] as usize].clase == Clase::Clase;
        Some((n.id.clone(), format!("{}{p}{}z", if priv_ { "#" } else { "" }, if miembro { corto } else { k.to_string() })))
    }).collect()
}
const TIENDA: &str = include_str!("programas_grafo/tienda.js");

#[test]
fn todo_cambiado() {
    for (n, t) in [("clases", include_str!("programas/clases.js")), ("control", include_str!("programas/control.js"))] {
        let mut s = lev_js::decompilar(t.as_bytes()).unwrap();
        let p = todos(&s.grafo);
        let ids: Vec<String> = s.grafo.nodos().iter().map(|n| n.id.clone()).collect();
        let (no, _) = lev_js::renombrar(&mut s.archivos, &mut s.grafo, &p);
        println!("{n}: {} de {} cambiados; {no:#?}", p.len() - no.len(), p.len());
        assert!(no.iter().all(|x| ["del lenguaje", "de algo de fuera", "se llama así", "ya hay", "reciben otro nombre"].iter().any(|m| x.1.contains(m))), "{no:#?}");
        assert!(no.len() * 2 < p.len(), "{no:#?}");
        // Solo cambian los nombres que el programa escribe de sí mismo.
        let (a, mut b) = (node(t, n), node(&s.archivos[0].texto, &format!("{n}_r")));
        for (id, x) in &p { b = b.replace(x.as_str(), id.rsplit('.').next().unwrap()) }
        assert_eq!(a, b, "{}", s.archivos[0].texto);
        assert_eq!(ids, s.grafo.nodos().iter().map(|n| n.id.clone()).collect::<Vec<_>>());
    }
}
fn con(s: &Salida, v: &[(&str, &str)]) -> (Salida, Vec<(String, String)>, Vec<String>) {
    let mut s = s.clone();
    let (no, notas) = lev_js::renombrar(&mut s.archivos, &mut s.grafo, &v.iter().map(|x| (x.0.to_string(), x.1.to_string())).collect());
    (s, no, notas)
}
#[test]
fn cada_uso_y_solo_los_suyos() {
    let s = lev_js::decompilar(TIENDA.as_bytes()).unwrap();
    let (r, no, _) = con(&s, &[
        ("f@programa.redondear", "alEntero"), ("t@programa.Libro", "Novela"), ("f@programa.Articulo.valor", "importe"), ("k@programa.Articulo.base", "coste"),
        ("d@programa.total", "caja"), ("k@programa.Articulo.#oculto", "#recargo"), ("f@programa.principal", "arrancar"), (&local("f@programa.principal", "l"), "novela"),
        (&local("f@programa.Articulo.constructor", "base"), "precio"), (&local("f@programa.sumar", "p"), "pieza"),
    ]);
    assert_eq!(no, vec![]);
    let t = &r.archivos[0].texto;
    for q in ["const alEntero = (n)", "class Novela extends", "importe() { return this.coste * IVA + this.#recargo", "constructor(precio) { this.coste = precio; }", "Pan.prototype.importe", "function Pan(base) { this.coste = base; }",
        "const redondear = (x) => x;", "exports.principal = arrancar", "const novela = new Novela(3), p = new Pan(2)", "for (const pieza of ps) caja += pieza.importe()", "sumar([novela, p])", "arrancar();"] { assert!(t.contains(q), "{q}\n{t}") }
    let n = |i: &str| r.grafo.nodos().iter().find(|n| n.id == i).unwrap().nombre.clone();
    assert_eq!((n("f@programa.Libro.valor"), n("f@programa.Articulo.valor"), n("d@programa.total")), ("programa.Novela.importe".into(), "programa.Articulo.importe".into(), "programa.caja".into()));
    let v = lev_js::variables(&s.archivos[0], s.grafo.nodos().iter());
    let linea = |t: &str| TIENDA.lines().position(|l| l.contains(t)).unwrap() as u32 + 1;
    assert_eq!(v.iter().find(|x| x.id == "v@f@programa.principal|l").unwrap().lineas, vec![linea("new Libro(3)"), linea("console.log(l.ver"), linea("sumar([l, p])")]);
    assert!(!v.iter().any(|x| x.id == "v@f@programa.tapada|redondear"), "{v:?}");
    for (i, x, dice) in [
        ("f@programa.sumar", "total", "ya hay otro"), ("f@programa.sumar", "class", "no sirve"), ("f@programa.sumar", "con espacio", "no sirve"), ("f@programa.Articulo.constructor", "crear", "se llama así"),
        ("k@programa.Articulo.#oculto", "visto", "empezar por #"), ("f@programa.Articulo.ver", "valor", "ya hay un miembro"), ("f@programa.nada", "algo", "ya no está"), ("v@f@programa.sumar|zz", "algo", "ninguna variable"),
        ("v@f@programa.sumar|p", "ps", "ya hay otro"), ("m@programa", "otro", "se nombran las clases"),
    ] {
        let (r, no, _) = con(&s, &[(i, x)]);
        assert!(no.len() == 1 && no[0].1.contains(dice), "{i} {x}: {no:?}");
        assert_eq!(r, s);
    }
}
#[test]
fn varios_archivos_y_formas_cortas() {
    let a = |r: &str, t: &str| Archivo { ruta: r.into(), texto: t.into() };
    let v = vec![
        a("src/a.js", "export function leer(x) { return { x, saldo: 1 }; }\nconst uno = 1;\nexport { uno };\n"),
        a("src/b.js", "import { leer, uno } from './a';\nimport { leer as otra } from './a.js';\nconst { saldo, x = 2 } = leer(uno);\nconsole.log(saldo, x, otra(3)[\"saldo\"], 'saldo');\nfunction eco(saldo) { return { saldo }; }\nexport default eco;\n"),
        a("src/c.js", "function f(a) { return eval('a'); }\n"),
    ];
    let g = lev_js::grafo(&v);
    let ids: Vec<&str> = g.nodos().iter().map(|n| n.id.as_str()).collect();
    let id = |fin: &str| ids.iter().find(|i| i.ends_with(fin) && !i.starts_with("i@")).unwrap_or_else(|| panic!("{fin}: {ids:?}")).to_string();
    let s = Salida { archivos: v, grafo: g.clone(), ..Default::default() };
    let (r, no, _) = con(&s, &[(&id("a.leer"), "abrir"), (&id("a.uno"), "primero"), (&local(&id("b.eco"), "saldo"), "dinero"), (&local(&id("a.leer"), "x"), "valor"), (&local(&id("c.f"), "a"), "b")]);
    assert!(no.len() == 1 && no[0].1.contains("eval"), "{no:?}");
    assert_eq!(r.archivos[0].texto, "export function abrir(valor) { return { x: valor, saldo: 1 }; }\nconst primero = 1;\nexport { primero as uno };\n");
    assert_eq!(r.archivos[1].texto, "import { abrir as leer, uno } from './a';\nimport { abrir as otra } from './a.js';\nconst { saldo, x = 2 } = leer(uno);\nconsole.log(saldo, x, otra(3)[\"saldo\"], 'saldo');\nfunction eco(dinero) { return { saldo: dinero }; }\nexport default eco;\n");
}
