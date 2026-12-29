use lev_grafo::*;
use Certeza::*;
use Relacion::*;

/// Dos programas: uno en Java, con una clase que redefine un método y una función nativa, y la biblioteca que la define.
fn muestra(al_reves: bool) -> Grafo {
    let mut j = Obra::default();
    let nombres = ["Base", "Hija"];
    let mut partes: Vec<Box<dyn Fn(&mut Obra)>> = vec![];
    for n in nombres {
        partes.push(Box::new(move |o| {
            let c = o.nodo(Clase::Clase, &format!("t@{n}"), n);
            let f = o.nodo(Clase::Funcion, &format!("f@{n}.abrir()V"), &format!("{n}.abrir"));
            o.contiene(c, f, Fuente::Formato);
        }));
    }
    partes.push(Box::new(|o| {
        let (b, h) = (o.nodo(Clase::Clase, "t@Base", "Base"), o.nodo(Clase::Clase, "t@Hija", "Hija"));
        o.une(h, Hereda, b, Segura, Fuente::Formato);
        let (b, h) = (o.nodo(Clase::Funcion, "f@Base.abrir()V", "Base.abrir"), o.nodo(Clase::Funcion, "f@Hija.abrir()V", "Hija.abrir"));
        o.une(h, Hereda, b, Segura, Fuente::Formato);
        let m = o.nodo(Clase::Funcion, "f@Hija.main()V", "Hija.main");
        o.une(m, Llama, b, Deducida, Fuente::Codigo);
        o.une(m, Llama, b, Segura, Fuente::Codigo);
        let n = o.nodo(Clase::Funcion, "f@Hija.leer()I", "Hija.leer");
        o.une(h, Llama, n, Segura, Fuente::Codigo);
        let k = o.nodo(Clase::Campo, "k@Hija.n", "Hija.n");
        let t = o.nodo(Clase::Clase, "t@Hija", "Hija");
        o.contiene(t, k, Fuente::Formato);
        o.une(m, Lee, k, Segura, Fuente::Codigo);
        let a = o.archivo("Hija.java");
        o.situar(m, a, 7);
        let s = o.cadena("a\"b<&>\u{1}\n");
        o.une(m, Cita, s, Segura, Fuente::Codigo);
    }));
    if al_reves { partes.reverse() }
    for p in &partes { let mut x = Obra::default(); p(&mut x); j.sumar(x) }
    let mut c = Obra::default();
    let dirs = ["f@1000", "f@20", "f@300"];
    for d in dirs { c.nodo(Clase::Funcion, d, &format!("fun_{}", &d[2..])); }
    let (a, b) = (c.hay("f@1000").unwrap(), c.hay("f@20").unwrap());
    c.une(a, Llama, b, Segura, Fuente::Codigo);
    c.exporta.push(("Java_Hija_leer".into(), a));
    let leer = j.hay("f@Hija.leer()I").unwrap();
    j.fronteras.push(Frontera { nodo: leer, nombres: vec!["Java_Hija_leer".into(), "Java_Hija_leer__".into()], java: Some(("leer".into(), "()I".into())), ..Default::default() });
    unir(vec![("app.jar".into(), j), ("libleer.so".into(), c)])
}

#[test]
fn el_orden_no_influye() {
    let (a, b) = (muestra(false), muestra(true));
    assert_eq!(a, b);
    for f in Formato::TODOS { assert_eq!(exportar(&a, f), exportar(&b, f)) }
    // Las direcciones van por su valor.
    let d: Vec<_> = a.nodos.iter().filter_map(|n| n.dir()).collect();
    assert_eq!(d, [0x20, 0x300, 0x1000]);
}
#[test]
fn consultas() {
    let g = muestra(false);
    let id = |s: &str| g.por_id(s).unwrap_or_else(|| panic!("{s}"));
    for n in 0..g.nodos.len() as u32 { assert_eq!(g.por_id(&g.id(n)), Some(n)) }
    let (main, base, hija, leer) = (id("app.jar#f@Hija.main()V"), id("f@Base.abrir()V"), id("f@Hija.abrir()V"), id("f@Hija.leer()I"));
    // Repetida con dos certezas, queda la mejor y se suman las veces.
    let q = g.quien_llama(base);
    assert_eq!((q.len(), q[0].quien, q[0].certeza, q[0].veces), (1, main, Segura, 2));
    // A través del método que redefine, nunca es seguro.
    let q = g.quien_llama(hija);
    assert_eq!((q.len(), q[0].quien, q[0].certeza, q[0].por), (1, main, Deducida, Some(base)));
    // Desde el otro programa.
    let q = g.quien_llama(id("libleer.so#f@1000"));
    assert_eq!((q.len(), q[0].quien, q[0].por), (1, hija, Some(leer)));
    let usos = g.quien_usa(id("t@Hija"));
    assert!(usos.iter().any(|u| u.quien == main && u.que == Lee && u.por == Some(id("k@Hija.n"))));
    // main → Base.abrir → Hija.abrir → leer → fun_1000 → fun_20
    let c = g.camino(main, id("f@20")).unwrap();
    assert_eq!(c.iter().map(|p| p.que).collect::<Vec<_>>(), [Llama, Hereda, Llama, Enlaza, Llama]);
    assert!(g.camino_seguro(main, id("f@20")).is_none() && g.camino(id("f@20"), main).is_none() && g.camino(main, main).is_none());
    assert_eq!(g.buscar("0x20"), [id("f@20")]);
    assert_eq!(g.buscar("abrir").len(), 2);
    assert_eq!(g.buscar("Hija.main"), [main]);
    assert!(g.buscar("nada de esto").is_empty());
    let v = g.vecindad(base, 1, 40, |a| a.que == Llama);
    assert_eq!((v.nodos, v.aristas.len(), v.ocultos), (vec![(base, 0), (main, -1)], 1, vec![0, 0]));
    assert_eq!(g.dentro_de(hija), Some(id("t@Hija")));
}
#[test]
fn la_vecindad_no_pasa_del_tope() {
    let mut o = Obra::default();
    let c = o.nodo(Clase::Funcion, "f@1", "centro");
    for k in 0..5000u32 {
        let n = o.nodo(Clase::Funcion, &format!("f@{:x}", 100 + k), "x");
        if k < 4990 { o.une(n, Llama, c, Segura, Fuente::Codigo) } else { o.une(c, Llama, n, Segura, Fuente::Codigo) }
    }
    let g = o.acabar();
    let c = g.por_id("f@1").unwrap();
    let v = g.vecindad(c, 3, 30, |a| a.que == Llama);
    // Lo que llama el centro no lo tapan los miles que lo llaman a él.
    assert_eq!((v.nodos.len(), v.nodos.iter().filter(|n| n.1 == 1).count(), v.ocultos[0]), (30, 10, 4971));
}
#[test]
fn exportaciones() {
    let g = muestra(false);
    let j: serde_json::Value = serde_json::from_str(&exportar(&g, Formato::Json)).unwrap();
    assert_eq!((j["nodos"].as_array().unwrap().len(), j["relaciones"].as_array().unwrap().len()), (g.nodos.len(), g.aristas.len()));
    let s = j["nodos"].as_array().unwrap().iter().find(|n| n["clase"] == "cadena").unwrap();
    assert_eq!(s["nombre"], "a\"b<&>\u{1}\n");
    let x = exportar(&g, Formato::GraphMl);
    assert_eq!((x.matches("<node ").count(), x.matches("<edge ").count()), (g.nodos.len(), g.aristas.len()));
    assert!(x.contains("a&quot;b&lt;&amp;&gt;\u{fffd}&#10;"));
    let d = exportar(&g, Formato::Dot);
    assert_eq!(d.matches(" -> ").count(), g.aristas.len());
}
#[test]
fn guardado_y_leido() {
    let g = muestra(false);
    let mut l: Grafo = serde_json::from_slice(&serde_json::to_vec(&g).unwrap()).unwrap();
    assert!(l.indexar() && l == g && l.salen(1) == g.salen(1));
    // Uno que no encaja no se da por bueno.
    l.aristas[0].a = 9999;
    assert!(!l.indexar());
    let p = g.parte([g.por_id("f@20").unwrap()]);
    assert_eq!(p.nodos.len(), 2);
}
#[test]
fn fronteras() {
    let une = |biblioteca: &str, programas: &[(&str, &str)]| {
        let mut o = Obra::default();
        let n = o.de_fuera("abrir");
        o.fronteras.push(Frontera { nodo: n, biblioteca: biblioteca.into(), nombres: vec!["abrir".into()], java: None });
        let mut v = vec![("principal".to_string(), o)];
        for (p, s) in programas {
            let mut o = Obra::default();
            let f = o.nodo(Clase::Funcion, "f@10", s);
            o.exporta.push((s.to_string(), f));
            v.push((p.to_string(), o));
        }
        let g = unir(v);
        g.aristas.iter().filter(|a| a.que == Enlaza).map(|a| (g.id(a.a), a.certeza)).collect::<Vec<_>>()
    };
    assert_eq!(une("libred.so.1", &[("lib/libred.so", "abrir"), ("otra.so", "abrir")]), [("lib/libred.so#f@10".to_string(), Segura)]);
    assert_eq!(une("", &[("a.so", "abrir"), ("b.so", "cerrar")]), [("a.so#f@10".to_string(), Deducida)]);
    // Dos la dan: no se elige.
    assert!(une("", &[("a.so", "abrir"), ("b.so", "abrir")]).is_empty() && une("red", &[("libotra.so", "abrir")]).is_empty());
}
