//! Con todos los nombres cambiados, el programa recompilado hace lo mismo; y lo que no se puede cambiar se dice.
mod comun;
use comun::*;
use lev_comun::grafo::Clase;
use std::collections::BTreeMap;
use std::path::Path;

/// Un nombre nuevo para cada cosa que declara el programa.
fn todos_nuevos(b: &[u8]) -> BTreeMap<String, String> {
    let g = lev_jvm::decompilar(b).unwrap().grafo;
    g.nodos().iter().enumerate().filter_map(|(k, n)| {
        let p = match n.clase { Clase::Clase => "Zc", Clase::Funcion => "zm", Clase::Campo => "zk", _ => return None };
        Some((n.id.clone(), format!("{p}{k}z")))
    }).collect()
}
/// Los nombres de las variables de todos los métodos.
fn variables(s: &lev_comun::Salida) -> BTreeMap<String, String> {
    let n = s.grafo.nodos();
    let mut v = BTreeMap::new();
    for a in &s.archivos {
        let de = s.grafo.hay(&format!("a@{}", a.ruta));
        for x in lev_comun::grafo::escrito::variables(&a.ruta, &a.texto, n.iter().filter(|n| Some(n.archivo) == de)) { let k = v.len(); v.insert(x.id, format!("zv{k}z")); }
    }
    v
}
/// La salida del programa cambiado, con los nombres de antes: algunos programas escriben los suyos.
fn deshacer(t: &str, viejos: &BTreeMap<String, String>) -> String {
    // Todos acaban en «z» y llevan un número: ninguno es el principio de otro.
    viejos.iter().fold(t.to_string(), |t, (n, v)| t.replace(n, v))
}
fn vuelta_con(n: &str, caso: &str, d: &Path, originales: &Path, b: &[u8]) -> Result<usize, String> {
    let mut ped = todos_nuevos(b);
    let vs = variables(&lev_jvm::decompilar(b).unwrap());
    let de_variables = vs.len();
    ped.extend(vs);
    let (s, no) = lev_jvm::decompilar_con(b, &ped).map_err(|e| format!("{caso}: {e}"))?;
    for (id, _) in &no { ped.remove(id); }
    let nombre = |id: &str| id[2..].split('(').next().unwrap().rsplit(['.', '$']).next().unwrap().to_string();
    let viejos: BTreeMap<String, String> = ped.iter().filter(|x| !x.0.starts_with("v@")).map(|(id, n)| (n.clone(), nombre(id))).collect();
    // Se rechazan constructores, `main`, lo sintético y lo que redefine una biblioteca; lo demás, no.
    let raros: Vec<_> = no.iter().filter(|x| !["se llama como su clase", "por donde empieza", "añadió el compilador", "lo añade el compilador", "de una biblioteca", "que prepara la clase", "anónima", "es el mismo método que otro", "ya hay otro", "de un registro"].iter().any(|m| x.1.contains(m))).collect();
    let malas = no.iter().filter(|x| x.0.starts_with("v@")).count();
    println!("{caso}: {} nombres, {malas} de {de_variables} variables sin cambiar", ped.len());
    if malas * 20 > de_variables { return Err(format!("{caso}: {no:#?}")) }
    if !raros.is_empty() { return Err(format!("{caso}: {raros:?}")) }
    let f = d.join("fuentes");
    for a in &s.archivos {
        let p = f.join(&a.ruta);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, &a.texto).unwrap();
    }
    javac(&[], &d.join("nuevas"), &archivos(&f, "java")).map_err(|e| format!("{caso}: no recompila\n{e}\nrechazos: {no:#?}"))?;
    let (ok, a) = java(originales, n);
    assert!(ok && a.lines().count() >= 8, "{caso}: el original no se ejecuta");
    let (_, x) = java(&d.join("nuevas"), ped.get(&format!("t@{n}")).map_or(n, |x| x));
    let x = deshacer(&x, &viejos);
    if a != x { return Err(format!("{caso}: salida distinta\n--- original\n{a}\n--- renombrado\n{x}")) }
    Ok(ped.len())
}

#[test]
fn todo_cambiado() {
    if !hay(&jdk("javac")) { return }
    let raiz = carpeta("renombrar");
    let casos: Vec<(&str, bool)> = PROGRAMAS.iter().flat_map(|p| [(*p, false), (*p, true)]).filter(|c| !c.1 || hay(&d8())).collect();
    todos(&casos, |(p, dex)| {
        let caso = format!("{p}{}", if *dex { "-dex" } else { "" });
        let d = raiz.join(&caso);
        javac(&["-g"], &d.join("clases"), &[programa(p)])?;
        let b = if *dex { dex_de(&d.join("clases"), &d.join("dex"), "26", "--debug")? } else { jar_de(&d.join("clases")) };
        vuelta_con(p, &caso, &d, &d.join("clases"), &b)
    });
}

#[test]
fn familias_y_rechazos() {
    if !hay(&jdk("javac")) { return }
    let d = carpeta("renombrar_tienda");
    let f = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programas/grafo/Tienda.java");
    javac(&["-g"], &d, &[f]).unwrap();
    let mut z: Vec<(String, Vec<u8>)> = archivos(&d, "class").iter().map(|p| (p.strip_prefix(&d).unwrap().to_string_lossy().into_owned(), std::fs::read(p).unwrap())).collect();
    z.push(("META-INF/services/tienda.Tienda$Precio".into(), b"tienda.Tienda$Libro\n".to_vec()));
    let b = zip(&z);
    let con = |v: &[(&str, &str)]| lev_jvm::decompilar_con(&b, &v.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()).unwrap();
    let ids: Vec<String> = lev_jvm::decompilar(&b).unwrap().grafo.nodos().iter().map(|n| n.id.clone()).collect();
    let id = |t: &str| ids.iter().find(|i| i.starts_with(t)).unwrap_or_else(|| panic!("{t} en {ids:#?}")).as_str();
    // Pedir el de una clase cambia el de la interfaz y los de las demás que lo cumplen.
    let (s, no) = con(&[(id("f@tienda.Tienda$Libro.valor("), "importe"), ("t@tienda.Tienda$Precio", "Tarifa"), (id("k@tienda.Tienda$Articulo.base"), "coste"), ("t@tienda.Tienda$Libro", "Novela")]);
    assert_eq!(no, vec![]);
    let t = &s.archivos.iter().find(|a| a.ruta == "tienda/Tienda.java").unwrap().texto;
    for q in ["valor(", "Precio", ".base", "Libro"] { assert!(!t.contains(q), "{q}\n{t}") }
    for q in ["importe(", "interface Tarifa", ".coste", "class Novela"] { assert!(t.contains(q), "{q}\n{t}") }
    let a = s.archivos.iter().find(|a| a.ruta.starts_with("META-INF/services")).unwrap();
    assert_eq!((a.ruta.as_str(), a.texto.as_str()), ("META-INF/services/tienda.Tienda$Tarifa", "tienda.Tienda$Novela\n"));
    // Las identidades no cambian: la corrección se puede quitar o volver a cambiar.
    let n = s.grafo.nodos().iter().find(|n| n.id == id("f@tienda.Tienda$Pan.valor(")).unwrap();
    assert_eq!(n.nombre, "tienda.Tienda.Pan.importe");
    assert!(n.linea > 0 && t.lines().nth(n.linea as usize - 1).unwrap().contains("importe("));
    let de_codigo = |i: &String| !i.starts_with("a@");
    let mut otras: Vec<String> = s.grafo.nodos().iter().map(|n| n.id.clone()).filter(de_codigo).collect();
    let mut antes: Vec<String> = ids.iter().filter(|i| de_codigo(i)).cloned().collect();
    (otras.sort(), antes.sort());
    assert_eq!(antes, otras);
    // Lo que no puede ser, con su motivo.
    for (i, n, dice) in [
        (id("f@tienda.Tienda$Libro.<init>("), "crear", "se llama como su clase"),
        (id("f@tienda.Tienda.main("), "inicio", "por donde empieza"),
        (id("f@tienda.Tienda.cobrar("), "cobro", "biblioteca nativa"),
        ("t@tienda.Tienda$Pan", "Libro", "ya hay una clase"),
        ("t@tienda.Tienda$Pan", "Tienda", "ya hay una clase"),
        ("t@tienda.Tienda$Pan", "class", "no sirve"),
        (id("f@tienda.Tienda$Pan.valor("), "ver", "ya hay un método"),
        ("t@tienda.Nada", "Algo", "ya no está"),
    ] {
        let (_, no) = con(&[(i, n)]);
        assert!(no.len() == 1 && no[0].0 == i && no[0].1.contains(dice), "{i} {n}: {no:?}");
    }
}
