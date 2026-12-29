//! Con todos los nombres cambiados, el programa recompilado hace lo mismo; y lo que no se puede cambiar se dice.
mod comun;
use lev_comun::grafo::Clase;
use std::collections::BTreeMap;
use std::path::Path;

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

fn probar(n: &str, conf: &str, motivos: &[&str]) {
    let Some(sdk) = comun::sdk() else { return };
    let w = comun::carpeta(&format!("nombres-{n}"));
    let a = w.join("a");
    std::fs::create_dir_all(&a).unwrap();
    comun::proyecto(n, "cs", &a);
    comun::compilar(&sdk, &a, conf, &w.join("oa"));
    let dll = w.join("oa").join(format!("{n}.dll"));
    let b = std::fs::read(&dll).unwrap();
    let antes = lev_dotnet::decompilar(&b).unwrap();
    let g = &antes.grafo;
    let mut ped: BTreeMap<String, String> = g.nodos().iter().enumerate().filter_map(|(k, n)| {
        let p = match n.clase { Clase::Clase | Clase::Tipo => "Zc", Clase::Funcion => "Zm", Clase::Campo => "zk", _ => return None };
        Some((n.id.clone(), format!("{p}{k}z")))
    }).collect();
    let vs = variables(&antes);
    let de_variables = vs.len();
    ped.extend(vs);
    let (s, no) = lev_dotnet::decompilar_con(&b, &ped).unwrap();
    let malas = no.iter().filter(|x| x.0.starts_with("v@")).count();
    assert!(malas * 20 <= de_variables, "{n}: {no:#?}");
    for (id, _) in &no { ped.remove(id); }
    let raros: Vec<_> = no.iter().filter(|x| !["constructor", "que prepara la clase", "operador", "indizador", "lo escribe el compilador", "implementa un miembro", "por donde empieza", "por su nombre", "es el mismo que otro", "ya hay otro", "de una biblioteca"].iter().chain(motivos).any(|m| x.1.contains(m))).collect();
    assert!(raros.is_empty(), "{n}: {raros:#?}");
    // Las identidades son las de antes.
    let ids = |s: &lev_comun::Salida| { let mut v: Vec<String> = s.grafo.nodos().iter().map(|n| n.id.clone()).filter(|i| !i.starts_with("a@")).collect(); v.sort(); v };
    let (x, y) = (ids(&antes), ids(&s));
    assert!(x == y, "{n}: {:#?}", x.iter().filter(|i| !y.contains(i)).map(|i| format!("falta {i}")).chain(y.iter().filter(|i| !x.contains(i)).map(|i| format!("sobra {i}"))).collect::<Vec<_>>());
    let mut viejos: Vec<(String, String)> = ped.iter().filter(|x| !x.0.starts_with("v@")).map(|(id, n)| (n.clone(), id[2..].split('~').next().unwrap().rsplit(['.', '/']).next().unwrap().split('`').next().unwrap().to_string())).collect();
    for v in &mut viejos { for p in ["get_", "set_", "add_", "remove_"] { if let Some(r) = v.1.strip_prefix(p) { v.1 = r.into() } } }
    comun::escribir(&s, &w.join("b"));
    comun::compilar(&sdk, &w.join("b"), conf, &w.join("ob"));
    let (x, y) = (comun::ejecutar(&sdk, &dll), comun::ejecutar(&sdk, &w.join("ob").join(format!("{n}.dll"))));
    let y = (y.0, viejos.iter().fold(y.1, |t, (n, v)| t.replace(n, v)));
    assert_eq!(x, y, "{n}: la salida cambia");
    println!("{n} {conf}: {malas} de {de_variables} variables sin cambiar; {} nombres cambiados, {} rechazados", ped.len(), no.len());
}

#[test]
fn basico() { probar("basico", "Release", &[]) }
#[test]
fn moderno() { probar("moderno", "Debug", &[]) }
#[test]
fn rincones() { probar("rincones", "Release", &[]) }
#[test]
fn rincones2() { probar("rincones2", "Debug", &[]) }
#[test]
fn rincones3() { probar("rincones3", "Release", &[]) }
#[test]
fn clausuras() { probar("clausuras", "Debug", &[]) }
#[test]
fn asincronos() { probar("asincronos", "Release", &[]) }
#[test]
fn iteradores() { probar("iteradores", "Debug", &[]) }

#[test]
fn familias_y_rechazos() {
    let Some(sdk) = comun::sdk() else { return };
    let w = comun::carpeta("nombres-tienda");
    let a = w.join("a");
    std::fs::create_dir_all(&a).unwrap();
    comun::proyecto("tienda", "cs", &a);
    comun::compilar(&sdk, &a, "Release", &w.join("oa"));
    let b = std::fs::read(Path::new(&w.join("oa/tienda.dll"))).unwrap();
    let con = |v: &[(&str, &str)]| lev_dotnet::decompilar_con(&b, &v.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()).unwrap();
    // Pedir el de una clase cambia el de la interfaz y los de las demás; y una propiedad, con sus dos métodos y su campo.
    let (s, no) = con(&[("f@Comercio.Libro.Valor", "Importe"), ("t@Comercio.IPrecio", "ITarifa"), ("f@Comercio.Articulo.set_Clase", "Categoria"), ("k@Comercio.Articulo.baseImp", "coste"), ("f@Comercio.Tienda.cobrar", "CobrarEnCaja"), ("k@Comercio.Clase.Oferta", "Rebaja")]);
    assert_eq!(no, vec![]);
    let t: String = s.archivos.iter().map(|a| a.texto.as_str()).collect();
    for q in ["Valor(", "IPrecio", "baseImp", "Oferta"] { assert!(!t.contains(q), "{q}\n{t}") }
    for q in ["override int Importe()", "interface ITarifa", "public Clase Categoria { get; set; }", "articulo.Categoria = Clase.Rebaja", "EntryPoint = \"cobrar\"", "CobrarEnCaja(total)"] { assert!(t.contains(q), "{q}\n{t}") }
    assert!(s.archivos.iter().any(|a| a.ruta == "Comercio/ITarifa.cs"));
    let n = s.grafo.nodos().iter().find(|n| n.id == "f@Comercio.Pan.Valor").unwrap();
    assert!(n.nombre == "Comercio.Pan.Importe" && n.linea > 0, "{n:?}");
    // Lo que no puede ser, con su motivo.
    for (i, n, dice) in [
        ("f@Comercio.Libro..ctor", "Crear", "se llama como su clase"),
        ("f@Comercio.Tienda.Main", "Inicio", "por donde empieza"),
        ("t@Comercio.Pan", "Libro", "ya hay un tipo"),
        ("t@Comercio.Pan", "class", "no sirve"),
        ("f@Comercio.Pan.Valor", "Ver", "ya hay algo"),
        ("f@Comercio.Tienda.Doble", "GetAwaiter", ""),
        ("f@Comercio.Nada.Valor", "Algo", "ya no está"),
    ] {
        let (_, no) = con(&[(i, n)]);
        assert!(if dice.is_empty() { no.is_empty() } else { no.len() == 1 && no[0].0 == i && no[0].1.contains(dice) }, "{i} {n}: {no:?}");
    }
}
