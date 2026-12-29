//! La consola como la usa quien la llama desde un guion: salida, JSON y código de cada orden.
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

struct Fin { codigo: i32, salida: String, errores: String }
fn lev(args: &[&str]) -> Fin {
    let o = Command::new(env!("CARGO_BIN_EXE_leviathan")).args(args).stdin(Stdio::null()).output().unwrap();
    let f = Fin { codigo: o.status.code().unwrap_or(-1), salida: String::from_utf8_lossy(&o.stdout).into(), errores: String::from_utf8_lossy(&o.stderr).into() };
    assert!(!f.errores.contains("panicked") && !f.errores.contains("fallo interno"), "{args:?}: {}", f.errores);
    f
}
/// Con `--json`: lo que sale es un solo valor, también si falla.
fn json(codigo: i32, args: &[&str]) -> Value {
    let f = lev(&[args, &["--json"]].concat());
    assert_eq!(f.codigo, codigo, "{args:?}\n{}\n{}", f.salida, f.errores);
    let v: Value = serde_json::from_str(&f.salida).unwrap_or_else(|e| panic!("{args:?}: {e}\n{}", f.salida));
    if codigo != 0 && codigo != 3 && v.is_object() {
        assert_eq!(v["codigo"], codigo);
        assert!(v["error"].as_str().is_some_and(|e| e.len() > 5));
    }
    v
}
fn repo(r: &str) -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join(r) }
fn carpeta() -> tempfile::TempDir { tempfile::Builder::new().prefix("lev-").tempdir().unwrap() }

#[test]
fn nativo_de_principio_a_fin() {
    let d = carpeta();
    let (exe, o) = (d.path().join("cuentas"), d.path().join("s"));
    assert!(Command::new("gcc").args(["-O1", "-w", "-o"]).arg(&exe).arg(repo("tests/persistencia/cuentas.c")).arg("-lm").status().expect("hace falta gcc").success());
    let (exe, o) = (exe.to_str().unwrap(), o.to_str().unwrap());
    let que = [exe, "-o", o, "--entradas", "20", "--sin-demostrar"];
    let con = |a: &[&str], b: &[&str]| -> Vec<String> { [a, &que, b].concat().iter().map(|x| x.to_string()).collect() };
    let j = |c: i32, a: &[&str], b: &[&str]| { let v = con(a, b); json(c, &v.iter().map(String::as_str).collect::<Vec<_>>()) };
    assert_eq!(j(0, &["decompilar"], &[])["guardado"], false);
    assert_eq!(j(0, &["decompilar"], &[])["guardado"], true, "la segunda vez se reabre");
    let fs = j(0, &["listar", "funciones"], &[]);
    let una = fs["resultados"].as_array().unwrap().iter().find(|f| f["nombre"] == "sumar").expect("falta sumar").clone();
    let dir = una["direccion"].as_str().unwrap();
    for c in ["programas", "archivos", "tipos", "importaciones", "cadenas", "secciones", "conclusiones", "correcciones", "notas"] { j(0, &["listar", c], &[]); }
    assert_eq!(j(0, &["listar", "funciones"], &["--filtro", "sumar", "--tope", "1"])["resultados"].as_array().unwrap().len(), 1);
    let v = j(0, &["ver"], &["--funcion", dir, "--ensamblador"]);
    assert!(v["c"].as_str().unwrap().contains("sumar("));
    let primera = v["instrucciones"][0]["direccion"].as_str().unwrap().to_string();
    assert!(!j(0, &["buscar", "SUMAR"], &[])["resultados"].as_array().unwrap().is_empty());
    // Corregir: el nombre nuevo se ve en todas las órdenes, y vacío lo devuelve.
    j(0, &["corregir"], &["--funcion", dir, "--nombre", "arranque"]);
    j(0, &["corregir"], &["--comentar", &primera, "--texto", "aquí empieza"]);
    let v = j(0, &["ver"], &["--funcion", "arranque", "--ensamblador"]);
    assert_eq!((v["direccion"].as_str(), v["instrucciones"][0]["comentario"].as_str()), (Some(dir), Some("aquí empieza")));
    let c = d.path().join("todo.c");
    j(0, &["exportar"], &[c.to_str().unwrap()]);
    assert!(std::fs::read_to_string(&c).unwrap().contains("arranque("));
    j(0, &["exportar"], &["--proyecto", d.path().join("copia").to_str().unwrap()]);
    assert!(d.path().join("copia/proyecto").is_dir());
    j(0, &["corregir"], &["--funcion", "arranque", "--nombre", ""]);
    j(0, &["ver"], &["--funcion", "sumar"]);
    j(0, &["consultar"], &[]);
    // Lo que no está o no se puede: 4.
    j(4, &["ver"], &["--funcion", "no_existe"]);
    j(4, &["corregir"], &["--funcion", "sumar", "--nombre", "dos palabras"]);
    j(4, &["corregir"], &["--funcion", "sumar", "--firma", "int ("]);
    j(4, &["exportar"], &[d.path().join("todo.xyz").to_str().unwrap()]);
    j(4, &["listar", "funciones"], &["--programa", "otro"]);
    j(4, &["corregir"], &["--funcion", "main", "--nombre", "principal"]);
    // No se puede escribir: 1.
    j(1, &["exportar"], &["/proc/no/todo.c"]);
    // Cerrar la tubería antes de tiempo no es un fallo.
    let mut h = Command::new(env!("CARGO_BIN_EXE_leviathan")).args(con(&["buscar", "e"], &[])).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    drop(h.stdout.take());
    let mut e = String::new();
    std::io::Read::read_to_string(&mut h.stderr.take().unwrap(), &mut e).unwrap();
    assert!(h.wait().unwrap().success() && !e.contains("panic"), "{e}");
}

#[test]
fn gestionado_de_principio_a_fin() {
    let d = carpeta();
    let casos = [("tests/bytecode/inventario-5.4.luac", "ordenadas", "t", "tornillo"), ("tests/bytecode/saludo.dex", "de", "stringBuilder", "Hola")];
    for (r, f, var, texto) in casos {
        let o = d.path().join(f);
        let (r, o) = (repo(r), o.to_str().unwrap().to_string());
        let r = r.to_str().unwrap();
        let j = |c: i32, a: &[&str], b: &[&str]| json(c, &[a, &[r, "-o", &o], b].concat());
        j(0, &["decompilar"], &[]);
        assert!(j(0, &["listar", "funciones"], &[])["total"].as_u64().unwrap() > 0);
        assert!(!j(0, &["buscar", texto], &[])["resultados"].as_array().unwrap().is_empty());
        let v = j(0, &["ver"], &["--funcion", f]);
        let t = v["texto"].as_str().unwrap();
        assert!(t.contains(f) && t.lines().count() > 2 && (t.trim_end().ends_with('}') || t.trim_end().ends_with("end")), "{t}");
        assert!(j(0, &["ver"], &["--fuente", v["archivo"].as_str().unwrap()])["texto"].as_str().unwrap().contains(t.lines().next().unwrap()));
        j(0, &["corregir"], &["--funcion", f, "--variable", var, "--nombre", "cambiada"]);
        assert!(j(0, &["ver"], &["--funcion", f])["texto"].as_str().unwrap().contains("cambiada"));
        j(0, &["corregir"], &["--funcion", f, "--nombre", "otra_cosa"]);
        let v = j(0, &["ver"], &["--funcion", "otra_cosa"]);
        assert!(v["texto"].as_str().unwrap().contains("cambiada"));
        let c = d.path().join(format!("{f}_copia"));
        let e = j(0, &["exportar"], &[c.to_str().unwrap()]);
        let copia = Path::new(e["exportado"].as_str().unwrap()).join(v["archivo"].as_str().unwrap());
        assert!(std::fs::read_to_string(copia).unwrap().contains("otra_cosa"));
        // Una palabra del lenguaje no vale, y lo de los nativos se dice que no es para él.
        j(4, &["corregir"], &["--funcion", "otra_cosa", "--nombre", "return"]);
        j(4, &["corregir"], &["--funcion", "otra_cosa", "--firma", "int f(void)"]);
        j(4, &["ver"], &["--funcion", "otra_cosa", "--ensamblador"]);
        j(0, &["ver"], &["--funcion", "otra_cosa"]);
    }
}

#[test]
fn ordenes_mal_escritas_y_ayuda() {
    for a in [&["ver", "x"][..], &["listar", "patatas", "x"], &["corregir", "x", "--nombre", "a"], &["decompilar"], &["identificar"], &["decompilar", "x", "--base", "0"]] {
        let f = lev(a);
        assert_eq!(f.codigo, 2, "{a:?}: {}", f.errores);
        assert!(!f.errores.is_empty());
    }
    for a in [&["--help"][..], &["decompilar", "--help"], &["corregir", "--help"], &["consultar", "--help"], &["--version"]] { assert_eq!(lev(a).codigo, 0, "{a:?}") }
    assert!(lev(&["--help"]).salida.contains("Códigos de salida"));
    assert!(json(0, &["motores"])["motores"].as_array().unwrap().len() > 5);
}

/// Cada muestra, cortada por varios sitios y con bytes cambiados: un código de los documentados y JSON, nunca un pánico.
#[test]
fn archivos_danados() {
    let d = carpeta();
    let exe = d.path().join("bueno");
    assert!(Command::new("gcc").args(["-O1", "-w", "-o"]).arg(&exe).arg(repo("tests/persistencia/cuentas.c")).arg("-lm").status().expect("hace falta gcc").success());
    let muestras = [exe, repo("tests/bytecode/saludo.dex"), repo("tests/bytecode/inventario-5.4.luac"), repo("tests/bytecode/inventario-jit.luac"), repo("crates/lev-jsbc/tests/datos/hbc/96-O/cierres.hbc"), repo("crates/lev-jsbc/tests/datos/v8/e14.6.asar")];
    let mut n = 0;
    for m in &muestras {
        let b = std::fs::read(m).unwrap();
        let mut malos: Vec<Vec<u8>> = [3, 40, b.len() / 2, b.len() - 1].iter().map(|k| b[..*k].to_vec()).collect();
        let mut x = 0x9e3779b9u32;
        for _ in 0..2 {
            let mut c = b.clone();
            for _ in 0..12 { x ^= x << 13; x ^= x >> 17; x ^= x << 5; let k = x as usize % c.len(); c[k] ^= (x >> 24) as u8 | 1; }
            malos.push(c);
        }
        for c in malos {
            n += 1;
            let r = d.path().join(format!("malo{n}"));
            std::fs::write(&r, c).unwrap();
            let f = lev(&["decompilar", r.to_str().unwrap(), "-o", d.path().join(format!("s{n}")).to_str().unwrap(), "--entradas", "5", "--sin-demostrar", "--json"]);
            assert!([0, 1, 3].contains(&f.codigo), "{} n.º {n}: código {}\n{}", m.display(), f.codigo, f.errores);
            let v: Value = serde_json::from_str(&f.salida).unwrap_or_else(|e| panic!("{} n.º {n}: {e}", m.display()));
            assert_eq!(f.codigo == 1, v["error"].is_string());
        }
    }
    let nada = d.path().join("nada");
    std::fs::write(&nada, []).unwrap();
    assert!(json(1, &["decompilar", nada.to_str().unwrap(), "-o", d.path().join("s").to_str().unwrap()])["error"].as_str().unwrap().contains("vacío"));
    assert!(json(1, &["decompilar", d.path().join("no_esta").to_str().unwrap()])["error"].as_str().unwrap().contains("no existe"));
    let v = json(1, &["identificar", nada.to_str().unwrap(), d.path().join("no_esta").to_str().unwrap()]);
    assert_eq!(v.as_array().unwrap().len(), 2);
}

/// La edición libre lo dice; la normal no cambia.
#[test]
fn version_y_edicion() {
    let v = concat!("leviathan ", env!("CARGO_PKG_VERSION"));
    assert_eq!(lev(&["--version"]).salida.trim_end(), if cfg!(feature = "libre") { format!("{v} (edición libre)") } else { v.into() });
}
