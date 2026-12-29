//! Las propuestas de la IA no tocan nada hasta que se aceptan, y aceptadas solo cambian nombres y comentarios.
#[path = "comun/fingida.rs"]
mod fingida;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

struct Mesa { d: tempfile::TempDir, exe: PathBuf, motor: PathBuf }
impl Mesa {
    fn nueva() -> Self {
        let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
        let exe = d.path().join("cuentas");
        assert!(Command::new("gcc").args(["-O1", "-w", "-s", "-o"]).arg(&exe).arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/persistencia/cuentas.c")).arg("-lm").status().expect("hace falta gcc").success());
        let motor = fingida::motor(d.path());
        Self { d, exe, motor }
    }
    fn salida(&self) -> PathBuf { self.d.path().join("s") }
    fn lev(&self, orden: &str, modelo: Option<&str>, args: &[&str]) -> (i32, String, String) {
        let mut c = Command::new(env!("CARGO_BIN_EXE_leviathan"));
        c.arg(orden).arg(&self.exe).arg("-o").arg(self.salida()).args(["--entradas", "20", "--sin-demostrar"]).args(args).stdin(Stdio::null()).env("LEVIATHAN_IA", &self.motor).env_remove("LEVIATHAN_MODELO");
        if let Some(m) = modelo { c.arg("--modelo").arg(fingida::modelo(self.d.path(), m)); }
        let o = c.output().unwrap();
        let e = String::from_utf8_lossy(&o.stderr).into_owned();
        assert!(!e.contains("panicked") && !e.contains("fallo interno"), "{e}");
        (o.status.code().unwrap_or(-1), String::from_utf8_lossy(&o.stdout).into(), e)
    }
    fn json(&self, orden: &str, modelo: Option<&str>, args: &[&str]) -> Value {
        let (c, o, e) = self.lev(orden, modelo, &[args, &["--json"]].concat());
        assert_eq!(c, 0, "{args:?}: {o}{e}");
        serde_json::from_str(&o).unwrap()
    }
    fn exportar(&self, ext: &str) -> String {
        let r = self.d.path().join(format!("todo.{ext}"));
        self.json("exportar", None, &[r.to_str().unwrap()]);
        std::fs::read_to_string(r).unwrap()
    }
    fn archivos(&self) -> BTreeMap<PathBuf, Vec<u8>> {
        fn mira(d: &Path, m: &mut BTreeMap<PathBuf, Vec<u8>>) {
            for e in std::fs::read_dir(d).unwrap().map(|e| e.unwrap().path()) {
                if e.is_dir() { mira(&e, m) } else { m.insert(e.clone(), std::fs::read(&e).unwrap()); }
            }
        }
        let mut m = BTreeMap::new();
        mira(&self.salida(), &mut m);
        m
    }
}
/// El código sin comentarios ni espacios, por piezas.
fn piezas(c: &str) -> Vec<String> {
    let (mut v, mut r) = (vec![], c);
    while let Some(x) = r.chars().next() {
        let es = |c: char| c.is_alphanumeric() || c == '_';
        let n = if r.starts_with("//") { r.find('\n').unwrap_or(r.len()) }
            else if r.starts_with("/*") { r.find("*/").map_or(r.len(), |k| k + 2) }
            else if es(x) { r.find(|c| !es(c)).unwrap_or(r.len()) }
            else if x == '"' { let b = r.as_bytes(); let mut k = 1; while k < b.len() && b[k] != b'"' { k += if b[k] == b'\\' { 2 } else { 1 } } (k + 1).min(r.len()) }
            else { x.len_utf8() };
        if !x.is_whitespace() && !r.starts_with("//") && !r.starts_with("/*") { v.push(r[..n].to_string()) }
        r = &r[n..];
    }
    v
}
fn compila(d: &Path, c: &str) {
    let r = d.join("prueba.c");
    std::fs::write(&r, c).unwrap();
    let o = Command::new("gcc").args(["-std=gnu17", "-fwrapv", "-fno-strict-aliasing", "-w", "-fsyntax-only"]).arg(&r).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
}
/// Lo que no son nombres en la evidencia: dirección, nivel, entradas, cobertura.
fn evidencia(csv: &str) -> Vec<Vec<String>> {
    csv.lines().map(|l| { let c: Vec<&str> = l.split(',').collect(); [0, 2, 3, 4, 5, 6].iter().map(|k| c[*k].to_string()).collect() }).collect()
}

#[test]
fn propuestas_de_principio_a_fin() {
    let m = Mesa::nueva();
    m.json("decompilar", None, &[]);
    let (antes, c, csv, js) = (m.archivos(), m.exportar("c"), m.exportar("csv"), m.exportar("json"));
    // Pedir no cambia ni un byte: solo aparece su archivo.
    let j = m.json("proponer", Some("buena"), &["--todas"]);
    let ps = j["propuestas"].as_array().unwrap().clone();
    assert!(ps.len() > 20 && ps.iter().all(|p| p["origen"] == "ia" && p["comprobado"] == false && p.get("confianza").is_none()), "{}", ps.len());
    for clase in ["Función", "Parámetro", "Variable", "Campo", "Resumen"] { assert!(ps.iter().any(|p| p["clase"] == clase), "falta {clase}") }
    let mut ahora = m.archivos();
    assert!(ahora.remove(&m.salida().join("propuestas-ia.json")).is_some());
    assert!(ahora == antes, "han cambiado archivos al pedir propuestas");
    assert_eq!((m.exportar("c"), m.exportar("csv"), m.exportar("json")), (c.clone(), csv.clone(), js));
    let (_, t, _) = m.lev("proponer", None, &[]);
    assert!(t.contains("propuesta de la IA (buena)") && t.contains("Resumen de la IA, sin comprobar: ") && t.contains("Nada de esto está comprobado") && !t.contains(" %)"));
    // Una se rechaza y no vuelve.
    let id = |clase: &str| ps.iter().find(|p| p["clase"] == clase).unwrap()["id"].as_str().unwrap().to_string();
    let no = id("Campo");
    assert_eq!(m.json("proponer", None, &["--rechazar", &no])["rechazadas"], 1);
    assert_eq!(m.lev("proponer", None, &["--rechazar", &no]).0, 4);
    assert!(!m.json("proponer", None, &[])["propuestas"].as_array().unwrap().iter().any(|p| p["id"] == no[..]));
    // Aceptar una cambia solo ese nombre.
    let una = id("Función");
    let n = ps.iter().find(|p| p["id"] == una[..]).unwrap()["propuesta"].as_str().unwrap().to_string();
    m.json("proponer", None, &["--aceptar", &una]);
    let v = m.json("ver", None, &["--funcion", &n]);
    assert!(v["evidencia"]["correcciones"].to_string().contains("propuesto por la IA"), "{v}");
    // En grupo, solo resúmenes y variables si no se dice más.
    let clases = |m: &Mesa| m.json("proponer", None, &[])["propuestas"].as_array().unwrap().iter().map(|p| p["clase"].as_str().unwrap().to_string()).collect::<std::collections::BTreeSet<_>>();
    let r = m.json("proponer", None, &["--aceptar-todas"]);
    assert!(r["aceptadas"].as_u64().unwrap() > 5 && r["quedan"].as_u64().unwrap() > 5, "{r}");
    assert_eq!(clases(&m), ["Campo", "Función", "Parámetro"].map(String::from).into());
    m.json("proponer", None, &["--aceptar-todas", "--incluir", "campos"]);
    assert_eq!(clases(&m), ["Función", "Parámetro"].map(String::from).into());
    // Y todas: el código es el mismo salvo nombres y comentarios, y la evidencia no cambia.
    let r = m.json("proponer", None, &["--aceptar-todas", "--incluir", "funciones,parametros"]);
    assert!(r["aceptadas"].as_u64().unwrap() > 5 && r["quedan"] == 0, "{r}");
    let (c2, csv2) = (m.exportar("c"), m.exportar("csv"));
    assert_eq!(evidencia(&csv), evidencia(&csv2));
    let (a, b) = (piezas(&c), piezas(&c2));
    assert_eq!(a.len(), b.len());
    let mut cambios = 0;
    for (x, y) in a.iter().zip(&b).filter(|(x, y)| x != y) {
        cambios += 1;
        // `m_` y los de compilación llevan el nombre dentro.
        assert!(y.contains("nombre_") && x.chars().all(|c| c.is_alphanumeric() || c == '_'), "{x} -> {y}");
    }
    assert!(cambios > 50 && c2.contains("// Resumen de la IA, sin comprobar: "));
    compila(m.d.path(), &c2);
    // Queda escrito de quién es cada nombre, y deja de ser suyo si el usuario pone otro.
    let de = |m: &Mesa| m.json("corregir", None, &[]);
    let x = de(&m);
    let ia = x["programas"].as_object().unwrap().values().next().unwrap()["ia"].as_object().unwrap().clone();
    let f = ia.keys().find(|k| k.starts_with("f@")).unwrap().clone();
    assert_eq!(ia[&f], "buena");
    assert!(ia.keys().any(|k| k.starts_with("t@")) && x["anotaciones"].as_object().unwrap().values().next().unwrap()["resumenes"].as_object().unwrap().values().all(|r| r["origen"] == "ia" && r["comprobado"] == false));
    m.json("corregir", None, &["--funcion", &format!("0x{}", &f[2..]), "--nombre", "mio"]);
    assert!(de(&m)["programas"].as_object().unwrap().values().next().unwrap()["ia"].get(&f).is_none());
}

/// Lo que contesta la IA puede ser cualquier cosa: no entra en el código nada que no sea un nombre o una línea de texto.
#[test]
fn una_ia_hostil_no_escribe_codigo() {
    let m = Mesa::nueva();
    m.json("decompilar", None, &[]);
    let c = m.exportar("c");
    let ps = m.json("proponer", Some("hostil"), &["--todas"])["propuestas"].as_array().unwrap().clone();
    assert!(!ps.is_empty() && ps.iter().all(|p| p["clase"] == "Resumen"), "{ps:?}");
    m.json("proponer", None, &["--aceptar-todas"]);
    let c2 = m.exportar("c");
    assert_eq!(piezas(&c), piezas(&c2), "ha entrado código");
    compila(m.d.path(), &c2);
    // Tampoco si alguien cambia a mano el archivo de propuestas.
    m.json("proponer", Some("buena"), &["--todas"]);
    let r = m.salida().join("propuestas-ia.json");
    let t = std::fs::read_to_string(&r).unwrap();
    let malo: Vec<String> = t.lines().map(|l| if l.trim_start().starts_with("\"texto\": \"nombre_") { "\"texto\": \"x; int intruso\",".to_string() } else { l.into() }).collect();
    std::fs::write(&r, malo.join("\n")).unwrap();
    let j = m.json("proponer", None, &["--aceptar-todas", "--incluir", "funciones,parametros,campos"]);
    assert!(j["sin_aplicar"].as_array().unwrap().len() > 20);
    assert_eq!(piezas(&c), piezas(&m.exportar("c")));
}

#[test]
fn si_la_ia_falla_se_dice_y_no_pasa_nada() {
    let m = Mesa::nueva();
    m.json("decompilar", None, &[]);
    let antes = m.archivos();
    let falla = |modo: &str, dice: &str| {
        let (c, _, e) = m.lev("proponer", Some(modo), &["--todas"]);
        assert!(c == 1 && e.contains(dice), "{modo}: {c} {e}");
    };
    falla("no_arranca", "no hay memoria para el modelo");
    falla("muere", "se ha cerrado");
    falla("basura", "no se entiende");
    falla("larga", "se ha cerrado");
    let mut ahora: HashMap<_, _> = m.archivos().into_iter().collect();
    ahora.remove(&m.salida().join("propuestas-ia.json"));
    assert_eq!(ahora, antes.into_iter().collect());
    // Sin modelo, sin programa que lo lleve, con otra cosa por modelo.
    assert_eq!(m.lev("proponer", None, &["--todas"]).0, 2);
    let (c, _, e) = m.lev("proponer", None, &["--todas", "--modelo", m.exe.to_str().unwrap()]);
    assert!(c == 1 && e.contains("GGUF"), "{e}");
    assert!(m.lev("proponer", None, &[]).1.contains("No hay propuestas esperando"));
    assert_eq!(m.lev("proponer", None, &["--aceptar", "0x1/f"]).0, 4);
    let o = Command::new(env!("CARGO_BIN_EXE_leviathan")).arg("proponer").arg(&m.exe).arg("-o").arg(m.salida()).args(["--entradas", "20", "--sin-demostrar", "--todas", "--modelo"]).arg(fingida::modelo(m.d.path(), "buena")).env("LEVIATHAN_IA", "/no/existe").output().unwrap();
    assert!(o.status.code() == Some(1) && String::from_utf8_lossy(&o.stderr).contains("LEVIATHAN_IA"));
}

#[test]
fn bajar_un_modelo_solo_si_se_pide() {
    let d = tempfile::Builder::new().prefix("lev-").tempdir().unwrap();
    let motor = fingida::motor(d.path());
    let lev = |a: &[&str]| { let o = Command::new(env!("CARGO_BIN_EXE_leviathan")).arg("modelos").args(a).env("LEVIATHAN_IA", &motor).output().unwrap(); (o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned()) };
    let (c, t) = lev(&[]);
    assert!(c == Some(0) && t.contains("Apache-2.0") && !d.path().join("uno.gguf").exists());
    assert_eq!(lev(&["--descargar", "uno"]).0, Some(2));
    assert_eq!(lev(&["--descargar", "uno", "--en", d.path().to_str().unwrap()]).0, Some(0));
    assert!(d.path().join("uno.gguf").exists());
}
