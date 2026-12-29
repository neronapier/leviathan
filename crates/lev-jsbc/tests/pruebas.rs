//! Ida y vuelta con Hermes, programas al azar, reconocimiento de V8 y entradas dañadas.
//!
//! El original y el resultado se ejecutan en Node y se compara lo que escriben. Los programas son propios o del
//! generador. Hay bytecode ya compilado en `datos/hbc`; con `LEV_HERMESC` (carpeta con compiladores oficiales de
//! Hermes, uno por archivo) se compila además todo de nuevo y se prueban programas al azar.

#[path = "comun/azar.rs"]
mod azar;
use lev_jsbc::{decompilar, reconocer, HERMES, V8};
use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const AVISO: &str = "si se abandona esta generadora";

fn datos() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/datos") }
fn carpeta(n: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(n);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}
fn variable(n: &str, d: u64) -> u64 { std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d) }

/// Lo que escribe un guion, o nada si no acaba en diez segundos: agotar el tiempo no cuenta como coincidir.
fn corre(js: &Path) -> Option<String> {
    let o = Command::new("timeout").args(["-k", "2", "10", "node"]).arg(datos().join("correr.js")).arg(js).stdin(Stdio::null()).output().unwrap();
    assert!(!matches!(o.status.code(), Some(125..=127)), "hace falta Node para estas pruebas");
    let t = String::from_utf8_lossy(&o.stdout).into_owned();
    (o.status.code() == Some(0)).then_some(t)
}

/// Compiladores oficiales disponibles, con la versión de bytecode que escriben.
/// Se busca una sola vez: dos pruebas a la vez se pisarían el archivo con el que se mira la versión.
fn compiladores() -> Vec<(u32, PathBuf)> {
    static V: std::sync::OnceLock<Vec<(u32, PathBuf)>> = std::sync::OnceLock::new();
    V.get_or_init(busca_compiladores).clone()
}
fn busca_compiladores() -> Vec<(u32, PathBuf)> {
    let Some(d) = std::env::var_os("LEV_HERMESC") else { println!("OMITIDA: falta LEV_HERMESC, la carpeta con los compiladores de Hermes"); return vec![] };
    let t = carpeta("versiones");
    std::fs::write(t.join("a.js"), "print(1);").unwrap();
    let mut v: Vec<(u32, PathBuf)> = std::fs::read_dir(d).unwrap().filter_map(|e| {
        let p = e.ok()?.path();
        compila(&p, &["-O"], &t.join("a.js"), &t.join("a.hbc")).map(|b| (version(&b), p))
    }).collect();
    v.sort();
    v.dedup_by_key(|x| x.0);
    assert!(!v.is_empty(), "LEV_HERMESC no contiene ningún compilador que funcione");
    v
}
fn version(b: &[u8]) -> u32 { u32::from_le_bytes(b[8..12].try_into().unwrap()) }
fn compila(h: &Path, op: &[&str], js: &Path, a: &Path) -> Option<Vec<u8>> {
    let _ = std::fs::remove_file(a);
    let o = Command::new("timeout").arg("20").arg(h).args(op).args(["-emit-binary", "-out"]).args([a, js]).stdin(Stdio::null()).output().ok()?;
    if o.status.success() { std::fs::read(a).ok() } else { None }
}

/// Hasta la versión 96 (y después, si no se pide lo contrario) Hermes trata `let` como `var` en los bucles; la zona
/// muerta desapareció en la 84. Para esos dos programas la referencia es otra.
fn referencia(n: &str, ver: u32, bloques: bool) -> PathBuf {
    let alt = datos().join("js/sin_bloques").join(format!("{n}.js"));
    if !bloques && alt.exists() && !(n == "tdz" && ver < 84) { alt } else { datos().join(format!("js/{n}.js")) }
}

fn comprueba(b: &[u8], refe: Option<&str>, sal: &Path) -> Result<bool, String> {
    let s = decompilar(b)?;
    let t = &s.archivos[0].texto;
    std::fs::write(sal, t).unwrap();
    if let Some(n) = s.notas.iter().find(|n| n.contains("no recuperad")) { return Err(n.clone()) }
    let Some(refe) = refe else { return Err("el original agota el tiempo".into()) };
    let Some(x) = corre(sal) else { return Err("el resultado agota el tiempo".into()) };
    if x == refe { return Ok(true) }
    if t.contains(AVISO) { return Ok(false) }
    Err(format!("escribe otra cosa:\n--- original\n{}\n--- resultado\n{}", &refe.chars().take(400).collect::<String>(), &x.chars().take(400).collect::<String>()))
}

fn guardados() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(datos().join("hbc")).unwrap().flat_map(|d| std::fs::read_dir(d.unwrap().path()).unwrap().map(|e| e.unwrap().path())).collect();
    v.sort();
    v
}

#[test]
fn bytecode_guardado() {
    let d = carpeta("guardado");
    let v = guardados();
    let mal: Vec<String> = v.par_iter().filter_map(|p| {
        let b = std::fs::read(p).unwrap();
        let n = p.file_stem().unwrap().to_str().unwrap();
        let c = p.parent().unwrap().file_name().unwrap().to_str().unwrap();
        assert_eq!(reconocer(&b), Some(HERMES));
        let r = corre(&referencia(n, version(&b), false));
        match comprueba(&b, r.as_deref(), &d.join(format!("{c}.{n}.js"))) { Ok(true) => None, Ok(false) => Some(format!("{c}/{n}: avisado")), Err(e) => Some(format!("{c}/{n}: {e}")) }
    }).collect();
    let mut vs: Vec<u32> = v.iter().map(|p| version(&std::fs::read(p).unwrap())).collect();
    vs.sort_unstable();
    vs.dedup();
    println!("{} archivos de las versiones {vs:?}, {} distintos", v.len(), mal.len());
    assert_eq!(vs, [74, 76, 83, 84, 85, 89, 90, 94, 96, 98, 99]);
    assert!(mal.is_empty(), "{}", mal.join("\n"));
}

/// Todos los programas propios con todos los compiladores, optimizando y sin optimizar.
#[test]
fn programas_propios() {
    let d = carpeta("propios");
    let mut js: Vec<PathBuf> = std::fs::read_dir(datos().join("js")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "js")).collect();
    js.sort();
    let mut tareas = vec![];
    for (ver, h) in compiladores() {
        let mut ops: Vec<(&[&str], bool)> = vec![(&["-O"], false), (&["-O0"], false)];
        if ver >= 98 {
            ops.push((&["-O", "-Xes6-block-scoping", "-Xenable-tdz", "-Xasync-generators"], true));
            ops.push((&["-O0", "-Xes6-block-scoping", "-Xenable-tdz", "-Xasync-generators"], true));
        }
        for (o, bl) in ops { for j in &js { tareas.push((ver, h.clone(), o, bl, j.clone())) } }
    }
    let res: Vec<(String, Result<Option<bool>, String>)> = tareas.par_iter().map(|(ver, h, o, bl, j)| {
        let n = j.file_stem().unwrap().to_str().unwrap();
        let q = format!("{ver}{}{}", o[0], if *bl { "+" } else { "" });
        let Some(b) = compila(h, o, j, &d.join(format!("{q}.{n}.hbc"))) else { return (q, Ok(None)) };
        let r = corre(&referencia(n, *ver, *bl));
        let r = comprueba(&b, r.as_deref(), &d.join(format!("{q}.{n}.js"))).map(Some).map_err(|e| format!("{q} {n}: {e}"));
        (q, r)
    }).collect();
    cuenta(&res, 0);
}

fn cuenta(res: &[(String, Result<Option<bool>, String>)], avisos: usize) {
    let mut c: std::collections::BTreeMap<&str, [usize; 4]> = Default::default();
    for (q, r) in res { c.entry(q).or_default()[match r { Ok(Some(true)) => 0, Ok(Some(false)) => 1, Ok(None) => 2, Err(_) => 3 }] += 1 }
    for (q, [i, a, n, m]) in &c {
        println!("{q}: {i} iguales, {a} avisados, {n} que el compilador no admite, {m} mal");
        assert!(*i > 0, "{q}: nada que comparar");
    }
    let mal: Vec<&String> = res.iter().filter_map(|r| r.1.as_ref().err()).collect();
    assert!(mal.is_empty(), "{} mal\n{}", mal.len(), mal.iter().take(10).map(|s| s.as_str()).collect::<Vec<_>>().join("\n"));
    let a = c.values().map(|x| x[1]).sum::<usize>();
    assert!(a <= avisos, "{a} avisados");
}

/// `LEV_SEMILLAS` programas de cada clase (60 si no se dice), desde la semilla `LEV_DESDE`.
#[test]
fn programas_al_azar() {
    let d = carpeta("azar");
    let (n, desde) = (variable("LEV_SEMILLAS", 60), variable("LEV_DESDE", 1));
    let hs = compiladores();
    let mut tareas = vec![];
    for (ver, h) in &hs {
        // Los compiladores antiguos tienen fallos propios al optimizar: ahí solo se compara sin optimizar.
        let ops: &[&str] = match ver { 96 | 99 => &["-O", "-O0"], 76 | 90 => &["-O0"], _ => continue };
        for o in ops { for (clases, asinc) in [(false, false), (false, true), (true, true)] {
            if clases && *ver < 98 || asinc && *ver < 90 { continue }
            for s in desde..desde + n { tareas.push((*ver, h, *o, clases, asinc, s)) }
        } }
    }
    let res: Vec<(String, Result<Option<bool>, String>)> = tareas.par_iter().map(|&(ver, h, o, clases, asinc, s)| {
        let q = format!("{ver}{o}");
        let prueba = |js: &str, x: &str| {
            let b = d.join(format!("{q}-{s}-{}{}{x}", clases as u8, asinc as u8));
            std::fs::write(b.with_extension("orig.js"), js).unwrap();
            let Some(c) = compila(h, &[o], &b.with_extension("orig.js"), &b.with_extension("hbc")) else { return Ok(None) };
            let r = corre(&b.with_extension("orig.js"));
            comprueba(&c, r.as_deref(), &b.with_extension("dec.js")).map(Some).map_err(|e| format!("{q} semilla {s} {clases} {asinc}{x}: {e}"))
        };
        let js = azar::programa(s, clases, asinc);
        let r = prueba(&js, "").and_then(|r| {
            if r != Some(false) { return Ok(r) }
            // El aviso solo puede afectar a abandonar la generadora: si se agota, ha de coincidir.
            let entera = js.replace("if (k-- <= 0) break;", "if (--fuel < -400) break;");
            assert_ne!(js, entera);
            match prueba(&entera, "e")? { Some(true) => Ok(Some(false)), _ => Err(format!("{q} semilla {s}: distinto también sin abandonar")) }
        });
        (q, r)
    }).collect();
    // Medido: en torno al 1 %.
    if !hs.is_empty() { cuenta(&res, res.len() * 3 / 100 + 2) }
}

fn mb_max() -> u64 {
    std::fs::read_to_string("/proc/self/status").ok().and_then(|s| s.lines().find_map(|l| l.strip_prefix("VmHWM:")?.split_whitespace().next()?.parse::<u64>().ok())).unwrap_or(0) / 1024
}

/// Cortes, bytes cambiados y campos de la cabecera con valores extremos: ni pánicos, ni cuelgues, ni memoria sin límite.
#[test]
fn entradas_danadas() {
    let vueltas = variable("LEV_DANOS", 60);
    let mut casos: Vec<(String, Vec<u8>)> = vec![];
    for (k, p) in guardados().iter().enumerate() {
        let b = std::fs::read(p).unwrap();
        let n = p.strip_prefix(datos()).unwrap().display().to_string();
        let mut x = 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(k as u64 + 1);
        let mut az = |m: usize| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x % m as u64) as usize };
        for _ in 0..vueltas {
            let i = az(b.len());
            casos.push((format!("{n} cortado en {i}"), b[..i].to_vec()));
            let mut c = b.clone();
            let mut q = vec![];
            for _ in 0..1 + az(4) { let i = 12 + az(b.len() - 12); c[i] = az(256) as u8; q.push((i, c[i])); }
            casos.push((format!("{n} con {q:?}"), c));
        }
        if k % 12 == 0 { for i in (12..128).step_by(4) { for v in [0u32, 1, 0xffff, 0x7fff_ffff, u32::MAX] {
            let mut c = b.clone();
            c[i..i + 4].copy_from_slice(&v.to_le_bytes());
            casos.push((format!("{n} con {v:#x} en {i}"), c));
        } } }
    }
    let mal: Vec<String> = casos.par_iter().filter_map(|(n, b)| {
        let t = Instant::now();
        let _ = reconocer(b);
        let r = decompilar(b);
        if t.elapsed() > Duration::from_secs(20) { return Some(format!("{n}: {:?}", t.elapsed())) }
        match r { Err(e) if e.contains("fallo interno") => Some(format!("{n}: {e}")), Ok(s) if s.archivos[0].texto.len() > 300 << 20 => Some(format!("{n}: {} bytes", s.archivos[0].texto.len())), _ => None }
    }).collect();
    println!("{} entradas dañadas, {} mal; memoria máxima {} MB", casos.len(), mal.len(), mb_max());
    assert!(mal.is_empty(), "{}", mal.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
    assert!(mb_max() < 4096, "{} MB", mb_max());
}

#[test]
fn siempre_igual() {
    for p in guardados().iter().step_by(9) {
        let b = std::fs::read(p).unwrap();
        assert_eq!(decompilar(&b), decompilar(&b), "{}", p.display());
    }
}

#[test]
fn versiones_no_admitidas() {
    let b = std::fs::read(&guardados()[0]).unwrap();
    for v in [0u32, 59, 75, 95, 97, 100, u32::MAX] {
        let mut c = b.clone();
        c[8..12].copy_from_slice(&v.to_le_bytes());
        assert_eq!(reconocer(&c), Some(HERMES));
        let e = decompilar(&c).unwrap_err();
        assert!(e.contains(&format!("versión {v}")) && e.contains("99") && e.contains("no se ha contrastado"), "{e}");
    }
    let mut c = b.clone();
    for x in &mut c[..8] { *x = !*x }
    assert_eq!(reconocer(&c), Some(HERMES));
    assert!(decompilar(&c).unwrap_err().contains("delta"));
}

#[test]
fn v8() {
    let b = std::fs::read(datos().join("v8/suma.jsc")).unwrap();
    assert_eq!(reconocer(&b), Some(V8));
    let e = decompilar(&b).unwrap_err();
    assert!(e.contains("14.6.202.34") && e.contains("97ffbd52") && e.contains("no se decompila"), "{e}");
    // Cortado sigue siendo de V8, y se dice.
    assert!(decompilar(&b[..200]).unwrap_err().contains("dañado"));
    // Versión que no existe: el hash no da con ninguna, pero el tamaño encaja.
    let mut c = b.clone();
    c[4..8].copy_from_slice(&[1, 2, 3, 4]);
    assert_eq!(reconocer(&c), Some(V8));
    assert!(decompilar(&c).unwrap_err().contains("04030201"));
    for n in 0..b.len() { let _ = (reconocer(&b[..n]), decompilar(&b[..n])); }
    // Instantánea: número de contextos, reproducible, dos sumas y la versión en 64 bytes.
    let mut s = [3u32, 1, 7, 7].map(u32::to_le_bytes).concat();
    s.extend(b"15.0.245.31-electron.0");
    s.resize(400, 0);
    assert_eq!(reconocer(&s), Some(V8));
    assert!(decompilar(&s).unwrap_err().contains("15.0.245.31-electron.0"));
    // Lo que solo se parece.
    for x in [&b"\x01\x02\xde\xc0"[..], &[0xa9, 6, 0xde, 0xc0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4], b"function f() {}", b"", &[0; 200]] { assert_eq!(reconocer(x), None) }
}
