//! Ida y vuelta con la caché de código de V8: muestras guardadas, programas propios y al azar, y entradas dañadas.
//!
//! El original y el resultado se ejecutan en Node y se compara lo que escriben. Los programas son propios o del
//! generador. Las muestras de `datos/v8/<versión>` se hicieron con los Node oficiales; con `LEV_NODES` (carpeta con
//! `<versión>/bin/node`) se compila todo de nuevo con ellos y se ejecuta en cada uno.

#[path = "comun/azar.rs"]
mod azar;
use lev_jsbc::{decompilar, reconocer, V8};
use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Carpetas de muestras: las de Electron, que comprime los punteros, empiezan por `e`.
const VERSIONES: [&str; 9] = ["10.2", "11.3", "12.4", "13.6", "14.6", "e12.4", "e13.6", "e14.6", "e15.6"];
/// Los motores de `LEV_NODES` cuya versión tiene tabla (y las muestras guardadas): ahí un rechazo es un fallo.
const ADMITIDOS: [&str; 18] = ["18.20.8", "20.20.2", "22.24.0", "24.24.0", "26.14.0", "e30.5.1", "e36.9.5", "e41.10.7", "e45.8.2", "10.2", "11.3", "12.4", "13.6", "14.6", "e12.4", "e13.6", "e14.6", "e15.6"];

fn datos() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/datos") }
fn carpeta(n: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(n);
    std::fs::create_dir_all(&d).unwrap();
    d
}
fn variable(n: &str, d: u64) -> u64 { std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d) }

/// Lo que escribe un guion, o nada si no acaba en diez segundos: agotar el tiempo no cuenta como coincidir.
fn corre(node: &Path, js: &Path) -> Option<String> {
    let o = Command::new("timeout").args(["-k", "2", "10"]).arg(node).arg(datos().join("correr.js")).arg(js).stdin(Stdio::null()).output().unwrap();
    assert!(!matches!(o.status.code(), Some(125..=127)), "hace falta Node para estas pruebas");
    (o.status.code() == Some(0)).then(|| String::from_utf8_lossy(&o.stdout).into_owned())
}

/// Los Node oficiales de `LEV_NODES`, con su versión.
fn nodes() -> Vec<(String, PathBuf)> {
    let Some(d) = std::env::var_os("LEV_NODES") else { println!("OMITIDA: falta LEV_NODES, la carpeta con los Node oficiales"); return vec![] };
    let mut v: Vec<(String, PathBuf)> = std::fs::read_dir(d).unwrap().filter_map(|e| {
        let e = e.ok()?;
        let p = e.path().join("bin/node");
        p.is_file().then(|| (e.file_name().to_string_lossy().into_owned(), p))
    }).collect();
    v.sort();
    assert!(!v.is_empty(), "LEV_NODES no contiene ningún Node");
    v
}

fn compila(node: &Path, js: &Path, sal: &Path) -> Vec<u8> {
    let o = Command::new("timeout").arg("20").arg(node).arg(datos().join("v8/hacer.js")).args([js, sal]).stdin(Stdio::null()).output().unwrap();
    assert!(o.status.success(), "{} no compila: {}", js.display(), String::from_utf8_lossy(&o.stderr));
    std::fs::read(sal).unwrap()
}

#[derive(Debug, PartialEq)]
enum Res { Igual, Incompleta(String), Tiempo, NoAdmitida, Mal(String) }

/// Una función que no se recupera se declara: no cuenta como igual, aunque la salida coincida.
fn comprueba(b: &[u8], node: &Path, orig: &Path, sal: &Path) -> Res {
    let s = match decompilar(b) { Ok(s) => s, Err(e) if e.contains("no se ha contrastado") => return Res::NoAdmitida, Err(e) => return Res::Mal(e) };
    let t = &s.archivos[0].texto;
    std::fs::write(sal, t).unwrap();
    if let Some(n) = s.notas.iter().find(|n| n.contains("no recuperadas")) { return Res::Incompleta(n.clone()) }
    let (Some(a), Some(x)) = (corre(node, orig), corre(node, sal)) else { return Res::Tiempo };
    if x == a { return Res::Igual }
    let corta = |s: &str| s.chars().take(400).collect::<String>();
    Res::Mal(format!("escribe otra cosa:\n--- original\n{}\n--- resultado\n{}", corta(&a), corta(&x)))
}

fn cuenta(res: &[(String, String, Res)], incompletas: usize, tiempos: usize) {
    let mut c: std::collections::BTreeMap<&str, [usize; 5]> = Default::default();
    for (v, _, r) in res { c.entry(v).or_default()[match r { Res::Igual => 0, Res::Incompleta(_) => 1, Res::Tiempo => 2, Res::Mal(_) => 3, Res::NoAdmitida => 4 }] += 1 }
    for (v, [i, n, t, m, no]) in &c {
        if *no > 0 {
            // Se cuenta aparte, pero solo si de verdad no se admite: ni a medias, ni una de las que tienen tabla.
            println!("{v}: versión no admitida, {no} programas sin comparar");
            assert!(i + n + t + m == 0 && !ADMITIDOS.contains(v), "{v}: se admite y {no} programas se han rechazado");
            continue;
        }
        println!("{v}: {i} iguales, {n} con funciones no recuperadas, {t} agotan el tiempo, {m} mal");
        assert!(*i > 0, "{v}: nada que comparar");
    }
    let mal: Vec<String> = res.iter().filter_map(|(v, n, r)| if let Res::Mal(e) = r { Some(format!("{v} {n}: {e}")) } else { None }).collect();
    assert!(mal.is_empty(), "{} mal\n{}", mal.len(), mal.iter().take(10).cloned().collect::<Vec<_>>().join("\n"));
    let quejas: Vec<&(String, String, Res)> = res.iter().filter(|r| !matches!(r.2, Res::Igual | Res::NoAdmitida)).collect();
    let n = quejas.iter().filter(|r| matches!(r.2, Res::Tiempo)).count();
    assert!(quejas.len() - n <= incompletas && n <= tiempos, "{:?}", &quejas[..quejas.len().min(10)]);
}

fn fuentes() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = ["js", "v8/js"].iter().flat_map(|d| std::fs::read_dir(datos().join(d)).unwrap()).map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "js")).collect();
    v.sort();
    v
}
/// Muestras guardadas: versión, nombre del programa y archivo.
fn guardados() -> Vec<(&'static str, String, PathBuf)> {
    let mut v = vec![];
    for d in VERSIONES { for e in std::fs::read_dir(datos().join("v8").join(d)).unwrap() {
        let p = e.unwrap().path();
        v.push((d, p.file_stem().unwrap().to_string_lossy().into_owned(), p));
    } }
    v.sort();
    v
}

#[test]
fn muestras_guardadas() {
    let d = carpeta("v8_guardado");
    let js = fuentes();
    let v: Vec<_> = guardados().into_iter().filter(|g| g.1 != "perezoso" && g.1 != "modulo").collect();
    let res: Vec<(String, String, Res)> = v.par_iter().map(|(ver, n, p)| {
        let b = std::fs::read(p).unwrap();
        assert_eq!(reconocer(&b), Some(V8), "{}", p.display());
        let o = js.iter().find(|j| j.file_stem().unwrap().to_string_lossy() == *n).unwrap();
        (ver.to_string(), n.clone(), comprueba(&b, Path::new("node"), o, &d.join(format!("{ver}.{n}.js"))))
    }).collect();
    cuenta(&res, 0, 0);
    for x in VERSIONES { assert!(res.iter().any(|r| r.0 == x), "sin muestras de {x}") }
}

/// Todos los programas propios con cada Node.
#[test]
fn programas_propios() {
    let d = carpeta("v8_propios");
    let ns = nodes();
    let js = fuentes();
    let tareas: Vec<_> = ns.iter().flat_map(|n| js.iter().map(move |j| (n, j))).collect();
    let res: Vec<(String, String, Res)> = tareas.par_iter().map(|((v, node), j)| {
        let n = j.file_stem().unwrap().to_str().unwrap();
        let b = compila(node, j, &d.join(format!("{v}.{n}.jsc")));
        (v.clone(), n.into(), comprueba(&b, node, j, &d.join(format!("{v}.{n}.js"))))
    }).collect();
    cuenta(&res, 0, 0);
}

/// `LEV_SEMILLAS` programas de cada clase (40 si no se dice), desde la semilla `LEV_DESDE`.
#[test]
fn programas_al_azar() {
    let d = carpeta("v8_azar");
    let (n, desde) = (variable("LEV_SEMILLAS", 40), variable("LEV_DESDE", 1));
    let ns = nodes();
    let mut tareas = vec![];
    for x in &ns { for (clases, asinc) in [(false, false), (false, true), (true, true)] { for s in desde..desde + n { tareas.push((x, clases, asinc, s)) } } }
    let res: Vec<(String, String, Res)> = tareas.par_iter().map(|&((v, node), clases, asinc, s)| {
        let n = format!("{s}-{}{}", clases as u8, asinc as u8);
        let b = d.join(format!("{}-{n}", v.replace('.', "_")));
        let orig = b.with_extension("orig.js");
        std::fs::write(&orig, azar::programa(s, clases, asinc)).unwrap();
        let c = compila(node, &orig, &b.with_extension("jsc"));
        (v.clone(), n, comprueba(&c, node, &orig, &b.with_extension("dec.js")))
    }).collect();
    // Medido: menos del 1 % con alguna función sin recuperar.
    if !ns.is_empty() { cuenta(&res, res.len() / 100 + 1, res.len() / 100) }
}

/// Sin `--no-lazy` solo está lo que V8 llegó a compilar: se dice qué funciones faltan y dónde estaban.
#[test]
fn funciones_perezosas() {
    for v in VERSIONES {
        let b = std::fs::read(datos().join("v8").join(v).join("perezoso.jsc")).unwrap();
        let s = decompilar(&b).unwrap();
        let nota = s.notas.iter().find(|n| n.contains("no están en el archivo")).unwrap_or_else(|| panic!("{v}: {:?}", s.notas));
        for n in ["fo [", "fa [", "sg [", "fi ["] { assert!(nota.contains(n), "{v}: {nota}") }
        assert!(!s.notas.iter().any(|n| n.contains("no recuperadas")), "{v}: {:?}", s.notas);
        let t = &s.archivos[0].texto;
        assert!(t.contains("V8 aún no la había compilado") && t.contains("new B(4, 5)"), "{v}:\n{t}");
    }
}

/// Lo que hace bytenode: el guion entrega la función con la que Node envuelve cada módulo, y ha de seguir entregándola.
#[test]
fn modulo_envuelto() {
    let d = carpeta("v8_modulo");
    let usa = |js: &Path| {
        let o = Command::new("timeout").args(["10", "node"]).arg(datos().join("v8/usa.js")).arg(js).stdin(Stdio::null()).output().unwrap();
        assert!(o.status.success(), "{}: {}", js.display(), String::from_utf8_lossy(&o.stderr));
        String::from_utf8(o.stdout).unwrap()
    };
    let bien = usa(&datos().join("v8/modulo.js"));
    assert!(bien.contains("Pérez Juan: 8.50"), "{bien}");
    for v in VERSIONES {
        let s = decompilar(&std::fs::read(datos().join("v8").join(v).join("modulo.jsc")).unwrap()).unwrap();
        let t = &s.archivos[0].texto;
        assert!(t.contains("(function(exports, require, module, __filename, __dirname) {") && t.contains("require(\"path\")"), "{v}:\n{t}");
        let p = d.join(format!("{v}.js"));
        std::fs::write(&p, t).unwrap();
        assert_eq!(usa(&p), bien, "{v}");
    }
}

/// Cada compilación de V8 coloca sus cadenas corrientes en otro sitio. Si no se conoce, se da el sitio y no un nombre
/// inventado; lo demás sale igual.
#[test]
fn compilacion_desconocida() {
    let mut n = 0;
    for (v, p, r) in guardados() {
        if v < "12.4" || p == "perezoso" { continue }
        let b = std::fs::read(r).unwrap();
        let bien = decompilar(&b).unwrap();
        let mut c = b.clone();
        c[if v == "e15.6" { 44 } else { 16 }] ^= 0xff;
        let s = decompilar(&c).unwrap();
        assert!(!s.notas.iter().any(|n| n.contains("no recuperadas")), "{v} {p}: {:?}", s.notas);
        assert!(!bien.archivos[0].texto.contains("$lectura_"), "{v} {p}");
        let t = &s.archivos[0].texto;
        if !t.contains("$lectura_") { continue }
        n += 1;
        assert!(s.notas.iter().any(|n| n.contains("$lectura_<")), "{v} {p}: {:?}", s.notas);
        let signos = |t: &str| t.chars().filter(|c| "{};".contains(*c)).collect::<String>();
        assert_eq!(signos(&bien.archivos[0].texto), signos(t), "{v} {p}");
    }
    assert!(n >= 10, "solo {n} muestras usan cadenas del motor");
    // La del Node instalado, que no es el oficial, se conoce.
    let s = decompilar(&std::fs::read(datos().join("v8/suma.jsc")).unwrap()).unwrap();
    assert!(s.archivos[0].texto.contains("console.log(suma(2, 3), \"hola\")"), "{}", s.archivos[0].texto);
}

fn mb_max() -> u64 {
    std::fs::read_to_string("/proc/self/status").ok().and_then(|s| s.lines().find_map(|l| l.strip_prefix("VmHWM:")?.split_whitespace().next()?.parse::<u64>().ok())).unwrap_or(0) / 1024
}

/// Cortes, bytes cambiados y palabras con valores extremos: ni pánicos, ni cuelgues, ni memoria sin límite.
#[test]
fn entradas_danadas() {
    let vueltas = variable("LEV_DANOS", 60);
    let mut casos: Vec<(String, Vec<u8>)> = vec![];
    for (k, (v, n, p)) in guardados().iter().enumerate() {
        let b = std::fs::read(p).unwrap();
        let mut x = 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(k as u64 + 1);
        let mut az = |m: usize| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x % m as u64) as usize };
        // La longitud declarada se corrige, para que el corte llegue al lector de objetos y no se quede en la cabecera.
        let (campo, ini) = match *v { "10.2" => (16, 24), "e15.6" => (48, 56), _ => (20, 32) };
        for _ in 0..vueltas {
            let i = az(b.len());
            casos.push((format!("{v}/{n} cortado en {i}"), b[..i].to_vec()));
            if i > ini + 8 {
                let mut c = b[..i].to_vec();
                c[campo..campo + 4].copy_from_slice(&((i - ini) as u32).to_le_bytes());
                casos.push((format!("{v}/{n} cortado en {i} con la longitud ajustada"), c));
            }
            let mut c = b.clone();
            let mut q = vec![];
            for _ in 0..1 + az(4) { let i = ini + az(b.len() - ini); c[i] = az(256) as u8; q.push((i, c[i])); }
            casos.push((format!("{v}/{n} con {q:?}"), c));
            let mut c = b.clone();
            let (i, w) = (ini + az(b.len() - ini - 4), [0u32, 1, 0xffff, 0x7fff_ffff, u32::MAX][az(5)]);
            c[i..i + 4].copy_from_slice(&w.to_le_bytes());
            casos.push((format!("{v}/{n} con {w:#x} en {i}"), c));
        }
    }
    let mal: Vec<String> = casos.par_iter().filter_map(|(n, b)| {
        let t = Instant::now();
        let _ = reconocer(b);
        let r = decompilar(b);
        if t.elapsed() > Duration::from_secs(20) { return Some(format!("{n}: {:?}", t.elapsed())) }
        match r { Err(e) if e.contains("fallo interno") => Some(format!("{n}: {e}")), Ok(s) if s.archivos[0].texto.len() > 300 << 20 => Some(format!("{n}: {} bytes", s.archivos[0].texto.len())), _ => None }
    }).collect();
    println!("{} entradas dañadas, {} mal; memoria máxima {} MB", casos.len(), mal.len(), mb_max());
    assert!(mal.is_empty(), "{} mal\n{}", mal.len(), mal.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
    assert!(mb_max() < 4096, "{} MB", mb_max());
}

#[test]
fn siempre_igual() {
    for (_, _, p) in guardados().iter().step_by(4) {
        let b = std::fs::read(p).unwrap();
        assert_eq!(decompilar(&b), decompilar(&b), "{}", p.display());
    }
}

/// Sin tabla para esa versión se explica qué es, y no se inventa código.
#[test]
fn versiones_no_admitidas() {
    let b = std::fs::read(datos().join("v8/suma.jsc")).unwrap();
    // Cortado sigue siendo de V8, y se dice.
    assert!(decompilar(&b[..200]).unwrap_err().contains("dañado"));
    // Versión que no existe: el hash no da con ninguna, pero el tamaño encaja.
    let mut c = b.clone();
    c[4..8].copy_from_slice(&[1, 2, 3, 4]);
    assert_eq!(reconocer(&c), Some(V8));
    let e = decompilar(&c).unwrap_err();
    assert!(e.contains("04030201") && e.contains("no se decompila"), "{e}");
    // 9.4.146.26, la de Node 16.
    c[4..8].copy_from_slice(&hash_antiguo([9, 4, 146, 26]).to_le_bytes());
    let e = decompilar(&c).unwrap_err();
    assert!(e.contains("9.4.146.26") && e.contains("no se decompila"), "{e}");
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

/// Si los objetos no miden lo que en ninguna compilación conocida, se dice, y no se intenta leer con las posiciones de siempre.
#[test]
fn otra_disposicion() {
    for (v, ini, palabras) in [("10.2", 24, 9u8), ("14.6", 32, 10), ("e14.6", 32, 13), ("e15.6", 56, 10)] {
        let mut b = std::fs::read(datos().join("v8").join(v).join("clases.jsc")).unwrap();
        assert!(b[ini] <= 3 && b[ini + 1] & 3 == 0);
        b[ini + 1] = palabras << 2;
        assert_eq!(reconocer(&b), Some(V8));
        let e = decompilar(&b).unwrap_err();
        assert!(e.contains("otra disposición de la memoria") && e.contains(&format!("{palabras} palabras")) && e.contains("no se decompila"), "{v}: {e}");
        assert_eq!(lev_jsbc::describir(&b).unwrap().1, Some(e));
    }
}

/// La caché de módulos de Node lleva otra cabecera delante; las versiones más nuevas, un resumen del fuente en la suya.
#[test]
fn otras_cabeceras() {
    let b = std::fs::read(datos().join("v8/13.6/clases.jsc")).unwrap();
    let envuelta = |b: &[u8]| [[0x8adf_dbb2u32, 1234, b.len() as u32, 5, 6].map(u32::to_le_bytes).concat(), b.to_vec()].concat();
    assert_eq!(reconocer(&envuelta(&b)), Some(V8));
    assert_eq!(decompilar(&envuelta(&b)), decompilar(&b));
    // La 15.6 de Electron lleva en el hash una huella de sus parches: se reconocen las publicadas, y las demás no se adivinan.
    let e45 = std::fs::read(datos().join("v8/e15.6/clases.jsc")).unwrap();
    let s = decompilar(&e45).unwrap();
    assert!(s.notas[0].contains("15.6.75.113") && s.notas[0].contains("Electron") && s.notas[0].contains("45.8.2"), "{:?}", s.notas);
    assert_eq!(decompilar(&envuelta(&e45)).unwrap().archivos[0].texto, s.archivos[0].texto);
    let datos = [&[1u8, 0x30][..], &[0; 62]].concat();
    let c = [&0xc0de_06d6u32.to_le_bytes()[..], &0xa8f9_71f5u32.to_le_bytes(), &[7; 32], &[1; 8], &(datos.len() as u32).to_le_bytes(), &[0; 4], &datos].concat();
    for c in [envuelta(&c), c] {
        assert_eq!(reconocer(&c), Some(V8));
        let e = decompilar(&c).unwrap_err();
        assert!(e.contains("a8f971f5") && e.contains("no se ha podido deducir") && e.contains("huella") && e.contains("no se decompila") && !e.contains("dañado") && !e.contains("caracteres"), "{e}");
    }
    for n in 0..60 { let _ = decompilar(&envuelta(&b)[..n]); }
}

/// El hash que V8 calculaba de su versión hasta la 11, escrito aparte del que se prueba.
fn hash_antiguo(v: [u32; 4]) -> u32 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    v.iter().rev().fold(0u64, |s, &x| {
        let mut h = (!x).wrapping_add(x << 15);
        h ^= h >> 12;
        h = h.wrapping_add(h << 2);
        h ^= h >> 4;
        h = h.wrapping_mul(2057);
        let k = ((h ^ h >> 16) as u64).wrapping_mul(M);
        (s ^ (k ^ k >> 47).wrapping_mul(M)).wrapping_mul(M)
    }) as u32
}
