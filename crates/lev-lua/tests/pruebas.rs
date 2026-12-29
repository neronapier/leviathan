//! Ida y vuelta, programas al azar, corpus real y entradas dañadas.
//!
//! 5.1 y 5.5 se compilan y ejecutan con `luac`/`lua` y LuaJIT con `luajit`; 5.2 a 5.4, con el crate luna-core
//! (ejemplo `luna`), que escribe el formato oficial con su propio generador de código.
//! Con archivos ajenos solo se compila; nunca se ejecutan.

#[path = "comun/genera.rs"]
mod genera;
use genera::{Azar, Dialecto, Gen};
use lev_lua::{comparar, decompilar, decompilar_con_recuento};
use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const VERSIONES: [&str; 6] = ["5.1", "5.2", "5.3", "5.4", "5.5", "jit"];

fn variable(n: &str, d: u64) -> u64 {
    std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

fn suya(v: &str) -> bool {
    matches!(v, "5.2" | "5.3" | "5.4")
}

fn luna() -> PathBuf {
    let p = Path::new(env!("CARGO_TARGET_TMPDIR")).with_file_name(if cfg!(debug_assertions) { "debug" } else { "release" }).join("examples/luna");
    assert!(p.exists(), "falta {}: cargo build --examples", p.display());
    p
}

fn hay(v: &str) -> bool {
    let p = match v {
        "jit" => "luajit".to_string(),
        v if suya(v) => return true,
        v => format!("luac{v}"),
    };
    let si = Command::new(&p).arg("-v").output().is_ok_and(|o| o.status.success());
    if !si {
        println!("{v}: {p} no está instalado, no se prueba");
    }
    si
}

fn compila(v: &str, de: &Path, a: &Path, sin_nombres: bool) -> Result<Vec<u8>, String> {
    let mut c;
    if v == "jit" {
        c = Command::new("luajit");
        c.args(["-b", if sin_nombres { "-s" } else { "-g" }, "-t", "raw"]).args([de, a]);
    } else if suya(v) {
        c = Command::new(luna());
        c.args([v, "vuelca"]).args([de, a]).args(sin_nombres.then_some("s"));
    } else {
        c = Command::new(format!("luac{v}"));
        c.args(sin_nombres.then_some("-s")).arg("-o").args([a, de]);
    }
    let o = c.stdin(Stdio::null()).output().map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err(String::from_utf8_lossy(&o.stderr).into_owned());
    }
    std::fs::read(a).map_err(|e| e.to_string())
}

/// Salida del programa, o nada si no acaba a tiempo.
fn corre(v: &str, f: &Path) -> Option<(Vec<u8>, String)> {
    let mut c = Command::new("timeout");
    c.arg("5");
    if suya(v) {
        c.arg(luna()).args([v, "corre"]);
    } else {
        c.arg(if v == "jit" { "luajit".into() } else { format!("lua{v}") });
    }
    let o = c.arg(f).stdin(Stdio::null()).output().unwrap();
    (o.status.code() != Some(124)).then(|| (o.stdout, String::from_utf8_lossy(&o.stderr).into_owned()))
}

fn carpeta(n: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(n);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Programas propios que admite cada versión.
fn propios(v: &str) -> Vec<PathBuf> {
    let mut r = vec!["agenda", "control", "cierres"];
    if v != "5.1" {
        r.push("saltos");
    }
    if matches!(v, "5.3" | "5.4" | "5.5") {
        r.push("enteros");
    }
    if matches!(v, "5.4" | "5.5") {
        r.push("cerrar");
    }
    r.into_iter().map(|n| Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programas").join(format!("{n}.lua"))).collect()
}

#[test]
fn programas_propios_dan_la_misma_salida() {
    let d = carpeta("propios");
    for v in VERSIONES.into_iter().filter(|v| hay(v)) {
        for p in propios(v) {
            for s in [false, true] {
                let n = format!("{}-{v}-{s}", p.file_stem().unwrap().to_str().unwrap());
                let b = compila(v, &p, &d.join(format!("{n}.o")), s).unwrap();
                let (r, k) = decompilar_con_recuento(&b).unwrap();
                assert_eq!(k.fallidas, 0, "{n}: {:?}", r.notas);
                let q = d.join(format!("{n}.lua"));
                std::fs::write(&q, &r.archivos[0].texto).unwrap();
                compila(v, &q, &d.join(format!("{n}.o2")), s).unwrap_or_else(|e| panic!("{n}: {e}"));
                let (a, b) = (corre(v, &p).unwrap(), corre(v, &q).unwrap());
                assert!(!a.0.is_empty() && a.1.is_empty(), "{n}: el original falla: {}", a.1);
                assert!(a.0 == b.0 && b.1.is_empty(), "{n}: salida distinta\n{}\n---\n{}\n{}", String::from_utf8_lossy(&a.0), String::from_utf8_lossy(&b.0), b.1);
            }
        }
    }
}

/// `LEV_LUA_AZAR`: programas por versión; `LEV_LUA_SEMILLA`: por dónde empezar.
#[test]
fn programas_al_azar_hacen_lo_mismo() {
    let d = carpeta("azar");
    let (n, de) = (variable("LEV_LUA_AZAR", 100), variable("LEV_LUA_SEMILLA", 1));
    let mut malos = vec![];
    for v in VERSIONES.into_iter().filter(|v| hay(v)) {
        let di = Dialecto { salta: v != "5.1", enteros: matches!(v, "5.3" | "5.4" | "5.5"), bits: matches!(v, "5.3" | "5.4" | "5.5" | "jit"), cierra: matches!(v, "5.4" | "5.5"), aparte: suya(v) };
        let r: Vec<(usize, usize, Option<String>)> = (de..de + n).into_par_iter().map(|i| {
            let f = d.join(format!("{v}-{i}.lua"));
            let t = Gen::programa(i.wrapping_mul(0x9e37_79b9_7f4a_7c15), di);
            std::fs::write(&f, t).unwrap();
            // En 5.2 luna-core siempre guarda los nombres.
            let b = compila(v, &f, &d.join(format!("{v}-{i}.o")), i % 2 == 0).unwrap_or_else(|e| panic!("generador, {v} {i}: {e}"));
            let (r, k) = decompilar_con_recuento(&b).unwrap();
            if k.fallidas > 0 {
                return (0, k.fallidas, None);
            }
            let g = d.join(format!("{v}-{i}.r.lua"));
            std::fs::write(&g, &r.archivos[0].texto).unwrap();
            match (corre(v, &f), corre(v, &g)) {
                (Some(a), _) if a.0.is_empty() => (0, 0, None),
                (Some(a), Some(b)) => (1, 0, (a.0 != b.0).then(|| format!("{v} semilla {i}: {}", b.1))),
                _ => (0, 0, None),
            }
        }).collect();
        let (iguales, desensambladas) = (r.iter().map(|x| x.0).sum::<usize>(), r.iter().map(|x| x.1).sum::<usize>());
        println!("{v}: {n} programas, {iguales} comparados, {desensambladas} funciones desensambladas");
        assert!(iguales as u64 >= n * 3 / 4, "{v}: casi nada que comparar");
        // Con el tamaño por defecto no se admite ninguna, salvo los `<close>` de 5.4.
        assert!(desensambladas as u64 * 1000 <= n * if v == "5.4" { 30 } else { 1 }, "{v}: funciones sin reconstruir");
        malos.extend(r.into_iter().filter_map(|x| x.2));
    }
    assert!(malos.is_empty(), "{malos:#?}");
}

fn busca(d: &Path, r: &mut Vec<PathBuf>, hondo: usize) {
    let Ok(l) = std::fs::read_dir(d) else { return };
    let mut l: Vec<_> = l.flatten().collect();
    l.sort_by_key(|e| e.file_name());
    for e in l {
        let Ok(t) = e.file_type() else { continue };
        if t.is_dir() && hondo > 0 {
            busca(&e.path(), r, hondo - 1);
        } else if t.is_file() && e.path().extension().is_some_and(|x| x == "lua" || x == "luac") {
            r.push(e.path());
        }
    }
}

/// `LEV_LUA_CORPUS`: carpetas separadas por `:`. Los archivos se compilan, no se ejecutan.
#[test]
fn corpus_real() {
    let d = carpeta("corpus");
    let c = std::env::var("LEV_LUA_CORPUS").unwrap_or_else(|_| "/usr/share:/usr/lib/vlc/lua".into());
    let mut l = vec![];
    c.split(':').for_each(|c| busca(Path::new(c), &mut l, 12));
    l.truncate(variable("LEV_LUA_MAXIMO", 1500) as usize);
    if l.is_empty() {
        println!("sin archivos de Lua en {c}");
        return;
    }
    for v in VERSIONES.into_iter().filter(|v| hay(v)) {
        for s in [false, true] {
            if s && v == "5.2" {
                continue;
            }
            let r: Vec<([usize; 5], Duration, Option<String>)> = l.par_iter().enumerate().filter_map(|(i, f)| {
                let b = if f.extension().is_some_and(|x| x == "luac") {
                    std::fs::read(f).ok().filter(|b| v == "5.1" && b.starts_with(b"\x1bLuaQ"))?
                } else {
                    compila(v, f, &d.join(format!("{i}.o")), s).ok()?
                };
                let t = Instant::now();
                let x = decompilar_con_recuento(&b);
                let t = t.elapsed();
                let (x, k) = match x {
                    Ok(x) => x,
                    Err(e) => return Some(([0; 5], t, Some(format!("{}: {e}", f.display())))),
                };
                let q = d.join(format!("{i}.lua"));
                std::fs::write(&q, &x.archivos[0].texto).unwrap();
                match compila(v, &q, &d.join(format!("{i}.o2")), s).and_then(|q| comparar(&b, &q)) {
                    Ok(p) => Some(([k.recuperadas, k.fallidas, p.funciones, p.iguales, p.mismo_flujo], t, None)),
                    Err(e) => Some(([k.recuperadas, k.fallidas, 0, 0, 0], t, Some(format!("{}: {e}", f.display())))),
                }
            }).collect();
            let k = r.iter().fold([0; 5], |a, x| std::array::from_fn(|i| a[i] + x.0[i]));
            let t: Duration = r.iter().map(|x| x.1).sum();
            let p = |x: usize| 100.0 * x as f64 / k[2].max(1) as f64;
            println!(
                "{v}{}: {} archivos, {} funciones recuperadas, {} fallidas; mismo bytecode {} de {} ({:.2} %), mismo flujo {:.2} %; {t:.1?} de proceso",
                if s { " sin nombres" } else { "" }, r.len(), k[0], k[1], k[3], k[2], p(k[3]), p(k[4])
            );
            let malos: Vec<&String> = r.iter().filter_map(|x| x.2.as_ref()).collect();
            assert!(malos.is_empty(), "{v}: no se leen o no compilan: {malos:#?}");
            assert!(k[1] * 100 <= k[0], "{v}: demasiadas funciones fallidas");
        }
    }
}

fn muestras() -> Vec<Vec<u8>> {
    let d = carpeta(&format!("muestras-{:?}", std::thread::current().id()));
    let mut r = vec![];
    for v in VERSIONES.into_iter().filter(|v| hay(v)) {
        for (i, p) in propios(v).iter().enumerate() {
            r.push(compila(v, p, &d.join(format!("{v}-{i}.o")), i % 2 == 1).unwrap());
        }
        let f = d.join("azar.lua");
        std::fs::write(&f, Gen::programa(77, Dialecto { salta: v != "5.1", enteros: false, bits: false, cierra: matches!(v, "5.4" | "5.5"), aparte: suya(v) })).unwrap();
        r.push(compila(v, &f, &d.join("azar.o"), false).unwrap());
    }
    r
}

/// `LEV_LUA_DANOS`: mutaciones por muestra.
#[test]
fn entradas_danadas_sin_panico() {
    let m = muestras();
    let n = variable("LEV_LUA_DANOS", 400);
    let casos: Vec<(usize, u64)> = (0..m.len()).flat_map(|i| (0..n + 60).map(move |j| (i, j))).collect();
    let peor = casos.par_iter().map(|&(i, j)| {
        let mut b = m[i].clone();
        let mut r = Azar((i as u64 + 1).wrapping_mul(0x9e37_79b9) ^ (j + 1).wrapping_mul(0x517c_c1b7_2722_0a95));
        if j < 60 {
            b.truncate(b.len() * j as usize / 60);
        } else {
            for _ in 0..1 + r.n(6) {
                let p = r.n(b.len());
                match r.n(5) {
                    0 => b[p] = r.n(256) as u8,
                    1 => b[p] ^= 1 << r.n(8),
                    2 => b[p] = [0, 0x7f, 0x80, 0xff][r.n(4)],
                    3 => drop(b.remove(p)),
                    _ => {
                        let q = r.n(b.len());
                        let l = r.n(24).min(b.len() - p.max(q));
                        b.copy_within(p..p + l, q);
                    }
                }
            }
        }
        let t = Instant::now();
        let ok = std::panic::catch_unwind(|| drop(decompilar(&b))).is_ok();
        if !ok || t.elapsed() > Duration::from_secs(5) {
            let f = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("mal-{i}-{j}.luac"));
            std::fs::write(&f, &b).unwrap();
            println!("{} en {:?}: {}", if ok { "lento" } else { "pánico" }, t.elapsed(), f.display());
        }
        (!ok as usize, t.elapsed())
    }).reduce(Default::default, |a, b| (a.0 + b.0, a.1.max(b.1)));
    println!("{} entradas dañadas, {} con pánico, la más lenta {:?}", casos.len(), peor.0, peor.1);
    assert_eq!(peor.0, 0);
    assert!(peor.1 < Duration::from_secs(10));
    assert!(decompilar(b"").is_err() && decompilar(b"\x1bLua").is_err() && decompilar(b"\x1bLJ\x02").is_err());
}

#[test]
fn salida_determinista() {
    for b in muestras() {
        let a = decompilar(&b).unwrap();
        for _ in 0..3 {
            let c = decompilar(&b).unwrap();
            assert!(a.archivos[0].texto == c.archivos[0].texto && a.notas == c.notas);
        }
    }
}
