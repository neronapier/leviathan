//! Ida y vuelta con programas propios, corpus de la biblioteca estándar y entradas dañadas.
//! CPython solo se usa aquí, para compilar, ejecutar lo propio y comparar.

use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::process::Command;

const GUIONES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/guiones");
const PROGRAMAS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programas");

/// Intérpretes disponibles con su versión menor.
fn interpretes() -> Vec<(u32, PathBuf)> {
    let casa = std::env::var("HOME").unwrap_or_default();
    let mut v: Vec<(u32, PathBuf)> = vec![];
    for r in ["python3".to_string(), format!("{casa}/.local/bin/python3.10"), "python3.12".into(), format!("{casa}/.local/share/uv/python/cpython-3.12-linux-x86_64-gnu/bin/python3.12")] {
        let Ok(s) = Command::new(&r).args(["-I", "-c", "import sys; print(sys.version_info[1])"]).output() else { continue };
        if let Ok(n) = String::from_utf8_lossy(&s.stdout).trim().parse() {
            if !v.iter().any(|x| x.0 == n) {
                v.push((n, r.into()));
            }
        }
    }
    assert!(!v.is_empty(), "hace falta algún CPython para estas pruebas");
    v
}

fn carpeta(nombre: &str) -> PathBuf {
    let p = Path::new(env!("CARGO_TARGET_TMPDIR")).join(nombre);
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

fn corre(py: &Path, args: &[&str]) -> String {
    let s = Command::new(py).arg("-I").args(args).env("PYTHONHASHSEED", "0").output().unwrap();
    assert!(s.status.success(), "falló {args:?}:\n{}", String::from_utf8_lossy(&s.stderr));
    String::from_utf8(s.stdout).unwrap()
}

fn compila(py: &Path, fuente: &Path, destino: &Path) -> Vec<(PathBuf, String)> {
    corre(py, &[&format!("{GUIONES}/compilar.py"), fuente.to_str().unwrap(), destino.to_str().unwrap()]);
    let l = std::fs::read_to_string(destino.join("lista.txt")).unwrap();
    l.lines().filter_map(|l| l.split_once('\t')).map(|(a, b)| (a.into(), b.to_string())).collect()
}

fn minimo(nombre: &str) -> u32 {
    nombre.strip_prefix("desde_3_").and_then(|x| x.strip_suffix(".py")).map_or(8, |x| x.parse().unwrap())
}

#[test]
fn programas_propios_dan_la_misma_salida() {
    for (ver, py) in interpretes() {
        let (o, d) = (carpeta(&format!("propios{ver}")), carpeta(&format!("propios{ver}_pyc")));
        for f in std::fs::read_dir(PROGRAMAS).unwrap().flatten() {
            if minimo(&f.file_name().to_string_lossy()) <= ver {
                std::fs::copy(f.path(), o.join(f.file_name())).unwrap();
            }
        }
        let l = compila(&py, &o, &d);
        assert!(!l.is_empty());
        for (pyc, nombre) in l {
            let s = lev_python::decompilar(&std::fs::read(&pyc).unwrap()).unwrap();
            assert!(s.notas.is_empty(), "3.{ver} {nombre}: {:?}", s.notas);
            let rec = d.join(&nombre);
            std::fs::write(&rec, &s.archivos[0].texto).unwrap();
            let (a, b) = (corre(&py, &[o.join(&nombre).to_str().unwrap()]), corre(&py, &[rec.to_str().unwrap()]));
            assert!(!a.is_empty());
            assert_eq!(a, b, "3.{ver} {nombre}");
        }
    }
}

/// Compila (sin ejecutar) la biblioteca estándar, la recupera y compara el bytecode por función.
/// Lo que no coincide queda en `<tmp>/informe<ver>.txt`.
#[test]
fn biblioteca_estandar() {
    for (ver, py) in interpretes() {
        let lib = corre(&py, &["-c", "import sysconfig; print(sysconfig.get_path('stdlib'))"]);
        let (d, r) = (carpeta(&format!("std{ver}")), carpeta(&format!("rec{ver}")));
        let l = compila(&py, Path::new(lib.trim()), &d);
        let ini = std::time::Instant::now();
        let v: Vec<(usize, usize)> = l
            .par_iter()
            .map(|(pyc, nombre)| {
                let (s, n) = lev_python::decompilar_con_recuento(&std::fs::read(pyc).unwrap()).unwrap();
                std::fs::write(r.join(nombre), &s.archivos[0].texto).unwrap();
                assert_eq!(n.fallidos > 0, !s.notas.is_empty(), "{nombre}: un fallo debe quedar anotado");
                (n.recuperados, n.fallidos)
            })
            .collect();
        let t = ini.elapsed();
        let (ok, mal) = v.iter().fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        let informe = d.with_file_name(format!("informe{ver}.txt"));
        let s = corre(&py, &[&format!("{GUIONES}/comparar.py"), d.to_str().unwrap(), r.to_str().unwrap(), informe.to_str().unwrap()]);
        println!("3.{ver}: {} módulos, {ok} códigos recuperados, {mal} fallidos, {t:?}\n  {}\n  detalle: {}", l.len(), s.trim(), informe.display());
        let pct = |tras: &str| -> f64 { s.split(tras).nth(1).and_then(|x| x.split('=').nth(1)).and_then(|x| x.split('%').next()).unwrap().trim().parse().unwrap() };
        assert!(pct("códigos idénticos") >= 98.4, "{s}");
        assert!(pct("mismo flujo") >= 99.8, "{s}");
    }
}

struct Azar(u64);

impl Azar {
    fn n(&mut self, tope: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % tope.max(1) as u64) as usize
    }
}

#[test]
fn entradas_truncadas_y_mutadas() {
    let mut semillas = vec![];
    for (ver, py) in interpretes() {
        let (o, d) = (carpeta(&format!("dañados{ver}")), carpeta(&format!("dañados{ver}_pyc")));
        for f in std::fs::read_dir(PROGRAMAS).unwrap().flatten() {
            if minimo(&f.file_name().to_string_lossy()) <= ver {
                std::fs::copy(f.path(), o.join(f.file_name())).unwrap();
            }
        }
        semillas.extend(compila(&py, &o, &d).into_iter().map(|x| std::fs::read(x.0).unwrap()));
    }
    let casos: Vec<Vec<u8>> = semillas
        .iter()
        .enumerate()
        .flat_map(|(k, s)| {
            let mut z = Azar(0x9e37_79b9_7f4a_7c15 ^ (k as u64 + 1));
            let cortes = (0..120).map(|i| s[..s.len() * i / 120].to_vec()).collect::<Vec<_>>();
            let mutados = (0..500).map(|_| {
                let mut v = s.clone();
                for _ in 0..1 + z.n(12) {
                    let i = if z.n(20) == 0 { z.n(16) } else { 16 + z.n(v.len() - 16) };
                    match z.n(5) {
                        0 => v[i] = z.n(256) as u8,
                        1 => v[i] ^= 1 << z.n(8),
                        2 => v[i] = 0xff,
                        3 => {
                            let (a, n) = (z.n(v.len()), z.n(40));
                            let t = v[a..(a + n).min(v.len())].to_vec();
                            v.splice(i..i, t);
                        }
                        _ => {
                            let j = (i + z.n(30)).min(v.len());
                            v.drain(i..j);
                            if v.len() < 40 {
                                break;
                            }
                        }
                    }
                }
                v
            });
            cortes.into_iter().chain(mutados.collect::<Vec<_>>()).collect::<Vec<_>>()
        })
        .collect();
    let r: Vec<(bool, std::time::Duration)> = casos
        .par_iter()
        .map(|c| {
            let ini = std::time::Instant::now();
            let r = lev_python::decompilar(c);
            if let Err(e) = &r {
                assert!(!e.contains("error interno"), "panic con una entrada dañada");
            }
            (r.is_ok(), ini.elapsed())
        })
        .collect();
    let peor = r.iter().map(|x| x.1).max().unwrap();
    println!("{} entradas dañadas, {} aún legibles, la más lenta {peor:?}", r.len(), r.iter().filter(|x| x.0).count());
    assert!(peor.as_secs() < 20, "entrada que dispara el tiempo: {peor:?}");
}

#[test]
fn salida_determinista() {
    let (_, py) = interpretes().remove(0);
    let d = carpeta("determinista");
    for (pyc, _) in compila(&py, Path::new(PROGRAMAS), &d) {
        let b = std::fs::read(pyc).unwrap();
        let a = lev_python::decompilar(&b).unwrap();
        for _ in 0..5 {
            let c = lev_python::decompilar(&b).unwrap();
            assert_eq!((&a.archivos[0].texto, &a.notas), (&c.archivos[0].texto, &c.notas));
        }
    }
}
