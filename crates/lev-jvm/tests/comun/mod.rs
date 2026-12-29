//! Herramientas de las pruebas. javac, java y D8 solo se usan aquí, nunca en el programa.
#![allow(dead_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

pub const PROGRAMAS: [&str; 6] = ["Flujo", "Numeros", "Modernas", "Clases", "Antiguo", "Monitores"];

pub fn herramientas() -> PathBuf {
    std::env::var_os("LEV_HERRAMIENTAS").map(PathBuf::from).unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../herramientas"))
}

/// Sin JDK no hay prueba posible: se dice en voz alta y se omite.
pub fn hay(p: &Path) -> bool {
    let si = p.exists();
    if !si {
        eprintln!("PRUEBA OMITIDA: falta {}", p.display());
    }
    si
}

pub fn jdk(x: &str) -> PathBuf {
    herramientas().join("jdk/bin").join(x)
}

pub fn d8() -> PathBuf {
    herramientas().join("jadx/lib/jadx-1.5.7-all.jar")
}

pub fn carpeta(n: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(n);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Ejecuta y devuelve si acabó bien y la salida completa.
pub fn ejecutar(c: &mut Command) -> (bool, String) {
    let o = c.output().unwrap();
    (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr))
}

pub fn archivos(d: &Path, ext: &str) -> Vec<PathBuf> {
    let mut v = vec![];
    let mut pend = vec![d.to_path_buf()];
    while let Some(d) = pend.pop() {
        for e in std::fs::read_dir(d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                pend.push(p);
            } else if p.extension().is_some_and(|x| x == ext) {
                v.push(p);
            }
        }
    }
    v.sort();
    v
}

pub fn javac(ops: &[&str], sal: &Path, fuentes: &[PathBuf]) -> Result<(), String> {
    std::fs::create_dir_all(sal).unwrap();
    let (ok, t) = ejecutar(Command::new(jdk("javac")).args(["-nowarn", "-encoding", "UTF-8"]).args(ops).arg("-d").arg(sal).args(fuentes));
    if ok { Ok(()) } else { Err(t) }
}

pub fn programa(n: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programas").join(format!("{n}.java"))
}

pub fn java(cp: &Path, n: &str) -> (bool, String) {
    ejecutar(Command::new(jdk("java")).args(["-ea", "-Dstdout.encoding=UTF-8", "-cp"]).arg(cp).arg(n))
}

pub fn zip(entradas: &[(String, Vec<u8>)]) -> Vec<u8> {
    use std::io::Write;
    let mut z = zip::ZipWriter::new(std::io::Cursor::new(vec![]));
    for (n, b) in entradas {
        z.start_file(n.as_str(), zip::write::SimpleFileOptions::default()).unwrap();
        z.write_all(b).unwrap();
    }
    z.finish().unwrap().into_inner()
}

pub fn jar_de(d: &Path) -> Vec<u8> {
    let v: Vec<(String, Vec<u8>)> = archivos(d, "class").iter().map(|p| (p.strip_prefix(d).unwrap().to_string_lossy().replace('\\', "/"), std::fs::read(p).unwrap())).collect();
    zip(&v)
}

/// DEX de una carpeta de clases.
pub fn dex_de(clases: &Path, sal: &Path, api: &str, modo: &str) -> Result<Vec<u8>, String> {
    std::fs::create_dir_all(sal).unwrap();
    let (ok, t) = ejecutar(Command::new(jdk("java")).arg("-cp").arg(d8()).args(["com.android.tools.r8.D8", modo, "--min-api", api, "--lib"]).arg(herramientas().join("jdk")).arg("--output").arg(sal).args(archivos(clases, "class")));
    if !ok {
        return Err(t);
    }
    std::fs::read(sal.join("classes.dex")).map_err(|e| e.to_string())
}

/// Decompila, recompila, ejecuta y compara con la salida del original.
pub fn vuelta(n: &str, caso: &str, d: &Path, originales: &Path, bytes: &[u8]) -> Result<usize, String> {
    let (s, c) = lev_jvm::decompilar_con_cifras(bytes).map_err(|e| format!("{caso}: {e}"))?;
    if c.fallidos > 0 || s.notas.iter().any(|n| n.contains("no recuperado") || n.contains("error interno")) {
        return Err(format!("{caso}: {} métodos sin recuperar\n{}", c.fallidos, s.notas.join("\n")));
    }
    let f = d.join("fuentes");
    for a in &s.archivos {
        let p = f.join(&a.ruta);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, &a.texto).unwrap();
    }
    javac(&[], &d.join("nuevas"), &archivos(&f, "java")).map_err(|e| format!("{caso}: no recompila\n{e}"))?;
    let (ok, a) = java(originales, n);
    if !ok || a.lines().count() < 8 {
        return Err(format!("{caso}: el original no se ejecuta bien\n{a}"));
    }
    let (_, b) = java(&d.join("nuevas"), n);
    if a != b {
        return Err(format!("{caso}: salida distinta\n--- original\n{a}\n--- decompilado\n{b}"));
    }
    Ok(c.metodos)
}

/// Lanza los casos en paralelo y junta todos los fallos.
pub fn todos<T: Sync>(casos: &[T], f: impl Fn(&T) -> Result<usize, String> + Sync + Send) {
    use rayon::prelude::*;
    let r: Vec<Result<usize, String>> = rayon::ThreadPoolBuilder::new().num_threads(8).build().unwrap().install(|| casos.par_iter().map(f).collect());
    let mal: Vec<&String> = r.iter().filter_map(|x| x.as_ref().err()).collect();
    println!("{} casos bien, {} mal, {} métodos", r.len() - mal.len(), mal.len(), r.iter().flatten().sum::<usize>());
    assert!(mal.is_empty(), "{}", mal.iter().map(|s| s.as_str()).collect::<Vec<_>>().join("\n\n"));
}
