//! Lista de licencias de lo que acaba dentro del programa, con sus textos.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Licencias que permiten distribuir el programa con sus avisos. De cada expresión basta una rama que lo cumpla entera.
const ADMITIDAS: [&str; 17] = ["MIT", "MIT-0", "Apache-2.0", "BSD-2-Clause", "BSD-3-Clause", "ISC", "Zlib", "0BSD", "CC0-1.0", "Unlicense", "Unicode-3.0", "Unicode-DFS-2016", "bzip2-1.0.6", "NCSA", "OFL-1.1", "Ubuntu-font-1.0", "BSL-1.0"];

fn admitida(e: &str) -> bool {
    let e = e.replace('/', " OR ").replace('(', " ( ").replace(')', " ) ").replace("WITH LLVM-exception", "");
    let v: Vec<&str> = e.split_whitespace().collect();
    fn o(v: &[&str], i: &mut usize) -> bool {
        let mut r = y(v, i);
        while v.get(*i) == Some(&"OR") { *i += 1; r |= y(v, i) }
        r
    }
    fn y(v: &[&str], i: &mut usize) -> bool {
        let mut r = uno(v, i);
        while v.get(*i) == Some(&"AND") { *i += 1; r &= uno(v, i) }
        r
    }
    fn uno(v: &[&str], i: &mut usize) -> bool {
        let t = v.get(*i).copied().unwrap_or_default();
        *i += 1;
        if t == "(" { let r = o(v, i); *i += 1; r } else { ADMITIDAS.contains(&t) }
    }
    let mut i = 0;
    o(&v, &mut i) && i >= v.len()
}
/// Archivos de licencia de una dependencia, también los de sus carpetas (tipos de letra, código incluido de otros).
fn textos(d: &Path, hondo: u8, v: &mut Vec<PathBuf>) {
    let mut l: Vec<_> = std::fs::read_dir(d).into_iter().flatten().flatten().map(|e| e.path()).collect();
    l.sort();
    for p in l {
        let n = p.file_name().unwrap_or_default().to_string_lossy().to_lowercase();
        if p.is_dir() {
            if hondo > 0 && !["target", "tests", "examples", "benches"].contains(&&*n) { textos(&p, hondo - 1, v) }
        } else if ["license", "licence", "copying", "notice", "copyright", "unlicense", "ofl", "ufl"].iter().any(|x| n.contains(x)) && !n.ends_with(".rs") || d.ends_with("fonts") && n.ends_with(".txt") {
            v.push(p);
        }
    }
}
fn autores(p: &Value) -> String {
    let v: Vec<_> = p["authors"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    if v.is_empty() { "los del repositorio".into() } else { v.join(", ") }
}
/// Escribe la lista para un destino. `proyectos` son las carpetas de lo que se instala; `sueltos`, las carpetas con los textos de lo que no viene
/// de crates.io.
pub fn lista(cargo: &Path, proyectos: &[PathBuf], destino: &str, propias: &str, sueltos: &[&Path]) -> Result<String> {
    let mut filas = BTreeSet::new();
    let mut cuerpos: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for proyecto in proyectos {
        let o = Command::new(cargo).current_dir(proyecto).args(["metadata", "--locked", "--format-version", "1", "--filter-platform", destino]).output()?;
        ensure!(o.status.success(), "cargo metadata: {}", String::from_utf8_lossy(&o.stderr));
        let m: Value = serde_json::from_slice(&o.stdout)?;
        let paquetes: BTreeMap<&str, &Value> = m["packages"].as_array().context("sin paquetes")?.iter().filter_map(|p| Some((p["id"].as_str()?, p))).collect();
        let nodos: BTreeMap<&str, &Value> = m["resolve"]["nodes"].as_array().context("sin dependencias")?.iter().filter_map(|p| Some((p["id"].as_str()?, p))).collect();
        // Solo lo que se enlaza: lo de compilar y lo de probar no se distribuye.
        let mut hay = BTreeSet::new();
        let mut cola = vec![m["resolve"]["root"].as_str().context("sin raíz")?];
        while let Some(i) = cola.pop() {
            if !hay.insert(i) { continue }
            for d in nodos.get(i).and_then(|n| n["deps"].as_array()).into_iter().flatten() {
                let macro_ = d["pkg"].as_str().and_then(|p| paquetes.get(p)).is_some_and(|p| p["targets"].as_array().into_iter().flatten().any(|t| t["kind"][0] == "proc-macro"));
                if !macro_ && d["dep_kinds"].as_array().into_iter().flatten().any(|k| k["kind"].is_null()) { cola.extend(d["pkg"].as_str()) }
            }
        }
        for i in hay {
            let p = paquetes[i];
            if p["source"].is_null() { continue }
            let (n, l) = (format!("{} {}", p["name"].as_str().unwrap_or_default(), p["version"].as_str().unwrap_or_default()), p["license"].as_str().unwrap_or("sin declarar"));
            ensure!(admitida(l), "{n}: la licencia «{l}» no está entre las admitidas");
            let dir = Path::new(p["manifest_path"].as_str().unwrap_or_default()).parent().context("sin carpeta")?;
            let mut v = Vec::new();
            textos(dir, 3, &mut v);
            filas.insert(format!("{n} | {l} | {}{}", p["repository"].as_str().unwrap_or("-"), if v.is_empty() { format!(" | el paquete no trae el texto; autores: {}", autores(p)) } else { String::new() }));
            for t in v {
                let t = String::from_utf8_lossy(&std::fs::read(&t)?).replace('\r', "").trim().to_owned();
                if !t.is_empty() { cuerpos.entry(t).or_default().insert(n.clone()); }
            }
        }
    }
    for d in sueltos {
        for e in std::fs::read_dir(d)? {
            let p = e?.path();
            if p.is_file() {
                cuerpos.entry(std::fs::read_to_string(&p)?.replace('\r', "").trim().to_owned()).or_default().insert(p.file_stem().unwrap_or_default().to_string_lossy().into());
            }
        }
    }
    let mut s = propias.trim().to_owned();
    write!(s, "\n\n== Dependencias de Rust enlazadas en {destino}: {} ==\n\n", filas.len())?;
    filas.iter().for_each(|f| { s.push_str(f); s.push('\n') });
    s.push_str("\n== Textos ==\n");
    let mut cuerpos: Vec<_> = cuerpos.into_iter().collect();
    cuerpos.sort_by(|a, b| a.1.first().cmp(&b.1.first()).then_with(|| a.0.cmp(&b.0)));
    for (t, de) in cuerpos {
        write!(s, "\n{}\n{}\n\n{t}\n", "-".repeat(80), de.into_iter().collect::<Vec<_>>().join(", "))?;
    }
    Ok(s)
}

#[cfg(test)]
mod pruebas {
    #[test]
    fn expresiones() {
        for x in ["MIT", "MIT/Apache-2.0", "Apache-2.0 OR GPL-2.0-only", "(MIT OR Apache-2.0) AND OFL-1.1 AND Ubuntu-font-1.0", "Apache-2.0 WITH LLVM-exception"] { assert!(super::admitida(x), "{x}") }
        for x in ["GPL-2.0-only", "MIT AND GPL-3.0", "sin declarar", "", "(MIT OR GPL-2.0) AND LGPL-2.1"] { assert!(!super::admitida(x), "{x}") }
    }
}
