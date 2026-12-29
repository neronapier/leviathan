//! Genera `src/hermes/tablas.txt` a partir de las fuentes de Hermes (https://github.com/facebook/hermes, licencia MIT):
//! `cargo run --release --example tablas_hermes -- <carpeta> src/hermes/tablas.txt`
//!
//! La carpeta tiene, por cada etiqueta de `FUENTES`, los dos archivos con la misma ruta que en el repositorio:
//! `<etiqueta>/include/hermes/BCGen/HBC/BytecodeList.def` y `Builtins.def`, este en `include/hermes/FrontEndDefs` o, en las
//! versiones antiguas, en `include/hermes/Inst`.
use std::collections::HashMap;
use std::path::Path;

/// Versión del bytecode y la etiqueta del repositorio de la que se toma.
const FUENTES: [(u32, &str); 11] = [
    (74, "v0.6.0"),
    (76, "v0.7.2"),
    (83, "v0.8.0"),
    (84, "v0.11.0"),
    (85, "hermes-2022-05-20-RNv0.69.0-ee8941b8874132b8f83e4486b63ed5c19fc3f111"),
    (89, "hermes-2023-04-13-RNv0.70.8-c9b539bf3d7bfa4143ff1a5751886c7b2dd728a2"),
    (90, "hermes-2024-04-26-RNv0.71.19-b34632e6c603fb375ac4c8f423b2ee9cc45bed97"),
    (94, "hermes-2024-08-19-RNv0.72.17-8db50ff842863990bff1f2ec6e982ccbffbc0e14"),
    (96, "hermes-v0.17.0"),
    (98, "hermes-v250829098.0.19"),
    (99, "hermes-v260318099.0.9"),
];
const CABECERA: &str = "\
# Tablas de instrucciones de Hermes por versión de bytecode, extraídas de BytecodeList.def y Builtins.def
# (https://github.com/facebook/hermes, licencia MIT, Copyright (c) Meta Platforms, Inc. and affiliates).
# r/R registro, b/h/w entero sin signo, s/t/u cadena, a/A salto, i entero, d doble.
";

/// Quita lo que hay entre `a` y el primer `b` que le siga; el final de línea se queda.
fn quita(s: &str, a: &str, b: &str) -> String {
    let (mut o, mut r) = (String::new(), s);
    while let Some(i) = r.find(a) {
        o += &r[..i];
        let Some(k) = r[i..].find(b) else { return o };
        r = &r[i + k + if b == "\n" { 0 } else { b.len() }..];
    }
    o + r
}
/// Las macros se definen antes de usarse, a veces en varias líneas.
fn sin_macros(s: &str) -> String {
    let (mut o, mut sigue) = (String::new(), false);
    for l in s.split_inclusive('\n') {
        let define = sigue || l.starts_with("#define");
        sigue = define && l.trim_end_matches('\n').ends_with('\\');
        if !define { o += l }
    }
    o
}
/// Cada `NOMBRE(a, b...)` del texto, en orden.
fn usos(s: &str) -> impl Iterator<Item = (&str, Vec<&str>)> {
    s.match_indices('(').filter_map(move |(i, _)| {
        let n = s[..i].rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_').map_or(0, |k| k + 1);
        Some((&s[n..i], s[i + 1..].split_once(')')?.0.split(',').map(str::trim).collect()))
    })
}
fn instrucciones(s: &str) -> Vec<String> {
    let s = sin_macros(&quita(&quita(&quita(s, "//", "\n"), "/*", "*/"), "#ifdef HERMES_RUN_WASM", "#endif"));
    let (mut ops, mut textos) = (vec![], HashMap::new());
    for (m, a) in usos(&s) {
        if m.starts_with("DEFINE_OPCODE_") {
            let t: String = a[1..].iter().map(|x| match *x {
                "Reg8" => 'r', "Reg32" => 'R', "UInt8" => 'b', "UInt16" => 'h', "UInt32" => 'w', "Addr8" => 'a', "Addr32" => 'A', "Imm32" => 'i', "Double" => 'd',
                x => panic!("operando desconocido: {x}"),
            }).collect();
            ops.push((a[0].to_string(), t));
        } else if let Some(n) = m.strip_prefix("DEFINE_JUMP_").and_then(|n| n.parse::<usize>().ok()) {
            // Cada salto tiene su versión de cuatro bytes.
            let r = "r".repeat(n - 1);
            ops.push((a[0].to_string(), format!("a{r}")));
            ops.push((format!("{}Long", a[0]), format!("A{r}")));
        } else if m == "OPERAND_STRING_ID" {
            textos.insert(a[0].to_string(), a[1].parse::<usize>().unwrap());
        }
    }
    ops.into_iter().map(|(n, mut t)| {
        // Qué operando es una cadena; a `DefineOwnById` no lo marcan las fuentes.
        if let Some(k) = textos.get(&n).copied().or((n == "DefineOwnById").then_some(4)) {
            let x = match &t[k - 1..k] { "b" => "s", "h" => "t", "w" => "u", x => panic!("{n}: {x} no puede ser una cadena") };
            t.replace_range(k - 1..k, x);
        }
        if t.is_empty() { n } else { format!("{n}:{t}") }
    }).collect()
}
fn internas(s: &str) -> Vec<String> {
    let s = quita(s, "//", "\n");
    s.lines().filter_map(|l| {
        let (m, a) = usos(l).next()?;
        let propia = l.starts_with(m) && ["NORMAL_METHOD", "BUILTIN_METHOD", "PRIVATE_BUILTIN", "JS_BUILTIN"].contains(&m);
        propia.then(|| if a.len() == 2 { a.join(".") } else { format!("${}", a[0]) })
    }).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut o = CABECERA.to_string();
    for (v, etiqueta) in FUENTES {
        let d = Path::new(&a[1]).join(etiqueta).join("include/hermes");
        let lee = |n: &[&str]| n.iter().find_map(|n| std::fs::read_to_string(d.join(n)).ok()).unwrap_or_else(|| panic!("falta {n:?} en {}", d.display()));
        let i = instrucciones(&lee(&["BCGen/HBC/BytecodeList.def"]));
        let b = internas(&lee(&["FrontEndDefs/Builtins.def", "Inst/Builtins.def"]));
        println!("{v}: {} instrucciones, {} funciones internas", i.len(), b.len());
        o += &format!("I {v} {}\nB {v} {}\n", i.join(" "), b.join(" "));
    }
    std::fs::write(&a[2], o).unwrap();
}
