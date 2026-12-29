//! Decompilador de WebAssembly a C.
//!
//! `modulo` lee → `traduce` pasa la pila a expresiones → `limpia` da forma de C → `imprimir`.
//! El resultado es C compilable con el mismo comportamiento; lo que no se puede traducir queda
//! desensamblado dentro de su función y anotado.
#![forbid(unsafe_code)]

mod desens;
mod imprimir;
mod ir;
mod limpia;
mod modulo;
mod relaciones;
mod traduce;

use lev_comun::{Archivo, Hilos, Salida};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

/// Los módulos de prueba más hondos no pasan de unos cientos de bloques; esto deja margen de sobra.
const PILA: usize = 256 << 20;
static HILOS: Hilos = Hilos::con_pila(PILA);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Recuento {
    pub recuperadas: usize,
    pub fallidas: usize,
    /// `goto` que quedaron en el código.
    pub saltos: usize,
}

pub fn decompilar(bytes: &[u8]) -> Result<Salida, String> {
    decompilar_con_recuento(bytes).map(|x| x.0)
}

pub fn decompilar_con_recuento(bytes: &[u8]) -> Result<(Salida, Recuento), String> {
    if !bytes.starts_with(b"\0asm") {
        return Err("no es WebAssembly".into());
    }
    HILOS.ejecutar(|| interno(bytes))?
}

fn interno(bytes: &[u8]) -> Result<(Salida, Recuento), String> {
    let m = modulo::Modulo::lee(bytes)?;
    if m.interiores.is_empty() {
        return Ok(uno(m, "", "modulo"));
    }
    // Componente: cada módulo interior por separado.
    let mut s = Salida { lenguaje: "C", archivos: vec![], notas: m.notas, ..Default::default() };
    s.notas.push("componente de WebAssembly: se decompilan sus módulos, no sus interfaces".into());
    let mut r = Recuento::default();
    for (i, (a, b)) in m.interiores.iter().enumerate() {
        match bytes.get(*a..*b).ok_or_else(|| "módulo cortado".to_string()).and_then(modulo::Modulo::lee) {
            Ok(x) if x.interiores.is_empty() => {
                let (t, k) = uno(x, &format!("modulo{i}/"), "modulo");
                s.archivos.extend(t.archivos);
                s.grafo.sumar(t.grafo);
                s.notas.extend(t.notas.into_iter().map(|n| format!("módulo {i}: {n}")));
                r.recuperadas += k.recuperadas;
                r.fallidas += k.fallidas;
                r.saltos += k.saltos;
            }
            Ok(_) => s.notas.push(format!("módulo {i}: componente dentro de otro, sin tratar")),
            Err(e) => s.notas.push(format!("módulo {i}: {e}")),
        }
    }
    Ok((s, r))
}

fn uno(mut m: modulo::Modulo, carpeta: &str, por_defecto: &str) -> (Salida, Recuento) {
    let hechas: Vec<(String, BTreeSet<String>, Option<String>, Vec<relaciones::Uso>)> = m
        .codigo
        .par_iter()
        .map(|f| match traduce::traduce(&m, f) {
            Ok(mut c) => {
                let vacia = m.firma(f.indice).is_none_or(|t| t.results().is_empty());
                c.s = limpia::limpia(std::mem::take(&mut c.s), c.etiquetas, vacia, c.params.len());
                let (t, a) = imprimir::funcion(&m, f, &c);
                (t, a, None, relaciones::usos(&m, &c.s))
            }
            Err(e) => (sin_traducir(&m, f, &e), BTreeSet::new(), Some(e), vec![]),
        })
        .collect();
    let mut r = Recuento::default();
    let mut motivos: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut funcs = Vec::with_capacity(hechas.len());
    let mut usos = Vec::with_capacity(hechas.len());
    for (f, (t, a, e, u)) in m.codigo.iter().zip(hechas) {
        r.saltos += t.matches(" goto etiqueta_").count();
        match e {
            None => r.recuperadas += 1,
            Some(e) => {
                r.fallidas += 1;
                motivos.entry(e).or_default().push(m.c_func[f.indice as usize].clone());
            }
        }
        funcs.push((t, a));
        usos.push((f.indice, u));
    }
    let nombre = m.nombre.as_deref().map(|n| modulo::identificador(n.trim_end_matches(".wasm"))).filter(|n| n.len() < 80 && n != "datos" && n != "wasm").unwrap_or_else(|| por_defecto.into());
    let p = imprimir::modulo(&mut m, funcs);
    let mut notas = std::mem::take(&mut m.notas);
    for (e, v) in motivos {
        let muestra = v.iter().take(8).cloned().collect::<Vec<_>>().join(", ");
        notas.push(format!("{} funciones quedan desensambladas ({e}): {muestra}{}", v.len(), if v.len() > 8 { "…" } else { "" }));
    }
    let grafo = relaciones::grafo(&m, &nombre, &format!("{carpeta}{nombre}.c"), &p.codigo, usos);
    let a = |ruta: &str, texto| Archivo { ruta: format!("{carpeta}{ruta}"), texto };
    let archivos = vec![a(&format!("{nombre}.c"), p.codigo), a("datos.h", p.datos), a("wasm.h", p.apoyo)];
    (Salida { lenguaje: "C", archivos, notas, grafo }, r)
}

fn sin_traducir(m: &modulo::Modulo, f: &modulo::Funcion, e: &str) -> String {
    let n = m.firma(f.indice).map_or(0, |t| t.params().len());
    let nombres = imprimir::nombres_locales(m, f.indice, n, n);
    let mut t = format!("static {} {{\n    // Sin traducir: {}\n", imprimir::cabecera(m, f.indice, Some(&nombres)), e.replace(['\n', '\\'], " "));
    for l in desens::desensambla(&f.cuerpo) {
        t.push_str("    // ");
        t.push_str(&l.replace(['\n', '\\'], " "));
        t.push('\n');
    }
    t.push_str("    trampa();\n}\n");
    t
}

/// Funciones de `math.h` que usa la traducción.
fn es_de_c(n: &str) -> bool {
    matches!(n, "fabsf" | "ceilf" | "floorf" | "truncf" | "rintf" | "sqrtf" | "copysignf" | "fabs" | "ceil" | "floor" | "trunc" | "rint" | "sqrt" | "copysign")
}
