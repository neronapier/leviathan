//! Recupera JavaScript a partir de bytecode: Hermes (React Native) y caché de V8 (bytenode, Node, Electron).
#![forbid(unsafe_code)]
use lev_comun::{Archivo, Hilos, Salida};

mod hermes;
mod nucleo;
mod v8;

pub const HERMES: &str = "JavaScript (Hermes)";
pub const V8: &str = "JavaScript (V8)";

#[cfg(feature = "traza")]
pub use v8::{instrucciones, lecturas, volcar};

static HILOS: Hilos = Hilos::con_pila(256 << 20);

/// Reconoce el bytecode solo por su contenido.
pub fn reconocer(b: &[u8]) -> Option<&'static str> {
    if hermes::formato::es(b) { return Some(HERMES) }
    v8::es(b).then_some(V8)
}

pub fn decompilar(b: &[u8]) -> Result<Salida, String> {
    if hermes::formato::es(b) {
        let (texto, notas) = HILOS.ejecutar(|| hermes::decompilar(b))??;
        return Ok(Salida { lenguaje: "JavaScript", archivos: vec![Archivo { ruta: "programa.js".into(), texto }], notas, ..Default::default() });
    }
    if v8::es(b) {
        let (texto, notas) = HILOS.ejecutar(|| v8::decompilar(b))??;
        return Ok(Salida { lenguaje: "JavaScript", archivos: vec![Archivo { ruta: "programa.js".into(), texto }], notas, ..Default::default() });
    }
    Err("no es bytecode de JavaScript reconocido".into())
}

/// Compilador y versión de un bytecode reconocido y, si no se decompila, por qué.
pub fn describir(b: &[u8]) -> Option<(String, Option<String>)> {
    if hermes::formato::es(b) { return Some(hermes::formato::describir(b)) }
    v8::es(b).then(|| (v8::nombre(b), (!v8::legible(b)).then(|| v8::explicar(b))))
}
