//! Recupera JavaScript a partir de bytecode: Hermes (React Native) y caché de V8 (bytenode, Node, Electron).
#![forbid(unsafe_code)]
use lev_comun::{Archivo, Hilos, Salida};

mod hermes;
mod nucleo;
mod v8;

pub const HERMES: &str = "JavaScript (Hermes)";
pub const V8: &str = "JavaScript (V8)";

static HILOS: Hilos = Hilos::con_pila(256 << 20);

/// Reconoce el bytecode solo por su contenido.
pub fn reconocer(b: &[u8]) -> Option<&'static str> {
    if hermes::formato::es(b) { return Some(HERMES) }
    v8::es(b).then_some(V8)
}

pub fn decompilar(b: &[u8]) -> Result<Salida, String> {
    if hermes::formato::es(b) {
        let (texto, notas) = HILOS.ejecutar(|| hermes::decompilar(b))??;
        return Ok(Salida { lenguaje: HERMES, archivos: vec![Archivo { ruta: "programa.js".into(), texto }], notas });
    }
    Err(if v8::es(b) { v8::explicar(b) } else { "no es bytecode de JavaScript reconocido".into() })
}
