//! Recupera JavaScript a partir de bytecode: Hermes (React Native) y caché de V8 (bytenode, Node, Electron).
#![forbid(unsafe_code)]
use lev_comun::{Archivo, Hilos, Salida};

mod hermes;
mod nucleo;

pub const HERMES: &str = "JavaScript (Hermes)";
pub const V8: &str = "JavaScript (V8)";

static HILOS: Hilos = Hilos::con_pila(256 << 20);

/// Reconoce el bytecode solo por su contenido.
pub fn reconocer(b: &[u8]) -> Option<&'static str> {
    if b.len() >= 12 && b[..8] == hermes::formato::MAGIA.to_le_bytes() { return Some(HERMES) }
    None
}

pub fn decompilar(b: &[u8]) -> Result<Salida, String> {
    match reconocer(b) {
        Some(HERMES) => {
            let (texto, notas) = HILOS.ejecutar(|| hermes::decompilar(b))??;
            Ok(Salida { lenguaje: HERMES, archivos: vec![Archivo { ruta: "programa.js".into(), texto }], notas })
        }
        _ => Err("no es bytecode de JavaScript reconocido".into()),
    }
}
