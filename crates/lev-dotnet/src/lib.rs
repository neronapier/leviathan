//! Decompilador de .NET (PE con metadatos CLI) a C# moderno.
#![forbid(unsafe_code)]

pub mod ajuste;
pub mod api;
mod azucar;
mod clases;
mod clausuras;
mod ctores;
mod decisiones;
mod declarar;
mod emision;
mod estructura;
mod expresiones;
mod formas;
pub mod il;
mod importar;
mod iniciales;
mod ir;
mod maquinas;
pub mod meta;
mod metodo;
pub mod modulo;
mod nombres;
pub mod paquete;
#[doc(hidden)]
pub mod pasos;
mod patron_tipo;
pub mod patrones;
mod pe;
mod proyecto;
mod reducir;
mod relaciones;
mod renombrar;
mod ssa;
pub mod tipos;

pub use formas::aviso;
pub use paquete::{lanzador, paquete};

/// Recuento de métodos de una decompilación.
#[derive(Clone, Copy, Debug, Default)]
pub struct Cifras {
    pub metodos: usize,
    pub fallidos: usize,
    pub gotos: usize,
}

/// Los árboles se recorren con recursión acotada; los hilos llevan pila de sobra para la cota.
static HILOS: lev_comun::Hilos = lev_comun::Hilos::con_pila(256 << 20);

pub fn decompilar_con_cifras(bytes: &[u8]) -> Result<(lev_comun::Salida, Cifras), String> {
    let (s, e) = HILOS.ejecutar(|| proyecto::generar(bytes))??;
    Ok((s, Cifras { metodos: e.metodos, fallidos: e.fallidos, gotos: e.gotos }))
}

/// Decompila un ensamblado .NET a un proyecto de C#.
pub fn decompilar(bytes: &[u8]) -> Result<lev_comun::Salida, String> {
    decompilar_con_cifras(bytes).map(|x| x.0)
}

/// Como [`decompilar`], en el grupo de hilos desde el que se llama (sus pilas han de ser amplias).
#[doc(hidden)]
pub fn decompilar_aqui(bytes: &[u8]) -> Result<lev_comun::Salida, String> {
    proyecto::generar(bytes).map(|x| x.0)
}
