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

/// Como [`decompilar`], con los nombres que ha puesto el usuario: identidad en el grafo → nombre. Devuelve también los que no
/// se pueden aplicar, y por qué.
pub fn decompilar_con(bytes: &[u8], nombres: &Pedidos) -> Result<(lev_comun::Salida, Rechazos), String> {
    lev_comun::con_variables(nombres, |n| HILOS.ejecutar(|| proyecto::generar_con(bytes, n))?.map(|r| (r.0, r.2)))
}
pub use renombrar::{Pedidos, Rechazos};

/// Como [`decompilar`], en el grupo de hilos desde el que se llama (sus pilas han de ser amplias).
#[doc(hidden)]
pub fn decompilar_aqui(bytes: &[u8]) -> Result<lev_comun::Salida, String> {
    proyecto::generar(bytes).map(|x| x.0)
}
