//! Demostración de igualdades entre valores del `Grafo` de lev-nucleo, para todas las entradas.
//!
//! Los valores se traducen a un circuito (`traducir`, `aig`), se prueban al azar y, si no difieren,
//! un solucionador SAT propio (`sat`) busca una diferencia. Sus demostraciones se dan por buenas solo
//! cuando un comprobador independiente (`lrat`) acepta la prueba. Las que cierra la propia construcción
//! del circuito (etapas «estructura» y «álgebra») no tienen prueba aparte: dependen de `aig` y
//! `traducir`, que se auditan de forma exhaustiva a anchos pequeños en `tests/traductor.rs`.
#![forbid(unsafe_code)]
pub mod aig;
mod demostrar;
pub mod funciones;
pub mod lrat;
pub mod sat;
pub mod traducir;
pub use demostrar::*;
