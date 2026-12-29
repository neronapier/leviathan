//! Núcleo de decompilación nativa de Leviathan, sin herramientas externas.
//! Cada instrucción se traduce a una semántica exacta (`x86`), que puede ejecutarse (`emular`).
#![forbid(unsafe_code)]
pub mod arm32;
pub mod arm64;
pub mod c;
mod altura;
pub mod convenio;
pub mod emular;
pub mod formato;
pub mod func;
pub mod generar;
pub mod f80;
pub mod fijar;
pub mod ir;
pub mod m68k;
pub mod maquina;
pub mod mips;
pub mod ppc;
pub mod programa;
pub mod riscv;
pub mod simple;
pub mod sparc;
pub mod tipar;
pub mod x86;
pub mod verificar;
