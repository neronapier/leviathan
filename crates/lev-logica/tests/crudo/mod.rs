//! Programas de unos pocos bytes, sin formato.
#![allow(dead_code)]
use lev_nucleo::{convenio::*, func::*, generar::*};

/// Código suelto, sin formato: solo bytes, dirección y arquitectura.
pub struct Crudo { pub base: u64, pub bytes: Vec<u8>, pub conv: &'static Convenio, pub firmas: std::sync::RwLock<rustc_hash::FxHashMap<u64, Firma>> }
impl Entorno for Crudo {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.bytes.get(usize::try_from(d.checked_sub(self.base)?).ok()?..).filter(|b| !b.is_empty()) }
    fn es_funcion(&self, d: u64) -> bool { d == self.base }
    fn firma(&self, d: u64) -> Option<Firma> { self.firmas.read().unwrap().get(&d).cloned() }
    fn importada(&self, _: u64) -> Option<Firma> { None }
    fn constante(&self, _: u64, _: u8) -> Option<u64> { None }
    fn convenio(&self) -> &'static Convenio { self.conv }
}
impl Nombres for Crudo {
    fn funcion(&self, d: u64) -> String { format!("fun_{d:x}") }
    fn importada(&self, d: u64) -> String { format!("importada_{d:x}") }
    fn dato(&self, _: u64) -> Option<String> { None }
}
/// Con una segunda función en esa dirección.
pub struct Dos(pub Crudo, pub u64);
impl Entorno for Dos {
    fn codigo(&self, d: u64) -> Option<&[u8]> { self.0.codigo(d) }
    fn es_funcion(&self, d: u64) -> bool { d == self.1 || self.0.es_funcion(d) }
    fn firma(&self, d: u64) -> Option<Firma> { self.0.firma(d) }
    fn importada(&self, _: u64) -> Option<Firma> { None }
    fn constante(&self, _: u64, _: u8) -> Option<u64> { None }
    fn convenio(&self) -> &'static Convenio { self.0.conv }
}
impl Nombres for Dos {
    fn funcion(&self, d: u64) -> String { format!("fun_{d:x}") }
    fn importada(&self, d: u64) -> String { format!("importada_{d:x}") }
    fn dato(&self, _: u64) -> Option<String> { None }
}
