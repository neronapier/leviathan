//! Identidad de un tipo recuperado. Los tipos se numeran por orden de aparición, así que su nombre y su posición cambian en
//! cuanto cambia algo del programa. Lo que no cambia es dónde se ven: «aquello a lo que apunta el segundo parámetro de la
//! función 0x401000» sigue siendo el mismo tipo aunque pase de ser el tercero a ser el quinto.
use crate::proyecto::{ClaseTipo, Papel, Tipo};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Ancla {
    /// Lo que señala un parámetro de una función o lo que devuelve.
    Uso(u64, Papel),
    /// Lo que hay en un dato, o aquello a lo que apunta su contenido.
    Global(u64, bool),
    /// El objeto de una tabla virtual.
    Tabla(u64),
}
impl Ancla {
    /// `401000:1` (primer parámetro), `401000:r` (retorno), `d4010`, `*d4010`, `v4010`.
    pub fn texto(&self) -> String {
        match self {
            Ancla::Uso(d, Papel::Parametro(k)) => format!("{d:x}:{}", *k as u32 + 1),
            Ancla::Uso(d, Papel::Retorno) => format!("{d:x}:r"),
            Ancla::Global(d, false) => format!("d{d:x}"),
            Ancla::Global(d, true) => format!("*d{d:x}"),
            Ancla::Tabla(d) => format!("v{d:x}"),
        }
    }
    pub fn leer(s: &str) -> Option<Self> {
        let h = |s: &str| u64::from_str_radix(s, 16).ok();
        // Antes que nada las funciones: su dirección en hexadecimal también puede empezar por «d».
        if let Some((d, p)) = s.split_once(':') {
            let p = if p == "r" { Papel::Retorno } else { Papel::Parametro(p.parse::<u16>().ok()?.checked_sub(1)?) };
            return Some(Ancla::Uso(h(d)?, p));
        }
        if let Some(d) = s.strip_prefix("*d") { return Some(Ancla::Global(h(d)?, true)) }
        if let Some(d) = s.strip_prefix('d') { return Some(Ancla::Global(h(d)?, false)) }
        Some(Ancla::Tabla(h(s.strip_prefix('v')?)?))
    }
    /// La primera de un tipo; `None` si solo se ve dentro de una función.
    pub fn de(t: &Tipo) -> Option<Self> {
        let tabla = match &t.clase { ClaseTipo::Clase { tablas } => tablas.first().copied(), _ => None };
        t.usos.first().map(|(f, p)| Ancla::Uso(f.dir, *p)).or_else(|| t.globales.first().map(|g| Ancla::Global(g.0, g.1))).or(tabla.map(Ancla::Tabla))
    }
    pub fn esta_en(&self, usos: &[(crate::Ref, Papel)], globales: &[(u64, bool)], tablas: &[u64]) -> bool {
        match self {
            Ancla::Uso(d, p) => usos.iter().any(|(f, q)| f.dir == *d && q == p),
            Ancla::Global(d, c) => globales.contains(&(*d, *c)),
            Ancla::Tabla(d) => tablas.contains(d),
        }
    }
    /// El tipo al que señala entre los de una unidad.
    pub fn buscar(&self, ts: &[Tipo]) -> Option<usize> {
        ts.iter().position(|t| self.esta_en(&t.usos, &t.globales, match &t.clase { ClaseTipo::Clase { tablas } => tablas, _ => &[] }))
    }
}

/// Lo que el usuario dice de los tipos de una unidad.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct CorreccionTipos {
    pub nombres: Vec<(Ancla, String)>,
    /// (tipo, desplazamiento, nombre del campo).
    pub campos: Vec<(Ancla, u64, String)>,
    /// Este parámetro o este retorno apunta a ese tipo. Si los accesos de uno y otro se contradicen, no se aplica.
    pub apuntan: Vec<(u64, Papel, Ancla)>,
}
impl CorreccionTipos {
    pub fn vacia(&self) -> bool {
        self.nombres.is_empty() && self.campos.is_empty() && self.apuntan.is_empty()
    }
}
