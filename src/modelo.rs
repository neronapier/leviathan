//! Programa nativo decompilado, tal como lo muestra la ventana.
use serde::{Deserialize, Serialize};

#[derive(Clone, Serialize, Deserialize)]
pub struct Programa {
    pub formato: String,
    pub lenguaje: String,
    pub bloques: Vec<Bloque>,
    pub externas: Vec<Simbolo>,
    pub funciones: Vec<Funcion>,
    pub cadenas: Vec<Cadena>,
    /// C que necesita el código para compilar: tipos, ayudas y declaraciones.
    pub cabecera: String,
    /// Contenido de los datos globales, en C. Va después de las funciones.
    pub datos: String,
    /// Lo que necesita el reconstructor de proyectos; lo retira quien lo usa.
    #[serde(skip)]
    pub unidad: Option<Box<lev_proyecto::material::Unidad>>,
    /// Huella del contenido del archivo.
    pub huella: String,
    /// Bits de `long` en este sistema.
    pub largo: u8,
    /// Por qué no se pueden corregir las firmas, si no se puede.
    pub sin_firmas: Option<String>,
    pub tipos: Vec<lev_proyecto::Tipo>,
    /// Datos con nombre en el C.
    pub globales: Vec<Simbolo>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Bloque {
    pub nombre: String,
    pub x: bool,
    pub w: bool,
    pub inicio: u64,
    pub tam: u64,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Simbolo {
    pub nombre: String,
    pub dir: u64,
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub struct Funcion {
    /// Nombre con el que aparece en el código C: único y válido.
    pub id: String,
    pub nombre: String,
    pub dir: u64,
    pub tam: u64,
    pub error: Option<String>,
    pub c: Option<String>,
    pub refs: Vec<Ref>,
    pub bloques_basicos: Vec<String>,
    pub instrucciones: Vec<Instruccion>,
    /// Origen de cada línea de `c`.
    pub lineas: Vec<Linea>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Instruccion {
    pub dir: u64,
    pub bytes: String,
    pub nem: String,
    pub ops: String,
    pub destino: Option<String>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Linea {
    /// Número de línea, desde 1.
    pub n: usize,
    pub dirs: Vec<String>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Cadena {
    pub dir: u64,
    pub texto: String,
    pub usos: Vec<String>,
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub struct Ref {
    pub clase: String,
    pub nombre: String,
    pub dir: u64,
    pub externa: bool,
}

pub fn parse_hex(s: &str) -> Option<u64> {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).ok()
}

/// Convierte un nombre cualquiera en un identificador de C.
pub fn sanear(n: &str) -> String {
    let s: String = n.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if s.starts_with(|c: char| c.is_ascii_digit()) || s.is_empty() { format!("_{s}") } else { s }
}
