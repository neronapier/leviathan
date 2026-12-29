//! Lo que se dicen Leviathan y este proceso: un objeto JSON por línea.
use serde::{Deserialize, Serialize};

/// Una petición: el texto que lee el modelo y un formulario que rellena. El modelo no escribe nada fuera de sus huecos.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Peticion {
    pub id: u64,
    pub sistema: String,
    /// Material sin confianza: puede llevar cualquier cosa.
    pub texto: String,
    pub huecos: Vec<Hueco>,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Hueco {
    /// Lo que va escrito delante. Con `de`, `{}` es lo que se puso en aquel hueco.
    pub antes: String,
    pub clase: Clase,
    /// Trozos de palabra que puede ocupar.
    pub tope: usize,
    /// Explica lo que se puso en ese hueco, anterior: solo se rellena si llegó a la confianza `si`.
    #[serde(default)]
    pub de: Option<usize>,
    #[serde(default)]
    pub si: f32,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Clase {
    /// Un identificador: letras sin tilde, números y guion bajo.
    #[default]
    Nombre,
    /// Una línea corta.
    Texto,
}
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Relleno {
    pub texto: String,
    /// Probabilidad que el modelo da a lo escrito, entre 0 y 1.
    pub confianza: f32,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Respuesta {
    pub id: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub huecos: Vec<Relleno>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}
/// Lo primero que dice, cuando ya puede atender.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Listo {
    pub listo: bool,
    pub modelo: String,
    pub licencia: String,
    pub donde: String,
    /// Trozos de palabra que caben en una petición.
    pub cabe: usize,
}
