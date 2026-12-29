//! Lo que se dicen Leviathan y este proceso: un objeto JSON por línea.
use serde::{Deserialize, Serialize};

/// Lo que llega: una pregunta, o que se deje la que está en marcha.
#[derive(Clone, Debug, Deserialize)]
#[serde(untagged)]
pub enum Orden {
    Cancelar { cancelar: u64 },
    Pregunta(Box<Peticion>),
}
/// Lo que lee el modelo y los huecos que rellena. No puede contestar nada fuera de ellos.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Peticion {
    pub id: u64,
    pub sistema: String,
    /// Material sin confianza: puede llevar cualquier cosa.
    pub texto: String,
    pub huecos: Vec<Hueco>,
    /// Cuánto razona: `low`, `medium`, `high`… Vacío, lo que haga por su cuenta.
    #[serde(default)]
    pub esfuerzo: String,
    /// Trozos de palabra que puede pensar.
    #[serde(default)]
    pub pensar: u32,
    #[serde(default)]
    pub temperatura: f32,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Hueco {
    /// Cómo se llama en la pregunta.
    pub clave: String,
    pub clase: Clase,
    /// Que diga también por qué.
    #[serde(default)]
    pub motivo: bool,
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
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub motivo: String,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Respuesta {
    pub id: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub huecos: Vec<Relleno>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    /// Trozos de palabra leídos y escritos, con lo pensado.
    #[serde(default)]
    pub leidos: u64,
    #[serde(default)]
    pub escritos: u64,
}
/// Lo primero que dice, cuando ya puede atender.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Listo {
    pub listo: bool,
    pub modelo: String,
    pub donde: String,
    /// Parte del modelo va en el procesador: cada función puede tardar minutos.
    #[serde(default)]
    pub lento: bool,
}
/// Dónde iría el modelo ahora mismo, sin cargarlo.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Vistazo {
    pub donde: String,
    pub lento: bool,
    /// Si va a ir lento, por qué.
    pub porque: String,
}
/// Cómo va la pregunta en marcha. Sale varias veces antes que la respuesta.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct EnMarcha { pub id: u64, pub avance: Avance }
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Avance {
    /// Qué parte ha leído de la pregunta, de 0 a 1.
    pub leido: f32,
    /// Trozos de palabra que lleva, entre lo que piensa y lo que contesta.
    pub escritos: u64,
}
