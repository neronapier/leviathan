//! Modelo de clase común a `.class` y DEX.
use crate::tipos::*;
use std::sync::Arc;

pub mod acc {
    pub const PUBLIC: u32 = 1;
    pub const PRIVATE: u32 = 2;
    pub const PROTECTED: u32 = 4;
    pub const STATIC: u32 = 8;
    pub const FINAL: u32 = 0x10;
    pub const SYNCHRONIZED: u32 = 0x20;
    pub const BRIDGE: u32 = 0x40;
    pub const VOLATILE: u32 = 0x40;
    pub const VARARGS: u32 = 0x80;
    pub const TRANSIENT: u32 = 0x80;
    pub const NATIVE: u32 = 0x100;
    pub const INTERFACE: u32 = 0x200;
    pub const ABSTRACT: u32 = 0x400;
    pub const STRICT: u32 = 0x800;
    pub const SYNTHETIC: u32 = 0x1000;
    pub const ANNOTATION: u32 = 0x2000;
    pub const ENUM: u32 = 0x4000;
    pub const MODULE: u32 = 0x8000;
}

#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    Nulo,
    Bool(bool),
    Int(i32),
    Char(u16),
    Long(i64),
    /// Se guardan los bits para conservar los NaN y −0.
    Float(u32),
    Double(u64),
    Cadena(Arc<[u16]>),
    Clase(Tipo),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Anot {
    pub tipo: Tipo,
    pub valores: Vec<(Nom, ValorAnot)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ValorAnot {
    /// Literal con el tipo declarado.
    Lit(Lit, Tipo),
    Enum(Tipo, Nom),
    Anot(Anot),
    Lista(Vec<ValorAnot>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct RefM {
    pub clase: Tipo,
    pub nombre: Nom,
    pub desc: Nom,
    pub tipo: DescM,
    pub interfaz: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RefC {
    pub clase: Nom,
    pub nombre: Nom,
    pub tipo: Tipo,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Asa {
    /// Clase de referencia de la JVM (5..=9).
    Metodo(u8, Arc<RefM>),
    /// 1..=4.
    Campo(u8, Arc<RefC>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Constante {
    Lit(Lit),
    Asa(Asa),
    TipoMetodo(Nom),
    Dinamica(Arc<Dinamica>),
}

/// Llamada (`invokedynamic`) o constante dinámica.
#[derive(Clone, Debug, PartialEq)]
pub struct Dinamica {
    pub nombre: Nom,
    pub desc: Nom,
    pub arranque: Asa,
    pub args: Vec<Constante>,
}

#[derive(Clone, Debug, Default)]
pub struct Clase {
    pub nombre: Nom0,
    pub acceso: u32,
    pub superc: Option<Nom>,
    pub interfaces: Vec<Nom>,
    pub campos: Vec<Campo>,
    pub metodos: Vec<Metodo>,
    pub firma: Option<Nom>,
    pub anots: Vec<Anot>,
    pub internas: Vec<Interna>,
    pub encierra: Option<(Nom, Option<(Nom, Nom)>)>,
    pub componentes: Option<Vec<Componente>>,
    pub permitidas: Vec<Nom>,
    pub version: u16,
    pub modulo: Option<Modulo>,
    pub dex: bool,
    /// Lleva la anotación `kotlin.Metadata`.
    pub kotlin: bool,
    /// Declaración original según los metadatos de Kotlin.
    pub kotlin_decl: Option<Nom>,
    pub obsoleta: bool,
    pub avisos: Vec<String>,
}

/// `Arc<str>` con valor por defecto.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Nom0(pub Nom);
impl Default for Nom0 {
    fn default() -> Self {
        Nom0("".into())
    }
}
impl std::ops::Deref for Nom0 {
    type Target = Nom;
    fn deref(&self) -> &Nom {
        &self.0
    }
}

#[derive(Clone, Debug)]
pub struct Interna {
    pub nombre: Nom,
    pub externa: Option<Nom>,
    pub simple: Option<Nom>,
    pub acceso: u32,
}

#[derive(Clone, Debug)]
pub struct Componente {
    pub nombre: Nom,
    pub desc: Tipo,
    pub firma: Option<Nom>,
    pub anots: Vec<Anot>,
}

#[derive(Clone, Debug)]
pub struct Campo {
    pub nombre: Nom,
    pub desc: Tipo,
    pub acceso: u32,
    pub firma: Option<Nom>,
    pub valor: Option<Lit>,
    /// Propiedad de Kotlin a la que corresponde.
    pub kotlin: Option<Nom>,
    pub anots: Vec<Anot>,
}

#[derive(Clone, Debug)]
pub struct Metodo {
    pub nombre: Nom,
    pub desc: Nom,
    pub tipo: DescM,
    pub acceso: u32,
    pub firma: Option<Nom>,
    pub lanza: Vec<Nom>,
    pub anots: Vec<Anot>,
    pub anots_param: Vec<Vec<Anot>>,
    pub defecto: Option<ValorAnot>,
    /// Nombre y banderas de `MethodParameters`.
    pub nombres_param: Vec<(Option<Nom>, u32)>,
    pub cuerpo: Cuerpo,
    /// Declaración original en Kotlin.
    pub kotlin: Option<Nom>,
    /// Cambios comunes de `canon` y raíz de la clase.
    pub canon: Option<(Arc<crate::canon::Canon>, Nom)>,
}

#[derive(Clone, Debug)]
pub enum Cuerpo {
    Nada,
    Jvm(Arc<crate::clase::CodigoJvm>),
    Dex(Arc<crate::dex::CodigoDex>),
    Malo(String),
}

#[derive(Clone, Debug, Default)]
pub struct Modulo {
    pub nombre: String,
    pub abierto: bool,
    /// Líneas ya formadas: `requires …;`, `exports …;`.
    pub lineas: Vec<String>,
}

impl Metodo {
    pub fn es(&self, b: u32) -> bool {
        self.acceso & b != 0
    }
}
impl Campo {
    pub fn es(&self, b: u32) -> bool {
        self.acceso & b != 0
    }
}
impl Clase {
    pub fn es(&self, b: u32) -> bool {
        self.acceso & b != 0
    }
    pub fn metodo(&self, n: &str, d: &str) -> Option<&Metodo> {
        self.metodos.iter().find(|m| &*m.nombre == n && &*m.desc == d)
    }
    pub fn es_enum(&self) -> bool {
        self.es(acc::ENUM) && self.superc.as_deref() == Some("java/lang/Enum")
    }
    pub fn es_registro(&self) -> bool {
        self.componentes.is_some() && self.superc.as_deref() == Some("java/lang/Record")
    }
    pub fn info_interna(&self) -> Option<&Interna> {
        self.internas.iter().find(|i| i.nombre == *self.nombre)
    }
}
