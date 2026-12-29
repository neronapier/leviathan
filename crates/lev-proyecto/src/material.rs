//! Entrada: lo recuperado por los motores, en un modelo neutral.
//!
//! Todo es opcional salvo la dirección de cada función: un campo vacío significa «no se sabe», nunca «no hay».
//! Las direcciones son de enlace y sirven de identidad dentro de su unidad; no se repiten.
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Material {
    pub nombre: String,
    pub unidades: Vec<Unidad>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum ClaseUnidad {
    #[default]
    Ejecutable,
    Biblioteca,
}

/// Un binario, un paquete o un conjunto de archivos de un mismo lenguaje.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Unidad {
    /// Nombre del archivo de origen, con el que otras unidades la importan (`libred.so`).
    pub nombre: String,
    /// En minúsculas: `c`, `c++`, `java`, `kotlin`, `c#`, `python`, `javascript`, `go`, `rust`...
    pub lenguaje: String,
    pub clase: ClaseUnidad,
    /// Punto de entrada que declara el formato (`_start`).
    pub entrada: Option<u64>,
    /// Función del usuario a la que el arranque cede el control (`main`), si se demostró.
    pub principal: Option<u64>,
    pub funciones: Vec<Funcion>,
    pub datos: Vec<Dato>,
    pub cadenas: Vec<Cadena>,
    /// Palabras de datos que contienen una dirección: (dónde, a qué apunta).
    pub punteros: Vec<(u64, u64)>,
    pub importaciones: Vec<Importacion>,
    pub exportaciones: Vec<Exportacion>,
    /// Bibliotecas que el archivo pide cargar (`libm.so.6`), aunque no se sepa cuál da cada función.
    pub enlaza: Vec<String>,
    pub secciones: Vec<Seccion>,
    pub recursos: Vec<Recurso>,
    /// Archivos ya organizados que entregan los motores de lenguajes gestionados.
    pub archivos: Vec<ArchivoFuente>,
    /// C que necesita el texto de las funciones para compilar: inclusiones, tipos y ayudas `static inline`.
    pub preludio: String,
    /// El texto de las funciones usa los tipos de `tipos_de`: el preludio debe ir detrás de su declaración.
    #[serde(default)]
    pub usa_tipos: bool,
    /// Lo que el usuario ha corregido de los tipos.
    #[serde(default)]
    pub correccion: crate::CorreccionTipos,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum OrigenNombre {
    /// Puesto por el decompilador (`fun_401000`).
    #[default]
    Inventado,
    /// Leído del archivo: símbolos, depuración o exportación.
    Real,
    /// Reconocido por la firma de una biblioteca.
    Firma,
    /// Lo ha puesto el usuario.
    Usuario,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum EstadoTexto {
    /// `texto` es una definición completa en el lenguaje de la unidad.
    #[default]
    Completo,
    /// `texto` es desensamblado o está incompleto: se conserva como comentario.
    Parcial,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Funcion {
    pub dir: u64,
    /// Bytes que ocupa; 0 si no se sabe.
    pub tam: u64,
    /// Tal como aparece en los textos.
    pub nombre: String,
    pub origen_nombre: OrigenNombre,
    pub texto: String,
    pub estado: EstadoTexto,
    /// Primera línea de su definición (`int f(int a)`), también si el texto no se da por bueno. Vacía si no se sabe.
    pub firma: String,
    /// Número de parámetros; los accesos los citan por posición.
    pub parametros: u16,
    /// Verdadero si devuelve un valor en el registro entero.
    pub devuelve: bool,
    pub llamadas: Vec<Llamada>,
    pub datos: Vec<UsoDato>,
    /// Direcciones de `Unidad::cadenas` que usa.
    pub cadenas: Vec<u64>,
    /// Constantes inmediatas, sin direcciones ni desplazamientos.
    pub constantes: Vec<u64>,
    /// Valores del cuerpo que actúan como puntero; el resto los cita por su posición aquí.
    pub valores: Vec<OrigenValor>,
    pub accesos: Vec<Acceso>,
    /// Valores que devuelve.
    pub retornos: Vec<Valor>,
    /// Bloques que acaban en un salto calculado cuyos destinos no se conocen.
    #[serde(default)]
    pub saltos_sin_resolver: Vec<u64>,
    pub casos: Vec<Casos>,
    /// Ruta del fuente según DWARF o PDB.
    pub fuente: Option<String>,
    /// Biblioteca según un reconocedor de firmas (`libc`, `zlib 1.3`).
    pub biblioteca: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Destino {
    Funcion(u64),
    /// Posición en `Unidad::importaciones`.
    Importacion(u32),
    Indirecta,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Llamada {
    /// Dirección de la instrucción.
    pub sitio: u64,
    pub a: Destino,
    #[serde(default)]
    pub args: Vec<Valor>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Valor {
    #[default]
    Desconocido,
    Numero(u64),
    /// Dirección de un dato o de una cadena.
    Dato(u64),
    /// Dirección de una función.
    Funcion(u64),
    /// `valores[v] + desp`.
    Local { v: u32, desp: i64 },
}

/// De dónde sale un valor usado como puntero.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum OrigenValor {
    #[default]
    Desconocido,
    Parametro(u16),
    /// Lo que devuelve `llamadas[n]`.
    Retorno(u32),
    /// Leído de memoria: `*(valores[v] + desp)`.
    Carga { v: u32, desp: i64 },
    /// Leído de la variable global en esa dirección.
    CargaGlobal(u64),
    /// Dirección de un objeto global.
    DirGlobal(u64),
    /// Objeto en la pila propia, que empieza en ese desplazamiento.
    Pila(i64),
    /// El mismo valor según el camino (φ).
    Mezcla(Vec<Valor>),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Naturaleza {
    #[default]
    Desconocida,
    ConSigno,
    SinSigno,
    Flotante,
    /// Lo leído o escrito es una dirección.
    Puntero,
}

/// Lectura o escritura en `valores[v] + desp [+ indice * escala]`.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Acceso {
    pub v: u32,
    pub desp: i64,
    /// Bytes.
    pub ancho: u8,
    pub naturaleza: Naturaleza,
    pub escribe: bool,
    /// Bytes entre elementos si hay un índice variable.
    pub escala: Option<u32>,
    /// Lo que se escribe, si se sabe.
    pub guarda: Valor,
}

/// Comparación de un mismo valor con varias constantes (un `switch`).
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Casos {
    /// El campo `*(valores[v] + desp)` comparado.
    pub v: u32,
    pub desp: i64,
    pub constantes: Vec<u64>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Uso {
    #[default]
    Direccion,
    Lee,
    Escribe,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct UsoDato {
    pub dir: u64,
    pub uso: Uso,
    pub ancho: u8,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Dato {
    pub dir: u64,
    pub tam: u64,
    pub nombre: String,
    pub origen_nombre: OrigenNombre,
    /// Definición completa en C (`uint32_t dato_4010[4] = {1, 2, 3, 4};`). Vacía: no se emite.
    pub definicion: String,
    /// Declaración sin valor (`uint32_t dato_4010[4]`).
    pub declaracion: String,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Cadena {
    pub dir: u64,
    pub texto: String,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Importacion {
    pub nombre: String,
    /// Vacía si el formato no lo indica.
    pub biblioteca: String,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Exportacion {
    pub nombre: String,
    pub dir: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum ClaseSeccion {
    Codigo,
    #[default]
    Constantes,
    /// Cadenas y constantes que el enlazador funde entre archivos: su orden no informa.
    Fundida,
    Datos,
    /// Tablas del formato (GOT, relocaciones, excepciones).
    Tablas,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Seccion {
    pub nombre: String,
    pub dir: u64,
    pub tam: u64,
    pub clase: ClaseSeccion,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Recurso {
    pub ruta: String,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct ArchivoFuente {
    pub ruta: String,
    pub texto: String,
}

impl From<lev_comun::Archivo> for ArchivoFuente {
    fn from(a: lev_comun::Archivo) -> Self {
        ArchivoFuente { ruta: a.ruta, texto: a.texto }
    }
}
impl From<&lev_comun::Salida> for Unidad {
    /// Unidad de un lenguaje gestionado a partir de lo que entrega su motor.
    fn from(s: &lev_comun::Salida) -> Self {
        Unidad { lenguaje: s.lenguaje.to_lowercase(), archivos: s.archivos.iter().cloned().map(Into::into).collect(), ..Default::default() }
    }
}
