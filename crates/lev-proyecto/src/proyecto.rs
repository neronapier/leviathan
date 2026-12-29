//! Salida: el proyecto reconstruido y las conclusiones que lo justifican.
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Certeza {
    /// Está escrito en el archivo.
    Hecho,
    /// Se sigue de hechos.
    Deducido,
    /// Indicio razonable, puede ser falso.
    Propuesto,
}
impl Certeza {
    pub fn texto(self) -> &'static str {
        match self {
            Certeza::Hecho => "hecho",
            Certeza::Deducido => "deducido",
            Certeza::Propuesto => "propuesto",
        }
    }
}

/// Dato concreto que apoya una conclusión.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Evidencia {
    pub que: String,
    /// Dirección donde se ve.
    pub donde: Option<u64>,
}
impl Evidencia {
    pub fn en(donde: u64, que: impl Into<String>) -> Self {
        Evidencia { que: que.into(), donde: Some(donde) }
    }
    pub fn de(que: impl Into<String>) -> Self {
        Evidencia { que: que.into(), donde: None }
    }
}

/// Función o dato de una unidad.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Ref {
    pub unidad: u32,
    pub dir: u64,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Sujeto {
    Proyecto,
    Unidad(u32),
    Modulo(u32),
    Funcion(Ref),
    Tipo(u32),
    Dato(Ref),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Tema {
    Origen,
    Modulo,
    Proposito,
    Nombre,
    Tipo,
    Relacion,
    Inalcanzable,
    Limite,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Conclusion {
    pub sujeto: Sujeto,
    pub tema: Tema,
    pub texto: String,
    pub certeza: Certeza,
    pub evidencia: Vec<Evidencia>,
}

/// De quién es una función.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Origen {
    /// Sin indicios de que sea ajena: se trata como código del programa.
    #[default]
    Propio,
    Arranque,
    Biblioteca,
    /// Lo añade el compilador (trampolines, inicializadores).
    Compilador,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Modulo {
    pub unidad: u32,
    /// Único en el proyecto y válido como nombre de archivo.
    pub nombre: String,
    pub origen: Origen,
    /// En orden de dirección.
    pub funciones: Vec<u64>,
    /// Módulos a los que llama, sin repetir.
    pub usa: Vec<u32>,
    pub certeza: Certeza,
    /// Rutas de los archivos que le corresponden en el proyecto.
    pub archivos: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ClaseRelacion {
    Llama,
    /// Toma su dirección (retrollamada o tabla).
    Referencia,
    /// Unidad que importa de otra.
    Importa,
}

/// Arista del grafo, con las veces que se repite.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Relacion {
    pub clase: ClaseRelacion,
    pub de: Ref,
    pub a: Ref,
    pub veces: u32,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Relaciones {
    /// Entre funciones, ordenadas. En `Importa` los extremos son unidades (`dir` = 0 en el que importa).
    pub aristas: Vec<Relacion>,
    /// Grupos de funciones recursivas entre sí (más de una).
    pub ciclos: Vec<Vec<Ref>>,
    pub entradas: Vec<Ref>,
    /// Sin camino conocido desde las entradas ni desde datos.
    pub sin_uso_conocido: Vec<Ref>,
    /// Dependencias entre archivos de lenguajes gestionados: (unidad, archivo, archivo).
    pub archivos: Vec<(u32, u32, u32)>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum TipoCampo {
    Entero { con_signo: Option<bool> },
    Flotante,
    /// A otro tipo de `Proyecto::tipos`.
    Puntero(Option<u32>),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Campo {
    pub desp: u64,
    pub ancho: u8,
    pub tipo: TipoCampo,
    /// Hay accesos con índice: es el comienzo de una serie de elementos de este tamaño.
    pub serie: Option<u32>,
    pub lecturas: u32,
    pub escrituras: u32,
    /// Funciones distintas que lo usan.
    pub funciones: u32,
    pub nombre: String,
    /// Se vio también con otros anchos.
    pub otros_anchos: Vec<u8>,
    /// Más de uno en las listas que declara el usuario.
    pub elementos: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ClaseTipo {
    Estructura,
    /// Con tabla virtual.
    Clase { tablas: Vec<u64> },
    Enumeracion { valores: Vec<u64> },
    /// La ha definido el usuario; puede tener además tablas virtuales.
    Propia { id: u32, tablas: Vec<u64> },
}

/// Lugar donde se ve el tipo.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Papel {
    /// Puntero a este tipo en el parámetro n.
    Parametro(u16),
    /// Puntero a este tipo devuelto.
    Retorno,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Tipo {
    pub unidad: u32,
    pub nombre: String,
    pub clase: ClaseTipo,
    pub campos: Vec<Campo>,
    /// Extremo del último campo visto: el tamaño real puede ser mayor.
    pub tam_minimo: u64,
    /// Tamaño pedido al reservar memoria, si siempre es el mismo.
    pub tam_reservado: Option<u64>,
    pub usos: Vec<(Ref, Papel)>,
    /// Datos por los que se llega a él: (dirección, si es su contenido el que apunta y no ella misma).
    pub globales: Vec<(u64, bool)>,
    pub metodos: Vec<u64>,
    pub base: Option<u32>,
    pub certeza: Certeza,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Renombre {
    pub de: Ref,
    pub antes: String,
    pub ahora: String,
    pub certeza: Certeza,
    /// Verdadero si se cambió en el código; si no, solo se anota.
    pub aplicado: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Contenido {
    Texto(String),
    /// `Material::unidades[unidad].recursos[recurso]`, sin copiar.
    Recurso { unidad: u32, recurso: u32 },
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ArchivoSalida {
    /// Relativa, con «/», sin «..» y sin choques ni en sistemas que ignoran las mayúsculas.
    pub ruta: String,
    pub contenido: Contenido,
}

/// Dónde quedó escrita una función: bytes `ini..fin` de `archivos[archivo]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Sitio {
    pub de: Ref,
    pub archivo: u32,
    pub ini: u32,
    pub fin: u32,
    /// Escrita como comentario, porque su texto no es una definición completa.
    pub comentada: bool,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Proyecto {
    pub nombre: String,
    pub modulos: Vec<Modulo>,
    pub relaciones: Relaciones,
    pub tipos: Vec<Tipo>,
    pub conclusiones: Vec<Conclusion>,
    pub renombres: Vec<Renombre>,
    pub archivos: Vec<ArchivoSalida>,
    /// Ordenados por función.
    pub sitios: Vec<Sitio>,
    /// Lo que se sabe de cada unidad nativa, en su orden; lo retira quien lo reúne.
    #[serde(skip)]
    pub grafos: Vec<lev_comun::grafo::Obra>,
    /// Lo que no se pudo hacer, dicho con claridad.
    pub notas: Vec<String>,
}
impl Proyecto {
    /// Escribe el proyecto en `carpeta`. Es la única función con efectos.
    pub fn escribir(&self, m: &crate::Material, carpeta: &std::path::Path) -> std::io::Result<()> {
        for a in &self.archivos {
            let r = carpeta.join(&a.ruta);
            if let Some(p) = r.parent() {
                std::fs::create_dir_all(p)?;
            }
            match &a.contenido {
                Contenido::Texto(t) => std::fs::write(r, t)?,
                Contenido::Recurso { unidad, recurso } => {
                    let b = m.unidades.get(*unidad as usize).and_then(|u| u.recursos.get(*recurso as usize));
                    std::fs::write(r, b.map_or(&[][..], |x| &x.bytes))?
                }
            }
        }
        Ok(())
    }
    pub fn texto(&self, ruta: &str) -> Option<&str> {
        self.archivos.iter().find(|a| a.ruta == ruta).and_then(|a| match &a.contenido {
            Contenido::Texto(t) => Some(t.as_str()),
            _ => None,
        })
    }
}
