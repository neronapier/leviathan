//! Reconoce recursos por su contenido, los describe y, cuando se puede, los pasa a un formato abierto.
//! Todo en memoria: no escribe en disco ni ejecuta nada, y trata la entrada como hostil.
#![forbid(unsafe_code)]

mod bases;
mod bc6;
mod fuente;
mod imagen;
mod malla;
mod medios;
mod pe;
mod sombra;
mod sqlite;
pub mod textura;
mod util;
mod warcraft;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Clase {
    Imagen,
    Audio,
    Video,
    Fuente,
    Textura,
    Malla,
    Sombreador,
    BaseDeDatos,
    RecursosPe,
}

/// Archivo derivado del recurso. `ruta` es relativa, con «/» y sin «..».
#[derive(Clone, Debug, PartialEq)]
pub struct Derivado {
    pub ruta: String,
    pub datos: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Recurso {
    pub formato: &'static str,
    pub clase: Clase,
    /// Pares (nombre, valor) en el orden en que aparecen en el recurso.
    pub metadatos: Vec<(String, String)>,
    /// El mismo contenido en formatos abiertos. Vacío si el original ya lo es o si no se sabe convertir.
    pub abiertos: Vec<Derivado>,
    /// Lo que no se pudo interpretar.
    pub notas: Vec<String>,
}
impl Recurso {
    /// Primer metadato con ese nombre.
    pub fn dato(&self, nombre: &str) -> Option<&str> {
        self.metadatos.iter().find(|m| m.0 == nombre).map(|m| &m.1[..])
    }
    fn meta(&mut self, n: impl Into<String>, v: impl ToString) {
        self.metadatos.push((n.into(), v.to_string()));
    }
    fn abierto(&mut self, ruta: impl Into<String>, datos: impl Into<Vec<u8>>) {
        self.abiertos.push(Derivado { ruta: ruta.into(), datos: datos.into() });
    }
    fn nota(&mut self, n: impl Into<String>) {
        // Un recurso dañado podría repetir la misma queja millones de veces.
        if self.notas.len() < 200 {
            self.notas.push(n.into());
        }
    }
}

type Abre = fn(&[u8], &mut Recurso) -> util::Res<()>;
/// Lo que devuelve cada familia: nombre, clase e intérprete.
type Formato = (&'static str, Clase, Abre);

fn formato(b: &[u8]) -> Option<Formato> {
    // Las firmas más largas y específicas, primero.
    [sombra::formato, sqlite::formato, bases::formato, textura::formato, warcraft::formato, fuente::formato, malla::formato, imagen::formato, medios::formato, pe::formato]
        .iter()
        .find_map(|f| f(b))
}

/// Nombre del formato, según el contenido.
pub fn reconocer(bytes: &[u8]) -> Option<&'static str> {
    formato(bytes).map(|f| f.0)
}

pub fn interpretar(bytes: &[u8]) -> Result<Recurso, String> {
    interpretar_con(bytes, &|_| None)
}

/// Como [`interpretar`], para recursos repartidos en varios archivos (glTF): `vecino` da el contenido
/// de otro archivo por la ruta relativa que aparece en este. Quien la implemente debe acotarla a su carpeta.
pub fn interpretar_con(bytes: &[u8], vecino: &dyn Fn(&str) -> Option<Vec<u8>>) -> Result<Recurso, String> {
    let (nombre, clase, abre) = formato(bytes).ok_or("no es un recurso reconocido")?;
    let mut r = Recurso { formato: nombre, clase, metadatos: vec![], abiertos: vec![], notas: vec![] };
    util::protegido(|| if nombre == "glTF" { malla::gltf(bytes, &[], vecino, &mut r) } else { abre(bytes, &mut r) }).map_err(|e| format!("{nombre}: {e}"))?;
    Ok(r)
}
