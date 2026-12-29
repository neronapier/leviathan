//! Reconoce y abre paquetes, instaladores, imágenes de disco y ejecutables que envuelven otros
//! archivos. Todo en memoria: no escribe en disco ni ejecuta nada.
//!
//! La entrada es hostil por principio: las rutas se sanean, los tamaños se comprueban antes de
//! reservar memoria y la extracción tiene un tope de bytes y de entradas.
#![forbid(unsafe_code)]

mod apfs;
mod cab;
pub mod clave;
mod dmg;
mod envoltorios;
mod hfs;
mod iso;
mod mpq;
mod msi_;
mod rpm;
mod siete;
mod squash;
mod tar;
mod upx;
mod util;
mod zip;

pub use clave::{Clave, Pega};
pub use mpq::NOMBRES as NOMBRES_MPQ;
use util::Salida;

#[derive(Clone, Debug, PartialEq)]
pub struct Entrada {
    /// Relativa, con «/», sin componentes «..» y única dentro del resultado.
    pub ruta: String,
    pub datos: Vec<u8>,
}

#[derive(Clone, Copy, Debug)]
pub struct Limites {
    /// Bytes en total, contando los pasos intermedios.
    pub bytes: u64,
    pub entradas: usize,
}
impl Default for Limites {
    fn default() -> Self {
        Limites { bytes: 4 << 30, entradas: 300_000 }
    }
}

#[derive(Debug, Default)]
pub struct Abierto {
    pub formato: &'static str,
    pub entradas: Vec<Entrada>,
    /// Lo que no se pudo extraer o se cambió: el resultado puede ser parcial.
    pub avisos: Vec<String>,
    /// Hay partes cifradas que no se abrieron, y por qué.
    pub clave: Option<Pega>,
}
/// Por qué no se abrió. `clave` distingue que falte, o no sea esa, de lo demás.
#[derive(Clone, Debug, PartialEq)]
pub struct Fallo { pub texto: String, pub clave: Option<Pega> }
impl std::fmt::Display for Fallo {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.texto) }
}

type Reconoce = fn(&[u8]) -> bool;
type Abre = fn(&[u8], &mut Salida) -> Result<(), String>;

/// De más a menos específico: un AppImage también es un ELF, y un APK, un ZIP.
const FORMATOS: &[(&str, Reconoce, Abre)] = &[
    ("Paquete DEB", tar::es_deb, tar::abrir_deb),
    ("Paquete RPM", rpm::es, rpm::abrir),
    ("Imagen DMG", dmg::es, dmg::abrir),
    ("AppImage", squash::es_appimage, squash::abrir),
    ("PyInstaller", envoltorios::es_pyinstaller, envoltorios::abrir_pyinstaller),
    (".NET de un solo archivo", envoltorios::es_dotnet, envoltorios::abrir_dotnet),
    ("UPX", upx::es, upx::abrir),
    ("Mach-O universal", envoltorios::es_universal, envoltorios::abrir_universal),
    ("APK", zip::es_apk, zip::abrir),
    ("JAR", zip::es_jar, zip::abrir),
    ("ZIP", zip::es, zip::abrir),
    ("7-Zip", siete::es, siete::abrir),
    ("Instalador MSI", msi_::es, msi_::abrir),
    ("Cabinet", cab::es, cab::abrir),
    ("GZIP", tar::es_gz, tar::abrir_gz),
    ("XZ", tar::es_xz, tar::abrir_xz),
    ("Zstandard", tar::es_zst, tar::abrir_zst),
    ("BZIP2", tar::es_bz2, tar::abrir_bz2),
    ("Cifrado con OpenSSL (enc)", clave::es_openssl, clave::abrir_openssl),
    ("Electron (asar)", envoltorios::es_asar, envoltorios::abrir_asar),
    ("Biblioteca estática (ar)", tar::es_ar, tar::abrir_ar),
    ("CPIO", tar::es_cpio, tar::abrir_cpio),
    ("TAR", tar::es, tar::abrir),
    ("SquashFS", squash::es, squash::abrir),
    ("Mapa de Warcraft III", mpq::es_mapa, mpq::abrir),
    ("MPQ", mpq::es, mpq::abrir),
    ("ISO 9660", iso::es, iso::abrir),
    ("Volumen HFS+", hfs::es, hfs::abrir),
    ("Contenedor APFS", apfs::es, apfs::abrir),
];

/// Nombre del formato, según el contenido.
pub fn reconocer(bytes: &[u8]) -> Option<&'static str> {
    FORMATOS.iter().find(|f| f.1(bytes)).map(|f| f.0)
}

/// Extrae el contenido. Los avisos de una extracción parcial solo los da [`abrir_con`].
pub fn abrir(bytes: &[u8]) -> Result<Vec<Entrada>, String> {
    abrir_con(bytes, Limites::default()).map(|a| a.entradas)
}

/// Como [`abrir`], con límites propios y con los avisos.
pub fn abrir_con(bytes: &[u8], limites: Limites) -> Result<Abierto, String> {
    abrir_con_clave(bytes, limites, None).map_err(|e| e.texto)
}

/// Como [`abrir_con`], con la clave que haya dado el usuario para lo que esté cifrado.
pub fn abrir_con_clave(bytes: &[u8], limites: Limites, clave: Option<&Clave>) -> Result<Abierto, Fallo> {
    let (formato, _, f) = FORMATOS.iter().find(|f| f.1(bytes)).ok_or(Fallo { texto: "no es un paquete reconocido".into(), clave: None })?;
    let mut s = Salida::nueva(limites, clave.cloned());
    util::protegido(|| f(bytes, &mut s)).map_err(|e| Fallo { texto: format!("{formato}: {e}"), clave: Pega::de(&e) })?;
    let (entradas, avisos, clave) = s.terminar();
    if entradas.is_empty() && !avisos.is_empty() {
        return Err(Fallo { texto: format!("{formato}: {}", avisos.join("; ")), clave });
    }
    Ok(Abierto { formato, entradas, avisos, clave })
}
