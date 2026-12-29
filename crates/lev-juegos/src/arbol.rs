//! Conjunto de archivos del juego.
use lev_paquetes::Clave;
use std::collections::BTreeMap;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub trait Arbol: Sync {
    /// La clave que ha dado el usuario para lo cifrado.
    fn clave(&self) -> Option<&Clave> {
        None
    }
    /// Archivos que no son del conjunto, pero están al lado y se pueden consultar.
    fn vecinos(&self) -> &[String] {
        &[]
    }
    /// Rutas relativas con «/», ordenadas.
    fn rutas(&self) -> &[String];
    fn largo(&self, ruta: &str) -> u64;
    fn leer(&self, ruta: &str) -> Option<Arc<Vec<u8>>>;
    /// Hasta `n` bytes desde `pos`.
    fn trozo(&self, ruta: &str, pos: u64, n: usize) -> Vec<u8> {
        let i = pos as usize;
        self.leer(ruta).map_or(vec![], |b| b.get(i..).map_or(vec![], |b| b[..n.min(b.len())].to_vec()))
    }
}

/// Los mismos archivos, con la clave del usuario.
pub struct ConClave<'a>(pub &'a dyn Arbol, pub Option<Clave>);
impl Arbol for ConClave<'_> {
    fn clave(&self) -> Option<&Clave> {
        self.1.as_ref()
    }
    fn vecinos(&self) -> &[String] {
        self.0.vecinos()
    }
    fn rutas(&self) -> &[String] {
        self.0.rutas()
    }
    fn largo(&self, ruta: &str) -> u64 {
        self.0.largo(ruta)
    }
    fn leer(&self, ruta: &str) -> Option<Arc<Vec<u8>>> {
        self.0.leer(ruta)
    }
    fn trozo(&self, ruta: &str, pos: u64, n: usize) -> Vec<u8> {
        self.0.trozo(ruta, pos, n)
    }
}

/// Carpeta del disco. No sigue enlaces simbólicos. Une las partes `.split0`, `.split1`… que usa Android.
pub struct Carpeta {
    raiz: PathBuf,
    rutas: Vec<String>,
    largos: BTreeMap<String, u64>,
    /// Archivos partidos: número de partes.
    partes: BTreeMap<String, usize>,
}
/// Un juego con más archivos que esto no es creíble.
const MAX_ARCHIVOS: usize = 2_000_000;
impl Carpeta {
    pub fn abrir(raiz: &Path) -> Result<Self, String> {
        let mut largos = BTreeMap::new();
        let mut cola = vec![(raiz.to_path_buf(), String::new())];
        while let Some((d, p)) = cola.pop() {
            let Ok(l) = std::fs::read_dir(&d) else { continue };
            for e in l.flatten() {
                let Ok(t) = e.file_type() else { continue };
                // Las rutas que no son Unicode no se pueden nombrar en el informe ni volver a abrir: se omiten.
                let Some(n) = e.file_name().to_str().map(|n| format!("{p}{n}")) else { continue };
                if t.is_dir() {
                    cola.push((e.path(), n + "/"));
                } else if t.is_file() {
                    largos.insert(n, e.metadata().map_or(0, |m| m.len()));
                }
            }
            if largos.len() > MAX_ARCHIVOS {
                return Err("demasiados archivos".into());
            }
        }
        let mut partes = BTreeMap::new();
        let bases: Vec<String> = largos.keys().filter_map(|k| k.strip_suffix(".split0").map(Into::into)).collect();
        for b in bases.into_iter().filter(|b| !largos.contains_key(b)).collect::<Vec<_>>() {
            let mut total = 0;
            let mut n = 0;
            while let Some(x) = largos.remove(&format!("{b}.split{n}")) {
                total += x;
                n += 1;
            }
            largos.insert(b.clone(), total);
            partes.insert(b, n);
        }
        Ok(Carpeta { raiz: raiz.into(), rutas: largos.keys().cloned().collect(), largos, partes })
    }
}
impl Arbol for Carpeta {
    fn rutas(&self) -> &[String] {
        &self.rutas
    }
    fn largo(&self, ruta: &str) -> u64 {
        self.largos.get(ruta).copied().unwrap_or(0)
    }
    fn leer(&self, ruta: &str) -> Option<Arc<Vec<u8>>> {
        self.largos.get(ruta).filter(|n| **n <= crate::util::TOPE as u64)?;
        let mut v = vec![];
        match self.partes.get(ruta) {
            Some(n) => {
                for k in 0..*n {
                    std::fs::File::open(self.raiz.join(format!("{ruta}.split{k}"))).ok()?.read_to_end(&mut v).ok()?;
                }
            }
            None => v = std::fs::read(self.raiz.join(ruta)).ok()?,
        }
        Some(Arc::new(v))
    }
    fn trozo(&self, ruta: &str, pos: u64, n: usize) -> Vec<u8> {
        if !self.largos.contains_key(ruta) {
            return vec![];
        }
        if self.partes.contains_key(ruta) && pos == 0 && n <= 4096 {
            return std::fs::File::open(self.raiz.join(format!("{ruta}.split0"))).map_or(vec![], |f| inicio(f, n));
        }
        if self.partes.contains_key(ruta) {
            let i = pos as usize;
            return self.leer(ruta).and_then(|b| b.get(i..).map(|b| b[..n.min(b.len())].to_vec())).unwrap_or_default();
        }
        del_disco(&self.raiz.join(ruta), pos, n)
    }
}
pub(crate) fn del_disco(ruta: &Path, pos: u64, n: usize) -> Vec<u8> {
    std::fs::File::open(ruta).and_then(|mut f| f.seek(SeekFrom::Start(pos)).map(|_| f)).map_or(vec![], |f| inicio(f, n))
}
fn inicio(f: std::fs::File, n: usize) -> Vec<u8> {
    let mut v = vec![];
    _ = f.take(n as u64).read_to_end(&mut v);
    v
}

/// Un solo archivo abierto por su cuenta. Los de su carpeta no forman parte de él, pero le dan los datos que guarda fuera.
pub struct Suelto {
    propio: [String; 1],
    /// Su contenido, o dónde está y cuánto ocupa si se va leyendo del disco.
    datos: Result<Arc<Vec<u8>>, (PathBuf, u64)>,
    /// Por su nombre en minúsculas: los juegos hechos en Windows no siempre lo citan igual.
    junto: BTreeMap<String, (PathBuf, u64)>,
    vecinos: Vec<String>,
}
impl Suelto {
    /// Sin leerlo entero: los contenedores de algunos juegos ocupan más que la memoria.
    pub fn en_disco(ruta: &Path) -> Self {
        Self::con(ruta, Err((ruta.into(), std::fs::metadata(ruta).map_or(0, |m| m.len()))))
    }
    pub fn nuevo(ruta: &Path, datos: Vec<u8>) -> Self {
        Self::con(ruta, Ok(Arc::new(datos)))
    }
    fn con(ruta: &Path, datos: Result<Arc<Vec<u8>>, (PathBuf, u64)>) -> Self {
        let nombre = ruta.file_name().map_or("archivo".into(), |n| n.to_string_lossy().into_owned());
        let dir = ruta.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let mut o = Suelto { propio: [nombre.clone()], datos, junto: BTreeMap::new(), vecinos: vec![] };
        for (d, p) in [(dir.to_path_buf(), ""), (dir.join("Resources"), "Resources/")] {
            for e in std::fs::read_dir(d).into_iter().flatten().flatten().take(MAX_ARCHIVOS) {
                let (Ok(t), Some(n)) = (e.file_type(), e.file_name().to_str().map(|n| format!("{p}{n}"))) else { continue };
                if !t.is_file() || n == nombre { continue }
                o.junto.insert(n.to_lowercase(), (e.path(), e.metadata().map_or(0, |m| m.len())));
                o.vecinos.push(n);
            }
        }
        o.vecinos.sort();
        o
    }
    /// Devuelve el archivo, sin copiarlo si nadie más lo tiene.
    pub fn soltar(self) -> (String, Vec<u8>) {
        let [n] = self.propio;
        (n, self.datos.map_or_else(|x| std::fs::read(x.0).unwrap_or_default(), Arc::unwrap_or_clone))
    }
}
impl Arbol for Suelto {
    fn vecinos(&self) -> &[String] {
        &self.vecinos
    }
    fn rutas(&self) -> &[String] {
        &self.propio
    }
    fn largo(&self, ruta: &str) -> u64 {
        if ruta == self.propio[0] { return self.datos.as_ref().map_or_else(|x| x.1, |d| d.len() as u64) }
        self.junto.get(&ruta.to_lowercase()).map_or(0, |x| x.1)
    }
    fn leer(&self, ruta: &str) -> Option<Arc<Vec<u8>>> {
        if ruta == self.propio[0] {
            return match &self.datos {
                Ok(d) => Some(d.clone()),
                Err(x) if x.1 <= crate::util::TOPE as u64 => std::fs::read(&x.0).ok().map(Arc::new),
                Err(_) => None,
            };
        }
        let x = self.junto.get(&ruta.to_lowercase()).filter(|x| x.1 <= crate::util::TOPE as u64)?;
        std::fs::read(&x.0).ok().map(Arc::new)
    }
    fn trozo(&self, ruta: &str, pos: u64, n: usize) -> Vec<u8> {
        if ruta == self.propio[0] {
            return match &self.datos {
                Ok(d) => usize::try_from(pos).ok().and_then(|i| d.get(i..)).map_or(vec![], |b| b[..n.min(b.len())].to_vec()),
                Err(x) => del_disco(&x.0, pos, n),
            };
        }
        self.junto.get(&ruta.to_lowercase()).map_or(vec![], |x| del_disco(&x.0, pos, n))
    }
}

/// Archivos en memoria.
#[derive(Default)]
pub struct Memoria {
    rutas: Vec<String>,
    datos: BTreeMap<String, Arc<Vec<u8>>>,
}
impl Memoria {
    pub fn nueva(archivos: impl IntoIterator<Item = (String, Vec<u8>)>) -> Self {
        let datos: BTreeMap<_, _> = archivos.into_iter().map(|(n, d)| (n, Arc::new(d))).collect();
        Memoria { rutas: datos.keys().cloned().collect(), datos }
    }
    /// Devuelve los archivos, sin copiarlos si nadie más los tiene.
    pub fn soltar(self) -> impl Iterator<Item = (String, Vec<u8>)> {
        self.datos.into_iter().map(|(n, d)| (n, Arc::unwrap_or_clone(d)))
    }
}
impl Arbol for Memoria {
    fn rutas(&self) -> &[String] {
        &self.rutas
    }
    fn largo(&self, ruta: &str) -> u64 {
        self.datos.get(ruta).map_or(0, |d| d.len() as u64)
    }
    fn leer(&self, ruta: &str) -> Option<Arc<Vec<u8>>> {
        self.datos.get(ruta).cloned()
    }
}
