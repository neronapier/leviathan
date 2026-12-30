//! Guarda un análisis completo y lo vuelve a abrir sin repetirlo.
//!
//! En la carpeta de resultados quedan, junto a lo que se entrega al usuario:
//! - `analisis.lev`: los documentos tal como los muestran la ventana y la consola;
//! - `memoria.lev`: lo calculado para cada función (véase `memoria`), que solo hace falta si algo cambia;
//! - `correcciones.json`: lo que ha corregido el usuario. Es lo único que no se puede volver a calcular.
//!
//! Un análisis guardado vale solo si coinciden el contenido del archivo y su nombre, las opciones, el motor (la huella de
//! todo su código, no el número de versión) y los plugins; y si las correcciones son las mismas y los archivos entregados
//! siguen intactos. Si no, se repite: entero, o con lo que recuerde la memoria. Los dos `.lev` empiezan por una cabecera de
//! tamaño fijo con la versión del formato, esa clave y la huella de lo que sigue, así que un archivo cortado, dañado o de
//! otra versión se descarta antes de interpretarlo.
use lev_paquetes::Pega;
use crate::analisis::{analizar, Contenido, Control, Documento, Sesion, Cerrado};
use crate::correcciones::Correcciones;
use crate::memoria::{DePrograma, Memoria, Paso};
use crate::verificar::Opciones;
use anyhow::{Context, Result};
use rayon::prelude::*;
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub const ANALISIS: &str = "analisis.lev";
pub const MEMORIA: &str = "memoria.lev";
const MAGIA: [u8; 8] = *b"LEVIATAN";
/// Cambia con el formato de los archivos. Lo que cambie dentro del motor ya lo dice su huella.
const VERSION: u32 = 2;
const CABECERA: usize = 8 + 4 + 32 + 8 + 32;
/// Los trozos se comprimen en paralelo.
const TROZO: usize = 2 << 20;
/// Huella de todo el código de Leviathan y de cómo se compiló; la calcula `build.rs`.
pub const MOTOR: &str = env!("LEVIATHAN_HUELLA");

type Clave = [u8; 32];

// ---- Archivos ----

/// Escribe el archivo entero o deja el que había: nunca uno a medias.
pub fn escribir_entero(ruta: &Path, b: &[u8]) -> Result<()> {
    let t = ruta.with_file_name(format!(".{}.{}", ruta.file_name().unwrap_or_default().to_string_lossy(), std::process::id()));
    let r = (|| {
        let mut f = std::fs::File::create(&t)?;
        std::io::Write::write_all(&mut f, b)?;
        f.sync_data()?;
        std::fs::rename(&t, ruta)
    })();
    if r.is_err() { let _ = std::fs::remove_file(&t); }
    r.with_context(|| format!("no se pudo escribir {}", ruta.display()))
}

fn empaquetar(clave: &Clave, b: &[u8]) -> Vec<u8> {
    let trozos: Vec<Vec<u8>> = b.par_chunks(TROZO).map(|t| ruzstd::encoding::compress_to_vec(t, ruzstd::encoding::CompressionLevel::Fastest)).collect();
    let mut cuerpo = Vec::with_capacity(trozos.iter().map(|t| t.len() + 4).sum::<usize>() + 8);
    cuerpo.extend((b.len() as u64).to_le_bytes());
    for t in &trozos {
        cuerpo.extend((t.len() as u32).to_le_bytes());
        cuerpo.extend(t);
    }
    let mut r = Vec::with_capacity(CABECERA + cuerpo.len());
    r.extend(MAGIA);
    r.extend(VERSION.to_le_bytes());
    r.extend(clave);
    r.extend((cuerpo.len() as u64).to_le_bytes());
    r.extend(Sha256::digest(&cuerpo));
    r.extend(cuerpo);
    r
}
/// `None` si no es un archivo de esta versión, íntegro y, si se pide, con esa clave.
fn desempaquetar(b: &[u8], clave: Option<&Clave>) -> Option<Vec<u8>> {
    let cab = b.get(..CABECERA)?;
    if cab[..8] != MAGIA || cab[8..12] != VERSION.to_le_bytes() || clave.is_some_and(|c| cab[12..44] != c[..]) { return None }
    let cuerpo = &b[CABECERA..];
    if cab[44..52] != (cuerpo.len() as u64).to_le_bytes() || cab[52..] != Sha256::digest(cuerpo)[..] { return None }
    let total = usize::try_from(u64::from_le_bytes(cuerpo.get(..8)?.try_into().ok()?)).ok()?;
    let (mut trozos, mut r) = (vec![], &cuerpo[8..]);
    while !r.is_empty() {
        let n = u32::from_le_bytes(r.get(..4)?.try_into().ok()?) as usize;
        trozos.push(r.get(4..4usize.checked_add(n)?)?);
        r = &r[4 + n..];
    }
    if trozos.len() != total.div_ceil(TROZO) { return None }
    let v: Vec<Vec<u8>> = trozos.par_iter().map(|t| {
        let mut v = vec![];
        ruzstd::decoding::StreamingDecoder::new(*t).ok()?.take(TROZO as u64 + 1).read_to_end(&mut v).ok()?;
        Some(v)
    }).collect::<Option<_>>()?;
    let v = v.concat();
    (v.len() == total).then_some(v)
}
fn leer<T>(ruta: &Path, clave: Option<&Clave>, de: impl FnOnce(&[u8]) -> Option<T>) -> Option<T> {
    let b = std::fs::read(ruta).ok()?;
    // La huella ya descarta lo dañado; esto, un fallo de quien lo escribió.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| de(&desempaquetar(&b, clave)?))).ok()?
}
fn de_postcard<T: DeserializeOwned>(b: &[u8]) -> Option<T> {
    postcard::from_bytes(b).ok()
}

// ---- Clave ----

/// Un archivo se lee entero en memoria: uno que no cabe se dice, no se intenta. Los contenedores de Unreal se leen por partes.
const MAXIMO: u64 = 4 << 30;
/// Comprueba que el archivo se puede abrir, antes de leerlo.
pub fn admite(ruta: &Path) -> Result<()> {
    let m = std::fs::metadata(ruta).map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => anyhow::anyhow!("no existe {}", ruta.display()),
        std::io::ErrorKind::PermissionDenied => anyhow::anyhow!("no hay permiso para leer {}", ruta.display()),
        _ => anyhow::anyhow!("no se pudo leer {}: {e}", ruta.display()),
    })?;
    // Una tubería o un dispositivo no acabarían nunca.
    if !m.is_dir() && !m.is_file() { anyhow::bail!("{} no es un archivo ni una carpeta", ruta.display()) }
    if m.is_file() && m.len() > MAXIMO && lev_juegos::unreal::suelto::reconocer(ruta).is_none() { anyhow::bail!("ocupa {:.1} GB y el máximo es de {} GB. Si es de un juego o de un paquete, extráelo y abre su carpeta", m.len() as f64 / (1u64 << 30) as f64, MAXIMO >> 30) }
    Ok(())
}
/// Huella de un archivo, sin tenerlo entero en memoria.
pub fn huella(ruta: &Path) -> Result<String> {
    admite(ruta)?;
    let h = huella_de(ruta).with_context(|| format!("no se pudo leer {}", ruta.display()))?;
    Ok(h.iter().map(|b| format!("{b:02x}")).collect())
}
fn huella_de(p: &Path) -> std::io::Result<Clave> {
    let mut f = std::fs::File::open(p)?;
    let (mut h, mut b) = (Sha256::new(), vec![0; 1 << 20]);
    loop {
        match f.read(&mut b)? {
            0 => return Ok(h.finalize().into()),
            n => h.update(&b[..n]),
        }
    }
}
/// Archivos de una carpeta y de las que contiene, en orden.
fn archivos(d: &Path) -> Vec<PathBuf> {
    fn mira(d: &Path, v: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
            match e.file_type() {
                Ok(t) if t.is_dir() => mira(&e.path(), v),
                Ok(_) => v.push(e.path()),
                _ => {}
            }
        }
    }
    let mut v = vec![];
    mira(d, &mut v);
    v.sort();
    v
}
fn carpeta(h: &mut Sha256, d: &Path) {
    let v = archivos(d);
    // Uno ilegible cuenta como tal: si mañana se puede leer, el análisis cambia.
    let hs: Vec<Option<Clave>> = v.par_iter().map(|p| huella_de(p).ok()).collect();
    for (p, x) in v.iter().zip(hs) {
        campo(h, p.strip_prefix(d).unwrap_or(p).as_os_str().as_encoded_bytes());
        campo(h, x.as_ref().map_or(b"ilegible", |x| &x[..]));
    }
    campo(h, b"fin");
}
fn campo(h: &mut Sha256, b: &[u8]) {
    h.update((b.len() as u64).to_le_bytes());
    h.update(b);
}
/// De qué depende un análisis entero, aparte de las correcciones.
pub fn clave(ruta: &Path, op: &Opciones) -> Result<Clave> {
    let mut h = Sha256::new();
    campo(&mut h, MOTOR.as_bytes());
    let Opciones { entradas, min_validas, min_cobertura, saturar, demostrar, bruto, clave: _ } = op;
    campo(&mut h, format!("{entradas} {min_validas} {:x} {saturar} {demostrar} {:?}", min_cobertura.to_bits(), bruto).as_bytes());
    #[cfg(feature = "libre")]
    campo(&mut h, lev_jvm::jdk::este().map_or("", |j| &j.clave).as_bytes());
    // El nombre aparece en lo que se entrega.
    campo(&mut h, ruta.file_name().unwrap_or_default().as_encoded_bytes());
    if ruta.is_dir() {
        carpeta(&mut h, ruta);
    } else {
        campo(&mut h, &huella_de(ruta).with_context(|| format!("no se pudo leer {}", ruta.display()))?);
    }
    carpeta(&mut h, &crate::motores::PLUGINS.carpeta);
    Ok(h.finalize().into())
}

// ---- Documentos ----

#[derive(Serialize)]
struct PorGuardar<'a> {
    de: Lugar,
    /// Tal como se pidieron, y sin lo que no se pudo poner.
    correcciones: [Clave; 2],
    cifrado: Cifrado,
    docs: &'a [Documento],
}
#[derive(Deserialize)]
struct Guardado {
    de: Lugar,
    correcciones: [Clave; 2],
    cifrado: Cifrado,
    docs: Vec<Documento>,
}
/// Lo único que se guarda de una clave: si hizo falta y si queda algo sin abrir. Nunca ella, ni nada que salga de ella.
#[derive(Serialize, Deserialize, Clone, Copy, Default)]
struct Cifrado { con_clave: bool, queda: bool }
/// Dónde estaba todo: se puede haber movido.
#[derive(Serialize, Deserialize)]
struct Lugar {
    ruta: PathBuf,
    salida: PathBuf,
    /// Lo que se entregó, desde la carpeta de resultados, y su huella.
    archivos: Vec<(PathBuf, Clave)>,
}
fn huella_correcciones(c: &Correcciones) -> Clave {
    Sha256::digest(serde_json::to_vec(&(&c.programas, &c.gestionados)).unwrap_or_default()).into()
}
/// Las mismas correcciones sin lo que no se ha podido poner: el resultado es el mismo.
fn sin_rechazos(mut c: Correcciones, docs: &[Documento]) -> Correcciones {
    for d in docs {
        if let Contenido::Fuentes(s) = &d.contenido && let Some(m) = c.gestionados.get_mut(&s.huella) { for (i, _) in &s.rechazos { m.remove(i); } }
    }
    c.gestionados.retain(|_, m| !m.is_empty());
    c
}
/// Los archivos que ha dejado un análisis.
fn entregados(docs: &[Documento], salida: &Path) -> Vec<(PathBuf, Clave)> {
    let mut v = vec![];
    for d in docs {
        match &d.contenido {
            Contenido::Nativo { .. } => v.extend([d.dir.join("informe.json"), d.dir.join(format!("{}.c", d.nombre))]),
            Contenido::Fuentes(_) => v.extend(archivos(&d.dir.join("fuentes"))),
            Contenido::Recursos(r) => v.extend(r.iter().flat_map(|r| r.original.iter().chain(&r.abiertos)).cloned().chain([d.dir.join("recursos.json")])),
            Contenido::Proyecto { proyecto, .. } => v.extend(proyecto.archivos.iter().map(|a| d.dir.join(&a.ruta)).chain([salida.join("proyecto.json")])),
            Contenido::Fallo(_) => {}
        }
    }
    v.par_iter().filter_map(|p| Some((p.strip_prefix(salida).ok()?.to_path_buf(), huella_de(p).ok()?))).collect()
}
fn intactos(v: &[(PathBuf, Clave)], salida: &Path) -> bool {
    v.par_iter().all(|(p, h)| huella_de(&salida.join(p)).is_ok_and(|x| x == *h))
}
/// Quita lo que entregó el análisis anterior y este ya no, salvo lo que el usuario haya tocado.
fn quitar_viejos(antes: &[(PathBuf, Clave)], ahora: &[(PathBuf, Clave)], salida: &Path) {
    let quedan: std::collections::HashSet<&Path> = ahora.iter().map(|x| x.0.as_path()).collect();
    for (p, h) in antes.iter().filter(|x| !quedan.contains(x.0.as_path()) && x.0.components().all(|c| matches!(c, std::path::Component::Normal(_)))) {
        let a = salida.join(p);
        if huella_de(&a).is_ok_and(|x| x == *h) && std::fs::remove_file(&a).is_ok() {
            // Solo las carpetas que se han quedado vacías: `remove_dir` no borra otra cosa.
            let mut d = a.parent();
            while let Some(x) = d.filter(|x| *x != salida && x.starts_with(salida)) {
                if std::fs::remove_dir(x).is_err() { break }
                d = x.parent();
            }
        }
    }
}
/// Pone las rutas de un análisis guardado en su sitio de ahora.
fn mudar(g: &mut Guardado, ruta: &Path, salida: &Path) {
    let cambia = |p: &mut PathBuf, de: &Path, a: &Path| if let Ok(r) = p.strip_prefix(de) { *p = if r.as_os_str().is_empty() { a.into() } else { a.join(r) } };
    let de = &g.de;
    for d in &mut g.docs {
        cambia(&mut d.origen, &de.ruta, ruta);
        cambia(&mut d.dir, &de.salida, salida);
        match &mut d.contenido {
            Contenido::Recursos(v) => v.iter_mut().flat_map(|r| r.original.iter_mut().chain(&mut r.abiertos)).for_each(|p| cambia(p, &de.salida, salida)),
            Contenido::Proyecto { programas, .. } => programas.iter_mut().for_each(|p| cambia(p, &de.salida, salida)),
            _ => {}
        }
    }
}

// ---- Uso ----

pub struct Abierto {
    /// El último es el proyecto, si se pudo reconstruir.
    pub docs: Vec<Documento>,
    /// Se ha leído del disco tal como estaba.
    pub guardado: bool,
    /// Funciones cuyo C, nivel o demostración se ha tenido que calcular.
    pub calculadas: usize,
    /// Funciones que se han vuelto a mirar para deducir las firmas.
    pub miradas: usize,
    pub avisos: Vec<String>,
    /// Queda algo cifrado, y por qué no se ha abierto.
    pub pega: Option<Pega>,
}

impl Abierto {
    /// Lo que se sabe de todo lo abierto.
    pub fn grafo(&self) -> Option<&lev_comun::grafo::Grafo> {
        self.docs.iter().find_map(|d| if let Contenido::Proyecto { grafo, .. } = &d.contenido { Some(&**grafo) } else { None })
    }
}

/// Abre un programa: del disco si lo guardado vale, y si no, analizándolo. Con `repetir` no se usa nada de lo guardado.
pub fn abrir(ruta: &Path, salida: &Path, op: &Opciones, repetir: bool, ctl: &Control) -> Result<Abierto> {
    admite(ruta)?;
    ctl.fijar("Comprobando si ya se analizó", 0)?;
    let clave = clave(ruta, op)?;
    let (cor, aviso) = Correcciones::cargar(salida);
    let mut avisos: Vec<String> = aviso.into_iter().collect();
    let hc = huella_correcciones(&cor);
    let viejo = salida.join(ANALISIS);
    // Si lo guardado salió de una clave que quizá no era, con una clave se repite: puede que ahora sea la buena.
    let mut dudoso = false;
    let guardado = leer(&viejo, Some(&clave), |b| {
        dudoso = op.clave.is_some() && memchr::memmem::find(b, lev_paquetes::clave::DUDOSO.as_bytes()).is_some();
        de_postcard::<Guardado>(b)
    });
    let era = guardado.as_ref().map(|g| g.cifrado).unwrap_or_default();
    // Con una clave nueva se repite solo si quedaba algo por abrir.
    if !repetir && !(op.clave.is_some() && era.queda) && !dudoso && let Some(mut g) = guardado.filter(|g| g.correcciones.contains(&hc) && intactos(&g.de.archivos, salida))
        && g.docs.iter_mut().all(|d| if let Contenido::Proyecto { grafo, .. } = &mut d.contenido { grafo.indexar() } else { true }) {
        ctl.comprobar()?;
        mudar(&mut g, ruta, salida);
        return Ok(Abierto { docs: g.docs, guardado: true, calculadas: 0, miradas: 0, avisos, pega: era.queda.then_some(Pega::Falta) });
    }
    if era.con_clave && op.clave.is_none() {
        return Err(Cerrado { pega: Pega::Falta, texto: format!("{}: para volver a analizarlo hace falta otra vez su clave, que no se guarda", ruta.file_name().unwrap_or_default().to_string_lossy()) }.into());
    }
    let memoria = (!repetir).then(|| leer(&salida.join(MEMORIA), Some(&clave), leer_memoria)).flatten().unwrap_or_default();
    ctl.poner_sesion(Sesion { memoria, correcciones: cor });
    let docs = analizar(ruta, salida, op, ctl)?;
    let pega = ctl.pega();
    let cifrado = Cifrado { con_clave: op.clave.is_some(), queda: pega.is_some() };
    if cifrado.con_clave { avisos.push(format!("lo descifrado queda sin cifrar en {}: borra esa carpeta cuando no te haga falta", salida.display())) }
    let antes = leer(&viejo, None, |b| Some(postcard::take_from_bytes::<Lugar>(b).ok()?.0)).map_or(vec![], |x| x.archivos);
    let archivos = entregados(&docs, salida);
    quitar_viejos(&antes, &archivos, salida);
    // Sin poder guardar, el análisis sigue valiendo.
    ctl.fijar("Guardando el análisis", 0)?;
    let por = PorGuardar { de: Lugar { ruta: ruta.into(), salida: salida.into(), archivos }, correcciones: [hc, huella_correcciones(&sin_rechazos(ctl.sesion().correcciones.clone(), &docs))], cifrado, docs: &docs };
    let r = postcard::to_allocvec(&por).map_err(anyhow::Error::from).and_then(|b| escribir_entero(&viejo, &empaquetar(&clave, &b)))
        .and_then(|_| guardar_memoria(&ctl.sesion().memoria)).and_then(|b| escribir_entero(&salida.join(MEMORIA), &empaquetar(&clave, &b)));
    avisos.extend(r.err().map(|e| format!("el análisis no se ha podido guardar y habrá que repetirlo: {e:#}")));
    let mut hechas = std::collections::HashSet::new();
    let mut miradas = std::collections::HashSet::new();
    for (h, m) in ctl.sesion().memoria.0.read().unwrap_or_else(|e| e.into_inner()).iter() {
        for (d, p) in m.repetidas() {
            if p == Paso::Resumen { &mut miradas } else { &mut hechas }.insert((h.clone(), d));
        }
    }
    Ok(Abierto { docs, guardado: false, calculadas: hechas.len(), miradas: miradas.len(), avisos, pega })
}
fn guardar_memoria(m: &Memoria) -> Result<Vec<u8>> {
    let t: BTreeMap<String, Vec<u8>> = m.0.read().unwrap_or_else(|e| e.into_inner()).iter().map(|(h, m)| Ok((h.clone(), m.guardar()?))).collect::<Result<_, postcard::Error>>()?;
    Ok(postcard::to_allocvec(&t)?)
}
fn leer_memoria(b: &[u8]) -> Option<Memoria> {
    let t: BTreeMap<String, Vec<u8>> = de_postcard(b)?;
    Some(Memoria(std::sync::RwLock::new(t.into_iter().map(|(h, b)| Some((h, Arc::new(DePrograma::leer(&b)?)))).collect::<Option<_>>()?)))
}

/// Cambia las correcciones guardadas. Se aplican al volver a abrir el programa.
pub fn corregir(salida: &Path, cambia: impl FnOnce(&mut Correcciones) -> Result<(), String>) -> Result<(), String> {
    let (mut c, aviso) = Correcciones::cargar(salida);
    if let Some(a) = aviso { return Err(a) }
    cambia(&mut c)?;
    c.guardar(salida)
}
#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn un_archivo_danado_se_descarta() {
        let (clave, otra) = ([7; 32], [8; 32]);
        let b: Vec<u8> = (0..5_000_000u32).map(|k| (k.wrapping_mul(k) >> 7) as u8).collect();
        let a = empaquetar(&clave, &b);
        assert_eq!(desempaquetar(&a, Some(&clave)).as_ref(), Some(&b));
        assert!(desempaquetar(&a, Some(&otra)).is_none());
        assert_eq!(desempaquetar(&empaquetar(&clave, &[]), None), Some(vec![]));
        for n in (0..200).chain((0..a.len()).step_by(a.len() / 50)) { assert!(desempaquetar(&a[..n], None).is_none(), "cortado en {n}") }
        for k in (0..12).chain(44..200).chain((0..a.len()).step_by(a.len() / 50)).filter(|k| !(12..44).contains(k)) {
            let mut c = a.clone();
            c[k] ^= 1 << (k % 8);
            assert!(desempaquetar(&c, None).is_none(), "cambiado en {k}");
        }
    }
}
