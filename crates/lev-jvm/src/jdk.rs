//! Edición libre: la interfaz pública de Java se lee del JDK de este equipo, sin ejecutarlo, en lugar de ir dentro del
//! programa. Sin JDK se sigue decompilando, con menos tipos.
use crate::{clase, indice, modelo::Clase};
use std::collections::BTreeSet;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

/// El JDK que se usa. `clave` cambia si cambia él.
pub struct Jdk {
    pub carpeta: PathBuf,
    pub version: String,
    pub clave: String,
    clases: PathBuf,
}

static ESTE: LazyLock<Option<Jdk>> = LazyLock::new(|| {
    if let Some(p) = std::env::var_os("LEVIATHAN_JDK") {
        // Quien lo elige manda, también para no usar ninguno: `LEVIATHAN_JDK=`.
        return mira(Path::new(&p));
    }
    mira(&PathBuf::from(std::env::var_os("JAVA_HOME").unwrap_or_default())).or_else(del_camino).or_else(|| {
        habituales().iter().filter_map(|p| mira(p)).max_by_key(|j| (numeros(&j.version), j.carpeta.clone()))
    })
});

pub fn este() -> Option<&'static Jdk> {
    ESTE.as_ref()
}

/// Una frase para quien lee el resultado.
pub fn origen() -> String {
    match este() {
        Some(j) => format!("edición libre: la interfaz de Java sale del JDK {} de este equipo ({})", j.version, j.carpeta.display()),
        None => "edición libre sin JDK: no se conocen los tipos de la biblioteca de Java, así que habrá más conversiones y quizá no recompile. Instale un JDK o indique su carpeta en LEVIATHAN_JDK".into(),
    }
}

/// El índice del JDK del equipo; vacío si no hay o no se puede leer.
pub fn texto() -> String {
    este().and_then(|j| leer(&j.clases).ok()).map(|c| indice::texto(c, &indice::DEL_JDK).1).unwrap_or_default()
}

fn mira(d: &Path) -> Option<Jdk> {
    if d.as_os_str().is_empty() { return None }
    let clases = ["lib/modules", "jre/lib/rt.jar", "lib/rt.jar"].iter().map(|x| d.join(x)).find(|p| p.is_file())?;
    // Una imagen comprimida con jlink no sirve: se prueba con otro JDK.
    if !clases.ends_with("rt.jar") { Imagen::abre(&clases).ok()?; }
    let release = std::fs::read_to_string(d.join("release")).unwrap_or_default();
    let version = release.lines().find_map(|l| l.strip_prefix("JAVA_VERSION=")).map(|v| v.trim_matches('"').to_string()).unwrap_or_else(|| "de versión desconocida".into());
    let m = std::fs::metadata(&clases).ok()?;
    let fecha = m.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?.as_nanos();
    Some(Jdk { clave: format!("{}\n{release}\n{}\n{fecha}", clases.display(), m.len()), carpeta: d.to_path_buf(), version, clases })
}

/// El JDK al que pertenece el `java` que se ejecutaría.
fn del_camino() -> Option<Jdk> {
    let nombre = if cfg!(windows) { "java.exe" } else { "java" };
    std::env::split_paths(&std::env::var_os("PATH")?).find_map(|d| {
        let j = std::fs::canonicalize(d.join(nombre)).ok()?;
        let casa = j.parent()?.parent()?;
        mira(casa).or_else(|| mira(casa.parent()?))
    })
}

fn habituales() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = ["/usr/lib/jvm", "/usr/lib64/jvm", "/usr/java", "/opt/java", "/Library/Java/JavaVirtualMachines"].map(PathBuf::from).into();
    for k in ["ProgramFiles", "LOCALAPPDATA"] {
        if let Some(p) = std::env::var_os(k).map(PathBuf::from) {
            v.extend(["Java", "Eclipse Adoptium", "Microsoft", "Zulu", "Amazon Corretto", "BellSoft", "Programs/Eclipse Adoptium"].map(|x| p.join(x)));
        }
    }
    if let Some(p) = std::env::var_os(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).map(PathBuf::from) {
        v.extend([".jdks", ".sdkman/candidates/java", "Library/Java/JavaVirtualMachines"].map(|x| p.join(x)));
    }
    let mut r = BTreeSet::new();
    for d in v.iter().filter_map(|d| std::fs::read_dir(d).ok()).flatten().flatten() {
        let p = d.path();
        r.extend([p.join("Contents/Home"), p].into_iter().filter_map(|p| std::fs::canonicalize(p).ok()));
    }
    r.into_iter().collect()
}

/// `1.8.0_402` es la 8.
fn numeros(v: &str) -> Vec<u32> {
    let v: Vec<u32> = v.split(|c: char| !c.is_ascii_digit()).filter_map(|x| x.parse().ok()).collect();
    if v.first() == Some(&1) { v[1..].to_vec() } else { v }
}

fn interesa(ruta: &str) -> bool {
    ruta.ends_with(".class") && indice::DEL_JDK.iter().any(|x| ruta.starts_with(x))
}

fn leer(p: &Path) -> Result<Vec<Clase>, String> {
    let datos = if p.ends_with("rt.jar") { de_jar(p)? } else { Imagen::abre(p)?.clases()? };
    // Hilos propios: esto puede ocurrir dentro de uno de rayon, que mientras espera tomaría otra tarea que necesita este índice.
    let n = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8);
    Ok(std::thread::scope(|s| {
        let v: Vec<_> = datos.chunks(datos.len().div_ceil(n).max(1)).map(|t| s.spawn(move || t.iter().filter_map(|b| clase::leer(b).ok()).collect::<Vec<_>>())).collect();
        v.into_iter().flat_map(|h| h.join().unwrap_or_default()).collect()
    }))
}

/// Java 8 y anteriores.
fn de_jar(p: &Path) -> Result<Vec<Vec<u8>>, String> {
    let e = |x: &dyn std::fmt::Display| format!("{}: {x}", p.display());
    let mut z = zip::ZipArchive::new(std::io::BufReader::new(File::open(p).map_err(|x| e(&x))?)).map_err(|x| e(&x))?;
    let mut v = vec![];
    for i in 0..z.len() {
        let f = z.by_index(i).map_err(|x| e(&x))?;
        if !f.name().is_ok_and(|n| interesa(&n)) { continue }
        let mut b = vec![];
        f.take(TOPE).read_to_end(&mut b).map_err(|x| e(&x))?;
        v.push(b);
    }
    Ok(v)
}

/// Ninguna clase del JDK se acerca.
const TOPE: u64 = 64 << 20;

/// `lib/modules` de Java 9 y posteriores: cabecera, tabla de saltos, posiciones de las fichas, fichas, textos y contenidos.
struct Imagen {
    f: File,
    largo: u64,
    fichas: Vec<u32>,
    atributos: Vec<u8>,
    textos: Vec<u8>,
    contenidos: u64,
}

impl Imagen {
    fn abre(p: &Path) -> Result<Imagen, String> {
        Imagen::de(File::open(p).map_err(|x| x.to_string())?).map_err(|x| format!("{}: {x}", p.display()))
    }
    fn de(mut f: File) -> Result<Imagen, String> {
        let largo = f.metadata().map_err(|x| x.to_string())?.len();
        let mut c = [0; 28];
        f.read_exact(&mut c).map_err(|x| x.to_string())?;
        // Cada equipo escribe la suya en su orden de bytes.
        let grande = c[..4] == [0xca, 0xfe, 0xda, 0xda];
        if !grande && c[..4] != [0xda, 0xda, 0xfe, 0xca] { return Err("no es una imagen de módulos".into()) }
        let n = |i: usize| entero(&c[4 * i..4 * i + 4], grande) as u64;
        if n(1) >> 16 != 1 { return Err("versión de la imagen de módulos sin soporte".into()) }
        let (tabla, atr, tex) = (n(4), n(5), n(6));
        let contenidos = 28 + 8 * tabla + atr + tex;
        if contenidos > largo { return Err("imagen de módulos cortada".into()) }
        let mut lee = |n: u64| -> Result<Vec<u8>, String> {
            let mut v = vec![0; n as usize];
            f.read_exact(&mut v).map(|_| v).map_err(|x| x.to_string())
        };
        lee(4 * tabla)?;
        let fichas = lee(4 * tabla)?.chunks_exact(4).map(|x| entero(x, grande)).collect();
        let (atributos, textos) = (lee(atr)?, lee(tex)?);
        let i = Imagen { f, largo, fichas, atributos, textos, contenidos };
        if i.fichas.iter().any(|x| i.ficha(*x).is_some_and(|a| a[COMPRIMIDO] != 0)) { return Err("imagen de módulos comprimida".into()) }
        Ok(i)
    }
    /// Los atributos de una ficha: cada uno, su clase y su largo en un byte y detrás el valor, siempre de mayor a menor.
    fn ficha(&self, d: u32) -> Option<[u64; 8]> {
        let mut a = [0; 8];
        let mut i = d as usize;
        loop {
            let c = *self.atributos.get(i)?;
            let (k, n) = ((c >> 3) as usize, (c & 7) as usize + 1);
            if k == 0 { return Some(a) }
            *a.get_mut(k)? = self.atributos.get(i + 1..i + 1 + n)?.iter().fold(0, |x, b| x << 8 | *b as u64);
            i += 1 + n;
        }
    }
    fn texto(&self, d: u64) -> Option<&str> {
        let t = self.textos.get(usize::try_from(d).ok()?..)?;
        std::str::from_utf8(&t[..t.iter().position(|b| *b == 0)?]).ok()
    }
    fn clases(mut self) -> Result<Vec<Vec<u8>>, String> {
        let mut v: Vec<(u64, u64)> = self.fichas.iter().filter_map(|d| {
            let a = self.ficha(*d)?;
            let ruta = format!("{}/{}.{}", self.texto(a[CARPETA])?, self.texto(a[NOMBRE])?, self.texto(a[EXTENSION])?);
            (interesa(&ruta) && a[LARGO] <= TOPE).then_some((a[POSICION], a[LARGO]))
        }).collect();
        v.sort_unstable();
        v.into_iter().map(|(p, n)| {
            let p = self.contenidos.checked_add(p).filter(|p| p.checked_add(n).is_some_and(|f| f <= self.largo)).ok_or("clase fuera de la imagen de módulos")?;
            let mut b = vec![0; n as usize];
            self.f.seek(SeekFrom::Start(p)).and_then(|_| self.f.read_exact(&mut b)).map_err(|x| x.to_string())?;
            Ok(b)
        }).collect()
    }
}
const CARPETA: usize = 2;
const NOMBRE: usize = 3;
const EXTENSION: usize = 4;
const POSICION: usize = 5;
const COMPRIMIDO: usize = 6;
const LARGO: usize = 7;

fn entero(b: &[u8], grande: bool) -> u32 {
    let b = [b[0], b[1], b[2], b[3]];
    if grande { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }
}

#[cfg(test)]
mod pruebas {
    use super::*;

    #[test]
    fn versiones() {
        assert!(numeros("25.0.5.1") > numeros("21.0.2") && numeros("9") > numeros("1.8.0_402") && numeros("1.8.0_402") > numeros("1.7.0"));
    }

    /// Con el mismo JDK, el índice es el que lleva la edición normal.
    #[test]
    fn mismo_indice() {
        let h = std::env::var_os("LEV_HERRAMIENTAS").map(PathBuf::from).unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../herramientas"));
        let Some(j) = mira(&h.join("jdk")).filter(|j| j.version == "25.0.5.1") else { return eprintln!("PRUEBA OMITIDA: falta el JDK 25.0.5.1 en {}", h.display()) };
        let mut t = String::new();
        flate2::read::DeflateDecoder::new(&include_bytes!("jdk25.idx")[..]).read_to_string(&mut t).unwrap();
        assert!(indice::texto(leer(&j.clases).unwrap(), &indice::DEL_JDK).1 == t);
    }

    /// Una imagen dañada da un error o menos clases, nunca un pánico ni una reserva desmedida.
    #[test]
    fn imagen_danada() {
        let mut b = vec![0xda, 0xda, 0xfe, 0xca];
        for x in [1u32 << 16, 0, 1, 1, 13, 25, 0, 0] { b.extend(x.to_le_bytes()) }
        b.extend([2 << 3, 1, 3 << 3, 11, 4 << 3, 18, 7 << 3, 4, 0, 0, 0, 0, 0]);
        b.extend(b"\0java/lang\0Objeto\0class\0\0");
        b.extend([1, 2, 3, 4]);
        let d = std::env::temp_dir().join(format!("lev-imagen-{}", std::process::id()));
        let abre = |b: &[u8]| { std::fs::write(&d, b).unwrap(); Imagen::abre(&d).and_then(|i| i.clases()) };
        assert_eq!(abre(&b), Ok(vec![vec![1, 2, 3, 4]]));
        for i in 0..b.len() {
            for x in [0, 1, 7, 0x3f, 0x80, 0xff] {
                let mut c = b.clone();
                c[i] = x;
                let _ = abre(&c);
            }
            let _ = abre(&b[..i]);
        }
        std::fs::remove_file(&d).unwrap();
    }
}
