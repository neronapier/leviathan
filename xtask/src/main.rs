//! Genera los instalables de Leviathan desde un commit.
//!
//!     cargo run --release --manifest-path xtask/Cargo.toml -- todo [--edicion normal|libre] [--commit HEAD] [--trabajo CARPETA] [--salida CARPETA] [--hilos N]
//!
//! `linux` y `windows` hacen solo esa parte; `mac` se ejecuta en un Mac con las herramientas de Apple ya instaladas.
//! La edición libre se compila con la característica `libre`: solo lleva datos de licencia permisiva y origen claro.
//! Hacen falta git, curl, tar y rustup, y para el instalador de Windows además python3, un compilador de C++ y zlib.
//! Lo demás se baja de su sitio oficial, con versión y suma fijas, a la carpeta de trabajo. No firma ni publica nada.
mod envoltorio;
mod herramientas;
mod icono;
mod licencias;
mod linux;
mod mac;
mod windows;

use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct Obra {
    /// Árbol del commit, sin nada de la carpeta de trabajo de quien lo genera.
    pub fuente: PathBuf,
    pub trabajo: PathBuf,
    pub salida: PathBuf,
    pub version: String,
    pub commit: String,
    /// Fecha del commit: es la de todos los archivos, para que el mismo commit dé los mismos instalables.
    pub fecha: u64,
    hilos: String,
    pub libre: bool,
}

pub fn ejecuta(c: &mut Command) -> Result<()> {
    let s = c.status().with_context(|| format!("no se pudo ejecutar {:?}", c.get_program()))?;
    ensure!(s.success(), "{:?} terminó con {s}", c.get_program());
    Ok(())
}
pub fn con<T>(p: &Path, f: impl FnOnce(std::fs::File) -> Result<T>) -> Result<T> {
    std::fs::File::open(p).map_err(Into::into).and_then(f).with_context(|| p.display().to_string())
}
pub fn suma(p: &Path) -> Result<String> {
    con(p, |mut f| {
        let mut h = Sha256::new();
        let mut b = vec![0; 1 << 20];
        loop {
            let n = std::io::Read::read(&mut f, &mut b)?;
            if n == 0 { break }
            h.update(&b[..n]);
        }
        Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
    })
}
fn texto(c: &mut Command) -> Result<String> {
    let o = c.output().with_context(|| format!("no se pudo ejecutar {:?}", c.get_program()))?;
    ensure!(o.status.success(), "{:?}: {}", c.get_program(), String::from_utf8_lossy(&o.stderr));
    Ok(String::from_utf8(o.stdout)?.trim().into())
}

/// Lo que cambia de un sistema a otro al compilar.
#[derive(Default)]
pub struct Enlace {
    /// Destino para zig; vacío, el enlazador del sistema.
    pub zig: &'static str,
    pub extra: Vec<String>,
    pub entorno: Vec<(&'static str, String)>,
}

/// Lo que se instala: la aplicación y, junto a ella, el programa que lleva la IA, que es un proyecto de cargo aparte.
#[derive(Clone, Copy)]
pub enum Programa { Leviathan, Ia }
impl Programa {
    fn carpeta(self) -> &'static str { match self { Self::Leviathan => ".", Self::Ia => "crates/lev-ia" } }
    fn nombre(self) -> &'static str { match self { Self::Leviathan => "leviathan", Self::Ia => "leviathan-ia" } }
}

impl Obra {
    /// Un archivo de `xtask/datos`, con la versión y el commit en su sitio.
    pub fn dato(&self, n: &str) -> Result<String> {
        let t = std::fs::read_to_string(self.fuente.join("xtask/datos").join(n)).with_context(|| n.to_owned())?;
        Ok(t.replace("@VERSION@", &self.version).replace("@COMMIT@", &self.commit).replace("@EDICION@", if self.libre { ", edición libre" } else { "" }))
    }
    /// Nombre de los instalables y del paquete.
    pub fn nombre(&self) -> &'static str {
        if self.libre { "leviathan-libre" } else { "leviathan" }
    }
    pub fn leeme(&self, sistema: &str) -> Result<String> {
        Ok(self.dato(&format!("LEEME-{sistema}.txt"))? + &if self.libre { self.dato("LEEME-libre.txt")? } else { String::new() })
    }
    pub fn licencias(&self, cargo: &Path, destino: &str) -> Result<String> {
        let e = if self.libre { "libre" } else { "normal" };
        let propias = self.dato("LICENCIAS.txt")?.replace("@DATOS@", &self.dato(&format!("LICENCIAS-{e}.txt"))?);
        let d = self.fuente.join("xtask/datos/licencias");
        licencias::lista(cargo, &[Programa::Leviathan, Programa::Ia].map(|p| self.fuente.join(p.carpeta())), destino, &propias, &[&d, &d.join(e)])
    }
    /// Carpeta nueva para montar un instalable.
    pub fn montaje(&self, n: &str) -> Result<PathBuf> {
        let d = self.trabajo.join("montaje").join(format!("{}-{}", n, std::process::id()));
        std::fs::create_dir_all(&d)?;
        Ok(d)
    }
    /// Compila uno de los programas para un destino y devuelve dónde queda.
    pub fn compila(&self, que: Programa, cargo: &Path, destino: &str, e: Enlace) -> Result<PathBuf> {
        println!("Compilando {} para {destino}", que.nombre());
        let papeles = self.trabajo.join("papeles");
        std::fs::create_dir_all(&papeles)?;
        let yo = std::env::current_exe()?;
        let papel = |n: &str| -> Result<PathBuf> {
            let p = papeles.join(n);
            if p.is_symlink() { std::fs::remove_file(&p)? }
            std::os::unix::fs::symlink(&yo, &p)?;
            Ok(p)
        };
        let casa = std::env::var_os("CARGO_HOME").map(PathBuf::from).or_else(|| Some(PathBuf::from(std::env::var_os("HOME")?).join(".cargo"))).context("falta HOME")?;
        let objetos = self.trabajo.join("target");
        let rutas = [(self.fuente.as_path(), "/leviathan"), (&casa, "/cargo"), (&objetos, "/target"), (&self.trabajo, "/trabajo")];
        let mut c = Command::new(cargo);
        // Las opciones de quien lo genera no deben cambiar el resultado, ni las bibliotecas del cargo que ejecuta esto usarse
        // con el rustc fijado.
        for (k, _) in std::env::vars_os() {
            let t = k.to_string_lossy();
            if t.starts_with("CARGO_") && t != "CARGO_HOME" || t.starts_with("RUST") || t.ends_with("LIBRARY_PATH") { c.env_remove(&k); }
        }
        let bin = cargo.parent().context("cargo sin carpeta")?;
        let camino = std::env::join_paths(std::iter::once(bin.to_path_buf()).chain(std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())))?;
        c.current_dir(self.fuente.join(que.carpeta()))
            .env("PATH", camino)
            .env("RUSTC", bin.join("rustc"))
            .env("CARGO_TARGET_DIR", &objetos)
            .env("CARGO_INCREMENTAL", "0")
            .env("CARGO_PROFILE_RELEASE_STRIP", "symbols")
            .env("RUSTC_WRAPPER", papel(envoltorio::RUSTC)?)
            .env(envoltorio::RUTAS, rutas.map(|(d, a)| format!("{}={a}", d.display())).join("\n"))
            .env("SOURCE_DATE_EPOCH", self.fecha.to_string())
            .envs(e.entorno);
        if !e.zig.is_empty() {
            c.env(format!("CARGO_TARGET_{}_LINKER", destino.replace('-', "_").to_uppercase()), papel(&format!("{}{}", envoltorio::ENLAZA, e.zig))?);
            c.env(envoltorio::ZIG, herramientas::zig(&self.trabajo)?);
            c.env("ZIG_GLOBAL_CACHE_DIR", self.trabajo.join("zig-cache")).env("ZIG_LOCAL_CACHE_DIR", self.trabajo.join("zig-cache"));
        }
        c.args(["rustc", "--release", "--locked", "--bin", que.nombre(), "--target", destino, "-j", &self.hilos]);
        if self.libre && matches!(que, Programa::Leviathan) { c.args(["--features", "libre"]); }
        c.arg("--");
        ejecuta(c.args(e.extra))?;
        let p = objetos.join(destino).join("release").join(format!("{}{}", que.nombre(), if destino.contains("windows") { ".exe" } else { "" }));
        let b = std::fs::read(&p)?;
        for (d, _) in rutas {
            let d = d.to_string_lossy();
            ensure!(!b.windows(d.len()).any(|x| x == d.as_bytes()), "{} lleva dentro la ruta {d}", p.display());
        }
        Ok(p)
    }
}

/// Un archivo de un instalable: ruta, contenido y si se ejecuta.
pub struct Pieza(pub String, pub Vec<u8>, pub bool);

/// `tar.gz` determinista, con las carpetas y todo a nombre de root. `antes` va delante de cada ruta.
pub fn tar_gz(antes: &str, piezas: &[Pieza], fecha: u64) -> Result<Vec<u8>> {
    let mut t = tar::Builder::new(flate2::GzBuilder::new().mtime(0).write(Vec::new(), flate2::Compression::best()));
    let cabeza = |modo, largo, tipo| {
        let mut h = tar::Header::new_gnu();
        h.set_mode(modo);
        h.set_size(largo);
        h.set_mtime(fecha);
        h.set_entry_type(tipo);
        (h.set_uid(0), h.set_gid(0));
        let _ = (h.set_username("root"), h.set_groupname("root"));
        h
    };
    let mut hechas = std::collections::BTreeSet::new();
    for Pieza(ruta, b, corre) in piezas {
        let ruta = format!("{antes}{ruta}");
        for (i, _) in ruta.match_indices('/').filter(|x| x.0 > 1) {
            if hechas.insert(ruta[..=i].to_owned()) { t.append_data(&mut cabeza(0o755, 0, tar::EntryType::Directory), &ruta[..=i], &[][..])? }
        }
        t.append_data(&mut cabeza(if *corre { 0o755 } else { 0o644 }, b.len() as u64, tar::EntryType::Regular), &ruta, &b[..])?;
    }
    Ok(t.into_inner()?.finish()?)
}
/// `zip` determinista.
pub fn zip(antes: &str, piezas: &[Pieza]) -> Result<Vec<u8>> {
    let mut z = zip::ZipWriter::new(std::io::Cursor::new(Vec::new()));
    for Pieza(ruta, b, corre) in piezas {
        let op = zip::write::SimpleFileOptions::default().compression_level(Some(9)).last_modified_time(zip::DateTime::default()).unix_permissions(if *corre { 0o755 } else { 0o644 });
        z.start_file(format!("{antes}{ruta}"), op)?;
        std::io::Write::write_all(&mut z, b)?;
    }
    Ok(z.finish()?.into_inner())
}

fn main() -> Result<()> {
    if let Some(c) = envoltorio::papel() { std::process::exit(c) }
    let mut a = std::env::args().skip(1);
    let que = a.next().unwrap_or_default();
    let (mut commit, mut trabajo, mut salida, mut hilos, mut libre) = ("HEAD".to_owned(), None, None, "4".to_owned(), false);
    while let Some(o) = a.next() {
        let v = a.next().with_context(|| format!("falta el valor de {o}"))?;
        match &*o {
            "--commit" => commit = v,
            "--trabajo" => trabajo = Some(PathBuf::from(v)),
            "--salida" => salida = Some(PathBuf::from(v)),
            "--hilos" => hilos = v,
            "--edicion" => libre = match &*v { "libre" => true, "normal" => false, _ => bail!("la edición es normal o libre, no «{v}»") },
            _ => bail!("opción desconocida: {o}"),
        }
    }
    let partes: &[&str] = match &*que {
        "todo" => &["linux", "windows"],
        "linux" => &["linux"],
        "windows" => &["windows"],
        "mac" => &["mac"],
        _ => bail!("uso: xtask todo|linux|windows|mac [--edicion normal|libre] [--commit HEAD] [--trabajo CARPETA] [--salida CARPETA] [--hilos N]"),
    };
    let raiz = Path::new(env!("CARGO_MANIFEST_DIR")).parent().context("sin raíz")?;
    let git = || { let mut c = Command::new("git"); c.arg("-C").arg(raiz); c };
    let commit = texto(git().args(["rev-parse", "--verify", &format!("{commit}^{{commit}}")]))?;
    let fecha = texto(git().args(["show", "-s", "--format=%ct", &commit]))?.parse()?;
    let cache = || std::env::var_os("XDG_CACHE_HOME").map(PathBuf::from).or_else(|| Some(PathBuf::from(std::env::var_os("HOME")?).join(".cache")));
    let trabajo = std::path::absolute(trabajo.or_else(|| Some(cache()?.join("leviathan-instalables"))).context("falta HOME")?)?;
    ensure!(!trabajo.to_string_lossy().contains(char::is_whitespace), "la carpeta de trabajo no puede llevar espacios: {} (--trabajo elige otra)", trabajo.display());
    let fuente = trabajo.join("fuente").join(&commit);
    if !fuente.exists() {
        // Con otro nombre hasta que esté entero: si se corta, se repite.
        let t = trabajo.join("fuente").join(format!("{commit}.{}", std::process::id()));
        std::fs::create_dir_all(&t)?;
        let tar = t.with_extension("tar");
        ejecuta(git().args(["archive", "--format=tar", "-o"]).arg(&tar).arg(&commit))?;
        ejecuta(Command::new("tar").arg("xf").arg(&tar).arg("-C").arg(&t))?;
        std::fs::remove_file(&tar)?;
        std::fs::rename(&t, &fuente)?;
    }
    let version = std::fs::read_to_string(fuente.join("Cargo.toml"))?.lines().find_map(|l| Some(l.strip_prefix("version = \"")?.strip_suffix('"')?.to_owned())).context("Cargo.toml sin versión")?;
    let salida = std::path::absolute(salida.unwrap_or_else(|| trabajo.join("salida").join(format!("{version}-{}{}", &commit[..10], if libre { "-libre" } else { "" }))))?;
    std::fs::create_dir_all(&salida)?;
    let o = Obra { fuente, trabajo, salida, version, commit, fecha, hilos, libre };
    let mut hechos = Vec::new();
    for p in partes {
        hechos.extend(match *p {
            "linux" => linux::hacer(&o)?,
            "windows" => windows::hacer(&o)?,
            _ => mac::hacer(&o)?,
        });
    }
    hechos.sort();
    let mut s = String::new();
    for n in &hechos {
        s += &format!("{}  {n}\n", suma(&o.salida.join(n))?);
    }
    // Un Mac añade lo suyo aparte: así juntar las dos carpetas no pierde ninguna suma.
    std::fs::write(o.salida.join(if que == "todo" { "SHA256SUMS".into() } else { format!("SHA256SUMS-{que}") }), &s)?;
    print!("\nLeviathan {}{} ({}), en {}:\n{s}", o.version, if libre { ", edición libre" } else { "" }, o.commit, o.salida.display());
    Ok(())
}
