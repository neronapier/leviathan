//! Herramientas ajenas: de su sitio oficial, con versión y suma fijas, en la carpeta de trabajo. Nada se instala.
use crate::{con, ejecuta, suma};
use anyhow::{Context, Result, ensure};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const RUST: &str = "1.100.1";
const ZIG: (&str, &str) = ("https://ziglang.org/download/0.17.1/zig-x86_64-linux-0.17.1.tar.xz", "3581863e3cbcfd0fce0efc682ce7e9e93da96668a977791d356a26d2a7e9b17a");
const NSIS_FUENTE: (&str, &str) = ("https://downloads.sourceforge.net/project/nsis/NSIS%203/3.13/nsis-3.13-src.tar.bz2", "a8ffe024602d46b6d766f9e1ce30c324ad2a24daeacd3efc2642d436a0c157ac");
/// Las partes que se ejecutan en Windows, ya compiladas por el proyecto NSIS.
const NSIS_ZIP: (&str, &str) = ("https://downloads.sourceforge.net/project/nsis/NSIS%203/3.13/nsis-3.13.zip", "ba63dffc4410ee89193e1cb5a41989991bd77c61068da17e3156d136b7b0b3d8");
const SCONS: (&str, &str) = ("https://files.pythonhosted.org/packages/8e/43/d6285848e893c19682c06e92679dc1a07d37ff7ea148747b1df681ec496c/scons-4.11.1-py3-none-any.whl", "454cef364348053422696e3d2ecb4fa593c96a624f955842eaaea64f95c8d11d");

/// Baja un archivo si no está ya, y comprueba su suma siempre.
fn baja(dir: &Path, (url, sha): (&str, &str)) -> Result<PathBuf> {
    let d = dir.join(url.rsplit('/').next().unwrap_or("archivo"));
    if !d.exists() {
        std::fs::create_dir_all(dir)?;
        println!("Bajando {url}");
        let t = d.with_extension("parcial");
        ejecuta(Command::new("curl").args(["-fsSL", "--proto", "=https", "--proto-redir", "=https", "-m", "1800", "-o"]).arg(&t).arg(url))?;
        std::fs::rename(&t, &d)?;
    }
    let s = suma(&d)?;
    ensure!(s == sha, "{}: la suma es {s} y debería ser {sha}", d.display());
    Ok(d)
}
/// Prepara una carpeta aparte y le da su nombre al acabar: si se corta, se repite.
fn una_vez(d: &Path, f: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
    if d.exists() { return Ok(()) }
    let t = d.with_file_name(format!("{}.{}", d.file_name().unwrap_or_default().to_string_lossy(), std::process::id()));
    std::fs::create_dir_all(&t)?;
    f(&t)?;
    std::fs::rename(&t, d).with_context(|| d.display().to_string())
}

/// `cargo` de la versión fijada, con las bibliotecas de los destinos que se piden.
pub fn rust(dir: &Path, destinos: &[&str]) -> Result<PathBuf> {
    let casa = dir.join("rustup");
    let mut c = Command::new("rustup");
    c.env("RUSTUP_HOME", &casa).env_remove("RUSTUP_TOOLCHAIN").args(["toolchain", "install", RUST, "--profile", "minimal", "--no-self-update"]);
    destinos.iter().for_each(|d| { c.args(["--target", d]); });
    ejecuta(&mut c)?;
    let o = Command::new("rustup").env("RUSTUP_HOME", &casa).args(["which", "--toolchain", RUST, "cargo"]).output()?;
    ensure!(o.status.success(), "rustup no encuentra cargo {RUST}");
    Ok(String::from_utf8(o.stdout)?.trim().into())
}
pub fn zig(dir: &Path) -> Result<PathBuf> {
    ensure!(cfg!(all(target_os = "linux", target_arch = "x86_64")), "Los instalables de Linux y Windows se generan desde Linux x86-64");
    let d = dir.join("zig-0.17.1");
    let a = baja(&dir.join("bajado"), ZIG)?;
    una_vez(&d, |t| ejecuta(Command::new("tar").arg("xf").arg(&a).arg("-C").arg(t).arg("--strip-components=1")))?;
    Ok(d.join("zig"))
}
/// `makensis` compilado aquí. Necesita python3, un compilador de C++ y zlib.
pub fn nsis(dir: &Path) -> Result<(PathBuf, PathBuf)> {
    let b = dir.join("bajado");
    let (fuente, listo, scons) = (baja(&b, NSIS_FUENTE)?, baja(&b, NSIS_ZIP)?, baja(&b, SCONS)?);
    let d = dir.join("nsis-3.13");
    una_vez(&d, |t| {
        con(&listo, |f| Ok(zip::ZipArchive::new(f)?.extract(t)?))?;
        con(&scons, |f| Ok(zip::ZipArchive::new(f)?.extract(t.join("scons"))?))?;
        ejecuta(Command::new("tar").arg("xf").arg(&fuente).arg("-C").arg(t))?;
        ejecuta(Command::new("python3").current_dir(t.join("nsis-3.13-src")).env("PYTHONPATH", t.join("scons")).args(["-m", "SCons", "makensis", "VERSION=3.13", "SKIPMISC=all", "SKIPPLUGINS=all", "SKIPSTUBS=all", "SKIPUTILS=all", "NSIS_CONFIG_CONST_DATA_PATH=no"]))
    })?;
    Ok((d.join("nsis-3.13-src/build/urelease/makensis/makensis"), d.join("nsis-3.13")))
}
