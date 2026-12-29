//! El propio programa hace de `rustc` y de enlazador, según el nombre con el que se le llame: así no hacen falta guiones
//! ni opciones que cambien con el equipo.
use anyhow::{Context, Result};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const RUSTC: &str = "lev-rustc";
pub const ENLAZA: &str = "lev-enlaza-";
/// Rutas que no deben quedar en el programa: `de=a` por línea.
pub const RUTAS: &str = "LEV_XTASK_RUTAS";
pub const ZIG: &str = "LEV_XTASK_ZIG";

/// Si se le llama como `rustc` o como enlazador, hace ese papel y devuelve su código de salida.
pub fn papel() -> Option<i32> {
    let mut args = std::env::args_os();
    let yo = args.next()?;
    let yo = Path::new(&yo).file_name()?.to_str()?.to_owned();
    let mut c = if yo == RUSTC {
        let mut c = Command::new(args.next()?);
        c.args(args);
        for l in std::env::var(RUTAS).unwrap_or_default().lines() {
            c.arg("--remap-path-prefix").arg(l);
        }
        c
    } else {
        let destino = yo.strip_prefix(ENLAZA)?.to_owned();
        if std::env::args_os().any(|a| a == A53) {
            return Some(con_a53(&destino).unwrap_or_else(|e| { eprintln!("{e:#}"); 1 }));
        }
        let mut c = Command::new(std::env::var_os(ZIG)?);
        c.args(["cc", "-target", &destino]).args(if destino.contains("windows") { con_rutas(args.collect()) } else { args.filter_map(|a| filtra(a, false)).collect() });
        c
    };
    match c.status() {
        Ok(s) => Some(s.code().unwrap_or(1)),
        Err(e) => {
            eprintln!("no se pudo ejecutar {:?}: {e}", c.get_program());
            Some(1)
        }
    }
}
/// Rodeo de un fallo del Cortex-A53 (Raspberry Pi 3 y otros): sin él, un salto puede ir a una dirección equivocada.
const A53: &str = "-Wl,--fix-cortex-a53-843419";
/// `zig cc` no admite esa opción, pero el enlazador que lleva dentro sí: se le repite su última orden con ella.
fn con_a53(destino: &str) -> Result<i32> {
    let zig = std::env::var_os(ZIG).context("falta zig")?;
    let args: Vec<_> = std::env::args_os().skip(1).filter(|a| a != A53).filter_map(|a| filtra(a, false)).collect();
    let o = Command::new(&zig).args(["cc", "-target", destino]).args(args).env("ZIG_VERBOSE_LINK", "1").stdout(Stdio::inherit()).output()?;
    let t = String::from_utf8(o.stderr)?;
    if !o.status.success() {
        eprint!("{t}");
        return Ok(o.status.code().unwrap_or(1));
    }
    // La orden viene separada por espacios: una ruta con ellos no se podría leer, y entonces lld no encuentra el archivo.
    let orden = t.lines().rfind(|l| l.starts_with("ld.lld ")).context("zig no ha dicho cómo enlaza")?;
    let s = Command::new(&zig).args(orden.split(' ')).arg(&A53[4..]).status()?;
    Ok(s.code().unwrap_or(1))
}
/// En Windows zig solo busca `.dll` y `.dll.a`: a las bibliotecas de importación que traen los paquetes se les da la ruta.
fn con_rutas(args: Vec<OsString>) -> Vec<OsString> {
    let dirs: Vec<PathBuf> = args.windows(2).filter(|w| w[0] == "-L").map(|w| w[1].clone().into()).collect();
    let ruta = |a: &OsString| {
        let n = format!("lib{}.a", a.to_str()?.strip_prefix("-l")?);
        dirs.iter().map(|d| d.join(&n)).find(|p| p.is_file()).map(OsString::from)
    };
    args.into_iter().filter_map(|a| ruta(&a).or_else(|| filtra(a, true))).collect()
}
/// Lo que rustc pide al enlazador de GNU y zig resuelve por su cuenta o no admite.
fn filtra(a: OsString, windows: bool) -> Option<OsString> {
    let Some(t) = a.to_str() else { return Some(a) };
    match t {
        "-lgcc_s" | "-lgcc_eh" => Some("-lunwind".into()),
        "-lgcc" | "-l:libpthread.a" => None,
        _ if windows && t.ends_with(".def") => Some(t.trim_start_matches("-Wl,").into()),
        // El arranque y la biblioteca de C los pone zig, con UCRT, que viene con Windows 10.
        _ if windows && matches!(t, "-lmsvcrt" | "-lmingwex" | "-nolibc" | "--unwindlib=libunwind" | "-static-libgcc") => None,
        "-lmingw32" if windows => Some("-lunwind".into()),
        "-lsynchronization" if windows => Some("-lapi-ms-win-core-synch-l1-2-0".into()),
        _ => Some(a),
    }
}
