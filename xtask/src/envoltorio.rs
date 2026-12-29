//! El propio programa hace de `rustc` y de enlazador, según el nombre con el que se le llame: así no hacen falta guiones
//! ni opciones que cambien con el equipo.
use std::path::Path;
use std::process::Command;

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
        let mut c = Command::new(std::env::var_os(ZIG)?);
        c.args(["cc", "-target", &destino]).args(args.filter_map(|a| filtra(a, destino.contains("windows"))));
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
/// Lo que rustc pide al enlazador de GNU y zig resuelve por su cuenta o no admite.
fn filtra(a: std::ffi::OsString, windows: bool) -> Option<std::ffi::OsString> {
    let Some(t) = a.to_str() else { return Some(a) };
    match t {
        "-lgcc_s" | "-lgcc_eh" => Some("-lunwind".into()),
        "-lgcc" | "-l:libpthread.a" => None,
        _ if windows && matches!(t, "-Wl,--disable-auto-image-base" | "-Wl,--dynamicbase" | "-Wl,--high-entropy-va" | "-lwindows") => None,
        _ => Some(a),
    }
}
