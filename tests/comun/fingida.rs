//! Compila lo que hace de proceso de la IA.
use std::path::{Path, PathBuf};
pub fn motor(d: &Path) -> PathBuf {
    let r = d.join(if cfg!(windows) { "leviathan-ia.exe" } else { "leviathan-ia" });
    let f = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ia/fingida.rs");
    assert!(std::process::Command::new("rustc").args(["--edition", "2024", "-o"]).arg(&r).arg(f).status().expect("hace falta rustc").success());
    r
}
/// Un «modelo» con ese comportamiento.
pub fn modelo(d: &Path, modo: &str) -> PathBuf {
    let r = d.join(format!("{modo}.gguf"));
    std::fs::write(&r, "GGUF, de mentira").unwrap();
    r
}
