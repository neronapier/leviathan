use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};

fn main() {
    // Unicorn usa operaciones atómicas de 16 bytes, que GCC resuelve en libatomic.
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        println!("cargo:rustc-link-arg=-Wl,--no-as-needed");
        println!("cargo:rustc-link-arg=-latomic");
    }
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rustc-env=LEVIATHAN_HUELLA={}", huella());
}

/// Huella de todo lo que decide el resultado de un análisis: el código de Leviathan, sus dependencias y cómo se compila.
/// Un análisis guardado por otra versión del motor no vale, y un número de versión puesto a mano se olvida.
fn huella() -> String {
    let mut v = vec![PathBuf::from("Cargo.toml"), "Cargo.lock".into(), "build.rs".into()];
    mira(Path::new("src"), &mut v);
    println!("cargo:rerun-if-changed=src");
    for c in std::fs::read_dir("crates").into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir()) {
        v.push(c.join("Cargo.toml"));
        for d in ["src", "datos"].map(|d| c.join(d)).into_iter().filter(|d| d.exists()) {
            println!("cargo:rerun-if-changed={}", d.display());
            mira(&d, &mut v);
        }
    }
    v.sort();
    let mut h = Sha256::new();
    for p in v {
        let b = std::fs::read(&p).unwrap_or_default();
        h.update(p.to_string_lossy().replace('\\', "/"));
        h.update((b.len() as u64).to_le_bytes());
        h.update(b);
    }
    // Una comprobación de depuración puede convertir en error lo que sin ella no lo es.
    for k in ["TARGET", "PROFILE", "OPT_LEVEL", "DEBUG", "CARGO_CFG_PANIC", "CARGO_ENCODED_RUSTFLAGS"] {
        h.update(format!("{k}={}\n", std::env::var(k).unwrap_or_default()));
    }
    let rustc = std::process::Command::new(std::env::var_os("RUSTC").unwrap_or("rustc".into())).arg("-vV").output();
    h.update(rustc.map(|o| o.stdout).unwrap_or_default());
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}
fn mira(d: &Path, v: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(d).into_iter().flatten().flatten().map(|e| e.path()) {
        if e.is_dir() { mira(&e, v) } else { v.push(e) }
    }
}
