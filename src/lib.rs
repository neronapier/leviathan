pub mod analisis;
pub mod bruto;
pub mod consola;
pub mod consultar;
pub mod correcciones;
pub mod exportar;
pub mod ficha;
pub mod firmas;
pub mod go;
pub mod gui;
pub mod ia;
pub mod identificar;
pub mod juegos;
pub mod lenguaje;
pub mod marca;
pub mod material;
pub mod memoria;
pub mod modelo;
pub mod motores;
pub mod nativo;
pub mod pegados;
pub mod persistencia;
pub mod recursos;
pub mod verificar;

#[cfg(not(feature = "libre"))]
pub const VERSION: &str = env!("CARGO_PKG_VERSION");
#[cfg(feature = "libre")]
pub const VERSION: &str = concat!(env!("CARGO_PKG_VERSION"), " (edición libre)");
pub const TITULO: &str = if cfg!(feature = "libre") { "Leviathan, edición libre" } else { "Leviathan" };

/// Carpeta de datos de Leviathan en este sistema.
pub fn carpeta_datos() -> std::path::PathBuf {
    use std::path::PathBuf;
    let v = |k: &str| std::env::var_os(k).filter(|v| !v.is_empty()).map(PathBuf::from);
    let b = if cfg!(windows) {
        v("LOCALAPPDATA")
    } else if cfg!(target_os = "macos") {
        v("HOME").map(|h| h.join("Library/Application Support"))
    } else {
        v("XDG_DATA_HOME").or_else(|| v("HOME").map(|h| h.join(".local/share")))
    };
    b.unwrap_or_else(std::env::temp_dir).join("leviathan")
}
