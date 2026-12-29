//! Bajar un modelo, solo cuando se pide, de donde lo publica su autor y comprobando su suma.
use anyhow::{bail, Context, Result};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

#[derive(Serialize)]
pub struct Modelo {
    pub id: &'static str,
    pub nombre: &'static str,
    pub autor: &'static str,
    pub licencia: &'static str,
    pub url: &'static str,
    pub archivo: &'static str,
    pub bytes: u64,
    pub sha256: &'static str,
}

/// La dirección lleva la revisión: lo que se baja es siempre lo mismo.
pub const MODELOS: [Modelo; 2] = [
    Modelo {
        id: "qwen2.5-coder-7b",
        nombre: "Qwen2.5-Coder-7B-Instruct (Q4_K_M)",
        autor: "Qwen",
        licencia: "Apache-2.0",
        url: "https://huggingface.co/Qwen/Qwen2.5-Coder-7B-Instruct-GGUF/resolve/13fb94bfda8c8cf22497dc57b78f391a9acb426a/qwen2.5-coder-7b-instruct-q4_k_m.gguf",
        archivo: "qwen2.5-coder-7b-instruct-q4_k_m.gguf",
        bytes: 4683073536,
        sha256: "509287f78cb4d4cf6b3843734733b914b2c158e43e22a7f4bf5e963800894d3c",
    },
    Modelo {
        id: "qwen2.5-coder-14b",
        nombre: "Qwen2.5-Coder-14B-Instruct (Q4_K_M)",
        autor: "Qwen",
        licencia: "Apache-2.0",
        url: "https://huggingface.co/Qwen/Qwen2.5-Coder-14B-Instruct-GGUF/resolve/d0a692ef765eefbf2fabb130b3cb2e8917e3d225/qwen2.5-coder-14b-instruct-q4_k_m.gguf",
        archivo: "qwen2.5-coder-14b-instruct-q4_k_m.gguf",
        bytes: 8988110272,
        sha256: "c1e659736d89ac1065fb495330fb824d94001974a4bfa78e7270e43476a8d940",
    },
];

/// Copia comprobando tamaño y suma. Hasta que no coincide todo, el archivo no tiene su nombre.
fn guardar(m: &Modelo, mut de: impl Read, carpeta: &Path, avance: &mut dyn FnMut(u64, u64) -> Result<()>) -> Result<PathBuf> {
    let (fin, parcial) = (carpeta.join(m.archivo), carpeta.join(format!("{}.parcial", m.archivo)));
    let mut f = std::fs::File::create(&parcial).with_context(|| format!("no se puede escribir en {}", carpeta.display()))?;
    let (mut h, mut b, mut n, mut dicho) = (Sha256::new(), vec![0; 1 << 20], 0u64, 0u64);
    let r = loop {
        let k = match de.read(&mut b) { Ok(0) => break Ok(()), Ok(k) => k, Err(e) => break Err(e.into()) };
        n += k as u64;
        if n > m.bytes { break Err(anyhow::anyhow!("es más largo de lo que publica su autor")) }
        h.update(&b[..k]);
        if let Err(e) = f.write_all(&b[..k]) { break Err(e.into()) }
        if n - dicho >= 32 << 20 { dicho = n; avance(n, m.bytes)? }
    };
    let suma: String = h.finalize().iter().map(|x| format!("{x:02x}")).collect();
    let r = r.and_then(|_| if n == m.bytes && suma == m.sha256 { Ok(f.sync_all()?) } else { bail!("lo descargado no coincide con la suma que publica su autor") });
    if let Err(e) = r {
        let _ = std::fs::remove_file(&parcial);
        return Err(e);
    }
    std::fs::rename(&parcial, &fin)?;
    avance(n, m.bytes)?;
    Ok(fin)
}

pub fn descargar(id: &str, carpeta: &Path, avance: &mut dyn FnMut(u64, u64) -> Result<()>) -> Result<PathBuf> {
    let m = MODELOS.iter().find(|m| m.id == id).with_context(|| format!("no se conoce «{id}»: {}", MODELOS.map(|m| m.id).join(", ")))?;
    let fin = carpeta.join(m.archivo);
    if fin.exists() { bail!("ya existe {}", fin.display()) }
    std::fs::create_dir_all(carpeta)?;
    // El recomendado es el otro, que se enlaza con el sistema; para una descarga con la suma comprobada, este basta.
    #[allow(deprecated)]
    let tls = ureq::tls::TlsConfig::builder().unversioned_rustls_crypto_provider(std::sync::Arc::new(rustls::crypto::ring::default_provider())).build();
    let red = ureq::Agent::new_with_config(ureq::Agent::config_builder().https_only(true).timeout_connect(Some(std::time::Duration::from_secs(30))).tls_config(tls).build());
    let r = red.get(m.url).header("User-Agent", "leviathan").call().context("no se pudo descargar")?;
    guardar(m, r.into_body().into_reader(), carpeta, avance)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn solo_queda_lo_que_coincide() {
        let d = std::env::temp_dir().join(format!("lev-ia-bajar-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let m = |bytes, sha256| Modelo { id: "x", nombre: "x", autor: "x", licencia: "x", url: "", archivo: "m.gguf", bytes, sha256 };
        const HOLA: &str = "b221d9dbb083a7f33428d7c2a3c3198ae925614d70210e28716ccaa7cd4ddb79";
        for (n, s) in [(4, "00"), (3, HOLA), (5, HOLA)] {
            assert!(guardar(&m(n, s), &b"hola"[..], &d, &mut |_, _| Ok(())).is_err());
            assert_eq!(std::fs::read_dir(&d).unwrap().count(), 0, "no queda nada a medias");
        }
        assert_eq!(std::fs::read(guardar(&m(4, HOLA), &b"hola"[..], &d, &mut |_, _| Ok(())).unwrap()).unwrap(), b"hola");
    }
}
