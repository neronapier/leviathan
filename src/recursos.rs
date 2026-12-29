//! Recursos que acompañan a los programas: se describen y se copian, además, en formatos abiertos.
use crate::motores::escribir;
use anyhow::Result;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::path::{Path, PathBuf};

/// Un recurso tal como estaba en el paquete.
pub struct Bruto {
    pub ruta: String,
    pub datos: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
pub struct Recurso {
    /// Lugar que ocupaba en el paquete.
    pub ruta: String,
    pub formato: String,
    pub metadatos: Vec<(String, String)>,
    /// Copia del original. Falta en los recursos incrustados en un ejecutable.
    pub original: Option<PathBuf>,
    /// Lo mismo en formatos abiertos.
    pub abiertos: Vec<PathBuf>,
    pub notas: Vec<String>,
}
impl Recurso {
    /// Archivo que se puede dibujar: el original si ya es una imagen corriente, o su versión abierta.
    pub fn imagen(&self) -> Option<&Path> {
        self.original.iter().chain(&self.abiertos).map(PathBuf::as_path).find(|p| {
            p.extension().is_some_and(|e| ["png", "jpg", "jpeg", "gif", "bmp", "webp"].iter().any(|x| e.eq_ignore_ascii_case(x)))
        })
    }
}

/// Los recursos incrustados en un ejecutable de Windows, además de los sueltos.
pub fn de_ejecutable(ruta: &str, b: &[u8]) -> Option<(String, lev_recursos::Recurso)> {
    if !b.starts_with(b"MZ") {
        return None;
    }
    let r = lev_recursos::interpretar(b).ok()?;
    (!r.abiertos.is_empty()).then(|| (ruta.to_string(), r))
}

/// Interpreta en paralelo y escribe en `destino`. Un recurso dañado se anota y no detiene a los demás.
/// `propio` es lo que haya que decir del paquete entero.
pub fn recuperar(brutos: Vec<Bruto>, incrustados: Vec<(String, lev_recursos::Recurso)>, propio: Option<Recurso>, destino: &Path) -> Result<Vec<Recurso>> {
    let mut usadas = HashSet::new();
    let mut v: Vec<Recurso> = propio.into_iter().collect();
    // Por tandas: en memoria solo están a la vez los recursos de una.
    for tanda in brutos.chunks(64) {
        let hechos: Vec<_> = tanda.par_iter().map(|b| lev_recursos::interpretar(&b.datos)).collect();
        for (b, r) in tanda.iter().zip(hechos) {
            let original = Some(escribir(destino, &b.ruta, &b.datos, &mut usadas)?);
            v.push(match r {
                Ok(r) => guardar(&b.ruta, r, original, destino, &mut usadas)?,
                Err(e) => {
                    // Un texto o un archivo vacío no son recursos dañados.
                    let f = lev_recursos::reconocer(&b.datos);
                    let otro = crate::identificar::parece(&b.datos).map(|x| x.0).filter(|n| f.is_none() && ["Texto", "Vacío"].contains(n));
                    Recurso { ruta: b.ruta.clone(), formato: f.or(otro).unwrap_or("Desconocido").into(), metadatos: vec![], original, abiertos: vec![], notas: if otro.is_some() { vec![] } else { vec![e] } }
                }
            });
        }
    }
    for (ruta, r) in incrustados {
        v.push(guardar(&ruta, r, None, destino, &mut usadas)?);
    }
    std::fs::write(destino.join("recursos.json"), serde_json::to_string_pretty(&v)?)?;
    Ok(v)
}

fn guardar(ruta: &str, r: lev_recursos::Recurso, original: Option<PathBuf>, destino: &Path, usadas: &mut HashSet<String>) -> Result<Recurso> {
    let abiertos = r.abiertos.iter().map(|d| escribir(destino, &format!("{ruta}.abierto/{}", d.ruta), &d.datos, usadas)).collect::<Result<_>>()?;
    Ok(Recurso { ruta: ruta.into(), formato: r.formato.into(), metadatos: r.metadatos, original, abiertos, notas: r.notas })
}
