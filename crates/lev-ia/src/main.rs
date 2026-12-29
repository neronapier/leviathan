//! La IA local de Leviathan, en un proceso aparte.
//!
//! `leviathan-ia servir --modelo m.gguf` lee peticiones por su entrada y contesta por su salida, un objeto JSON por línea.
//! No abre conexiones, no escribe archivos y no ejecuta nada: solo devuelve texto, que quien pregunta comprueba y enseña.
//! `leviathan-ia descargar` es lo único que usa la red, solo cuando se le pide y sin recibir nada de ningún programa.
#![forbid(unsafe_code)]
mod descargar;
mod motor;
mod protocolo;
mod qwen3moe;

use anyhow::{bail, Context, Result};
use protocolo::{Listo, Peticion, Respuesta};
use std::io::{BufRead, Read, Write};
use std::path::PathBuf;

/// Lo que ocupa como mucho una petición.
const LINEA: u64 = 4 << 20;

fn decir(x: &impl serde::Serialize) -> Result<()> {
    let mut s = std::io::stdout().lock();
    serde_json::to_writer(&mut s, x)?;
    s.write_all(b"\n")?;
    Ok(s.flush()?)
}

fn servir(modelo: &std::path::Path, cpu: bool) -> Result<()> {
    let mut m = motor::Motor::cargar(modelo, motor::aparato(cpu))?;
    decir(&Listo { listo: true, modelo: m.modelo.clone(), licencia: m.licencia.clone(), donde: motor::describir(&m.aparato).into(), cabe: m.cabe() })?;
    let mut e = std::io::stdin().lock();
    loop {
        let mut l = vec![];
        if e.by_ref().take(LINEA).read_until(b'\n', &mut l)? == 0 { return Ok(()) }
        if l.last() != Some(&b'\n') && l.len() as u64 == LINEA { bail!("petición demasiado larga") }
        let r = match serde_json::from_slice::<Peticion>(&l) {
            Ok(p) => match m.rellenar(&p) {
                Ok(huecos) => Respuesta { id: p.id, huecos, error: None },
                Err(x) => Respuesta { id: p.id, error: Some(format!("{x:#}")), ..Default::default() },
            },
            Err(x) => Respuesta { error: Some(format!("petición que no se entiende: {x}")), ..Default::default() },
        };
        decir(&r)?;
    }
}

const USO: &str = "uso: leviathan-ia servir --modelo <archivo.gguf> [--cpu]\n     leviathan-ia modelos\n     leviathan-ia descargar <modelo> <carpeta>";

fn principal() -> Result<()> {
    let a: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    match a.first().and_then(|x| x.to_str()) {
        Some("servir") => {
            let k = a.iter().position(|x| x == "--modelo").context(USO)?;
            servir(&PathBuf::from(a.get(k + 1).context(USO)?), a.iter().any(|x| x == "--cpu"))
        }
        Some("modelos") => decir(&descargar::MODELOS),
        Some("descargar") => {
            let (m, c) = (a.get(1).and_then(|x| x.to_str()).context(USO)?, a.get(2).context(USO)?);
            descargar::descargar(m, std::path::Path::new(c), &mut |hecho, total| decir(&serde_json::json!({ "hecho": hecho, "total": total })))
                .and_then(|r| decir(&serde_json::json!({ "archivo": r })))
        }
        _ => bail!(USO),
    }
}

fn main() {
    if let Err(e) = principal() {
        eprintln!("{e:#}");
        std::process::exit(1);
    }
}
