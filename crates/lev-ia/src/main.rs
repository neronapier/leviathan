//! La IA local de Leviathan, en un proceso aparte.
//!
//! `leviathan-ia servir …` lee preguntas por su entrada y contesta por su salida, un objeto JSON por línea. No lleva el
//! modelo: se lo pregunta a un `llama-server` de este equipo, que arranca y cierra él mismo o que ya estaba abierto. No
//! habla con ningún otro sitio y no escribe archivos: solo devuelve texto, que quien pregunta comprueba y enseña.
#![forbid(unsafe_code)]
mod http;
mod protocolo;
mod servidor;

use anyhow::{bail, Context, Result};
use protocolo::{EnMarcha, Listo, Orden, Peticion, Respuesta};
use servidor::{Cual, Servidor};
use std::io::{BufRead, Read, Write};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::{mpsc, Arc};

/// Lo que ocupa como mucho una petición.
const LINEA: u64 = 4 << 20;

fn decir(x: &impl serde::Serialize) -> Result<()> {
    let mut s = std::io::stdout().lock();
    serde_json::to_writer(&mut s, x)?;
    s.write_all(b"\n")?;
    Ok(s.flush()?)
}

fn servir(c: &Cual) -> Result<()> {
    let (hilo, fin, cancelada) = (http::Hilo::default(), Arc::new(AtomicBool::new(false)), Arc::new(AtomicU64::new(0)));
    let (tx, rx) = mpsc::channel::<Result<Box<Peticion>, String>>();
    // Escucha siempre: mientras se espera al modelo puede llegar que se deje, o que Leviathan se ha cerrado.
    let (h, f, k) = (hilo.clone(), fin.clone(), cancelada.clone());
    std::thread::spawn(move || {
        let mut e = std::io::stdin().lock();
        loop {
            let mut l = vec![];
            if !e.by_ref().take(LINEA).read_until(b'\n', &mut l).is_ok_and(|n| n > 0) || l.last() != Some(&b'\n') { break }
            let r = match serde_json::from_slice::<Orden>(&l) {
                Ok(Orden::Cancelar { cancelar }) => { k.store(cancelar, Relaxed); http::cortar(&h); continue }
                Ok(Orden::Pregunta(p)) => Ok(p),
                Err(x) => Err(format!("petición que no se entiende: {x}")),
            };
            if tx.send(r).is_err() { break }
        }
        f.store(true, Relaxed);
        drop(tx);
        // Por si se estaba conectando justo ahora.
        for _ in 0..20 { http::cortar(&h); std::thread::sleep(std::time::Duration::from_millis(50)); }
    });
    let s = Servidor::abrir(c, hilo, &fin)?;
    decir(&Listo { listo: true, modelo: s.modelo.clone(), donde: s.donde.clone(), lento: s.lento })?;
    for p in rx {
        if fin.load(Relaxed) { break }
        let mal = |id, e| Respuesta { id, error: Some(e), ..Default::default() };
        let r = match p {
            Err(e) => mal(0, e),
            Ok(p) if cancelada.load(Relaxed) == p.id => mal(p.id, "cancelado".into()),
            Ok(p) => match s.preguntar(&p, &mut |avance| { let _ = decir(&EnMarcha { id: p.id, avance }); }) {
                Ok(r) => r,
                Err(_) if cancelada.load(Relaxed) == p.id => mal(p.id, "cancelado".into()),
                Err(e) if fin.load(Relaxed) || !s.vive() => return Err(e),
                Err(e) => mal(p.id, format!("{e:#}")),
            },
        };
        decir(&r)?;
    }
    Ok(())
}

const USO: &str = "uso: leviathan-ia --version\n     leviathan-ia mirar --servidor <llama-server> --modelo <archivo.gguf> [--cpu]\n     leviathan-ia servir --servidor <llama-server> --modelo <archivo.gguf> [--cpu]\n     leviathan-ia servir --direccion http://127.0.0.1:<puerto> [--nombre <modelo>]";

fn principal() -> Result<()> {
    let a: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    let que = a.first().and_then(|x| x.to_str()).unwrap_or_default();
    if que == "--version" { println!("leviathan-ia {}", env!("CARGO_PKG_VERSION")); return Ok(()) }
    if !["servir", "mirar"].contains(&que) { bail!(USO) }
    let dice = |n: &str| a.iter().position(|x| x == n).and_then(|k| a.get(k + 1));
    // Entera: un nombre suelto se buscaría en el PATH, y se arrancaría otro que no es el que se ha dicho.
    let ruta = |n: &str| -> Result<std::path::PathBuf> { Ok(std::path::absolute(dice(n).context(USO)?)?) };
    let c = match dice("--direccion") {
        Some(d) => Cual::Abierto { en: http::Direccion::leer(&d.to_string_lossy())?, nombre: dice("--nombre").map(|n| n.to_string_lossy().into_owned()) },
        None => Cual::Propio { programa: ruta("--servidor")?, modelo: ruta("--modelo")?, cpu: a.iter().any(|x| x == "--cpu") },
    };
    if que == "mirar" { decir(&servidor::mirar(&c)?) } else { servir(&c) }
}

fn main() {
    if let Err(e) = principal() {
        eprintln!("{e:#}");
        std::process::exit(1);
    }
}
