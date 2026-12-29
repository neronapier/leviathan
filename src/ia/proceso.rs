//! El proceso que lleva el modelo (`leviathan-ia`, en `crates/lev-ia`): se arranca cuando hace falta, se le pregunta por
//! líneas JSON y se cierra. Nada de lo que contesta se cree sin comprobarlo.
use serde::{Deserialize, Serialize};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

/// Lo que ocupa como mucho una respuesta.
const RESPUESTA: u64 = 1 << 20;
const ARRANQUE: Duration = Duration::from_secs(300);

#[derive(Clone, Debug, Default, Serialize)]
pub struct Peticion {
    pub id: u64,
    pub sistema: String,
    pub texto: String,
    pub huecos: Vec<Hueco>,
}
#[derive(Clone, Debug, Default, Serialize)]
pub struct Hueco {
    pub antes: String,
    pub clase: &'static str,
    pub tope: usize,
    /// Explica lo puesto en ese hueco, si llegó a la confianza `si`.
    pub de: Option<usize>,
    pub si: f32,
}
#[derive(Clone, Debug, Default, Deserialize)]
pub struct Relleno {
    pub texto: String,
    pub confianza: f32,
}
#[derive(Deserialize, Default)]
struct Respuesta {
    id: u64,
    #[serde(default)]
    huecos: Vec<Relleno>,
    #[serde(default)]
    error: Option<String>,
}
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
pub struct Listo {
    pub listo: bool,
    pub modelo: String,
    pub donde: String,
}

/// Con qué se pregunta.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Ajustes {
    pub motor: PathBuf,
    pub modelo: PathBuf,
    /// Aunque haya tarjeta gráfica.
    pub cpu: bool,
}
#[derive(Debug, PartialEq)]
pub enum Fallo {
    Cancelado,
    /// De esta pregunta: se puede seguir con otra.
    Pregunta(String),
    /// Del proceso: hay que arrancar otro.
    Proceso(String),
}

/// El programa que lleva el modelo: el que diga `LEVIATHAN_IA` o el que esté junto a Leviathan. No se busca en ningún otro sitio.
pub fn motor() -> Option<PathBuf> {
    let n = if cfg!(windows) { "leviathan-ia.exe" } else { "leviathan-ia" };
    std::env::var_os("LEVIATHAN_IA").filter(|v| !v.is_empty()).map(PathBuf::from).or_else(|| Some(std::env::current_exe().ok()?.parent()?.join(n))).filter(|p| p.is_file())
}

pub struct Proceso {
    hijo: Child,
    entrada: ChildStdin,
    lineas: Receiver<Vec<u8>>,
    quejas: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    pub listo: Listo,
    pub de: Ajustes,
}
impl Drop for Proceso {
    fn drop(&mut self) {
        let _ = self.hijo.kill();
        let _ = self.hijo.wait();
    }
}
impl Proceso {
    pub fn arrancar(a: &Ajustes, cancelar: &AtomicBool) -> Result<Self, Fallo> {
        let mal = |e: String| Fallo::Proceso(e);
        comprobar_modelo(&a.modelo).map_err(mal)?;
        let mut o = Command::new(&a.motor);
        o.arg("servir").arg("--modelo").arg(&a.modelo).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        if a.cpu { o.arg("--cpu"); }
        #[cfg(windows)]
        {
            // Sin ventana de consola.
            use std::os::windows::process::CommandExt;
            o.creation_flags(0x0800_0000);
        }
        let mut hijo = o.spawn().map_err(|e| mal(format!("no se pudo arrancar {}: {e}", a.motor.display())))?;
        let (Some(entrada), Some(salida), Some(errores)) = (hijo.stdin.take(), hijo.stdout.take(), hijo.stderr.take()) else { return Err(mal("no se puede hablar con el proceso de la IA".into())) };
        let (tx, lineas) = sync_channel(4);
        std::thread::spawn(move || {
            let mut r = BufReader::new(salida);
            loop {
                let mut l = vec![];
                match r.by_ref().take(RESPUESTA).read_until(b'\n', &mut l) {
                    Ok(n) if n > 0 && l.last() == Some(&b'\n') => if tx.send(l).is_err() { return },
                    // Cortada o sin fin: no se escucha más.
                    _ => return,
                }
            }
        });
        let quejas = std::sync::Arc::new(std::sync::Mutex::new(vec![]));
        let q = quejas.clone();
        std::thread::spawn(move || {
            let (mut e, mut b) = (errores, [0; 4096]);
            while let Ok(n) = e.read(&mut b) {
                if n == 0 { return }
                let mut q = q.lock().unwrap_or_else(|e| e.into_inner());
                q.extend(&b[..n]);
                let sobra = q.len().saturating_sub(4096);
                q.drain(..sobra);
            }
        });
        let mut p = Self { hijo, entrada, lineas, quejas, listo: Listo::default(), de: a.clone() };
        let l = p.linea(ARRANQUE, cancelar)?;
        p.listo = serde_json::from_slice(&l).ok().filter(|l: &Listo| l.listo).ok_or_else(|| mal("el proceso de la IA no contesta como se espera".into()))?;
        // El nombre que lleva dentro puede ser el de otro del que se convirtió: el que conoce el usuario es el del archivo.
        (p.listo.modelo, p.listo.donde) = (super::una_linea(&a.modelo.file_stem().unwrap_or_default().to_string_lossy(), 80), super::una_linea(&p.listo.donde, 80));
        Ok(p)
    }
    fn linea(&mut self, plazo: Duration, cancelar: &AtomicBool) -> Result<Vec<u8>, Fallo> {
        let fin = Instant::now() + plazo;
        loop {
            if cancelar.load(Relaxed) { return Err(Fallo::Cancelado) }
            match self.lineas.recv_timeout(Duration::from_millis(50)) {
                Ok(l) => return Ok(l),
                Err(RecvTimeoutError::Timeout) if Instant::now() < fin => {}
                Err(RecvTimeoutError::Timeout) => return Err(Fallo::Proceso(format!("la IA no ha contestado en {} s", plazo.as_secs()))),
                Err(RecvTimeoutError::Disconnected) => {
                    let _ = self.hijo.kill();
                    let _ = self.hijo.wait();
                    // Lo último que dijo puede estar aún llegando.
                    std::thread::sleep(Duration::from_millis(50));
                    let q = String::from_utf8_lossy(&self.quejas.lock().unwrap_or_else(|e| e.into_inner())).into_owned();
                    let q = q.trim().lines().last().map(|l| super::una_linea(l, 300)).unwrap_or_default();
                    return Err(Fallo::Proceso(if q.is_empty() { "el proceso de la IA se ha cerrado".into() } else { q }));
                }
            }
        }
    }
    pub fn pedir(&mut self, p: &Peticion, cancelar: &AtomicBool) -> Result<Vec<Relleno>, Fallo> {
        let mut b = serde_json::to_vec(p).map_err(|e| Fallo::Pregunta(e.to_string()))?;
        b.push(b'\n');
        // Si ya no está, lo dice al esperar su respuesta, con el motivo.
        let _ = self.entrada.write_all(&b).and_then(|()| self.entrada.flush());
        let l = self.linea(Duration::from_secs(if self.de.cpu || self.listo.donde == "procesador" { 1200 } else { 300 }), cancelar)?;
        let r: Respuesta = serde_json::from_slice(&l).map_err(|_| Fallo::Proceso("la IA ha contestado algo que no se entiende".into()))?;
        if let Some(e) = r.error { return Err(Fallo::Pregunta(super::una_linea(&e, 300))) }
        if r.id != p.id || r.huecos.len() != p.huecos.len() { return Err(Fallo::Proceso("la IA ha contestado a otra cosa".into())) }
        Ok(r.huecos)
    }
}

/// Un modelo es un archivo GGUF.
pub fn comprobar_modelo(p: &Path) -> Result<(), String> {
    let mut b = [0; 4];
    let r = std::fs::File::open(p).and_then(|mut f| f.read_exact(&mut b));
    match r {
        Ok(()) if &b == b"GGUF" => Ok(()),
        Err(e) if e.kind() != std::io::ErrorKind::UnexpectedEof => Err(format!("no se puede leer el modelo {}: {e}", p.display())),
        _ => Err(format!("{} no es un modelo en formato GGUF", p.display())),
    }
}

// ---- Bajar un modelo ----

/// Uno de los que el proceso sabe bajar, de donde lo publica su autor.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Descargable {
    pub id: String,
    pub nombre: String,
    pub autor: String,
    pub licencia: String,
    pub url: String,
    pub archivo: String,
    pub bytes: u64,
    pub sha256: String,
}
pub fn descargables(motor: &Path) -> Result<Vec<Descargable>, String> {
    let r = Command::new(motor).arg("modelos").stdin(Stdio::null()).stderr(Stdio::null()).output().map_err(|e| format!("no se pudo arrancar {}: {e}", motor.display()))?;
    serde_json::from_slice(&r.stdout).map_err(|_| "el proceso de la IA no dice qué modelos hay".into())
}
/// Baja un modelo. La suma la comprueba quien lo baja, antes de dar por bueno el archivo.
pub fn descargar(motor: &Path, id: &str, carpeta: &Path, cancelar: &AtomicBool, avance: &mut dyn FnMut(u64, u64)) -> Result<PathBuf, Fallo> {
    #[derive(Deserialize, Default)]
    #[serde(default)]
    struct Paso { hecho: u64, total: u64, archivo: Option<PathBuf> }
    let mut o = Command::new(motor);
    o.arg("descargar").arg(id).arg(carpeta).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        o.creation_flags(0x0800_0000);
    }
    let mut h = o.spawn().map_err(|e| Fallo::Proceso(format!("no se pudo arrancar {}: {e}", motor.display())))?;
    let (Some(s), Some(e)) = (h.stdout.take(), h.stderr.take()) else { return Err(Fallo::Proceso("no se puede hablar con el proceso de la IA".into())) };
    let (tx, rx) = sync_channel(64);
    std::thread::spawn(move || BufReader::new(s.take(1 << 20)).lines().map_while(Result::ok).try_for_each(|l| tx.send(l)));
    let r = loop {
        if cancelar.load(Relaxed) { let _ = h.kill(); break Err(Fallo::Cancelado) }
        match rx.recv_timeout(Duration::from_millis(100)) {
            Ok(l) => match serde_json::from_str::<Paso>(&l) {
                Ok(Paso { archivo: Some(a), .. }) => break Ok(a),
                Ok(p) => avance(p.hecho, p.total),
                Err(_) => {}
            },
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => {
                let mut t = String::new();
                let _ = e.take(4096).read_to_string(&mut t);
                break Err(Fallo::Proceso(super::una_linea(&t, 300)));
            }
        }
    };
    let _ = h.wait();
    r
}
