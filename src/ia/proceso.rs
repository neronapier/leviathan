//! El proceso que habla con el modelo (`leviathan-ia`, en `crates/lev-ia`): se arranca cuando hace falta, se le pregunta
//! por líneas JSON y se cierra, y él cierra el `llama-server` que haya arrancado. Nada de lo que contesta se cree sin
//! comprobarlo.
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
/// Lo que puede estar sin decir cómo va. El proceso tiene su propio plazo, más corto.
const CALLADO: Duration = Duration::from_secs(330);
const VISTAZO: Duration = Duration::from_secs(30);
pub const CIERRE: Duration = Duration::from_secs(4);

fn orden(motor: &Path) -> Command {
    let mut o = Command::new(motor);
    // La clave de un archivo cifrado no es para nadie más.
    o.env_remove("LEVIATHAN_CLAVE");
    #[cfg(windows)]
    {
        // Sin ventana de consola.
        use std::os::windows::process::CommandExt;
        o.creation_flags(0x0800_0000);
    }
    o
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct Peticion {
    pub id: u64,
    pub sistema: String,
    pub texto: String,
    pub huecos: Vec<Hueco>,
    /// Cuánto razona antes de contestar y con cuántos trozos de palabra.
    pub esfuerzo: String,
    pub pensar: u32,
    pub temperatura: f32,
}
#[derive(Clone, Debug, Default, Serialize)]
pub struct Hueco {
    /// Cómo se llama en la pregunta.
    pub clave: String,
    pub clase: &'static str,
    /// Que diga también por qué.
    pub motivo: bool,
}
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
pub struct Relleno {
    pub texto: String,
    pub motivo: String,
}
#[derive(Deserialize, Default)]
#[serde(default)]
struct Respuesta {
    id: u64,
    huecos: Vec<Relleno>,
    error: Option<String>,
    leidos: u64,
    escritos: u64,
    avance: Option<Avance>,
}
/// Qué parte de la pregunta ha leído, de 0 a 1, y cuántos trozos de palabra lleva escritos.
#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(default)]
pub struct Avance {
    pub leido: f32,
    pub escritos: u64,
}
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
pub struct Listo {
    pub listo: bool,
    pub modelo: String,
    pub donde: String,
    pub lento: bool,
}
/// Dónde iría el modelo ahora mismo, sin cargarlo, y por qué va a ir lento si va a ir.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
pub struct Vistazo {
    pub lento: bool,
    pub porque: String,
}
/// Algo que hace falta para usar la IA y no está.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Pieza { Servidor, Modelo }

/// Quién lleva el modelo: un `llama-server` que se arranca para esto, o uno que ya está abierto en este equipo.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Con {
    pub abierto: bool,
    pub servidor: Option<PathBuf>,
    pub modelo: Option<PathBuf>,
    pub direccion: String,
    /// Cuál de los modelos del que está abierto, si tiene varios.
    pub nombre: String,
}
impl Con {
    pub fn elegida(&self) -> bool { if self.abierto { !self.direccion.is_empty() } else { self.servidor.is_some() && self.modelo.is_some() } }
    pub fn comprobar(&self) -> Result<(), String> {
        if self.abierto { return direccion(&self.direccion) }
        match self.piezas().into_iter().find_map(|(_, r)| r.err()) { Some(e) => Err(e), None => Ok(()) }
    }
    /// Lo que hace falta para arrancar uno, y qué le pasa a cada cosa.
    pub fn piezas(&self) -> [(Pieza, Result<(), String>); 2] {
        [(Pieza::Servidor, comprobar_servidor(self.servidor.as_deref())), (Pieza::Modelo, self.modelo.as_deref().ok_or_else(|| "falta elegir el modelo".into()).and_then(comprobar_modelo))]
    }
    /// Para enseñarlo.
    pub fn corto(&self) -> String {
        if !self.abierto { return self.modelo.as_ref().and_then(|p| p.file_stem()).unwrap_or_default().to_string_lossy().into_owned() }
        if self.nombre.is_empty() { self.direccion.clone() } else { format!("{} en {}", self.nombre, self.direccion) }
    }
}
/// Solo 127.0.0.1 o ::1, en cifras: lo que se analiza no sale de este equipo. El proceso lo vuelve a comprobar.
pub fn direccion(t: &str) -> Result<(), String> {
    let r = t.trim().strip_prefix("http://").map(|r| r.strip_suffix('/').unwrap_or(r)).map(|r| r.strip_suffix("/v1").unwrap_or(r));
    match r.and_then(|r| r.parse::<std::net::SocketAddr>().ok()) {
        Some(a) if a.ip() == std::net::Ipv4Addr::LOCALHOST || a.ip() == std::net::Ipv6Addr::LOCALHOST => Ok(()),
        Some(_) => Err("esa dirección no es de este equipo: solo valen 127.0.0.1 y [::1]".into()),
        None => Err("la dirección tiene que ser como http://127.0.0.1:8080, sin nombres de equipo".into()),
    }
}

/// Con qué se pregunta.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Ajustes {
    pub motor: PathBuf,
    pub con: Con,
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

/// El programa que habla con el modelo: el que diga `LEVIATHAN_IA` o el que esté junto a Leviathan. No se busca en ningún otro sitio.
pub fn motor() -> Option<PathBuf> {
    let n = if cfg!(windows) { "leviathan-ia.exe" } else { "leviathan-ia" };
    std::env::var_os("LEVIATHAN_IA").filter(|v| !v.is_empty()).map(PathBuf::from).or_else(|| Some(std::env::current_exe().ok()?.parent()?.join(n))).filter(|p| p.is_file())
}

pub struct Proceso {
    hijo: Child,
    entrada: Option<ChildStdin>,
    vez: u64,
    /// No contesta a lo que se le dice: hace falta otro.
    pub roto: bool,
    /// Trozos de palabra leídos y escritos hasta ahora.
    pub cuenta: (u64, u64),
    lineas: Receiver<Vec<u8>>,
    quejas: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    pub listo: Listo,
    pub de: Ajustes,
}
impl Drop for Proceso {
    fn drop(&mut self) {
        // Al cerrarle la entrada cierra él su servidor. Si se le matara, quedaría abierto con el modelo cargado.
        self.entrada = None;
        let fin = Instant::now() + CIERRE;
        while Instant::now() < fin && matches!(self.hijo.try_wait(), Ok(None)) { std::thread::sleep(Duration::from_millis(20)) }
        let _ = self.hijo.kill();
        let _ = self.hijo.wait();
    }
}
impl Proceso {
    pub fn arrancar(a: &Ajustes, cancelar: &AtomicBool) -> Result<Self, Fallo> {
        a.con.comprobar().map_err(Fallo::Proceso)?;
        let mut p = Self::lanzar(a, "servir")?;
        let l = p.linea(ARRANQUE, cancelar)?;
        p.listo = serde_json::from_slice(&l).ok().filter(|l: &Listo| l.listo).ok_or_else(|| Fallo::Proceso("el proceso de la IA no contesta como se espera".into()))?;
        (p.listo.modelo, p.listo.donde) = (super::una_linea(&p.listo.modelo, 80), super::una_linea(&p.listo.donde, 160));
        Ok(p)
    }
    fn lanzar(a: &Ajustes, que: &str) -> Result<Self, Fallo> {
        let mal = |e: String| Fallo::Proceso(e);
        let mut o = orden(&a.motor);
        o.arg(que);
        if a.con.abierto {
            o.arg("--direccion").arg(a.con.direccion.trim());
            if !a.con.nombre.trim().is_empty() { o.arg("--nombre").arg(a.con.nombre.trim()); }
        } else {
            o.arg("--servidor").args(&a.con.servidor).arg("--modelo").args(&a.con.modelo);
        }
        o.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        if a.cpu { o.arg("--cpu"); }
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
        Ok(Self { hijo, entrada: Some(entrada), vez: 0, roto: false, cuenta: (0, 0), lineas, quejas, listo: Listo::default(), de: a.clone() })
    }
    /// Dónde iría el modelo ahora.
    pub fn mirar(a: &Ajustes, cancelar: &AtomicBool) -> Result<Vistazo, Fallo> {
        if a.con.abierto { return Ok(Vistazo::default()) }
        a.con.comprobar().map_err(Fallo::Proceso)?;
        let mut p = Self::lanzar(a, "mirar")?;
        let l = p.linea(VISTAZO, cancelar)?;
        let v: Vistazo = serde_json::from_slice(&l).map_err(|_| Fallo::Proceso("el proceso de la IA no contesta como se espera".into()))?;
        Ok(Vistazo { porque: super::una_linea(&v.porque, 300), ..v })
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
    fn decir(&mut self, x: &impl Serialize) {
        let Ok(mut b) = serde_json::to_vec(x) else { return };
        b.push(b'\n');
        // Si ya no está, lo dice al esperar su respuesta, con el motivo.
        if let Some(e) = &mut self.entrada { let _ = e.write_all(&b).and_then(|()| e.flush()); }
    }
    /// Espera la respuesta a `id`; mientras, da lo que diga de cómo va.
    fn respuesta(&mut self, id: u64, plazo: Duration, cancelar: &AtomicBool, di: &mut dyn FnMut(Avance)) -> Result<Respuesta, Fallo> {
        loop {
            let l = self.linea(plazo, cancelar)?;
            let r: Respuesta = serde_json::from_slice(&l).map_err(|_| Fallo::Proceso("la IA ha contestado algo que no se entiende".into()))?;
            match r.avance { Some(a) if r.id == id => di(a), _ => return Ok(r) }
        }
    }
    pub fn pedir(&mut self, p: &Peticion, cancelar: &AtomicBool, di: &mut dyn FnMut(Avance)) -> Result<Vec<Relleno>, Fallo> {
        self.vez += 1;
        let id = self.vez;
        self.decir(&Peticion { id, ..p.clone() });
        let r = match self.respuesta(id, CALLADO, cancelar, di) {
            Err(Fallo::Cancelado) => {
                // Que lo deje y siga con el modelo cargado, por si se le pregunta otra cosa.
                self.decir(&serde_json::json!({ "cancelar": id }));
                self.roto = self.respuesta(id, Duration::from_secs(3), &AtomicBool::new(false), &mut |_| ()).is_err();
                return Err(Fallo::Cancelado);
            }
            r => r?,
        };
        if let Some(e) = r.error { return Err(Fallo::Pregunta(super::una_linea(&e, 300))) }
        if r.id != id || r.huecos.len() != p.huecos.len() { return Err(Fallo::Proceso("la IA ha contestado a otra cosa".into())) }
        self.cuenta = (self.cuenta.0 + r.leidos, self.cuenta.1 + r.escritos);
        Ok(r.huecos)
    }
}

fn comprobar_servidor(p: Option<&Path>) -> Result<(), String> {
    let p = p.ok_or("falta decir dónde está llama-server")?;
    if !p.is_file() { return Err(format!("no está {}", p.display())) }
    // Vienen varios en la misma carpeta, y es fácil elegir otro.
    let n = p.file_stem().unwrap_or_default().to_string_lossy().to_lowercase();
    if n.starts_with("llama-") && !n.starts_with("llama-server") { return Err(format!("{n} es otro programa de llama.cpp: hace falta llama-server, que está en la misma carpeta")) }
    Ok(())
}
/// Un modelo es un archivo GGUF.
pub fn comprobar_modelo(p: &Path) -> Result<(), String> {
    let mut b = [0; 4];
    let r = std::fs::File::open(p).and_then(|mut f| f.read_exact(&mut b));
    match r {
        Ok(()) if &b == b"GGUF" => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Err(format!("no está {}", p.display())),
        Err(e) if e.kind() != std::io::ErrorKind::UnexpectedEof => Err(format!("no se puede leer el modelo {}: {e}", p.display())),
        _ => Err(format!("{} no es un modelo en formato GGUF", p.display())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn se_dice_que_pieza_falta() {
        let d = tempfile::tempdir().unwrap();
        let hay = |n: &str, t: &str| { let p = d.path().join(n); std::fs::write(&p, t).unwrap(); Some(p) };
        let dice = |servidor, modelo| Con { servidor, modelo, ..Default::default() }.piezas().map(|(_, r)| r.err().unwrap_or_default());
        assert_eq!(dice(None, None), ["falta decir dónde está llama-server", "falta elegir el modelo"]);
        assert_eq!(dice(hay("llama-server.exe", ""), hay("m.gguf", "GGUF y lo demás")), ["", ""]);
        let v = dice(hay("llama-cli", ""), hay("m.txt", "hola"));
        assert!(v[0].contains("hace falta llama-server") && v[1].contains("no es un modelo"), "{v:?}");
        let v = dice(Some(d.path().join("ya_no")), Some(d.path().join("tampoco.gguf")));
        assert!(v.iter().all(|x| x.starts_with("no está ")), "{v:?}");
    }
    #[test]
    fn solo_direcciones_de_este_equipo() {
        for t in ["http://127.0.0.1:8080", "http://[::1]:9/v1/"] { assert!(direccion(t).is_ok(), "{t}") }
        for t in ["", "http://localhost:80", "https://127.0.0.1:80", "http://10.0.0.1:80", "http://0.0.0.0:80", "http://ejemplo.invalid:80", "http://127.0.0.1:80@ejemplo.invalid"] { assert!(direccion(t).is_err(), "{t}") }
    }
}
