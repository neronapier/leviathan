//! Lo justo de HTTP para hablar con un servidor de este mismo equipo.
//!
//! La dirección se da en cifras y solo puede ser 127.0.0.1 o ::1: no se resuelve ningún nombre, no se usa ningún
//! intermediario y no se sigue ninguna redirección, así que lo que se manda no puede acabar en otro equipo.
use anyhow::{bail, ensure, Context, Result};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// Lo que ocupa como mucho una respuesta.
const RESPUESTA: u64 = 8 << 20;
const CABEZA: u64 = 64 << 10;

/// Un servidor de este equipo.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Direccion(SocketAddr);
impl Direccion {
    pub fn propia(puerto: u16) -> Self { Self((Ipv4Addr::LOCALHOST, puerto).into()) }
    /// `http://127.0.0.1:8080` o `http://[::1]:8080`, y nada más.
    pub fn leer(t: &str) -> Result<Self> {
        let r = t.trim().strip_prefix("http://").with_context(|| format!("«{t}» no vale: la dirección tiene que ser como http://127.0.0.1:8080"))?;
        let r = r.strip_suffix('/').unwrap_or(r);
        let r = r.strip_suffix("/v1").unwrap_or(r);
        let a: SocketAddr = r.parse().map_err(|_| anyhow::anyhow!("«{t}» no vale: hacen falta 127.0.0.1 o [::1] y el puerto, sin nombres de equipo"))?;
        ensure!([IpAddr::V4(Ipv4Addr::LOCALHOST), IpAddr::V6(Ipv6Addr::LOCALHOST)].contains(&a.ip()), "«{t}» no es de este equipo: el código que analizas no se manda a ningún otro");
        Ok(Self(a))
    }
}
impl std::fmt::Display for Direccion {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "http://{}", self.0) }
}

/// La conexión en marcha, para poder cortarla desde otro hilo.
pub type Hilo = Arc<Mutex<Option<TcpStream>>>;
pub fn cortar(h: &Hilo) {
    if let Some(c) = h.lock().unwrap_or_else(|e| e.into_inner()).as_ref() { let _ = c.shutdown(std::net::Shutdown::Both); }
}

pub struct Cliente { pub en: Direccion, pub clave: String, pub hilo: Hilo }
impl Cliente {
    /// Devuelve el código y el cuerpo.
    pub fn pedir(&self, metodo: &str, ruta: &str, cuerpo: &[u8], plazo: Duration) -> Result<(u16, Vec<u8>)> {
        self.lineas(metodo, ruta, cuerpo, plazo, &mut |_| false)
    }
    /// Da cada línea según llega. Las que `di` no se queda, y todas si no va bien, se devuelven juntas. `plazo` es lo que
    /// puede estar callado.
    pub fn lineas(&self, metodo: &str, ruta: &str, cuerpo: &[u8], plazo: Duration, di: &mut dyn FnMut(&[u8]) -> bool) -> Result<(u16, Vec<u8>)> {
        let mut c = TcpStream::connect_timeout(&self.en.0, Duration::from_secs(5)).with_context(|| format!("no contesta nadie en {}", self.en))?;
        c.set_read_timeout(Some(plazo))?;
        c.set_write_timeout(Some(Duration::from_secs(30)))?;
        *self.hilo.lock().unwrap_or_else(|e| e.into_inner()) = Some(c.try_clone()?);
        let clave = if self.clave.is_empty() { String::new() } else { format!("Authorization: Bearer {}\r\n", self.clave) };
        let r = (|| {
            c.write_all(format!("{metodo} {ruta} HTTP/1.1\r\nHost: {}\r\n{clave}Content-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", self.en.0, cuerpo.len()).as_bytes())?;
            c.write_all(cuerpo)?;
            let (codigo, r) = entender(BufReader::new(&mut c))?;
            let (mut r, mut b, mut l, mut van) = (BufReader::new(r), vec![], vec![], 0);
            loop {
                l.clear();
                let n = r.by_ref().take(RESPUESTA + 1 - van).read_until(b'\n', &mut l).map_err(|e| if e.kind() == std::io::ErrorKind::InvalidData { anyhow::anyhow!("{e}") } else { anyhow::Error::from(e).context("el servidor del modelo ha dejado de contestar") })?;
                if n == 0 { return Ok((codigo, b)) }
                van += n as u64;
                ensure!(van <= RESPUESTA, "el servidor del modelo contesta demasiado");
                if codigo != 200 || !di(&l) { b.extend_from_slice(&l) }
            }
        })();
        *self.hilo.lock().unwrap_or_else(|e| e.into_inner()) = None;
        r
    }
}

enum Largo { Trozos { queda: u64, primero: bool, fin: bool }, Justo(u64), HastaElFin }
/// El cuerpo de una respuesta, ya sin su envoltorio.
struct Cuerpo<R> { r: R, largo: Largo }
fn raro(t: &str) -> std::io::Error { std::io::Error::new(std::io::ErrorKind::InvalidData, t.to_string()) }
impl<R: BufRead> Read for Cuerpo<R> {
    fn read(&mut self, b: &mut [u8]) -> std::io::Result<usize> {
        if b.is_empty() { return Ok(0) }
        if let Largo::Trozos { queda: queda @ 0, primero, fin } = &mut self.largo {
            if *fin { return Ok(0) }
            let mut l = vec![];
            if !*primero { self.r.by_ref().take(2).read_until(b'\n', &mut l)?; }
            (*primero, l) = (false, vec![]);
            self.r.by_ref().take(256).read_until(b'\n', &mut l)?;
            if l.last() != Some(&b'\n') { return Err(raro("respuesta cortada")) }
            *queda = std::str::from_utf8(&l).ok().and_then(|t| u64::from_str_radix(t.split(';').next()?.trim(), 16).ok()).ok_or_else(|| raro("lo que contesta no es HTTP"))?;
            if *queda == 0 { *fin = true; return Ok(0) }
        }
        let (Largo::Trozos { queda, .. } | Largo::Justo(queda)) = &mut self.largo else { return self.r.read(b) };
        if *queda == 0 { return Ok(0) }
        let tope = usize::try_from(*queda).unwrap_or(usize::MAX).min(b.len());
        let n = self.r.read(&mut b[..tope])?;
        if n == 0 { return Err(raro("respuesta cortada")) }
        *queda -= n as u64;
        Ok(n)
    }
}
fn entender<R: BufRead>(mut r: R) -> Result<(u16, Cuerpo<R>)> {
    const RARO: &str = "lo que contesta no es HTTP";
    let mut b = vec![];
    while !b.ends_with(b"\r\n\r\n") {
        let n = r.by_ref().take(CABEZA.saturating_sub(b.len() as u64)).read_until(b'\n', &mut b).context("el servidor del modelo ha dejado de contestar")?;
        ensure!(n > 0, if b.is_empty() { "el servidor del modelo ha cerrado la conexión" } else { RARO });
    }
    let cabeza = std::str::from_utf8(&b).context(RARO)?;
    let codigo: u16 = cabeza.split("\r\n").next().and_then(|l| l.strip_prefix("HTTP/1.")?.split(' ').nth(1)?.parse().ok()).context(RARO)?;
    if (300..400).contains(&codigo) { bail!("el servidor manda a otra dirección, y no se sigue: el código que analizas no sale de este equipo") }
    let dice = |n: &str| cabeza.split("\r\n").skip(1).filter_map(|l| l.split_once(':')).find(|x| x.0.eq_ignore_ascii_case(n)).map(|x| x.1.trim());
    let largo = if dice("transfer-encoding").is_some_and(|t| t.eq_ignore_ascii_case("chunked")) { Largo::Trozos { queda: 0, primero: true, fin: false } } else { dice("content-length").and_then(|n| n.parse().ok()).map_or(Largo::HastaElFin, Largo::Justo) };
    Ok((codigo, Cuerpo { r, largo }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn solo_este_equipo() {
        for t in ["http://127.0.0.1:8080", "http://127.0.0.1:8080/", "http://[::1]:9/v1", " http://127.0.0.1:1/v1/ "] { assert!(Direccion::leer(t).is_ok(), "{t}") }
        for t in ["https://127.0.0.1:8080", "http://localhost:8080", "http://192.168.1.7:8080", "http://0.0.0.0:80", "http://127.0.0.1", "http://127.0.0.2:80", "http://127.0.0.1:80@ejemplo.invalid", "http://ejemplo.invalid:80", "http://[::ffff:127.0.0.1]:80", "http://[::]:80", "http://127.0.0.1:80/otra", "http://127.1:80", "http://2130706433:80", "127.0.0.1:80", ""] { assert!(Direccion::leer(t).is_err(), "{t}") }
    }
    /// Un servidor que contesta siempre lo mismo, y lo que se le pidió.
    fn fijo(r: &'static [u8]) -> (Cliente, std::thread::JoinHandle<Vec<String>>) {
        let s = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let en = Direccion(s.local_addr().unwrap());
        let h = std::thread::spawn(move || {
            let (mut c, _) = s.accept().unwrap();
            let v = std::io::BufReader::new(c.try_clone().unwrap()).lines().map_while(Result::ok).take_while(|l| !l.is_empty()).collect();
            c.write_all(r).unwrap();
            v
        });
        (Cliente { en, clave: "secreta".into(), hilo: Default::default() }, h)
    }
    #[test]
    fn se_entiende_lo_que_contesta() {
        for (r, sale) in [(&b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nholaX"[..], Some((200, "hola"))), (b"HTTP/1.1 503 No\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nho\r\n2\r\nla\r\n0\r\n\r\n", Some((503, "hola"))), (b"HTTP/1.0 200 OK\r\n\r\nhola", Some((200, "hola"))),
            (b"HTTP/1.1 307 Alli\r\nLocation: http://ejemplo.invalid/\r\n\r\n", None), (b"HTTP/1.1 302 Alli\r\nLocation: http://127.0.0.1:1/\r\n\r\n", None), (b"", None), (b"hola", None),
            (b"HTTP/1.1 200 OK\r\nContent-Length: 99\r\n\r\nhola", None), (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nffffffffffffffff\r\nx", None), (b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nho", None)] {
            let (c, h) = fijo(r);
            assert_eq!(c.pedir("GET", "/health", b"", Duration::from_secs(5)).ok(), sale.map(|(n, t)| (n, t.as_bytes().to_vec())), "{:?}", String::from_utf8_lossy(r));
            let v = h.join().unwrap();
            assert!(v[0] == "GET /health HTTP/1.1" && v.contains(&"Authorization: Bearer secreta".to_string()), "{v:?}");
        }
    }
    #[test]
    fn las_lineas_llegan_enteras_aunque_vengan_partidas() {
        let (c, h) = fijo(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nuna\nd\r\n6;x=1\r\nos\ntre\r\n1\r\ns\r\n0\r\n\r\n");
        let mut v = vec![];
        let r = c.lineas("GET", "/", b"", Duration::from_secs(5), &mut |l| { v.push(String::from_utf8_lossy(l).into_owned()); l != b"tres" }).unwrap();
        h.join().unwrap();
        assert_eq!((v, r), (vec!["una\n".into(), "dos\n".into(), "tres".into()], (200, b"tres".to_vec())));
    }
    #[test]
    fn se_puede_cortar_mientras_se_espera() {
        let s = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let c = Cliente { en: Direccion(s.local_addr().unwrap()), clave: String::new(), hilo: Default::default() };
        let h = c.hilo.clone();
        let t = std::thread::spawn(move || { let x = s.accept().unwrap(); std::thread::sleep(Duration::from_millis(100)); cortar(&h); x });
        let ini = std::time::Instant::now();
        assert!(c.pedir("POST", "/", b"{}", Duration::from_secs(20)).is_err() && ini.elapsed() < Duration::from_secs(5));
        drop(t.join());
    }
}
