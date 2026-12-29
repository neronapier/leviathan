//! Lo justo de HTTP para hablar con un servidor de este mismo equipo.
//!
//! La dirección se da en cifras y solo puede ser 127.0.0.1 o ::1: no se resuelve ningún nombre, no se usa ningún
//! intermediario y no se sigue ninguna redirección, así que lo que se manda no puede acabar en otro equipo.
use anyhow::{bail, ensure, Context, Result};
use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// Lo que ocupa como mucho una respuesta.
const RESPUESTA: u64 = 8 << 20;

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
        let mut c = TcpStream::connect_timeout(&self.en.0, Duration::from_secs(5)).with_context(|| format!("no contesta nadie en {}", self.en))?;
        c.set_read_timeout(Some(plazo))?;
        c.set_write_timeout(Some(Duration::from_secs(30)))?;
        *self.hilo.lock().unwrap_or_else(|e| e.into_inner()) = Some(c.try_clone()?);
        let clave = if self.clave.is_empty() { String::new() } else { format!("Authorization: Bearer {}\r\n", self.clave) };
        let r = (|| {
            c.write_all(format!("{metodo} {ruta} HTTP/1.1\r\nHost: {}\r\n{clave}Content-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", self.en.0, cuerpo.len()).as_bytes())?;
            c.write_all(cuerpo)?;
            let mut b = vec![];
            (&mut c).take(RESPUESTA + 1).read_to_end(&mut b).context("el servidor del modelo ha dejado de contestar")?;
            ensure!(b.len() as u64 <= RESPUESTA, "el servidor del modelo contesta demasiado");
            entender(&b)
        })();
        *self.hilo.lock().unwrap_or_else(|e| e.into_inner()) = None;
        r
    }
}

fn entender(b: &[u8]) -> Result<(u16, Vec<u8>)> {
    const RARO: &str = "lo que contesta no es HTTP";
    let k = b.windows(4).position(|w| w == b"\r\n\r\n").context(if b.is_empty() { "el servidor del modelo ha cerrado la conexión" } else { RARO })?;
    let cabeza = std::str::from_utf8(&b[..k]).context(RARO)?;
    let mut lineas = cabeza.split("\r\n");
    let codigo: u16 = lineas.next().and_then(|l| l.strip_prefix("HTTP/1.")?.split(' ').nth(1)?.parse().ok()).context(RARO)?;
    if (300..400).contains(&codigo) { bail!("el servidor manda a otra dirección, y no se sigue: el código que analizas no sale de este equipo") }
    let dice = |n: &str| cabeza.split("\r\n").skip(1).filter_map(|l| l.split_once(':')).find(|x| x.0.eq_ignore_ascii_case(n)).map(|x| x.1.trim().to_string());
    let mut resto = &b[k + 4..];
    if dice("transfer-encoding").is_some_and(|t| t.eq_ignore_ascii_case("chunked")) {
        let mut r = vec![];
        loop {
            let k = resto.windows(2).position(|w| w == b"\r\n").context("respuesta cortada")?;
            let n = std::str::from_utf8(&resto[..k]).ok().and_then(|t| usize::from_str_radix(t.split(';').next()?.trim(), 16).ok()).context(RARO)?;
            if n == 0 { return Ok((codigo, r)) }
            let trozo = k.checked_add(2).and_then(|i| resto.get(i..i.checked_add(n)?)).context("respuesta cortada")?;
            r.extend(trozo);
            resto = resto.get(k + 2 + n + 2..).context("respuesta cortada")?;
        }
    }
    if let Some(n) = dice("content-length").and_then(|n| n.parse::<usize>().ok()) { resto = resto.get(..n).context("respuesta cortada")? }
    Ok((codigo, resto.to_vec()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::BufRead;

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
