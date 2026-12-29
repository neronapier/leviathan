//! Archivos .pak de Unreal: índice y contenido sin cifrar.
use crate::deteccion::parte;
use crate::util::*;
use crate::{Arbol, Extraido, Informe};
use rayon::prelude::*;

const MARCA: u32 = 0x5a6f_12e1;
pub struct Pie {
    pub version: u32,
    pub cifrado: bool,
    indice: (u64, u64),
    metodos: Vec<String>,
}
#[derive(Clone, Default)]
struct Entrada {
    ruta: String,
    pos: u64,
    comprimido: u64,
    largo: u64,
    metodo: u32,
    cifrada: bool,
    /// Principio y fin de cada bloque, desde el principio del archivo.
    bloques: Vec<(u64, u64)>,
    bloque: u32,
}
pub fn pie(a: &dyn Arbol, r: &str) -> Option<Pie> {
    let n = a.largo(r);
    // El pie mide de 44 a 222 bytes según la versión.
    let k = n.min(256);
    let c = a.trozo(r, n - k, k as usize);
    let i = memchr::memmem::rfind(&c, &MARCA.to_le_bytes())?;
    let mut l = Lector::nuevo(&c, false);
    l.i = i + 4;
    let version = l.u32().ok().filter(|v| (1..=12).contains(v))?;
    let indice = (l.u64().ok()?, l.u64().ok()?);
    if indice.0.checked_add(indice.1).is_none_or(|f| f > n) {
        return None;
    }
    l.bytes(20).ok()?;
    let cifrado = version >= 4 && i > 0 && c[i - 1] == 1;
    if version == 9 {
        l.u8().ok()?;
    }
    let mut metodos = vec![];
    if version >= 8 {
        while let Ok(b) = l.bytes(32) {
            metodos.push(String::from_utf8_lossy(b).trim_end_matches('\0').to_string());
        }
    }
    Some(Pie { version, cifrado, indice, metodos })
}
/// Texto con su largo delante; negativo si es UTF-16.
fn texto(l: &mut Lector) -> Res<String> {
    let n = l.i32()?;
    let t = if n >= 0 {
        String::from_utf8_lossy(l.bytes(n as usize)?).into_owned()
    } else {
        let b = l.bytes((n.unsigned_abs() as usize).checked_mul(2).ok_or("texto imposible")?)?;
        String::from_utf16_lossy(&b.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>())
    };
    Ok(t.trim_end_matches('\0').to_string())
}
impl Pie {
    fn corta(&self) -> bool {
        self.version == 8 && self.metodos.len() == 4
    }
    /// Ficha completa de un archivo, como la guardan el índice antiguo y la cabecera de cada contenido.
    fn ficha(&self, l: &mut Lector) -> Res<Entrada> {
        let (pos, comprimido, largo) = (l.u64()?, l.u64()?, l.u64()?);
        // La primera revisión de la versión 8 tenía cuatro métodos y los citaba con un solo byte.
        let metodo = if self.corta() { l.u8()? as u32 } else { l.u32()? };
        let mut e = Entrada { pos, comprimido, largo, metodo, ..Default::default() };
        if self.version == 1 {
            l.u64()?;
        }
        l.bytes(20)?;
        if self.version >= 3 {
            if e.metodo != 0 {
                for _ in 0..l.cuenta(16)? {
                    e.bloques.push((l.u64()?, l.u64()?));
                }
            }
            e.cifrada = l.u8()? & 1 != 0;
            e.bloque = l.u32()?;
        }
        Ok(e)
    }
    /// Tamaño de la ficha que precede al contenido.
    fn cabecera(&self, metodo: u32, bloques: usize) -> u64 {
        (if self.corta() { 45 } else { 48 }) + if self.version == 1 { 8 } else { 0 } + if self.version >= 3 { 5 + if metodo != 0 { 4 + 16 * bloques as u64 } else { 0 } } else { 0 }
    }
    /// Ficha abreviada de los índices desde la versión 10.
    fn breve(&self, l: &mut Lector) -> Res<Entrada> {
        let m = l.u32()?;
        let mut e = Entrada { metodo: m >> 23 & 0x3f, cifrada: m >> 22 & 1 != 0, ..Default::default() };
        let n = (m >> 6 & 0xffff) as usize;
        e.bloque = if m & 0x3f == 0x3f { l.u32()? } else { (m & 0x3f) << 11 };
        let mut num = |bit: u32| if m >> bit & 1 != 0 { l.u32().map(u64::from) } else { l.u64() };
        e.pos = num(31)?;
        e.largo = num(30)?;
        e.comprimido = if e.metodo != 0 { num(29)? } else { e.largo };
        let mut p = self.cabecera(e.metodo, n);
        if n == 1 && !e.cifrada {
            e.bloques.push((p, p.saturating_add(e.comprimido)));
        } else {
            for _ in 0..n {
                let k = l.u32()? as u64;
                e.bloques.push((p, p + k));
                p += if e.cifrada { k.next_multiple_of(16) } else { k };
            }
        }
        Ok(e)
    }
    fn indice(&self, a: &dyn Arbol, r: &str) -> Res<Vec<Entrada>> {
        let b = parte(a, r, self.indice.0, self.indice.1)?;
        let mut l = Lector::nuevo(&b, false);
        let monte = texto(&mut l)?;
        let monte = monte.trim_start_matches("../").trim_start_matches('/').to_string();
        let mut v = vec![];
        if self.version < 10 {
            for _ in 0..l.cuenta(52)? {
                let ruta = texto(&mut l)?;
                v.push(Entrada { ruta: format!("{monte}{ruta}"), ..self.ficha(&mut l)? });
            }
            return Ok(v);
        }
        let _total = l.u32()?;
        l.u64()?;
        if l.u32()? != 0 {
            l.bytes(36)?;
        }
        if l.u32()? == 0 {
            return Err("el índice no guarda los nombres de los archivos".into());
        }
        let (pos, largo) = (l.u64()?, l.u64()?);
        l.bytes(20)?;
        let breves = l.bloque()?;
        let sueltas = (0..l.cuenta(53)?).map(|_| self.ficha(&mut l)).collect::<Res<Vec<_>>>()?;
        let d = parte(a, r, pos, largo)?;
        let mut l = Lector::nuevo(&d, false);
        for _ in 0..l.cuenta(8)? {
            let carpeta = texto(&mut l)?;
            for _ in 0..l.cuenta(8)? {
                let n = texto(&mut l)?;
                let i = l.i32()?;
                let e = if i >= 0 {
                    let mut x = Lector::nuevo(breves, false);
                    x.i = i as usize;
                    self.breve(&mut x)?
                } else if i == i32::MIN {
                    continue;
                } else {
                    sueltas.get(-(i + 1) as usize).cloned().ok_or("ficha inexistente")?
                };
                v.push(Entrada { ruta: format!("{monte}{}/{n}", carpeta.trim_matches('/')), ..e });
            }
        }
        Ok(v)
    }
    fn metodo(&self, m: u32) -> &str {
        match (self.version >= 8, m) {
            (true, m) => self.metodos.get((m as usize).wrapping_sub(1)).map_or("?", |s| s),
            (_, 1) => "Zlib",
            (_, 2) => "Gzip",
            _ => "Oodle o propio",
        }
    }
    fn contenido(&self, a: &dyn Arbol, r: &str, e: &Entrada) -> Res<Vec<u8>> {
        if e.metodo == 0 {
            let i = e.pos.checked_add(self.cabecera(0, 0)).ok_or("posición imposible")?;
            return parte(a, r, i, e.largo);
        }
        let m = self.metodo(e.metodo).to_string();
        if e.largo > TOPE as u64 {
            return Err("archivo demasiado grande".into());
        }
        let mut v = vec![];
        for (i, f) in &e.bloques {
            // Hasta la versión 4 las posiciones cuentan desde el principio del pak.
            let i2 = if self.version >= 5 { e.pos.checked_add(*i) } else { Some(*i) }.ok_or("posición imposible")?;
            let d = parte(a, r, i2, f.checked_sub(*i).ok_or("bloque imposible")?)?;
            let n = (e.largo as usize).saturating_sub(v.len()).min(if e.bloque == 0 { usize::MAX } else { e.bloque as usize });
            v.extend(match &*m {
                "Zlib" => zlib(&d, n)?,
                "Gzip" => leer_max(flate2::read::GzDecoder::new(&d[..]), n)?,
                "Zstd" => zstd(&d, n)?,
                "LZ4" => lz4(&d, n)?,
                _ => return Err(format!("compresión {m} sin soporte")),
            });
        }
        if v.len() as u64 != e.largo { Err("el contenido no tiene el tamaño declarado".into()) } else { Ok(v) }
    }
}
pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    for r in a.rutas().iter().filter(|r| r.to_lowercase().ends_with(".pak")) {
        let Some(p) = pie(a, r) else { continue };
        if p.cifrado {
            inf.nota(format!("{r}: el índice está cifrado: no se abre"));
            continue;
        }
        let v = match p.indice(a, r) {
            Ok(v) => v,
            Err(e) => {
                inf.nota(format!("{r}: {e}"));
                continue;
            }
        };
        let cifradas = v.iter().filter(|e| e.cifrada).count();
        if cifradas > 0 {
            inf.nota(format!("{r}: {cifradas} archivos cifrados, que no se abren"));
        }
        let base = format!("{}/", ruta_segura(r));
        let mut t = String::from("ruta,bytes,compresion,cifrado\n");
        for e in &v {
            t += &format!("{},{},{},{}\n", csv(&e.ruta), e.largo, if e.metodo == 0 { "" } else { p.metodo(e.metodo) }, if e.cifrada { "sí" } else { "no" });
        }
        salida(Extraido { ruta: format!("{base}indice.csv"), datos: t.into_bytes() });
        for t in v.chunks(64) {
            let h: Vec<_> = t.par_iter().filter(|e| !e.cifrada).map(|e| (&e.ruta, protegido(|| p.contenido(a, r, e)))).collect();
            for (n, d) in h {
                match d {
                    Ok(datos) => salida(Extraido { ruta: format!("{base}{}", ruta_segura(n)), datos }),
                    Err(e) => inf.nota(format!("{base}{n}: {e}")),
                }
            }
        }
    }
}
