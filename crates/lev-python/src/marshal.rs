//! Lectura del formato `marshal` de CPython, con límites frente a entradas hostiles.

use std::sync::Arc;

#[derive(Clone, Debug)]
pub enum Valor {
    Nulo,
    Nada,
    Si,
    No,
    Elipsis,
    /// Entero que cabe en 64 bits.
    Ent(i64),
    /// Entero grande: signo y magnitud en hexadecimal.
    EntGrande(bool, Arc<str>),
    /// Real, guardado por sus bits para poder comparar.
    Real(u64),
    Complejo(u64, u64),
    Txt(Arc<str>),
    /// Cadena con sustitutos sueltos: puntos de código.
    TxtRaro(Arc<[u32]>),
    Bytes(Arc<[u8]>),
    Tupla(Arc<Compuesto>),
    Lista(Arc<Compuesto>),
    Congelado(Arc<Compuesto>),
    Rebanada(Arc<Compuesto>),
    Codigo(usize),
}

/// Elementos de un valor compuesto y número total de nodos (para acotar la impresión).
#[derive(Debug)]
pub struct Compuesto {
    pub v: Vec<Valor>,
    pub peso: u64,
}

impl PartialEq for Valor {
    fn eq(&self, o: &Self) -> bool {
        use Valor::*;
        match (self, o) {
            (Nulo, Nulo) | (Nada, Nada) | (Si, Si) | (No, No) | (Elipsis, Elipsis) => true,
            (Ent(a), Ent(b)) => a == b,
            (EntGrande(s, a), EntGrande(t, b)) => s == t && a == b,
            (Real(a), Real(b)) => a == b,
            (Complejo(a, b), Complejo(c, d)) => a == c && b == d,
            (Txt(a), Txt(b)) => a == b,
            (TxtRaro(a), TxtRaro(b)) => a == b,
            (Bytes(a), Bytes(b)) => a == b,
            (Tupla(a), Tupla(b)) | (Lista(a), Lista(b)) | (Congelado(a), Congelado(b)) | (Rebanada(a), Rebanada(b)) => {
                Arc::ptr_eq(a, b) || (a.peso == b.peso && a.peso < 1_000_000 && a.v == b.v)
            }
            (Codigo(a), Codigo(b)) => a == b,
            _ => false,
        }
    }
}

impl Valor {
    pub fn peso(&self) -> u64 {
        match self {
            Valor::Tupla(c) | Valor::Lista(c) | Valor::Congelado(c) | Valor::Rebanada(c) => c.peso,
            Valor::Txt(s) => 1 + s.len() as u64 / 16,
            Valor::Bytes(s) => 1 + s.len() as u64 / 8,
            _ => 1,
        }
    }
    pub fn txt(&self) -> Option<&Arc<str>> {
        if let Valor::Txt(s) = self { Some(s) } else { None }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Codigo {
    pub args: u32,
    pub solo_pos: u32,
    pub solo_clave: u32,
    pub flags: u32,
    pub code: Arc<[u8]>,
    pub consts: Vec<Valor>,
    pub names: Vec<Arc<str>>,
    /// ≤3.10: varnames; ≥3.11: localsplusnames completo.
    pub locales: Vec<Arc<str>>,
    /// Solo ≥3.11: clase de cada local (0x20 local, 0x40 celda, 0x80 libre).
    pub clases: Arc<[u8]>,
    pub celdas: Vec<Arc<str>>,
    pub libres: Vec<Arc<str>>,
    pub nombre: Arc<str>,
    pub cualificado: Arc<str>,
    pub archivo: Arc<str>,
    pub linea: u32,
    pub lineas: Arc<[u8]>,
    pub excepciones: Arc<[u8]>,
}

pub struct Modulo {
    pub ver: u8,
    pub codigos: Vec<Codigo>,
    pub raiz: usize,
}

pub fn version(magia: u16) -> Option<u8> {
    Some(match magia {
        3400..=3419 => 8,
        3420..=3429 => 9,
        3430..=3449 => 10,
        3450..=3499 => 11,
        3500..=3549 => 12,
        3550..=3599 => 13,
        3600..=3649 => 14,
        _ => return None,
    })
}

struct Lector<'a> {
    b: &'a [u8],
    i: usize,
    refs: Vec<Valor>,
    codigos: Vec<Codigo>,
    ver: u8,
}

const HONDURA: u32 = 400;

type R<T> = Result<T, String>;

pub fn leer(b: &[u8]) -> R<Modulo> {
    if b.len() < 16 || b[2] != b'\r' || b[3] != b'\n' {
        return Err("no es un archivo .pyc de CPython 3.8 o posterior".into());
    }
    let magia = u16::from_le_bytes([b[0], b[1]]);
    let ver = version(magia).ok_or_else(|| format!("versión de bytecode no admitida (número mágico {magia}); se admiten CPython 3.8 a 3.14"))?;
    let mut l = Lector { b, i: 16, refs: vec![], codigos: vec![], ver };
    match l.valor(0)? {
        Valor::Codigo(raiz) => Ok(Modulo { ver, codigos: l.codigos, raiz }),
        _ => Err("el .pyc no contiene un objeto de código".into()),
    }
}

impl Lector<'_> {
    fn toma(&mut self, n: usize) -> R<&[u8]> {
        let f = self.i.checked_add(n).filter(|&f| f <= self.b.len()).ok_or("archivo .pyc truncado")?;
        let s = &self.b[self.i..f];
        self.i = f;
        Ok(s)
    }
    fn u8(&mut self) -> R<u8> {
        Ok(self.toma(1)?[0])
    }
    fn i32(&mut self) -> R<i32> {
        let s = self.toma(4)?;
        Ok(i32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }
    fn largo(&mut self) -> R<usize> {
        usize::try_from(self.i32()?).map_err(|_| "tamaño negativo en marshal".into())
    }
    fn f64(&mut self) -> R<u64> {
        let s = self.toma(8)?;
        Ok(u64::from_le_bytes(s.try_into().map_err(|_| "real truncado")?))
    }
    fn f64_txt(&mut self) -> R<u64> {
        let n = self.u8()? as usize;
        let s = self.toma(n)?;
        let t = std::str::from_utf8(s).map_err(|_| "real ilegible")?;
        Ok(t.trim().parse::<f64>().map_err(|_| "real ilegible")?.to_bits())
    }
    fn lista(&mut self, n: usize, h: u32) -> R<Compuesto> {
        // Cada elemento ocupa al menos un byte.
        if n > self.b.len() - self.i {
            return Err("tamaño imposible en marshal".into());
        }
        let mut v = Vec::with_capacity(n.min(4096));
        let mut peso = 1u64;
        for _ in 0..n {
            let x = self.valor(h + 1)?;
            peso = peso.saturating_add(x.peso());
            v.push(x);
        }
        Ok(Compuesto { v, peso })
    }
    fn texto(&mut self, n: usize) -> R<Valor> {
        let s = self.toma(n)?;
        Ok(match std::str::from_utf8(s) {
            Ok(t) => Valor::Txt(t.into()),
            Err(_) => Valor::TxtRaro(utf8_laxo(s).into()),
        })
    }
    fn valor(&mut self, h: u32) -> R<Valor> {
        if h > HONDURA {
            return Err("anidamiento excesivo en marshal".into());
        }
        let t = self.u8()?;
        let marca = t & 0x80 != 0;
        let t = t & 0x7f;
        // Los contenedores reservan su referencia antes de leer el contenido.
        let hueco = if marca && matches!(t, b'(' | b')' | b'<' | b'>' | b'c' | b'[' | b':') {
            self.refs.push(Valor::Nulo);
            Some(self.refs.len() - 1)
        } else {
            None
        };
        let v = match t {
            b'0' => Valor::Nulo,
            b'N' => Valor::Nada,
            b'T' => Valor::Si,
            b'F' => Valor::No,
            b'.' => Valor::Elipsis,
            b'i' => Valor::Ent(self.i32()? as i64),
            b'I' => Valor::Ent(self.f64()? as i64),
            b'f' => Valor::Real(self.f64_txt()?),
            b'g' => Valor::Real(self.f64()?),
            b'x' => Valor::Complejo(self.f64_txt()?, self.f64_txt()?),
            b'y' => Valor::Complejo(self.f64()?, self.f64()?),
            b'l' => self.entero()?,
            b's' => {
                let n = self.largo()?;
                Valor::Bytes(self.toma(n)?.into())
            }
            b't' | b'u' | b'a' | b'A' => {
                let n = self.largo()?;
                self.texto(n)?
            }
            b'z' | b'Z' => {
                let n = self.u8()? as usize;
                self.texto(n)?
            }
            b'r' => {
                let n = self.largo()?;
                return match self.refs.get(n) {
                    Some(Valor::Nulo) | None => Err("referencia inválida en marshal".into()),
                    Some(v) => Ok(v.clone()),
                };
            }
            b')' => {
                let n = self.u8()? as usize;
                Valor::Tupla(Arc::new(self.lista(n, h)?))
            }
            b'(' => {
                let n = self.largo()?;
                Valor::Tupla(Arc::new(self.lista(n, h)?))
            }
            b'[' => {
                let n = self.largo()?;
                Valor::Lista(Arc::new(self.lista(n, h)?))
            }
            b'<' | b'>' => {
                let n = self.largo()?;
                Valor::Congelado(Arc::new(self.lista(n, h)?))
            }
            b':' => Valor::Rebanada(Arc::new(self.lista(3, h)?)),
            b'c' => self.codigo(h)?,
            _ => return Err(format!("tipo marshal desconocido 0x{t:02x}")),
        };
        if let Some(k) = hueco {
            self.refs[k] = v.clone();
        } else if marca {
            self.refs.push(v.clone());
        }
        Ok(v)
    }
    fn entero(&mut self) -> R<Valor> {
        let n = self.i32()?;
        let k = n.unsigned_abs() as usize;
        let s = self.toma(k.checked_mul(2).ok_or("entero imposible")?)?;
        let mut hex: Vec<u8> = Vec::with_capacity(k * 4);
        let (mut ac, mut bits) = (0u32, 0);
        for d in s.chunks_exact(2) {
            ac |= (u16::from_le_bytes([d[0], d[1]]) as u32 & 0x7fff) << bits;
            bits += 15;
            while bits >= 4 {
                hex.push(b"0123456789abcdef"[(ac & 15) as usize]);
                ac >>= 4;
                bits -= 4;
            }
        }
        hex.push(b"0123456789abcdef"[(ac & 15) as usize]);
        while hex.len() > 1 && hex.last() == Some(&b'0') {
            hex.pop();
        }
        hex.reverse();
        let h = String::from_utf8(hex).unwrap_or_default();
        if h.len() <= 15 {
            let x = i64::from_str_radix(&h, 16).unwrap_or(0);
            return Ok(Valor::Ent(if n < 0 { -x } else { x }));
        }
        Ok(Valor::EntGrande(n < 0, h.into()))
    }
    fn nombres(&mut self, h: u32) -> R<Vec<Arc<str>>> {
        match self.valor(h + 1)? {
            Valor::Tupla(t) => t.v.iter().map(|x| x.txt().cloned().ok_or_else(|| "nombre no textual".to_string())).collect(),
            _ => Err("se esperaba una tupla de nombres".into()),
        }
    }
    fn bytes(&mut self, h: u32) -> R<Arc<[u8]>> {
        match self.valor(h + 1)? {
            Valor::Bytes(b) => Ok(b),
            _ => Err("se esperaban bytes".into()),
        }
    }
    fn cadena(&mut self, h: u32) -> R<Arc<str>> {
        match self.valor(h + 1)? {
            Valor::Txt(b) => Ok(b),
            Valor::TxtRaro(_) => Ok("?".into()),
            _ => Err("se esperaba un texto".into()),
        }
    }
    fn codigo(&mut self, h: u32) -> R<Valor> {
        let mut c = Codigo { args: self.i32()? as u32, solo_pos: self.i32()? as u32, solo_clave: self.i32()? as u32, ..Default::default() };
        if self.ver <= 10 {
            self.i32()?; // nlocals
        }
        self.i32()?; // tamaño de pila
        c.flags = self.i32()? as u32;
        c.code = self.bytes(h)?;
        c.consts = match self.valor(h + 1)? {
            Valor::Tupla(t) => t.v.clone(),
            _ => return Err("constantes ilegibles".into()),
        };
        c.names = self.nombres(h)?;
        c.locales = self.nombres(h)?;
        if self.ver <= 10 {
            c.libres = self.nombres(h)?;
            c.celdas = self.nombres(h)?;
        } else {
            c.clases = self.bytes(h)?;
            for (n, k) in c.locales.iter().zip(c.clases.iter()) {
                if k & 0x40 != 0 {
                    c.celdas.push(n.clone());
                }
                if k & 0x80 != 0 {
                    c.libres.push(n.clone());
                }
            }
        }
        c.archivo = self.cadena(h)?;
        c.nombre = self.cadena(h)?;
        c.cualificado = if self.ver >= 11 { self.cadena(h)? } else { c.nombre.clone() };
        c.linea = self.i32()? as u32;
        c.lineas = self.bytes(h)?;
        if self.ver >= 11 {
            c.excepciones = self.bytes(h)?;
        }
        let np = c.args as u64 + c.solo_clave as u64 + (c.flags >> 2 & 1) as u64 + (c.flags >> 3 & 1) as u64;
        if np > c.locales.len() as u64 || c.solo_pos > c.args {
            return Err("cabecera de función incoherente".into());
        }
        self.codigos.push(c);
        Ok(Valor::Codigo(self.codigos.len() - 1))
    }
}

/// UTF-8 con sustitutos (`surrogatepass`); los bytes inválidos se dejan como U+FFFD.
fn utf8_laxo(s: &[u8]) -> Vec<u32> {
    let mut r = vec![];
    let mut i = 0;
    while i < s.len() {
        let b = s[i] as u32;
        let (n, ini) = match b {
            0..=0x7f => (1, b),
            0xc0..=0xdf => (2, b & 0x1f),
            0xe0..=0xef => (3, b & 0xf),
            0xf0..=0xf7 => (4, b & 7),
            _ => (0, 0),
        };
        if n == 0 || i + n > s.len() || s[i + 1..i + n].iter().any(|c| c & 0xc0 != 0x80) {
            r.push(0xfffd);
            i += 1;
            continue;
        }
        r.push(s[i + 1..i + n].iter().fold(ini, |a, &c| a << 6 | (c as u32 & 0x3f)));
        i += n;
    }
    r
}
