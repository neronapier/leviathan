//! Contenedor de Hermes: cabecera, tablas y funciones.
use crate::nucleo::ast::Ex;
use std::sync::Arc;

pub const MAGIA: u64 = 0x1F19_03C1_03BC_1FC6;
/// Versiones cuya lectura se ha contrastado con el compilador oficial.
pub const CONTRASTADAS: &[u32] = &[74, 76, 83, 84, 85, 89, 90, 94, 96, 98, 99];

pub type Cad = Arc<[u16]>;

pub struct Funcion {
    pub nparam: u32,
    pub nombre: u32,
    pub marco: u32,
    pub ini: usize,
    pub tam: usize,
    pub estricta: bool,
    /// 0 no admite llamada, 1 no admite `new`, 2 admite todo.
    pub prohibe: u8,
    /// 0 normal, 1 generadora, 2 asíncrona (solo desde la versión 97).
    pub clase: u8,
    /// (inicio, fin, destino), primero las interiores.
    pub manejadores: Vec<(u32, u32, u32)>,
}

pub struct Archivo<'a> {
    pub b: &'a [u8],
    pub version: u32,
    pub global: u32,
    pub cadenas: Vec<Cad>,
    pub funciones: Vec<Result<Funcion, String>>,
    pub enteros: Vec<Arc<str>>,
    /// Literales de arrays (y también de valores de objetos desde la versión 97).
    pub arrays: &'a [u8],
    pub claves: &'a [u8],
    pub valores: &'a [u8],
    pub formas: Vec<(u32, u32)>,
    /// Módulos CommonJS: (nombre o número, función).
    pub modulos: Vec<(u32, u32)>,
    pub modulos_resueltos: bool,
    pub notas: Vec<String>,
}

pub fn u16e(b: &[u8], p: usize) -> Option<u16> { Some(u16::from_le_bytes(b.get(p..p.checked_add(2)?)?.try_into().ok()?)) }
pub fn u32e(b: &[u8], p: usize) -> Option<u32> { Some(u32::from_le_bytes(b.get(p..p.checked_add(4)?)?.try_into().ok()?)) }
pub fn u64e(b: &[u8], p: usize) -> Option<u64> { Some(u64::from_le_bytes(b.get(p..p.checked_add(8)?)?.try_into().ok()?)) }

struct Cursor<'a> { b: &'a [u8], p: usize }
impl<'a> Cursor<'a> {
    /// Sección siguiente, alineada a cuatro.
    fn sec(&mut self, que: &str, n: u32, tam: usize) -> Result<&'a [u8], String> {
        self.p = self.p.next_multiple_of(4);
        let t = (n as usize).checked_mul(tam).and_then(|t| t.checked_add(self.p));
        let s = t.and_then(|f| self.b.get(self.p..f)).ok_or_else(|| format!("bytecode de Hermes dañado: {que} se sale del archivo"))?;
        self.p += s.len();
        Ok(s)
    }
}

/// También la forma «delta», que guarda las diferencias con otro archivo y lleva la magia negada.
pub fn es(b: &[u8]) -> bool { u64e(b, 0).is_some_and(|m| m == MAGIA || m == !MAGIA) }

pub fn describir(b: &[u8]) -> (String, Option<String>) {
    let falta = admite(b).err();
    (match u32e(b, 8) { Some(v) if u64e(b, 0) == Some(MAGIA) => format!("Hermes (bytecode versión {v})"), _ => "Hermes".into() }, falta)
}

/// Versión, si es una de las contrastadas.
fn admite(b: &[u8]) -> Result<u32, String> {
    if u64e(b, 0) == Some(!MAGIA) { return Err("bytecode de Hermes en forma «delta»: solo guarda diferencias con otro archivo, sin el cual no se puede leer".into()) }
    if u64e(b, 0) != Some(MAGIA) { return Err("no es bytecode de Hermes".into()) }
    let version = u32e(b, 8).ok_or("bytecode de Hermes cortado en la cabecera")?;
    if !CONTRASTADAS.contains(&version) {
        return Err(format!("bytecode de Hermes versión {version}: no se ha contrastado y no se decompila, para no inventar código (admitidas: {})", CONTRASTADAS.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", ")));
    }
    Ok(version)
}

pub fn leer(b: &[u8]) -> Result<Archivo<'_>, String> {
    let version = admite(b)?;
    if b.len() < 128 { return Err("bytecode de Hermes cortado en la cabecera".into()) }
    let mut p = 32;
    let mut sig = || { let v = u32e(b, p).unwrap_or(0); p += 4; v };
    let nuevo = version >= 97;
    let largo = sig();
    let (global, nfun, ntipos, nident, ncad, ndesb, tcad) = (sig(), sig(), sig(), sig(), sig(), sig(), sig());
    let (nbig, tbig) = if version >= 87 { (sig(), sig()) } else { (0, 0) };
    let (nreg, treg) = (sig(), sig());
    let (tarr, tcla) = (sig(), sig());
    let (tval, nformas) = if nuevo { let n = sig(); sig(); (0, n) } else { (sig(), 0) };
    let segmento = sig();
    let nmod = sig();
    if version >= 84 { sig(); }
    sig();
    let opciones = b.get(p).copied().unwrap_or(0);
    let mut notas = vec![];
    if largo as usize != b.len() { notas.push(format!("la cabecera declara {largo} bytes y hay {}", b.len())) }
    let mut c = Cursor { b, p: 128 };
    let tcab = if nuevo { 12 } else { 16 };
    let cabs = c.sec("la tabla de funciones", nfun, tcab)?;
    c.sec("la tabla de clases de cadena", ntipos, 4)?;
    c.sec("la tabla de identificadores", nident, 4)?;
    let cortas = c.sec("la tabla de cadenas", ncad, 4)?;
    let desb = c.sec("la tabla de cadenas largas", ndesb, 8)?;
    let texto = c.sec("el texto de las cadenas", tcad, 1)?;
    let arrays = c.sec("los literales de arrays", tarr, 1)?;
    let claves = c.sec("las claves de objetos", tcla, 1)?;
    let (valores, formas) = if nuevo {
        let f = c.sec("la tabla de formas", nformas, 8)?;
        (arrays, f.as_chunks::<8>().0.iter().map(|x| (u32e(x, 0).unwrap_or(0), u32e(x, 4).unwrap_or(0))).collect())
    } else { (c.sec("los valores de objetos", tval, 1)?, vec![]) };
    let tabla_big = c.sec("la tabla de enteros grandes", nbig, 8)?;
    let datos_big = c.sec("los enteros grandes", tbig, 1)?;
    c.sec("la tabla de expresiones regulares", nreg, 8)?;
    c.sec("las expresiones regulares", treg, 1)?;
    // Hasta la versión 76, la tabla ya resuelta solo lleva la función: el número de módulo es su posición.
    let resueltos = opciones & 2 != 0;
    let modulos: Vec<(u32, u32)> = if resueltos && version < 83 {
        c.sec("la tabla de módulos", nmod, 4)?.as_chunks::<4>().0.iter().enumerate().map(|(i, x)| (segmento.wrapping_add(i as u32), u32::from_le_bytes(*x))).collect()
    } else {
        c.sec("la tabla de módulos", nmod, 8)?.as_chunks::<8>().0.iter().map(|x| (u32e(x, 0).unwrap_or(0), u32e(x, 4).unwrap_or(0))).collect()
    };

    // Las cadenas repetidas comparten zona: se limita lo que ocupan juntas.
    let mut total = 0usize;
    let mut cadenas = Vec::with_capacity(ncad as usize);
    let mut malas = 0usize;
    for i in 0..ncad as usize {
        let e = u32e(cortas, i * 4).unwrap_or(0);
        let (ancha, mut o, mut n) = (e & 1 == 1, (e >> 1 & 0x7f_ffff) as usize, (e >> 24) as usize);
        if n == 255 {
            (o, n) = match (u32e(desb, o * 8), u32e(desb, o * 8 + 4)) { (Some(a), Some(b)) => (a as usize, b as usize), _ => (usize::MAX, 0) };
        }
        let bytes = if ancha { n.saturating_mul(2) } else { n };
        total = total.saturating_add(bytes);
        let s = o.checked_add(bytes).and_then(|f| texto.get(o..f)).filter(|_| total <= b.len().saturating_mul(8).saturating_add(1 << 20));
        let Some(s) = s else { malas += 1; cadenas.push(Arc::from([])); continue };
        cadenas.push(if ancha { s.as_chunks::<2>().0.iter().map(|x| u16::from_le_bytes(*x)).collect() } else { s.iter().map(|&x| x as u16).collect() });
    }
    if malas > 0 { notas.push(format!("{malas} cadenas dañadas: se dejan vacías")) }
    let funciones = (0..nfun as usize).map(|i| funcion(b, &cabs[i * tcab..][..tcab], version)).collect();
    let enteros = (0..nbig as usize).map(|i| {
        let (o, n) = (u32e(tabla_big, i * 8).unwrap_or(0) as usize, u32e(tabla_big, i * 8 + 4).unwrap_or(0) as usize);
        decimal(o.checked_add(n).and_then(|f| datos_big.get(o..f)).unwrap_or(&[])).into()
    }).collect();
    Ok(Archivo { b, version, global, cadenas, funciones, enteros, arrays, claves, valores, formas, modulos, modulos_resueltos: resueltos, notas })
}

fn funcion(b: &[u8], c: &[u8], version: u32) -> Result<Funcion, String> {
    let mal = || "cabecera de función dañada".to_string();
    let w = |i: usize| u32e(c, i * 4).unwrap_or(0);
    let nuevo = version >= 97;
    let mut op = c[c.len() - 1];
    let (ini, nparam, tam, nombre, marco, mut info);
    if op >> 5 & 1 == 1 {
        let g = if nuevo { (w(1) >> 14 & 0xff) << 24 | (w(0) & 0xff_ffff) } else { (w(2) & 0x1ff_ffff) << 16 | (w(0) & 0x1ff_ffff) } as usize;
        let l = |i: usize| u32e(b, g + i * 4).ok_or_else(mal);
        if nuevo {
            (ini, nparam, tam, nombre, marco) = (l(0)?, l(1)?, l(3)?, l(4)?, l(7)?);
            info = g + if version == 98 { 37 } else { 36 };
        } else {
            (ini, nparam, tam, nombre, marco) = (l(0)?, l(1)?, l(2)?, l(3)?, l(5)?);
            info = g + 31;
        }
        op = *b.get(info - 1).ok_or_else(mal)?;
    } else if nuevo {
        (ini, nparam, tam, nombre, marco, info) = (w(0) & 0x1ff_ffff, w(0) >> 25 & 31, w(1) & 0x3fff, w(1) >> 14 & 0xff, w(2) & 0xff, 0);
    } else {
        (ini, nparam, tam, nombre, marco, info) = (w(0) & 0x1ff_ffff, w(0) >> 25, w(1) & 0x7fff, w(1) >> 15, w(2) >> 25, (w(2) & 0x1ff_ffff) as usize);
    }
    let (ini, tam) = (ini as usize, tam as usize);
    if ini.checked_add(tam).is_none_or(|f| f > b.len()) { return Err("su código se sale del archivo".into()) }
    let mut manejadores = vec![];
    if op >> 3 & 1 == 1 {
        info = info.next_multiple_of(4);
        let n = u32e(b, info).ok_or_else(mal)? as usize;
        let t = n.checked_mul(12).and_then(|t| b.get(info + 4..(info + 4).checked_add(t)?)).ok_or("tabla de excepciones dañada")?;
        manejadores = t.as_chunks::<12>().0.iter().map(|x| (u32e(x, 0).unwrap_or(0), u32e(x, 4).unwrap_or(0), u32e(x, 8).unwrap_or(0))).collect();
    }
    Ok(Funcion { nparam, nombre, marco, ini, tam, estricta: op >> 2 & 1 == 1, prohibe: op & 3, clase: if nuevo { op >> 6 } else { 0 }, manejadores })
}

/// Entero en complemento a dos, de menor a mayor peso, a decimal.
fn decimal(b: &[u8]) -> String {
    // El coste es cuadrático: por encima de este tamaño se escribe en hexadecimal.
    let neg = b.last().is_some_and(|x| x & 0x80 != 0);
    let mut m: Vec<u8> = b.to_vec();
    if neg {
        let mut lleva = true;
        for x in &mut m { *x = !*x; if lleva { (*x, lleva) = x.overflowing_add(1); } }
    }
    while m.last() == Some(&0) { m.pop(); }
    if m.is_empty() { return "0".into() }
    let mut s = String::new();
    if m.len() > 512 {
        s = "0x".into();
        for (i, x) in m.iter().rev().enumerate() { s += &if i == 0 { format!("{x:x}") } else { format!("{x:02x}") } }
    } else {
        let mut dig: Vec<String> = vec![];
        while !m.is_empty() {
            let mut r = 0u64;
            for x in m.iter_mut().rev() { let v = r << 8 | *x as u64; *x = (v / 1_000_000_000) as u8; r = v % 1_000_000_000; }
            while m.last() == Some(&0) { m.pop(); }
            dig.push(if m.is_empty() { r.to_string() } else { format!("{r:09}") });
        }
        s.extend(dig.into_iter().rev());
    }
    if neg { format!("-{s}") } else { s }
}

impl Archivo<'_> {
    pub fn cadena(&self, i: u32) -> Result<Cad, String> { self.cadenas.get(i as usize).cloned().ok_or_else(|| format!("cadena {i} inexistente")) }

    /// `n` literales de una zona a partir de `p`.
    pub fn literales(&self, zona: &[u8], p: usize, n: usize, claves: bool) -> Result<Vec<Ex>, String> {
        let mal = || "literales dañados".to_string();
        let mut b = zona.get(p..).ok_or_else(mal)?;
        // El máximo por grupo son 4095 literales en dos bytes de cabecera.
        if n > b.len().saturating_mul(4096) { return Err(mal()) }
        let mut r = Vec::with_capacity(n.min(1 << 16));
        fn saca<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> { let (x, y) = b.split_at_checked(n)?; *b = y; Some(x) }
        while r.len() < n {
            let t = saca(&mut b, 1).ok_or_else(mal)?[0];
            let mut k = (t & 15) as usize;
            if t & 0x80 != 0 { k = k << 8 | saca(&mut b, 1).ok_or_else(mal)?[0] as usize }
            for _ in 0..k {
                if r.len() >= n { break }
                r.push(match t >> 4 & 7 {
                    0 if claves => return Err("clave privada en un objeto literal".into()),
                    0 => Ex::Nulo,
                    1 => Ex::Bool(true),
                    2 => Ex::Bool(false),
                    3 => Ex::num(f64::from_bits(u64e(saca(&mut b, 8).ok_or_else(mal)?, 0).unwrap_or(0))),
                    4 => Ex::Str(self.cadena(u32e(saca(&mut b, 4).ok_or_else(mal)?, 0).unwrap_or(0))?),
                    5 => Ex::Str(self.cadena(u16e(saca(&mut b, 2).ok_or_else(mal)?, 0).unwrap_or(0) as u32)?),
                    6 if self.version >= 97 => Ex::Indef,
                    6 => Ex::Str(self.cadena(saca(&mut b, 1).ok_or_else(mal)?[0] as u32)?),
                    _ => Ex::num(u32e(saca(&mut b, 4).ok_or_else(mal)?, 0).unwrap_or(0) as i32 as f64),
                });
            }
            if k == 0 && b.is_empty() { return Err(mal()) }
        }
        Ok(r)
    }
}
