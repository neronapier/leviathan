//! Datos serializados de Ruby (Marshal 4.8), pasados a JSON. No crea objetos de Ruby ni llama a nada.
use crate::util::*;
use serde_json::{Map, Value, json};
use std::cell::Cell;

/// Anidamiento máximo al leer y al escribir; los datos de RPG Maker no pasan de diez niveles.
const HONDO: usize = 100;
/// Nodos de JSON: un mismo objeto citado muchas veces no puede crecer sin fin.
const NODOS: usize = 6_000_000;

#[derive(Clone, Debug)]
pub enum Dato {
    Nada,
    Si(bool),
    Entero(i64),
    /// Entero que no cabe en 64 bits, en hexadecimal.
    Largo(String),
    Real(f64),
    Texto(Vec<u8>),
    Simbolo(usize),
    Lista(Vec<usize>),
    Mapa(Vec<(usize, usize)>),
    Objeto(usize, Vec<(usize, usize)>),
    /// Clase con formato binario propio: Table, Color, Tone…
    Propio(usize, Vec<u8>),
    /// Clase, módulo, expresión regular u otro valor que solo se nombra.
    Nombre(String),
}
pub struct Marshal {
    pub nodos: Vec<Dato>,
    simbolos: Vec<String>,
    pub raiz: usize,
}
struct Lee<'a> {
    l: Lector<'a>,
    nodos: Vec<Dato>,
    simbolos: Vec<String>,
    /// Nodo de cada objeto, en el orden en que los numera Ruby.
    objetos: Vec<usize>,
}
/// ¿Empieza como un volcado de Ruby?
pub fn es(b: &[u8]) -> bool {
    b.starts_with(&[4, 8]) && b.get(2).is_some_and(|c| b"0TFilf\"/:[{}ouUSIeCcmM".contains(c))
}
impl Lee<'_> {
    fn entero(&mut self) -> Res<i64> {
        let c = self.l.u8()? as i8;
        Ok(match c {
            0 => 0,
            5..=127 => c as i64 - 5,
            -128..=-5 => c as i64 + 5,
            1..=4 => self.l.bytes(c as usize)?.iter().rev().fold(0, |x, b| x << 8 | *b as i64),
            _ => self.l.bytes(c.unsigned_abs() as usize)?.iter().rev().fold(-1, |x, b| x << 8 | *b as i64),
        })
    }
    /// Cuenta de elementos de al menos `min` bytes cada uno.
    fn cuenta(&mut self, min: usize) -> Res<usize> {
        let n = us(self.entero()?)?;
        if n.saturating_mul(min) > self.l.queda() { Err("cuenta imposible".into()) } else { Ok(n) }
    }
    fn bytes(&mut self) -> Res<Vec<u8>> {
        let n = self.cuenta(1)?;
        Ok(self.l.bytes(n)?.to_vec())
    }
    fn simbolo(&mut self) -> Res<usize> {
        match self.l.u8()? {
            b':' => {
                let b = self.bytes()?;
                self.simbolos.push(String::from_utf8_lossy(&b).into_owned());
                Ok(self.simbolos.len() - 1)
            }
            b';' => us(self.entero()?).ok().filter(|i| *i < self.simbolos.len()).ok_or("símbolo inexistente".into()),
            // Símbolo con su codificación.
            b'I' => {
                let s = self.simbolo()?;
                for _ in 0..self.cuenta(2)? {
                    self.simbolo()?;
                    self.valor(HONDO)?;
                }
                Ok(s)
            }
            _ => Err("se esperaba un símbolo".into()),
        }
    }
    fn pares(&mut self, h: usize) -> Res<Vec<(usize, usize)>> {
        (0..self.cuenta(2)?).map(|_| Ok((self.simbolo()?, self.valor(h + 1)?))).collect()
    }
    fn pon(&mut self, d: Dato) -> usize {
        self.nodos.push(d);
        self.nodos.len() - 1
    }
    /// Reserva el número de un objeto antes de leer su contenido.
    fn abre(&mut self) -> usize {
        let i = self.pon(Dato::Nada);
        self.objetos.push(i);
        i
    }
    fn valor(&mut self, h: usize) -> Res<usize> {
        if h > HONDO {
            return Err("datos demasiado anidados".into());
        }
        let t = self.l.u8()?;
        let d = match t {
            b'0' => return Ok(self.pon(Dato::Nada)),
            b'T' | b'F' => return Ok(self.pon(Dato::Si(t == b'T'))),
            b'i' => {
                let n = self.entero()?;
                return Ok(self.pon(Dato::Entero(n)));
            }
            b':' | b';' => {
                self.l.i -= 1;
                let s = self.simbolo()?;
                return Ok(self.pon(Dato::Simbolo(s)));
            }
            b'@' => return us(self.entero()?).ok().and_then(|i| self.objetos.get(i).copied()).ok_or("objeto inexistente".into()),
            b'I' => {
                let i = self.valor(h + 1)?;
                // Variables de un texto: su codificación, que no cambia lo que se lee.
                self.pares(h)?;
                return Ok(i);
            }
            b'e' => {
                self.simbolo()?;
                return self.valor(h + 1);
            }
            b'C' => {
                self.simbolo()?;
                return self.valor(h + 1);
            }
            _ => t,
        };
        let i = self.abre();
        let v = match d {
            b'l' => {
                let menos = self.l.u8()? == b'-';
                let n = self.cuenta(2)?;
                let b = self.l.bytes(n * 2)?;
                let x: String = b.iter().rev().map(|x| format!("{x:02x}")).collect();
                let x = x.trim_start_matches('0');
                match i64::from_str_radix(if x.is_empty() { "0" } else { x }, 16) {
                    Ok(v) => Dato::Entero(if menos { -v } else { v }),
                    Err(_) => Dato::Largo(format!("{}0x{x}", if menos { "-" } else { "" })),
                }
            }
            b'f' => {
                let b = self.bytes()?;
                // Las versiones antiguas añaden bytes de precisión tras un cero.
                let t = String::from_utf8_lossy(b.split(|c| *c == 0).next().unwrap_or_default()).into_owned();
                Dato::Real(match &*t { "inf" => f64::INFINITY, "-inf" => f64::NEG_INFINITY, "nan" => f64::NAN, t => t.parse().map_err(|_| "número real imposible")? })
            }
            b'"' => Dato::Texto(self.bytes()?),
            b'/' => {
                let b = self.bytes()?;
                self.l.u8()?;
                Dato::Nombre(format!("/{}/", String::from_utf8_lossy(&b)))
            }
            b'[' => {
                let n = self.cuenta(1)?;
                Dato::Lista((0..n).map(|_| self.valor(h + 1)).collect::<Res<_>>()?)
            }
            b'{' | b'}' => {
                let n = self.cuenta(2)?;
                let v = (0..n).map(|_| Ok((self.valor(h + 1)?, self.valor(h + 1)?))).collect::<Res<_>>()?;
                if d == b'}' {
                    self.valor(h + 1)?;
                }
                Dato::Mapa(v)
            }
            b'o' | b'S' => {
                let c = self.simbolo()?;
                Dato::Objeto(c, self.pares(h)?)
            }
            b'u' => {
                let c = self.simbolo()?;
                Dato::Propio(c, self.bytes()?)
            }
            b'U' => {
                let c = self.simbolo()?;
                let v = self.valor(h + 1)?;
                self.simbolos.push("datos".into());
                Dato::Objeto(c, vec![(self.simbolos.len() - 1, v)])
            }
            b'c' | b'm' | b'M' => Dato::Nombre(String::from_utf8_lossy(&self.bytes()?).into_owned()),
            _ => return Err(format!("tipo de dato 0x{d:02x} desconocido")),
        };
        self.nodos[i] = v;
        Ok(i)
    }
}
impl Marshal {
    pub fn leer(b: &[u8]) -> Res<Self> {
        if !es(b) {
            return Err("no es un volcado de Ruby 4.8".into());
        }
        let mut l = Lee { l: Lector::nuevo(b, false), nodos: vec![], simbolos: vec![], objetos: vec![] };
        l.l.i = 2;
        let raiz = l.valor(0)?;
        Ok(Marshal { nodos: l.nodos, simbolos: l.simbolos, raiz })
    }
    pub fn json(&self) -> Res<Value> {
        self.uno(self.raiz, 0, &Cell::new(NODOS))
    }
    fn nombre(&self, s: usize) -> &str {
        self.simbolos[s].trim_start_matches('@')
    }
    fn uno(&self, i: usize, h: usize, queda: &Cell<usize>) -> Res<Value> {
        if h > HONDO || queda.get() == 0 {
            return Err("los datos se contienen a sí mismos o crecen sin límite".into());
        }
        queda.set(queda.get() - 1);
        Ok(match &self.nodos[i] {
            Dato::Nada => Value::Null,
            Dato::Si(x) => json!(x),
            Dato::Entero(x) => json!(x),
            Dato::Largo(t) => json!(t),
            Dato::Real(x) => if x.is_finite() { json!(x) } else { json!(x.to_string()) },
            Dato::Texto(b) => {
                queda.set(queda.get().saturating_sub(b.len() / 16));
                json!(String::from_utf8_lossy(b))
            }
            Dato::Simbolo(s) => json!(self.simbolos[*s]),
            Dato::Nombre(t) => json!(t),
            Dato::Lista(v) => Value::Array(v.iter().map(|x| self.uno(*x, h + 1, queda)).collect::<Res<_>>()?),
            Dato::Mapa(v) => {
                let mut m = Map::new();
                for (k, x) in v {
                    let k = match self.uno(*k, h + 1, queda)? { Value::String(t) => t, o => o.to_string() };
                    m.insert(k, self.uno(*x, h + 1, queda)?);
                }
                Value::Object(m)
            }
            Dato::Objeto(c, v) => {
                let mut m = Map::new();
                m.insert("@clase".into(), json!(self.simbolos[*c]));
                for (k, x) in v {
                    m.insert(self.nombre(*k).into(), self.uno(*x, h + 1, queda)?);
                }
                Value::Object(m)
            }
            Dato::Propio(c, b) => {
                queda.set(queda.get().saturating_sub(b.len() / 2));
                if queda.get() == 0 {
                    return Err("los datos crecen sin límite".into());
                }
                propio(&self.simbolos[*c], b)
            }
        })
    }
}
/// Las clases del motor que se vuelcan a su manera.
fn propio(c: &str, b: &[u8]) -> Value {
    let f = |i: usize| b.get(8 * i..8 * i + 8).and_then(|x| x.try_into().ok()).map(f64::from_le_bytes);
    if matches!(c, "Color" | "Tone") && b.len() == 32 && let (Some(r), Some(v), Some(a), Some(x)) = (f(0), f(1), f(2), f(3)) && [r, v, a, x].iter().all(|x| x.is_finite()) {
        return json!({"@clase": c, "rojo": r, "verde": v, "azul": a, if c == "Color" { "alfa" } else { "gris" }: x});
    }
    if c == "Table" && let Ok(v) = (0..5).map(|i| le32(b, 4 * i)).collect::<Res<Vec<_>>>() && b.len() as u64 == 20 + 2 * v[4] as u64 {
        let d: Vec<i16> = b[20..].as_chunks::<2>().0.iter().map(|x| i16::from_le_bytes(*x)).collect();
        return json!({"@clase": c, "dimensiones": v[0], "x": v[1], "y": v[2], "z": v[3], "datos": d});
    }
    json!({"@clase": c, "hex": hex(b)})
}
