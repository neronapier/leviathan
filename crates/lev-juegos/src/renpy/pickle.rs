//! Lectura de datos serializados con pickle de Python sin ejecutar nada: las clases y funciones que citan
//! quedan como nombres, y los objetos, como su clase, sus argumentos y su estado.
use crate::util::*;
use std::collections::HashMap;

pub type Id = usize;
#[derive(Debug, Clone)]
pub enum Val {
    Nada,
    Logico(bool),
    Entero(i64),
    /// Entero que no cabe en 64 bits, en hexadecimal.
    Grande(String),
    Real(f64),
    Texto(String),
    Bytes(Vec<u8>),
    Lista(Vec<Id>),
    Tupla(Vec<Id>),
    Conjunto(Vec<Id>),
    Mapa(Vec<(Id, Id)>),
    /// Clase o función citada: módulo y nombre.
    Nombre(String, String),
    Objeto { clase: String, args: Vec<Id>, estado: Option<Id>, lista: Vec<Id>, pares: Vec<(Id, Id)> },
}
/// Todos los valores, enlazados por posición: puede haber ciclos.
pub struct Pickle {
    pub v: Vec<Val>,
    pub raiz: Id,
}
struct Maquina<'a> {
    l: Lector<'a>,
    v: Vec<Val>,
    pila: Vec<Id>,
    marcas: Vec<usize>,
    memo: HashMap<u64, Id>,
}
impl<'a> Maquina<'a> {
    fn pon(&mut self, x: Val) {
        self.v.push(x);
        self.pila.push(self.v.len() - 1);
    }
    fn saca(&mut self) -> Res<Id> {
        // Lo que está por debajo de la última marca no se puede tocar.
        if self.pila.len() <= self.marcas.last().copied().unwrap_or(0) {
            return Err("pickle: pila vacía".into());
        }
        self.pila.pop().ok_or("pickle: pila vacía".into())
    }
    fn cima(&self) -> Res<Id> {
        self.pila.last().copied().ok_or("pickle: pila vacía".into())
    }
    fn desde_marca(&mut self) -> Res<Vec<Id>> {
        let m = self.marcas.pop().ok_or("pickle: falta la marca")?;
        if m > self.pila.len() {
            return Err("pickle: marca imposible".into());
        }
        Ok(self.pila.split_off(m))
    }
    fn linea(&mut self) -> Res<&'a str> {
        let r = &self.l.b[self.l.i..];
        let n = memchr::memchr(b'\n', r).ok_or("pickle: línea sin fin")?;
        self.l.i += n + 1;
        std::str::from_utf8(&r[..n]).map(|t| t.trim_end_matches('\r')).map_err(|_| "pickle: texto no válido".into())
    }
    fn grande(&mut self, n: usize) -> Res<Val> {
        let b = self.l.bytes(n)?;
        if n <= 8 {
            let mut x = [if b.last().is_some_and(|x| x >> 7 != 0) { 0xff } else { 0 }; 8];
            x[..n].copy_from_slice(b);
            return Ok(Val::Entero(i64::from_le_bytes(x)));
        }
        Ok(Val::Grande(b.iter().rev().map(|x| format!("{x:02x}")).collect()))
    }
    fn nombre(&self, i: Id) -> String {
        match &self.v[i] {
            Val::Nombre(a, b) => format!("{a}.{b}"),
            _ => "?".into(),
        }
    }
    fn elementos(&self, i: Id) -> Vec<Id> {
        match &self.v[i] {
            Val::Tupla(v) | Val::Lista(v) | Val::Conjunto(v) => v.clone(),
            _ => vec![],
        }
    }
    fn crea(&mut self, clase: Id, args: Id) {
        let c = self.nombre(clase);
        let a = self.elementos(args);
        let x = match c.as_str() {
            // Protocolo 2: las clases antiguas y los conjuntos se construyen con funciones.
            "copy_reg._reconstructor" | "copyreg._reconstructor" if a.len() == 3 => Val::Objeto { clase: self.nombre(a[0]), args: vec![], estado: None, lista: vec![], pares: vec![] },
            "copy_reg.__newobj__" | "copyreg.__newobj__" if !a.is_empty() => Val::Objeto { clase: self.nombre(a[0]), args: a[1..].to_vec(), estado: None, lista: vec![], pares: vec![] },
            "__builtin__.set" | "builtins.set" | "__builtin__.frozenset" | "builtins.frozenset" => Val::Conjunto(a.first().map(|i| self.elementos(*i)).unwrap_or_default()),
            "_codecs.encode" if !a.is_empty() && matches!(self.v[a[0]], Val::Texto(_)) => {
                let Val::Texto(t) = &self.v[a[0]] else { return };
                Val::Bytes(t.chars().map(|c| c as u32 as u8).collect())
            }
            _ => Val::Objeto { clase: c, args: a, estado: None, lista: vec![], pares: vec![] },
        };
        self.pon(x);
    }
    fn anade(&mut self, a: Id, mut n: Vec<Id>) -> Res<()> {
        match &mut self.v[a] {
            Val::Lista(v) | Val::Conjunto(v) => v.append(&mut n),
            Val::Objeto { lista, .. } => lista.append(&mut n),
            _ => return Err("pickle: no es una lista".into()),
        }
        Ok(())
    }
    fn pares(&mut self, a: Id, n: Vec<Id>) -> Res<()> {
        if !n.len().is_multiple_of(2) {
            return Err("pickle: pareja incompleta".into());
        }
        let n = n.as_chunks::<2>().0.iter().map(|p| (p[0], p[1]));
        match &mut self.v[a] {
            Val::Mapa(v) => v.extend(n),
            Val::Objeto { pares, .. } => pares.extend(n),
            _ => return Err("pickle: no es un diccionario".into()),
        }
        Ok(())
    }
    fn memoriza(&mut self, k: u64) -> Res<()> {
        let c = self.cima()?;
        self.memo.insert(k, c);
        Ok(())
    }
    fn recuerda(&mut self, k: u64) -> Res<()> {
        let x = *self.memo.get(&k).ok_or("pickle: referencia inexistente")?;
        self.pila.push(x);
        Ok(())
    }
    fn texto(&mut self, n: usize) -> Res<()> {
        let t = String::from_utf8_lossy(self.l.bytes(n)?).into_owned();
        self.pon(Val::Texto(t));
        Ok(())
    }
    fn bytes(&mut self, n: usize) -> Res<()> {
        let b = self.l.bytes(n)?.to_vec();
        self.pon(Val::Bytes(b));
        Ok(())
    }
    /// Cadenas de Python 2: son bytes, pero casi siempre texto.
    fn antigua(&mut self, b: Vec<u8>) {
        self.pon(match String::from_utf8(b) {
            Ok(t) => Val::Texto(t),
            Err(e) => Val::Bytes(e.into_bytes()),
        });
    }
    /// Devuelve verdadero al terminar.
    fn paso(&mut self) -> Res<bool> {
        let op = self.l.u8()?;
        match op {
            0x80 => _ = self.l.u8()?,
            0x95 => _ = self.l.u64()?,
            b'.' => return Ok(true),
            b'(' => self.marcas.push(self.pila.len()),
            b'0' => _ = self.saca()?,
            b'1' => _ = self.desde_marca()?,
            b'2' => {
                let c = self.cima()?;
                self.pila.push(c);
            }
            b'N' => self.pon(Val::Nada),
            0x88 => self.pon(Val::Logico(true)),
            0x89 => self.pon(Val::Logico(false)),
            b'I' => {
                let t = self.linea()?;
                self.pon(match t {
                    "00" => Val::Logico(false),
                    "01" => Val::Logico(true),
                    _ => Val::Entero(t.trim().parse().map_err(|_| "pickle: entero no válido")?),
                });
            }
            b'L' => {
                let t = self.linea()?.trim_end_matches('L');
                self.pon(t.parse().map(Val::Entero).unwrap_or_else(|_| Val::Grande(t.into())));
            }
            b'J' => {
                let x = self.l.i32()? as i64;
                self.pon(Val::Entero(x));
            }
            b'K' => {
                let x = self.l.u8()? as i64;
                self.pon(Val::Entero(x));
            }
            b'M' => {
                let x = self.l.u16()? as i64;
                self.pon(Val::Entero(x));
            }
            0x8a => {
                let n = self.l.u8()? as usize;
                let x = self.grande(n)?;
                self.pon(x);
            }
            0x8b => {
                let n = us(self.l.i32()?)?;
                let x = self.grande(n)?;
                self.pon(x);
            }
            b'F' => {
                let x = self.linea()?.trim().parse().map_err(|_| "pickle: real no válido")?;
                self.pon(Val::Real(x));
            }
            b'G' => {
                let b = self.l.bytes(8)?;
                self.pon(Val::Real(f64::from_be_bytes(b.try_into().unwrap_or_default())));
            }
            b'X' => {
                let n = self.l.u32()? as usize;
                self.texto(n)?;
            }
            0x8c => {
                let n = self.l.u8()? as usize;
                self.texto(n)?;
            }
            0x8d => {
                let n = us(self.l.u64()?)?;
                self.texto(n)?;
            }
            b'V' => {
                let t = escapes(self.linea()?, true);
                self.pon(Val::Texto(t.into_iter().filter_map(char::from_u32).collect()));
            }
            b'S' => {
                let t = self.linea()?.trim();
                let t = t.get(1..t.len().max(2) - 1).ok_or("pickle: texto no válido")?;
                let mut b = vec![];
                for c in escapes(t, false) {
                    match (c, char::from_u32(c)) {
                        (0..=255, _) => b.push(c as u8),
                        (_, Some(c)) => b.extend(c.to_string().bytes()),
                        _ => {}
                    }
                }
                self.antigua(b);
            }
            b'T' | b'U' => {
                let n = if op == b'T' { us(self.l.i32()?)? } else { self.l.u8()? as usize };
                let b = self.l.bytes(n)?.to_vec();
                self.antigua(b);
            }
            b'B' => {
                let n = self.l.u32()? as usize;
                self.bytes(n)?;
            }
            b'C' => {
                let n = self.l.u8()? as usize;
                self.bytes(n)?;
            }
            0x8e | 0x96 => {
                let n = us(self.l.u64()?)?;
                self.bytes(n)?;
            }
            b']' => self.pon(Val::Lista(vec![])),
            b')' => self.pon(Val::Tupla(vec![])),
            b'}' => self.pon(Val::Mapa(vec![])),
            0x8f => self.pon(Val::Conjunto(vec![])),
            b'l' | b't' | 0x91 => {
                let v = self.desde_marca()?;
                self.pon(match op {
                    b'l' => Val::Lista(v),
                    b't' => Val::Tupla(v),
                    _ => Val::Conjunto(v),
                });
            }
            b'd' => {
                let v = self.desde_marca()?;
                self.pon(Val::Mapa(vec![]));
                let c = self.cima()?;
                self.pares(c, v)?;
            }
            0x85..=0x87 => {
                let mut v = (0..op - 0x84).map(|_| self.saca()).collect::<Res<Vec<_>>>()?;
                v.reverse();
                self.pon(Val::Tupla(v));
            }
            b'a' => {
                let x = self.saca()?;
                let a = self.cima()?;
                self.anade(a, vec![x])?;
            }
            b'e' | 0x90 => {
                let v = self.desde_marca()?;
                let a = self.cima()?;
                self.anade(a, v)?;
            }
            b's' => {
                let b = self.saca()?;
                let a = self.saca()?;
                let c = self.cima()?;
                self.pares(c, vec![a, b])?;
            }
            b'u' => {
                let v = self.desde_marca()?;
                let c = self.cima()?;
                self.pares(c, v)?;
            }
            b'p' => {
                let k = self.linea()?.trim().parse().map_err(|_| "pickle: referencia no válida")?;
                self.memoriza(k)?;
            }
            b'q' => {
                let k = self.l.u8()? as u64;
                self.memoriza(k)?;
            }
            b'r' => {
                let k = self.l.u32()? as u64;
                self.memoriza(k)?;
            }
            0x94 => self.memoriza(self.memo.len() as u64)?,
            b'g' => {
                let k = self.linea()?.trim().parse().map_err(|_| "pickle: referencia no válida")?;
                self.recuerda(k)?;
            }
            b'h' => {
                let k = self.l.u8()? as u64;
                self.recuerda(k)?;
            }
            b'j' => {
                let k = self.l.u32()? as u64;
                self.recuerda(k)?;
            }
            b'c' => {
                let a = self.linea()?.to_string();
                let b = self.linea()?.to_string();
                self.pon(Val::Nombre(a, b));
            }
            0x93 => {
                let (b, a) = (self.saca()?, self.saca()?);
                let (Val::Texto(a), Val::Texto(b)) = (&self.v[a], &self.v[b]) else { return Err("pickle: nombre no válido".into()) };
                let x = Val::Nombre(a.clone(), b.clone());
                self.pon(x);
            }
            b'R' | 0x81 => {
                let (a, c) = (self.saca()?, self.saca()?);
                self.crea(c, a);
            }
            0x92 => {
                let (_, a, c) = (self.saca()?, self.saca()?, self.saca()?);
                self.crea(c, a);
            }
            b'i' => {
                let a = self.linea()?.to_string();
                let b = self.linea()?.to_string();
                let args = self.desde_marca()?;
                self.pon(Val::Objeto { clase: format!("{a}.{b}"), args, estado: None, lista: vec![], pares: vec![] });
            }
            b'o' => {
                let mut v = self.desde_marca()?;
                if v.is_empty() {
                    return Err("pickle: objeto sin clase".into());
                }
                let clase = self.nombre(v.remove(0));
                self.pon(Val::Objeto { clase, args: v, estado: None, lista: vec![], pares: vec![] });
            }
            b'b' => {
                let e = self.saca()?;
                let c = self.cima()?;
                if let Val::Objeto { estado, .. } = &mut self.v[c] {
                    *estado = Some(e);
                }
            }
            b'P' | b'Q' | 0x82..=0x84 | 0x97 | 0x98 => return Err("pickle: referencia externa sin soporte".into()),
            n => return Err(format!("pickle: operación {n:#x} desconocida")),
        }
        Ok(false)
    }
}
fn escapes(t: &str, unicode: bool) -> Vec<u32> {
    let mut v = vec![];
    let mut c = t.chars().peekable();
    while let Some(x) = c.next() {
        if x != '\\' {
            v.push(x as u32);
            continue;
        }
        let n = match c.peek() {
            Some('u') if unicode => 4,
            Some('U') if unicode => 8,
            Some('x') if !unicode => 2,
            _ if unicode => {
                v.push('\\' as u32);
                continue;
            }
            Some(_) => 0,
            None => break,
        };
        let e = c.next().unwrap_or('\\');
        v.push(match (n, e) {
            (0, 'n') => 10,
            (0, 'r') => 13,
            (0, 't') => 9,
            (0, e) => e as u32,
            _ => u32::from_str_radix(&c.by_ref().take(n).collect::<String>(), 16).unwrap_or(0xfffd),
        });
    }
    v
}
impl Pickle {
    pub fn leer(b: &[u8]) -> Res<Pickle> {
        let mut m = Maquina { l: Lector::nuevo(b, false), v: vec![], pila: vec![], marcas: vec![], memo: HashMap::new() };
        while !m.paso()? {}
        let raiz = m.saca()?;
        Ok(Pickle { v: m.v, raiz })
    }
    pub fn clase(&self, i: Id) -> &str {
        match &self.v[i] {
            Val::Objeto { clase, .. } => clase,
            _ => "",
        }
    }
    /// Texto propio o el de un objeto que deriva de texto (su primer argumento).
    pub fn texto(&self, i: Id) -> Option<&str> {
        match &self.v[i] {
            Val::Texto(t) => Some(t),
            Val::Objeto { args, .. } => match self.v.get(*args.first()?)? {
                Val::Texto(t) => Some(t),
                _ => None,
            },
            _ => None,
        }
    }
    pub fn entero(&self, i: Id) -> Option<i64> {
        match &self.v[i] {
            Val::Entero(x) => Some(*x),
            Val::Objeto { args, .. } => match self.v.get(*args.first()?)? {
                Val::Entero(x) => Some(*x),
                _ => None,
            },
            _ => None,
        }
    }
    pub fn nada(&self, i: Id) -> bool {
        matches!(self.v[i], Val::Nada)
    }
    pub fn si(&self, i: Id) -> bool {
        matches!(self.v[i], Val::Logico(true)) || matches!(self.v[i], Val::Entero(n) if n != 0)
    }
    /// Elementos de una lista, tupla o conjunto, también los de una clase derivada.
    pub fn lista(&self, i: Id) -> &[Id] {
        match &self.v[i] {
            Val::Lista(v) | Val::Tupla(v) | Val::Conjunto(v) => v,
            Val::Objeto { lista, .. } => lista,
            _ => &[],
        }
    }
    pub fn mapa(&self, i: Id) -> &[(Id, Id)] {
        match &self.v[i] {
            Val::Mapa(v) => v,
            Val::Objeto { pares, .. } => pares,
            _ => &[],
        }
    }
    /// Atributo de un objeto, guardado en su diccionario o en sus ranuras.
    pub fn campo(&self, i: Id, n: &str) -> Option<Id> {
        let Val::Objeto { estado: Some(e), .. } = &self.v[i] else { return None };
        let busca = |d: Id| self.mapa(d).iter().rev().find(|p| self.texto(p.0) == Some(n)).map(|p| p.1);
        match &self.v[*e] {
            Val::Tupla(t) if t.len() == 2 => t.iter().find_map(|d| busca(*d)),
            _ => busca(*e),
        }
    }
    /// Lo mismo, sin los que valen `None`.
    pub fn dato(&self, i: Id, n: &str) -> Option<Id> {
        self.campo(i, n).filter(|x| !self.nada(*x))
    }
    pub fn dato_texto(&self, i: Id, n: &str) -> Option<&str> {
        self.dato(i, n).and_then(|x| self.texto(x))
    }
}
