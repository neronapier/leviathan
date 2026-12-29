//! Lectura de los archivos de `luac` (5.1 a 5.5) y de LuaJIT.

use crate::ir::{E, Item, Texto};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct Local {
    pub nombre: String,
    pub ini: u32,
    pub fin: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Proto {
    pub codigo: Vec<u32>,
    pub k: Vec<E>,
    /// LuaJIT: números aparte.
    pub kn: Vec<E>,
    /// Posición en `Trozo::protos`; en LuaJIT, por constante.
    pub hijos: Vec<u32>,
    /// Por valor superior: del registro del padre, o de sus valores superiores.
    pub sup: Vec<(bool, u8)>,
    pub nombres_sup: Vec<String>,
    pub locales: Vec<Local>,
    pub params: u8,
    pub vararg: bool,
    /// Un parámetro más, oculto: la tabla `arg` de 5.1 o la de argumentos variables de 5.5.
    pub extra: bool,
    pub linea: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ver {
    L51,
    L52,
    L53,
    L54,
    L55,
    /// Versión del volcado (1: LuaJIT 2.0, 2: 2.1) y si las llamadas reservan dos registros.
    Jit(u8, bool),
}

impl Ver {
    pub fn goto(self) -> bool {
        self != Ver::L51
    }
    /// Los números con decimales se escriben distinto de los enteros.
    pub fn enteros(self) -> bool {
        matches!(self, Ver::L53 | Ver::L54 | Ver::L55)
    }
    pub fn nombre(self) -> &'static str {
        match self {
            Ver::L51 => "Lua 5.1",
            Ver::L52 => "Lua 5.2",
            Ver::L53 => "Lua 5.3",
            Ver::L54 => "Lua 5.4",
            Ver::L55 => "Lua 5.5",
            Ver::Jit(1, _) => "LuaJIT 2.0",
            Ver::Jit(..) => "LuaJIT 2.1",
        }
    }
}

pub struct Trozo {
    pub ver: Ver,
    pub protos: Vec<Proto>,
    pub raiz: u32,
    pub origen: String,
}

type R<T> = Result<T, String>;

const HONDO: u32 = 200;

struct Lec<'a> {
    b: &'a [u8],
    p: usize,
    grande: bool,
    int: u8,
    size_t: u8,
    num: u8,
    entero: bool,
    ver: Ver,
    protos: Vec<Proto>,
    origen: String,
    /// 5.5: cadenas ya vistas.
    vistas: Vec<Texto>,
}

pub fn leer(b: &[u8]) -> R<Trozo> {
    let mut l = Lec { b, p: 0, grande: false, int: 4, size_t: 8, num: 8, entero: false, ver: Ver::L51, protos: vec![], origen: String::new(), vistas: vec![] };
    if b.starts_with(b"\x1bLJ") {
        return l.jit();
    }
    if !b.starts_with(b"\x1bLua") {
        return Err("no es bytecode de Lua".into());
    }
    l.p = 4;
    let v = l.u8()?;
    if l.u8()? != 0 {
        return Err("formato de bytecode no oficial".into());
    }
    l.ver = match v {
        0x51 => Ver::L51,
        0x52 => Ver::L52,
        0x53 => Ver::L53,
        0x54 => Ver::L54,
        0x55 => Ver::L55,
        v => return Err(format!("bytecode de Lua {}.{} no admitido", v >> 4, v & 15)),
    };
    const MARCA: &[u8] = b"\x19\x93\r\n\x1a\n";
    match l.ver {
        Ver::L51 | Ver::L52 => {
            l.grande = l.u8()? == 0;
            l.int = l.u8()?;
            l.size_t = l.u8()?;
            let ins = l.u8()?;
            l.num = l.u8()?;
            l.entero = l.u8()? != 0;
            if ins != 4 || !matches!(l.int, 4 | 8) || !matches!(l.size_t, 4 | 8) || !matches!(l.num, 4 | 8) {
                return Err("tamaños de tipos no admitidos".into());
            }
            if l.ver == Ver::L52 && l.trozo(6)? != MARCA {
                return Err("cabecera dañada".into());
            }
        }
        Ver::L53 | Ver::L54 => {
            if l.trozo(6)? != MARCA {
                return Err("cabecera dañada".into());
            }
            if l.ver == Ver::L53 {
                l.int = l.u8()?;
                l.size_t = l.u8()?;
            }
            let (ins, i, n) = (l.u8()?, l.u8()?, l.u8()?);
            if ins != 4 || i != 8 || !matches!(l.int, 4 | 8) || !matches!(l.size_t, 4 | 8) || !matches!(n, 4 | 8) {
                return Err("tamaños de tipos no admitidos".into());
            }
            l.num = n;
            l.grande = b.get(l.p) == Some(&0);
            if l.i64()? != 0x5678 || l.f64()? != 370.5 {
                return Err("cabecera dañada".into());
            }
            l.u8()?;
        }
        _ => {
            if l.trozo(6)? != MARCA {
                return Err("cabecera dañada".into());
            }
            l.int = l.u8()?;
            if !matches!(l.int, 4 | 8) {
                return Err("tamaños de tipos no admitidos".into());
            }
            l.grande = b.get(l.p) == Some(&0xff);
            l.trozo(l.int as usize)?;
            if l.u8()? != 4 || l.u32()? != 0x1234_5678 || l.u8()? != 8 || l.i64()? != -0x5678 {
                return Err("cabecera dañada".into());
            }
            l.num = l.u8()?;
            if !matches!(l.num, 4 | 8) || l.f64()? != -370.5 {
                return Err("cabecera dañada".into());
            }
            l.u8()?;
        }
    }
    let raiz = l.funcion(0)?;
    Ok(Trozo { ver: l.ver, protos: l.protos, raiz, origen: l.origen })
}

impl<'a> Lec<'a> {
    fn trozo(&mut self, n: usize) -> R<&'a [u8]> {
        let f = self.p.checked_add(n).filter(|f| *f <= self.b.len()).ok_or("archivo cortado")?;
        let r = &self.b[self.p..f];
        self.p = f;
        Ok(r)
    }
    fn u8(&mut self) -> R<u8> {
        Ok(self.trozo(1)?[0])
    }
    fn nat(&mut self, n: usize) -> R<u64> {
        let t = self.trozo(n)?;
        let f = |a: u64, c: &u8| a << 8 | *c as u64;
        Ok(if self.grande { t.iter().fold(0, f) } else { t.iter().rev().fold(0, f) })
    }
    fn u32(&mut self) -> R<u32> {
        Ok(self.nat(4)? as u32)
    }
    fn i64(&mut self) -> R<i64> {
        Ok(self.nat(8)? as i64)
    }
    fn f64(&mut self) -> R<f64> {
        let v = self.nat(self.num as usize)?;
        Ok(if self.num == 4 { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) })
    }
    /// Entero de siete bits por byte, del más alto al más bajo.
    fn var(&mut self) -> R<u64> {
        let mut x = 0u64;
        for _ in 0..10 {
            let c = self.u8()?;
            x = x << 7 | (c & 0x7f) as u64;
            // En 5.4 el bit alto marca el último byte; en 5.5, que hay más.
            if (c & 0x80 != 0) == (self.ver == Ver::L54) {
                return Ok(x);
            }
        }
        Err("entero demasiado largo".into())
    }
    fn int(&mut self) -> R<u64> {
        match self.ver {
            Ver::L54 | Ver::L55 => self.var(),
            _ => self.nat(self.int as usize),
        }
    }
    /// Número de elementos de al menos `min` bytes: no puede superar lo que queda de archivo.
    fn cuenta(&mut self, min: usize) -> R<usize> {
        let n = self.int()?;
        if n > ((self.b.len() - self.p) / min) as u64 {
            return Err("tamaño imposible: archivo cortado o dañado".into());
        }
        Ok(n as usize)
    }

    fn texto(&mut self) -> R<Option<Texto>> {
        let n = match self.ver {
            Ver::L51 | Ver::L52 => self.nat(self.size_t as usize)?,
            Ver::L53 => match self.u8()? {
                0xff => self.nat(self.size_t as usize)?,
                n => n as u64,
            },
            Ver::L54 => self.var()?,
            _ => {
                let n = self.var()?;
                if n == 0 {
                    let i = self.var()?;
                    return match i {
                        0 => Ok(None),
                        i => self.vistas.get(i as usize - 1).cloned().map(Some).ok_or_else(|| "cadena repetida inexistente".into()),
                    };
                }
                n
            }
        };
        if n == 0 {
            return Ok(None);
        }
        // 5.1, 5.2 y 5.5 guardan el cero final.
        let cero = matches!(self.ver, Ver::L51 | Ver::L52 | Ver::L55);
        let t = self.trozo(usize::try_from(n).map_err(|_| "archivo cortado")? - !cero as usize)?;
        let t: Texto = Arc::from(if cero { &t[..t.len() - 1] } else { t });
        if self.ver == Ver::L55 {
            self.vistas.push(t.clone());
        }
        Ok(Some(t))
    }
    fn nombre(&mut self) -> R<String> {
        Ok(self.texto()?.map_or(String::new(), |t| String::from_utf8_lossy(&t).into_owned()))
    }

    fn alinea(&mut self) -> R<()> {
        if self.ver == Ver::L55 {
            while !self.p.is_multiple_of(4) {
                self.u8()?;
            }
        }
        Ok(())
    }

    fn funcion(&mut self, h: u32) -> R<u32> {
        if h > HONDO {
            return Err("funciones demasiado anidadas".into());
        }
        let mut f = Proto::default();
        let origen_antes = matches!(self.ver, Ver::L51 | Ver::L53 | Ver::L54);
        if origen_antes {
            let o = self.nombre()?;
            if h == 0 {
                self.origen = o;
            }
        }
        f.linea = self.int()? as u32;
        self.int()?;
        let nsup = if self.ver == Ver::L51 { self.u8()? } else { 0 };
        f.params = self.u8()?;
        let v = self.u8()?;
        (f.vararg, f.extra) = match self.ver {
            // El bit 2 indica que la función admite argumentos variables.
            Ver::L51 => (v & 2 != 0, v & 1 != 0),
            Ver::L55 => (v & 3 != 0, v & 3 != 0),
            _ => (v != 0, false),
        };
        self.u8()?;
        let n = self.cuenta(4)?;
        self.alinea()?;
        let t = self.trozo(n * 4)?;
        let gr = self.grande;
        f.codigo = t.chunks_exact(4).map(|c| {
            let c = [c[0], c[1], c[2], c[3]];
            if gr { u32::from_be_bytes(c) } else { u32::from_le_bytes(c) }
        }).collect();
        for _ in 0..self.cuenta(1)? {
            let t = self.u8()?;
            let k = match (self.ver, t) {
                (_, 0) => E::Nil,
                (Ver::L51 | Ver::L52 | Ver::L53, 1) => E::Bool(self.u8()? != 0),
                (_, 1) => E::Bool(false),
                (Ver::L54 | Ver::L55, 17) => E::Bool(true),
                (Ver::L51 | Ver::L52, 3) => if self.entero { E::num(if self.num == 4 { self.u32()? as i32 as f64 } else { self.i64()? as f64 }) } else { E::num(self.f64()?) },
                (Ver::L53, 3) | (Ver::L54 | Ver::L55, 19) => E::num(self.f64()?),
                (Ver::L53, 19) | (Ver::L54, 3) => E::Int(self.i64()?),
                (Ver::L55, 3) => {
                    let x = self.var()?;
                    E::Int(if x & 1 == 0 { (x >> 1) as i64 } else { !((x >> 1) as i64) })
                }
                (Ver::L51 | Ver::L52, 4) | (_, 4 | 20) => E::Str(self.texto()?.unwrap_or_else(|| Arc::from(&b""[..]))),
                (_, t) => return Err(format!("constante de tipo {t} desconocido")),
            };
            f.k.push(k);
        }
        if matches!(self.ver, Ver::L51 | Ver::L52) {
            self.hijos(&mut f, h)?;
        }
        if self.ver == Ver::L51 {
            f.sup = vec![(false, 0); nsup as usize];
        } else {
            for _ in 0..self.cuenta(2)? {
                f.sup.push((self.u8()? != 0, self.u8()?));
                if matches!(self.ver, Ver::L54 | Ver::L55) {
                    self.u8()?;
                }
            }
        }
        if !matches!(self.ver, Ver::L51 | Ver::L52) {
            self.hijos(&mut f, h)?;
        }
        if !origen_antes {
            let o = self.nombre()?;
            if h == 0 {
                self.origen = o;
            }
        }
        let nuevo = matches!(self.ver, Ver::L54 | Ver::L55);
        let tl = if nuevo { 1 } else { self.int as usize };
        let n = self.cuenta(tl)?;
        self.trozo(n * tl)?;
        if nuevo {
            let n = self.cuenta(2)?;
            if self.ver == Ver::L55 {
                if n > 0 {
                    self.alinea()?;
                    self.trozo(n.checked_mul(8).ok_or("archivo cortado")?)?;
                }
            } else {
                for _ in 0..n {
                    self.var()?;
                    self.var()?;
                }
            }
        }
        for _ in 0..self.cuenta(2)? {
            f.locales.push(Local { nombre: self.nombre()?, ini: self.int()? as u32, fin: self.int()? as u32 });
        }
        for _ in 0..self.cuenta(1)? {
            let n = self.nombre()?;
            f.nombres_sup.push(n);
        }
        self.protos.push(f);
        Ok(self.protos.len() as u32 - 1)
    }

    fn hijos(&mut self, f: &mut Proto, h: u32) -> R<()> {
        for _ in 0..self.cuenta(8)? {
            let i = self.funcion(h + 1)?;
            f.hijos.push(i);
        }
        Ok(())
    }

    // ---------- LuaJIT ----------

    fn uleb(&mut self) -> R<u32> {
        let mut x = 0u64;
        for i in 0..5 {
            let c = self.u8()?;
            x |= ((c & 0x7f) as u64) << (7 * i);
            if c < 0x80 {
                return Ok(x as u32);
            }
        }
        Err("entero demasiado largo".into())
    }

    fn jit(mut self) -> R<Trozo> {
        self.p = 3;
        let v = self.u8()?;
        if !matches!(v, 1 | 2) {
            return Err(format!("volcado de LuaJIT versión {v} no admitido"));
        }
        let marcas = self.uleb()?;
        self.grande = marcas & 1 != 0;
        let sin_datos = marcas & 2 != 0;
        self.ver = Ver::Jit(v, marcas & 8 != 0);
        if !sin_datos {
            let n = self.uleb()? as usize;
            self.origen = String::from_utf8_lossy(self.trozo(n)?).into_owned();
        }
        // Las funciones interiores van antes que la que las usa.
        let mut pila: Vec<u32> = vec![];
        loop {
            if self.p == self.b.len() && !pila.is_empty() {
                break;
            }
            let n = self.uleb()? as usize;
            if n == 0 {
                break;
            }
            let fin = self.p.checked_add(n).filter(|f| *f <= self.b.len()).ok_or("archivo cortado")?;
            let f = self.jit_funcion(&mut pila, fin, sin_datos)?;
            self.p = fin;
            self.protos.push(f);
            pila.push(self.protos.len() as u32 - 1);
        }
        let raiz = pila.pop().ok_or("volcado vacío")?;
        // Las interiores ya están numeradas antes que su madre.
        let mut hondo = vec![0u32; self.protos.len()];
        for (i, f) in self.protos.iter().enumerate() {
            hondo[i] = f.hijos.iter().filter_map(|h| hondo.get(*h as usize)).max().map_or(0, |h| h + 1);
            if hondo[i] > HONDO {
                return Err("funciones demasiado anidadas".into());
            }
        }
        Ok(Trozo { ver: self.ver, protos: self.protos, raiz, origen: self.origen })
    }

    fn jit_funcion(&mut self, pila: &mut Vec<u32>, fin: usize, sin_datos: bool) -> R<Proto> {
        let mut f = Proto::default();
        let marcas = self.u8()?;
        f.vararg = marcas & 2 != 0;
        f.params = self.u8()?;
        self.u8()?;
        let nsup = self.u8()? as usize;
        let (nkgc, nkn, nbc) = (self.uleb()? as usize, self.uleb()? as usize, self.uleb()? as usize);
        let mut ndbg = 0;
        let mut lineas = 0;
        if !sin_datos {
            ndbg = self.uleb()? as usize;
            if ndbg > 0 {
                f.linea = self.uleb()?;
                lineas = self.uleb()?;
            }
        }
        if nkgc > fin || nkn > fin || nbc > fin / 4 {
            return Err("tamaño imposible: archivo cortado o dañado".into());
        }
        for _ in 0..nbc {
            f.codigo.push(self.u32()?);
        }
        for _ in 0..nsup {
            let x = self.nat(2)?;
            f.sup.push((x & 0x8000 != 0, x as u8));
        }
        for _ in 0..nkgc {
            let t = self.uleb()?;
            let mut hijo = u32::MAX;
            let k = match t {
                0 => {
                    hijo = pila.pop().ok_or("falta una función interior")?;
                    E::Nil
                }
                1 => self.jit_tabla()?,
                2 | 3 => {
                    let v = self.uleb()? as u64 | (self.uleb()? as u64) << 32;
                    E::Cdata(if t == 2 { format!("{}LL", v as i64) } else { format!("{v}ULL") })
                }
                4 => {
                    let mut p = || -> R<f64> { Ok(f64::from_bits(self.uleb()? as u64 | (self.uleb()? as u64) << 32)) };
                    let (r, i) = (p()?, p()?);
                    if r != 0.0 {
                        return Err("constante compleja no admitida".into());
                    }
                    E::Cdata(format!("{i}i"))
                }
                n => E::Str(Arc::from(self.trozo(n as usize - 5)?)),
            };
            f.k.push(k);
            f.hijos.push(hijo);
        }
        // El operando cuenta desde el final.
        f.k.reverse();
        f.hijos.reverse();
        for _ in 0..nkn {
            // El primer bit distingue entero de coma flotante.
            let c = self.u8()?;
            let mut x = (c >> 1) as u64 & 0x3f;
            if c >= 0x80 {
                let mut i = 6;
                loop {
                    let d = self.u8()?;
                    x |= ((d & 0x7f) as u64) << i;
                    i += 7;
                    if d < 0x80 {
                        break;
                    }
                    if i > 34 {
                        return Err("entero demasiado largo".into());
                    }
                }
            }
            let x = x as u32;
            f.kn.push(if c & 1 == 0 { E::num(x as i32 as f64) } else { E::num(f64::from_bits(x as u64 | (self.uleb()? as u64) << 32)) });
        }
        if ndbg > 0 {
            let t = if lineas < 256 { 1 } else if lineas < 65536 { 2 } else { 4 };
            self.trozo(nbc * t)?;
            let zeta = |s: &mut Self| -> R<String> {
                let n = s.b[s.p..fin.max(s.p)].iter().position(|c| *c == 0).ok_or("nombre sin final")?;
                let t = String::from_utf8_lossy(s.trozo(n)?).into_owned();
                s.u8()?;
                Ok(t)
            };
            for _ in 0..nsup {
                let n = zeta(self)?;
                f.nombres_sup.push(n);
            }
            let mut pc = 0u32;
            while self.p < fin {
                let c = self.b[self.p];
                let nombre = if c < 7 {
                    self.p += 1;
                    if c == 0 {
                        break;
                    }
                    "(for)".into()
                } else {
                    zeta(self)?
                };
                pc = pc.wrapping_add(self.uleb()?);
                let n = self.uleb()?;
                // La posición 0 es la cabecera de la función, que aquí no está.
                f.locales.push(Local { nombre, ini: pc.saturating_sub(1), fin: pc.wrapping_add(n).saturating_sub(1) });
            }
        }
        Ok(f)
    }

    fn jit_tabla(&mut self) -> R<E> {
        let (na, nh) = (self.uleb()? as usize, self.uleb()? as usize);
        if na.saturating_add(nh) > self.b.len() - self.p {
            return Err("tamaño imposible: archivo cortado o dañado".into());
        }
        let mut v = vec![];
        for i in 0..na {
            let x = self.jit_valor()?;
            if i > 0 {
                v.push(Item::Pos(x, None));
            } else if x != E::Nil {
                v.push(Item::Par(E::num(0.0), x));
            }
        }
        // El índice 0 no es posicional: va detrás.
        if matches!(v.first(), Some(Item::Par(..))) {
            v.rotate_left(1);
        }
        for _ in 0..nh {
            let (k, x) = (self.jit_valor()?, self.jit_valor()?);
            // Sin valor: hueco para un campo que se escribe después.
            if x != E::Nil {
                v.push(Item::Par(k, x));
            }
        }
        Ok(E::Tab(v))
    }

    fn jit_valor(&mut self) -> R<E> {
        Ok(match self.uleb()? {
            0 => E::Nil,
            1 => E::Bool(false),
            2 => E::Bool(true),
            3 => E::num(self.uleb()? as i32 as f64),
            4 => E::num(f64::from_bits(self.uleb()? as u64 | (self.uleb()? as u64) << 32)),
            n => E::Str(Arc::from(self.trozo(n as usize - 5)?)),
        })
    }
}
