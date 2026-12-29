//! Código intermedio de GameMaker: secciones CODE, VARI y FUNC, e instrucciones de todas sus versiones.
use super::Datos;
use crate::util::*;
use std::collections::HashMap;
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Tipo { Doble, Float, Int, Largo, Logico, Variable, Texto, Corto }
impl Tipo {
    fn de(x: u8) -> Res<Self> {
        Ok(match x & 15 {
            0 => Tipo::Doble,
            1 => Tipo::Float,
            2 => Tipo::Int,
            3 => Tipo::Largo,
            4 => Tipo::Logico,
            5 => Tipo::Variable,
            6 => Tipo::Texto,
            15 => Tipo::Corto,
            x => return Err(format!("tipo de dato {x} desconocido")),
        })
    }
    /// Bytes que ocupa en la pila de la máquina.
    pub fn ancho(self) -> usize {
        match self { Tipo::Variable => 16, Tipo::Doble | Tipo::Largo => 8, _ => 4 }
    }
    pub fn letra(self) -> char {
        match self { Tipo::Doble => 'd', Tipo::Float => 'f', Tipo::Int => 'i', Tipo::Largo => 'l', Tipo::Logico => 'b', Tipo::Variable => 'v', Tipo::Texto => 's', Tipo::Corto => 'e' }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bin { Mul, Div, Ent, Mod, Sum, Res, Y, O, Xor, Izq, Der }
impl Bin {
    pub fn signo(self) -> &'static str {
        match self { Bin::Mul => "*", Bin::Div => "/", Bin::Ent => "div", Bin::Mod => "mod", Bin::Sum => "+", Bin::Res => "-", Bin::Y => "&", Bin::O => "|", Bin::Xor => "^", Bin::Izq => "<<", Bin::Der => ">>" }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp { Menor, MenorIgual, Igual, Distinto, MayorIgual, Mayor }
impl Cmp {
    pub fn signo(self) -> &'static str {
        match self { Cmp::Menor => "<", Cmp::MenorIgual => "<=", Cmp::Igual => "==", Cmp::Distinto => "!=", Cmp::MayorIgual => ">=", Cmp::Mayor => ">" }
    }
}
/// Cómo toma una variable su instancia y sus índices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Acceso { Normal, Lista, Pila, Instancia, ListaLeer, ListaPoner }
#[derive(Clone, Debug, PartialEq)]
pub struct Var {
    pub nombre: String,
    /// Clase o número de la instancia: -1 self, -5 global, -7 local…
    pub dueno: i16,
    pub acceso: Acceso,
}
#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Conv(Tipo, Tipo),
    Bin(Bin, Tipo, Tipo),
    Neg(Tipo),
    No(Tipo),
    Cmp(Cmp, Tipo, Tipo),
    Entero(i64),
    Real(f64),
    /// `push.b`.
    Logico(bool),
    Texto(String),
    Funcion(String),
    /// Recurso citado por clase y número.
    Referencia(u32),
    Lee(Var),
    /// El tipo del valor y si este va encima de la instancia y el índice.
    Pon(Var, Tipo, bool),
    /// Intercambio usado por `a[i]++` como expresión.
    PonE(u16),
    Dup(Tipo, u8),
    /// Tipo, cuántos de arriba y cuántos de debajo se cambian de sitio.
    Cambia(Tipo, u8, u8),
    Llama(String, usize),
    LlamaValor(usize),
    Devuelve,
    Sale,
    Tira(Tipo),
    Salta(usize),
    SaltaSi(usize),
    SaltaNo(usize),
    Entra(usize),
    Repite(usize),
    /// Cierra un `with` que se abandona antes de terminar.
    Suelta,
    Especial(i16),
}
#[derive(Clone, Debug, PartialEq)]
pub struct Ins {
    /// Desde el principio del código.
    pub pos: usize,
    pub op: Op,
}
pub struct Codigo {
    pub nombre: String,
    pub argumentos: usize,
    /// En el archivo; las funciones hijas comparten el de su padre.
    pub cuerpo: Range<usize>,
    /// Dónde empieza dentro del cuerpo.
    pub inicio: usize,
}
pub struct Programa<'a> {
    b: &'a [u8],
    pub version: u8,
    pub codigos: Vec<Codigo>,
    /// Texto y dueño de cada variable, por la posición de quien la cita.
    vars: HashMap<usize, usize>,
    funs: HashMap<usize, usize>,
    var_n: Vec<(String, i32)>,
    fun_n: Vec<String>,
    textos: Vec<usize>,
    datos: &'a Datos<'a>,
    /// Bytes de texto ya copiados: muchas citas al mismo texto enorme no caben en memoria.
    copiado: std::sync::atomic::AtomicUsize,
}

impl<'a> Programa<'a> {
    pub fn abrir(d: &'a Datos<'a>, version: u8) -> Res<Self> {
        let mut p = Programa { b: d.b, version, codigos: vec![], vars: HashMap::new(), funs: HashMap::new(), var_n: vec![], fun_n: vec![], textos: d.lista(b"STRG"), datos: d, copiado: Default::default() };
        let mut suma = 0usize;
        for e in d.lista(b"CODE") {
            let mut l = Lector::nuevo(d.b, false);
            l.i = e;
            // Las entradas nulas son código que el compilador eliminó.
            if e == 0 {
                continue;
            }
            let nombre = d.texto(l.u32()?).ok_or("código sin nombre")?;
            let largo = l.u32()? as usize;
            let (argumentos, i, inicio) = if version >= 15 {
                let (_locales, args) = (l.u16()?, l.u16()?);
                let aqui = l.i as i64;
                let i = us(aqui + l.i32()? as i64)?;
                (args as usize & 0x7fff, i, l.u32()? as usize)
            } else {
                (0, l.i, 0)
            };
            tramo(d.b, i, largo)?;
            // Los códigos no se solapan, salvo las funciones hijas con su padre.
            suma += if inicio == 0 { largo } else { 0 };
            if suma > d.b.len() {
                return Err("los códigos se solapan".into());
            }
            p.codigos.push(Codigo { nombre, argumentos, cuerpo: i..i + largo, inicio });
        }
        p.variables()?;
        p.funciones()?;
        Ok(p)
    }
    /// Sigue la cadena de citas de un nombre: cada una guarda la distancia a la siguiente.
    fn cadena(&self, mut i: usize, veces: usize, uno: usize, t: &mut HashMap<usize, usize>) {
        for _ in 0..veces {
            if t.insert(i + 4, uno).is_some() {
                return;
            }
            let Ok(x) = le32(self.b, i + 4) else { return };
            i += (x & 0x07ff_ffff) as usize;
        }
    }
    fn variables(&mut self) -> Res<()> {
        let Some(r) = self.datos.partes.get(b"VARI").cloned() else { return Ok(()) };
        let mut l = Lector::nuevo(&self.b[..r.end], false);
        l.i = r.start;
        if self.version >= 15 {
            l.bytes(12)?;
        }
        let mut t = HashMap::new();
        while l.queda() >= if self.version >= 15 { 20 } else { 12 } {
            let n = self.datos.texto(l.u32()?).unwrap_or_default();
            let dueno = if self.version >= 15 { let x = l.i32()?; l.u32()?; x } else { 0 };
            let (veces, i) = (l.u32()? as usize, l.u32()? as usize);
            self.var_n.push((n, dueno));
            if i != u32::MAX as usize {
                self.cadena(i, veces, self.var_n.len() - 1, &mut t);
            }
        }
        self.vars = t;
        Ok(())
    }
    fn funciones(&mut self) -> Res<()> {
        let Some(r) = self.datos.partes.get(b"FUNC").cloned() else { return Ok(()) };
        let mut l = Lector::nuevo(&self.b[..r.end], false);
        l.i = r.start;
        let n = if self.version >= 15 { l.cuenta(12)? } else { l.queda() / 12 };
        let mut t = HashMap::new();
        for _ in 0..n {
            let nombre = self.datos.texto(l.u32()?).unwrap_or_default();
            let (veces, i) = (l.u32()? as usize, l.u32()? as usize);
            self.fun_n.push(nombre);
            if veces == 0 || i == u32::MAX as usize {
                continue;
            }
            // Desde 2.3 la primera cita señala al operando y no a la instrucción.
            let es = |i: usize| self.b.get(i + 3).is_some_and(|o| matches!(o, 0xd9 | 0xda | 0xc0 | 0xff));
            let i = if es(i) && !(i >= 4 && es(i - 4) && self.pregunta_operando(i)) { i } else { i.saturating_sub(4) };
            self.cadena(i, veces, self.fun_n.len() - 1, &mut t);
        }
        self.funs = t;
        Ok(())
    }
    /// ¿Lo que hay en `i` es el operando de una llamada o de un `push.i`?
    fn pregunta_operando(&self, i: usize) -> bool {
        matches!((self.b[i - 1], self.b[i - 2]), (0xd9 | 0xda, 2) | (0xc0, 2) | (0xff, 2))
    }
    fn var(&self, i: usize, dueno: i16) -> Res<Var> {
        let (n, d) = &self.var_n[*self.vars.get(&i).ok_or("variable sin nombre")?];
        let acceso = match le32(self.b, i)? >> 24 & 0xf8 {
            0x00 => Acceso::Lista,
            0x10 => Acceso::ListaLeer,
            0x90 => Acceso::ListaPoner,
            0x80 => Acceso::Pila,
            0xa0 => Acceso::Normal,
            0xe0 => Acceso::Instancia,
            x => return Err(format!("acceso 0x{x:x} a una variable, desconocido")),
        };
        Ok(Var { nombre: n.clone(), dueno: if dueno == 0 && *d < 0 && acceso == Acceso::Normal { *d as i16 } else { dueno }, acceso })
    }
    pub fn instrucciones(&self, c: &Codigo) -> Res<Vec<Ins>> {
        let mut l = Lector::nuevo(&self.b[..c.cuerpo.end], false);
        l.i = c.cuerpo.start;
        let mut v = vec![];
        while l.i < c.cuerpo.end {
            let pos = l.i - c.cuerpo.start;
            let op = self.una(&mut l, pos).map_err(|e| format!("instrucción en {pos}: {e}"))?;
            v.push(Ins { pos, op });
        }
        Ok(v)
    }
    fn una(&self, l: &mut Lector, pos: usize) -> Res<Op> {
        let x = l.u32()?;
        let viejo = self.version < 15;
        let (cod, t, bajo) = ((x >> 24) as u8, (x >> 16) as u8, x as u16);
        // Los números de las versiones antiguas, pasados a los nuevos.
        let (cod, comp) = if viejo {
            match cod {
                0x03..=0x10 => (cod + 4, 0),
                0x11..=0x16 => (0x15, [1, 2, 3, 4, 5, 6][cod as usize - 0x11]),
                0x41 => (0x45, 0),
                0x82 => (0x86, 0),
                0x9d..=0x9f => (cod - 1, 0),
                0xb7..=0xb9 | 0xbb | 0xbc => (cod - 1, 0),
                0xda => (0xd9, 0),
                0xc0 | 0xff => (cod, 0),
                _ => return Err(format!("código 0x{cod:02x} desconocido")),
            }
        } else {
            (cod, (bajo >> 8) as u8)
        };
        let t1 = || Tipo::de(t);
        let t2 = || Tipo::de(t >> 4);
        let salto = || -> Res<usize> {
            let n = if viejo { (x << 8) as i32 >> 8 } else { (x << 9) as i32 >> 9 };
            us(pos as i64 + n as i64 * 4)
        };
        let binaria = |b| Ok(Op::Bin(b, t2()?, t1()?));
        match cod {
            0x07 => Ok(Op::Conv(t1()?, t2()?)),
            0x08 => binaria(Bin::Mul),
            0x09 => binaria(Bin::Div),
            0x0a => binaria(Bin::Ent),
            0x0b => binaria(Bin::Mod),
            0x0c => binaria(Bin::Sum),
            0x0d => binaria(Bin::Res),
            0x0e => binaria(Bin::Y),
            0x0f => binaria(Bin::O),
            0x10 => binaria(Bin::Xor),
            0x11 => Ok(Op::Neg(t1()?)),
            0x12 => Ok(Op::No(t1()?)),
            0x13 => binaria(Bin::Izq),
            0x14 => binaria(Bin::Der),
            0x15 => Ok(Op::Cmp(match comp { 1 => Cmp::Menor, 2 => Cmp::MenorIgual, 3 => Cmp::Igual, 4 => Cmp::Distinto, 5 => Cmp::MayorIgual, 6 => Cmp::Mayor, x => return Err(format!("comparación {x} desconocida")) }, t2()?, t1()?)),
            0x45 => {
                if t1()? == Tipo::Corto {
                    return Ok(Op::PonE(bajo));
                }
                let i = l.i;
                l.u32()?;
                Ok(Op::Pon(self.var(i, bajo as i16)?, t2()?, t1()? == Tipo::Int))
            }
            0x84 => Ok(Op::Entero(bajo as i16 as i64)),
            0x86 => {
                let n = (bajo >> 8) as u8;
                if !viejo && n & 0x80 != 0 { Ok(Op::Cambia(t1()?, bajo as u8, (n & 0x7f) >> 3)) } else { Ok(Op::Dup(t1()?, bajo as u8)) }
            }
            0x9c => Ok(Op::Devuelve),
            0x9d => Ok(Op::Sale),
            0x9e => Ok(Op::Tira(t1()?)),
            0xb6 => Ok(Op::Salta(salto()?)),
            0xb7 => Ok(Op::SaltaSi(salto()?)),
            0xb8 => Ok(Op::SaltaNo(salto()?)),
            0xba => Ok(Op::Entra(salto()?)),
            0xbb => if x & 0xff_ffff == 0xf0_0000 { Ok(Op::Suelta) } else { Ok(Op::Repite(salto()?)) },
            0xc0..=0xc3 => {
                let i = l.i;
                Ok(match t1()? {
                    Tipo::Doble => Op::Real(l.f64()?),
                    Tipo::Float => Op::Real(l.f32()? as f64),
                    Tipo::Int => {
                        let n = l.i32()?;
                        match self.funs.get(&i) { Some(f) => Op::Funcion(self.fun_n[*f].clone()), None => Op::Entero(n as i64) }
                    }
                    Tipo::Largo => Op::Entero(l.i64()?),
                    Tipo::Logico => Op::Logico(l.u32()? != 0),
                    Tipo::Variable => {
                        l.u32()?;
                        Op::Lee(self.var(i, bajo as i16)?)
                    }
                    Tipo::Texto => {
                        let n = l.u32()? as usize;
                        let p = self.textos.get(n).ok_or("texto inexistente")?;
                        let largo = le32(self.b, *p)? as usize;
                        if self.copiado.fetch_add(largo, std::sync::atomic::Ordering::Relaxed) > 512 << 20 {
                            return Err("demasiado texto repetido".into());
                        }
                        Op::Texto(self.datos.texto(u32::try_from(p + 4).map_err(|e| e.to_string())?).ok_or("texto ilegible")?)
                    }
                    Tipo::Corto => Op::Entero(bajo as i16 as i64),
                })
            }
            0xd9 => {
                let i = l.i;
                l.u32()?;
                Ok(Op::Llama(self.fun_n[*self.funs.get(&i).ok_or("función sin nombre")?].clone(), bajo as usize))
            }
            0x99 => Ok(Op::LlamaValor(bajo as usize)),
            0xff => {
                if t1()? == Tipo::Int {
                    let i = l.i;
                    let n = l.u32()?;
                    return Ok(match self.funs.get(&i) { Some(f) => Op::Funcion(self.fun_n[*f].clone()), None => Op::Referencia(n) });
                }
                Ok(Op::Especial(bajo as i16))
            }
            _ => Err(format!("código 0x{cod:02x} desconocido")),
        }
    }
}
/// Una instrucción en texto, para lo que no se puede escribir en GML.
pub fn texto(i: &Ins) -> String {
    let v = |v: &Var| format!("{}.{} {:?}", v.dueno, v.nombre, v.acceso);
    let t = match &i.op {
        Op::Conv(a, b) => format!("conv.{}.{}", a.letra(), b.letra()),
        Op::Bin(o, a, b) => format!("{:?}.{}.{}", o, a.letra(), b.letra()),
        Op::Neg(t) => format!("neg.{}", t.letra()),
        Op::No(t) => format!("not.{}", t.letra()),
        Op::Cmp(c, a, b) => format!("cmp.{}.{} {}", a.letra(), b.letra(), c.signo()),
        Op::Entero(n) => format!("push {n}"),
        Op::Real(n) => format!("push {n:?}"),
        Op::Logico(n) => format!("push {n}"),
        Op::Texto(t) => format!("push {t:?}"),
        Op::Funcion(t) => format!("push función {t}"),
        Op::Referencia(n) => format!("push recurso {}:{}", n >> 24, n & 0xff_ffff),
        Op::Lee(x) => format!("push {}", v(x)),
        Op::Pon(x, t, e) => format!("pop.{}.{} {}", if *e { 'i' } else { 'v' }, t.letra(), v(x)),
        Op::PonE(n) => format!("pop.e {n}"),
        Op::Dup(t, n) => format!("dup.{} {n}", t.letra()),
        Op::Cambia(t, a, b) => format!("swap.{} {a} {b}", t.letra()),
        Op::Llama(f, n) => format!("call {f} argc={n}"),
        Op::LlamaValor(n) => format!("callv argc={n}"),
        Op::Devuelve => "ret".into(),
        Op::Sale => "exit".into(),
        Op::Tira(t) => format!("popz.{}", t.letra()),
        Op::Salta(p) => format!("b {p}"),
        Op::SaltaSi(p) => format!("bt {p}"),
        Op::SaltaNo(p) => format!("bf {p}"),
        Op::Entra(p) => format!("pushenv {p}"),
        Op::Repite(p) => format!("popenv {p}"),
        Op::Suelta => "popenv <fin>".into(),
        Op::Especial(n) => format!("break {n}"),
    };
    format!("{:>5}: {t}", i.pos)
}
