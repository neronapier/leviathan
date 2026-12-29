//! Motorola 68000 (68020 en adelante, con el coprocesador 68881): recorrido del código y desensamblado.

use crate::analisis::{Contexto, Flujo, Paso, Pila, Tabla};
use crate::modelo::Binario;
use crate::valores::{Registros, Texto, Valor};

/// Base de una dirección con índice.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Base { Nada, Dir(usize), Pc(u32) }
#[derive(Clone, Copy, Debug, PartialEq)]
struct Indice { reg: usize, largo: bool, escala: u32 }
#[derive(Clone, Copy, Debug, PartialEq)]
enum Op {
    /// 0-7, datos; 8-15, direcciones.
    Reg(usize),
    En(usize),
    /// `(a)+` y `-(a)`.
    Sube(usize),
    Baja(usize),
    Desp(usize, i32),
    Abs(u32),
    Pc(u32),
    Con { base: Base, i: Option<Indice>, k: i32 },
    /// A través de memoria: primer desplazamiento, si el índice se suma después, y segundo desplazamiento.
    Doble { base: Base, i: Option<Indice>, k: i32, tras: bool, k2: i32 },
    Inm(u32),
    /// Real inmediato, con sus palabras tal cual.
    Crudo([u32; 3], u8),
    Lista(u32),
    Real(usize),
    Reales(u32),
    Par(usize, usize),
    Destino(u32),
    Nombre(&'static str),
}
struct Ins {
    n: String,
    ops: Vec<Op>,
    /// `{desplazamiento:ancho}` de los campos de bits.
    campo: Option<(u32, u32)>,
    largo: usize,
    /// Bytes de cada dato.
    w: u32,
}
const SP: usize = 15;
const A6: usize = 14;
/// d0, d1, a0 y a1.
const VOLATILES: u32 = 0x0303;
const CC: [&str; 16] = ["t", "f", "hi", "ls", "cc", "cs", "ne", "eq", "vc", "vs", "pl", "mi", "ge", "lt", "gt", "le"];
const FCC: [&str; 32] = [
    "f", "eq", "ogt", "oge", "olt", "ole", "ogl", "or", "un", "ueq", "ugt", "uge", "ult", "ule", "ne", "t", "sf", "seq", "gt", "ge", "lt", "le", "gl", "gle", "ngle", "ngl", "nle", "nlt", "nge", "ngt", "sne", "st",
];

struct Lector<'a> { b: &'a [u8], i: usize, dir: u32 }
impl Lector<'_> {
    fn pal(&mut self) -> Option<u32> {
        let v = self.b.get(self.i..self.i + 2)?;
        self.i += 2;
        Some(u32::from(v[0]) << 8 | u32::from(v[1]))
    }
    fn larga(&mut self) -> Option<u32> { Some(self.pal()? << 16 | self.pal()?) }
    fn corta(&mut self) -> Option<i32> { Some(self.pal()? as i16 as i32) }
    fn desp(&mut self, n: u32) -> Option<i32> {
        match n { 1 => Some(0), 2 => self.corta(), 3 => Some(self.larga()? as i32), _ => None }
    }
    fn aqui(&self) -> u32 { self.dir.wrapping_add(self.i as u32) }
    fn indexada(&mut self, base: Base) -> Option<Op> {
        let e = self.pal()?;
        let i = Indice { reg: (e >> 12) as usize, largo: e >> 11 & 1 == 1, escala: 1 << (e >> 9 & 3) };
        if e >> 8 & 1 == 0 {
            return Some(Op::Con { base, i: Some(i), k: i32::from(e as i8) });
        }
        if e >> 3 & 1 == 1 { return None }
        let base = if e >> 7 & 1 == 1 { Base::Nada } else { base };
        let i = (e >> 6 & 1 == 0).then_some(i);
        let k = self.desp(e >> 4 & 3)?;
        let (tras, modo) = (e >> 2 & 1 == 1, e & 3);
        if tras && i.is_none() { return None }
        if modo == 0 { return (!tras).then_some(Op::Con { base, i, k }) }
        let k2 = self.desp(modo)?;
        Some(Op::Doble { base, i, k, tras, k2 })
    }
    /// Operando de los seis bits bajos; `w`: bytes del dato.
    fn ea(&mut self, m: u32, w: u32) -> Option<Op> {
        let n = (m & 7) as usize;
        Some(match m >> 3 & 7 {
            0 => Op::Reg(n),
            1 => Op::Reg(8 + n),
            2 => Op::En(8 + n),
            3 => Op::Sube(8 + n),
            4 => Op::Baja(8 + n),
            5 => Op::Desp(8 + n, self.corta()?),
            6 => self.indexada(Base::Dir(8 + n))?,
            _ => match n {
                0 => Op::Abs(self.corta()? as u32),
                1 => Op::Abs(self.larga()?),
                2 => { let a = self.aqui(); Op::Pc(a.wrapping_add(self.corta()? as u32)) }
                3 => { let a = self.aqui(); self.indexada(Base::Pc(a))? }
                4 => match w {
                    1 => Op::Inm(self.pal()? & 0xff),
                    2 => Op::Inm(self.pal()?),
                    4 => Op::Inm(self.larga()?),
                    8 => Op::Crudo([self.larga()?, self.larga()?, 0], 2),
                    12 => Op::Crudo([self.larga()?, self.larga()?, self.larga()?], 3),
                    _ => return None,
                },
                _ => return None,
            },
        })
    }
}
/// ¿Se puede escribir ahí? Ni inmediatos ni direcciones relativas a la instrucción.
fn escribible(m: u32) -> bool { m >> 3 & 7 != 7 || m & 7 < 2 }
/// ¿Es una dirección de memoria, sin contar `(a)+` y `-(a)`?
fn control(m: u32) -> bool { matches!(m >> 3 & 7, 2 | 5 | 6) || m >> 3 & 7 == 7 && m & 7 < 4 }

fn decodifica(b: &[u8], dir: u32) -> Option<Ins> {
    let mut l = Lector { b, i: 0, dir };
    let p = l.pal()?;
    let (m, r9, rb) = (p & 0x3f, (p >> 9 & 7) as usize, (p & 7) as usize);
    let modo = m >> 3;
    let tam = p >> 6 & 3;
    let w = [1, 2, 4, 0][tam as usize];
    let con = |n: &str, w: u32| format!("{n}.{}", match w { 1 => 'b', 2 => 'w', _ => 'l' });
    let mut campo = None;
    let mut ancho = w;
    let (n, ops): (String, Vec<Op>) = match p >> 12 {
        0 if p >> 8 & 1 == 1 && modo == 1 => {
            let k = Op::Desp(8 + rb, l.corta()?);
            ancho = if tam & 1 == 0 { 2 } else { 4 };
            (con("movep", ancho), if tam < 2 { vec![k, Op::Reg(r9)] } else { vec![Op::Reg(r9), k] })
        }
        0 if p >> 8 & 1 == 1 || r9 == 4 => {
            if tam != 0 && !escribible(m) || modo == 1 { return None }
            let bit = if p >> 8 & 1 == 1 { Op::Reg(r9) } else { Op::Inm(l.pal()? & 0xff) };
            ancho = if modo == 0 { 4 } else { 1 };
            (con(["btst", "bchg", "bclr", "bset"][tam as usize], ancho), vec![bit, l.ea(m, 1)?])
        }
        0 if tam == 3 && r9 < 3 => {
            if !control(m) { return None }
            let e = l.pal()?;
            ancho = 1 << r9;
            (con(if e >> 11 & 1 == 1 { "chk2" } else { "cmp2" }, ancho), vec![l.ea(m, ancho)?, Op::Reg((e >> 12) as usize)])
        }
        0 if tam == 3 && r9 == 3 => {
            if modo < 2 { return Some(Ins { n: "rtm".into(), ops: vec![Op::Reg((p & 15) as usize)], campo, largo: 2, w }) }
            if !control(m) { return None }
            let k = Op::Inm(l.pal()? & 0xff);
            ("callm".into(), vec![k, l.ea(m, 4)?])
        }
        0 if tam == 3 => {
            ancho = 1 << (r9 - 5);
            if m == 0x3c && r9 > 5 {
                let (x, y) = (l.pal()?, l.pal()?);
                let par = |s: u32| Op::Par((x >> s & 7) as usize, (y >> s & 7) as usize);
                (con("cas2", ancho), vec![par(0), par(6), Op::Par((x >> 12) as usize, (y >> 12) as usize)])
            } else {
                if modo < 2 || !escribible(m) { return None }
                let e = l.pal()?;
                (con("cas", ancho), vec![Op::Reg((e & 7) as usize), Op::Reg((e >> 6 & 7) as usize), l.ea(m, ancho)?])
            }
        }
        0 if r9 == 7 => {
            if modo < 2 || !escribible(m) { return None }
            let e = l.pal()?;
            let (x, y) = (Op::Reg((e >> 12) as usize), l.ea(m, w)?);
            (con("moves", w), if e >> 11 & 1 == 1 { vec![x, y] } else { vec![y, x] })
        }
        0 => {
            let n = ["ori", "andi", "subi", "addi", "", "eori", "cmpi", ""][r9];
            let k = l.ea(0x3c, w)?;
            if m == 0x3c && matches!(r9, 0 | 1 | 5) && w < 4 {
                (con(n, w), vec![k, Op::Nombre(if w == 1 { "ccr" } else { "sr" })])
            } else {
                if modo == 1 || !escribible(m) && !(r9 == 6 && m < 0x3c) { return None }
                (con(n, w), vec![k, l.ea(m, w)?])
            }
        }
        g @ 1..=3 => {
            ancho = [1, 4, 2][g as usize - 1];
            let d = p >> 3 & 0x38 | p >> 9 & 7;
            if g == 1 && (modo == 1 || d >> 3 == 1) || !escribible(d) { return None }
            let x = l.ea(m, ancho)?;
            (con(if d >> 3 == 1 { "movea" } else { "move" }, ancho), vec![x, l.ea(d, ancho)?])
        }
        4 => return cuatro(l, p, w),
        5 if tam == 3 => match modo {
            1 => { let a = l.aqui(); let d = a.wrapping_add(l.corta()? as u32); (format!("db{}", CC[(p >> 8 & 15) as usize]), vec![Op::Reg(rb), Op::Destino(d)]) }
            7 if (2..=4).contains(&rb) => {
                let n = format!("trap{}", CC[(p >> 8 & 15) as usize]);
                match rb { 2 => (n + ".w", vec![Op::Inm(l.pal()?)]), 3 => (n + ".l", vec![Op::Inm(l.larga()?)]), _ => (n, vec![]) }
            }
            _ => { if !escribible(m) { return None } ancho = 1; (format!("s{}", CC[(p >> 8 & 15) as usize]), vec![l.ea(m, 1)?]) }
        },
        5 => {
            if !escribible(m) || modo == 1 && w == 1 { return None }
            (con(if p >> 8 & 1 == 1 { "subq" } else { "addq" }, w), vec![Op::Inm(if r9 == 0 { 8 } else { r9 as u32 }), l.ea(m, w)?])
        }
        6 => {
            let a = l.aqui();
            let (k, s) = match p & 0xff { 0 => (l.corta()?, "w"), 0xff => (l.larga()? as i32, "l"), k => (i32::from(k as i8), "b") };
            let n = match p >> 8 & 15 { 0 => "bra".to_string(), 1 => "bsr".into(), c => format!("b{}", CC[c as usize]) };
            (format!("{n}.{s}"), vec![Op::Destino(a.wrapping_add(k as u32))])
        }
        7 => { if p >> 8 & 1 == 1 { return None } ancho = 4; ("moveq".into(), vec![Op::Inm(p as i8 as i32 as u32), Op::Reg(r9)]) }
        g @ (8 | 0xc) if tam == 3 => {
            if modo == 1 { return None }
            ancho = 2;
            let s = p >> 8 & 1 == 1;
            (con(match (g, s) { (8, false) => "divu", (8, _) => "divs", (_, false) => "mulu", _ => "muls" }, 2), vec![l.ea(m, 2)?, Op::Reg(r9)])
        }
        g @ (8 | 0xc) if p >> 8 & 1 == 1 && modo < 2 => {
            let par = |x: usize, y: usize| if modo == 0 { vec![Op::Reg(x), Op::Reg(y)] } else { vec![Op::Baja(8 + x), Op::Baja(8 + y)] };
            match (g, tam) {
                (_, 0) => { ancho = 1; (if g == 8 { "sbcd" } else { "abcd" }.into(), par(rb, r9)) }
                (8, _) => { let mut v = par(rb, r9); v.push(Op::Inm(l.pal()?)); (if tam == 1 { "pack" } else { "unpk" }.into(), v) }
                (_, 1) => { ancho = 4; let k = 8 * modo as usize; ("exg".into(), vec![Op::Reg(k + r9), Op::Reg(k + rb)]) }
                _ => { if modo == 0 { return None } ancho = 4; ("exg".into(), vec![Op::Reg(r9), Op::Reg(8 + rb)]) }
            }
        }
        g @ (9 | 0xb | 0xd) if tam == 3 => {
            ancho = if p >> 8 & 1 == 1 { 4 } else { 2 };
            (con(match g { 9 => "suba", 0xb => "cmpa", _ => "adda" }, ancho), vec![l.ea(m, ancho)?, Op::Reg(8 + r9)])
        }
        0xb if p >> 8 & 1 == 1 && modo == 1 => (con("cmpm", w), vec![Op::Sube(8 + rb), Op::Sube(8 + r9)]),
        g @ (9 | 0xd) if p >> 8 & 1 == 1 && modo < 2 => {
            (con(if g == 9 { "subx" } else { "addx" }, w), if modo == 0 { vec![Op::Reg(rb), Op::Reg(r9)] } else { vec![Op::Baja(8 + rb), Op::Baja(8 + r9)] })
        }
        g @ (8 | 9 | 0xb | 0xc | 0xd) => {
            let al = p >> 8 & 1 == 1;
            if al && !escribible(m) || modo == 1 && (w == 1 || al || matches!(g, 8 | 0xc)) { return None }
            let n = match g { 8 => "or", 9 => "sub", 0xb if al => "eor", 0xb => "cmp", 0xc => "and", _ => "add" };
            let x = l.ea(m, w)?;
            (con(n, w), if al { vec![Op::Reg(r9), x] } else { vec![x, Op::Reg(r9)] })
        }
        0xe if tam == 3 && p >> 11 & 1 == 1 => {
            let k = p >> 8 & 7;
            // De los que leen, los relativos a la instrucción también valen.
            if modo != 0 && !control(m) || matches!(k, 2 | 4 | 6 | 7) && !escribible(m) { return None }
            let e = l.pal()?;
            campo = Some((e >> 6 & 63, e & 63));
            ancho = 4;
            let x = l.ea(m, 4)?;
            let d = Op::Reg((e >> 12 & 7) as usize);
            (["bftst", "bfextu", "bfchg", "bfexts", "bfclr", "bfffo", "bfset", "bfins"][k as usize].into(), match k { 1 | 3 | 5 => vec![x, d], 7 => vec![d, x], _ => vec![x] })
        }
        0xe => {
            let n = |k: u32| format!("{}{}", ["as", "ls", "rox", "ro"][k as usize & 3], if p >> 8 & 1 == 1 { 'l' } else { 'r' });
            if tam == 3 {
                if modo < 2 || !escribible(m) { return None }
                ancho = 2;
                (con(&n(p >> 9), 2), vec![l.ea(m, 2)?])
            } else {
                let k = if p >> 5 & 1 == 1 { Op::Reg(r9) } else { Op::Inm(if r9 == 0 { 8 } else { r9 as u32 }) };
                (con(&n(p >> 3), w), vec![k, Op::Reg(rb)])
            }
        }
        0xf => return reales(l, p),
        _ => return None,
    };
    Some(Ins { n, ops, campo, largo: l.i, w: ancho })
}
fn cuatro(mut l: Lector, p: u32, w: u32) -> Option<Ins> {
    let (m, r9, rb) = (p & 0x3f, (p >> 9 & 7) as usize, (p & 7) as usize);
    let modo = m >> 3;
    let mut ancho = w;
    let con = |n: &str, w: u32| format!("{n}.{}", match w { 1 => 'b', 2 => 'w', _ => 'l' });
    let datos = modo != 1 && escribible(m);
    let (n, ops): (String, Vec<Op>) = match p {
        0x4afa => ("bgnd".into(), vec![]),
        0x4afc => ("illegal".into(), vec![]),
        0x4e70..=0x4e77 => match p & 7 {
            2 => ("stop".into(), vec![Op::Inm(l.pal()?)]),
            4 => ("rtd".into(), vec![Op::Inm(l.corta()? as u32)]),
            k => (["reset", "nop", "", "rte", "", "rts", "trapv", "rtr"][k as usize].into(), vec![]),
        },
        0x4e7a | 0x4e7b => {
            let e = l.pal()?;
            let (x, y) = (Op::Reg((e >> 12) as usize), Op::Inm(e & 0xfff));
            ("movec".into(), if p & 1 == 0 { vec![y, x] } else { vec![x, y] })
        }
        0x4e40..=0x4e4f => ("trap".into(), vec![Op::Inm(p & 15)]),
        0x4e50..=0x4e57 => ("link.w".into(), vec![Op::Reg(8 + rb), Op::Inm(l.corta()? as u32)]),
        0x4808..=0x480f => ("link.l".into(), vec![Op::Reg(8 + rb), Op::Inm(l.larga()?)]),
        0x4e58..=0x4e5f => ("unlk".into(), vec![Op::Reg(8 + rb)]),
        0x4e60..=0x4e67 => ("move".into(), vec![Op::Reg(8 + rb), Op::Nombre("usp")]),
        0x4e68..=0x4e6f => ("move".into(), vec![Op::Nombre("usp"), Op::Reg(8 + rb)]),
        0x4840..=0x4847 => ("swap".into(), vec![Op::Reg(rb)]),
        0x4848..=0x484f => ("bkpt".into(), vec![Op::Inm(p & 7)]),
        _ if p >> 6 & 7 == 7 && modo == 0 && matches!(p >> 9 & 7, 4) => { ancho = 4; ("extb.l".into(), vec![Op::Reg(rb)]) }
        _ if p >> 6 & 7 == 7 => { if !control(m) { return None } ancho = 4; ("lea.l".into(), vec![l.ea(m, 4)?, Op::Reg(8 + r9)]) }
        _ if matches!(p >> 6 & 7, 4 | 6) => {
            if modo == 1 { return None }
            ancho = if p >> 7 & 1 == 1 { 2 } else { 4 };
            (con("chk", ancho), vec![l.ea(m, ancho)?, Op::Reg(r9)])
        }
        _ => match p >> 6 & 0x3f {
            k @ (0..=2 | 8..=10 | 16..=18 | 24..=26) => { if !datos { return None } (con(["negx", "clr", "neg", "not"][k as usize >> 3], w), vec![l.ea(m, w)?]) }
            k @ (3 | 11) => { if !datos { return None } ancho = 2; ("move.w".into(), vec![Op::Nombre(if k == 3 { "sr" } else { "ccr" }), l.ea(m, 2)?]) }
            k @ (19 | 27) => { if modo == 1 { return None } ancho = 2; ("move.w".into(), vec![l.ea(m, 2)?, Op::Nombre(if k == 19 { "ccr" } else { "sr" })]) }
            32 => { if !datos { return None } ancho = 1; ("nbcd".into(), vec![l.ea(m, 1)?]) }
            33 => { if !control(m) { return None } ancho = 4; ("pea.l".into(), vec![l.ea(m, 4)?]) }
            k @ (34 | 35) if modo == 0 => { ancho = 2 * (k - 33); (con("ext", ancho), vec![Op::Reg(rb)]) }
            k @ (34 | 35) => {
                if !(modo == 4 || control(m) && escribible(m)) { return None }
                ancho = 2 * (k - 33);
                let e = l.pal()?;
                // Con `-(a)` la máscara va al revés.
                let e = if modo == 4 { e.reverse_bits() >> 16 } else { e };
                (con("movem", ancho), vec![Op::Lista(e), l.ea(m, ancho)?])
            }
            k @ 40..=42 => { if k == 40 && modo == 1 { return None } (con("tst", w), vec![l.ea(m, w)?]) }
            43 => { if !datos { return None } ancho = 1; ("tas".into(), vec![l.ea(m, 1)?]) }
            k @ (48 | 49) => {
                if modo == 1 { return None }
                let e = l.pal()?;
                let (bajo, alto) = ((e >> 12 & 7) as usize, (e & 7) as usize);
                ancho = 4;
                let s = if e >> 11 & 1 == 1 { 's' } else { 'u' };
                let x = l.ea(m, 4)?;
                let (doble, par) = (e >> 10 & 1 == 1, if k == 48 && e >> 10 & 1 == 0 || bajo == alto { Op::Reg(bajo) } else { Op::Par(alto, bajo) });
                (format!("{}{s}{}.l", if k == 48 { "mul" } else { "div" }, if k == 49 && !doble && bajo != alto { "l" } else { "" }), vec![x, par])
            }
            k @ (50 | 51) => {
                if !(modo == 3 || control(m)) { return None }
                ancho = 2 * (k - 49);
                let e = l.pal()?;
                (con("movem", ancho), vec![l.ea(m, ancho)?, Op::Lista(e)])
            }
            58 => { if !control(m) { return None } ancho = 4; ("jsr".into(), vec![l.ea(m, 4)?]) }
            59 => { if !control(m) { return None } ancho = 4; ("jmp".into(), vec![l.ea(m, 4)?]) }
            _ => return None,
        },
    };
    Some(Ins { n, ops, campo: None, largo: l.i, w: ancho })
}
const F_OPS: [&str; 64] = [
    "fmove", "fint", "fsinh", "fintrz", "fsqrt", "", "flognp1", "", "fetoxm1", "ftanh", "fatan", "", "fasin", "fatanh", "fsin", "ftan", "fetox", "ftwotox", "ftentox", "", "flogn", "flog10", "flog2", "", "fabs", "fcosh", "fneg", "", "facos", "fcos", "fgetexp", "fgetman",
    "fdiv", "fmod", "fadd", "fmul", "fsgldiv", "frem", "fscale", "fsglmul", "fsub", "", "", "", "", "", "", "", "fsincos", "fsincos", "fsincos", "fsincos", "fsincos", "fsincos", "fsincos", "fsincos", "fcmp", "", "ftst", "", "", "", "", "",
];
fn reales(mut l: Lector, p: u32) -> Option<Ins> {
    let m = p & 0x3f;
    let (modo, rb) = (m >> 3, (p & 7) as usize);
    let mut ancho = 0;
    if p >> 9 & 7 != 1 {
        // Caché, `move16` y MMU del 68040.
        let n = match p {
            0xf620..=0xf627 => { let e = l.pal()?; return Some(Ins { n: "move16".into(), ops: vec![Op::Sube(8 + rb), Op::Sube(8 + (e >> 12 & 7) as usize)], campo: None, largo: l.i, w: 16 }) }
            0xf600..=0xf61f => {
                let (a, x) = (if p >> 4 & 1 == 0 { Op::Sube(8 + rb) } else { Op::En(8 + rb) }, Op::Abs(l.larga()?));
                return Some(Ins { n: "move16".into(), ops: if p >> 3 & 1 == 0 { vec![a, x] } else { vec![x, a] }, campo: None, largo: l.i, w: 16 });
            }
            0xf400..=0xf4ff if p >> 3 & 3 != 0 => ["cinvl", "cinvp", "cinva", "cpushl", "cpushp", "cpusha"][(p >> 5 & 1) as usize * 3 + (p >> 3 & 3) as usize - 1],
            0xf500..=0xf51f => ["pflushn", "pflush", "pflushan", "pflusha"][(p >> 3 & 3) as usize],
            _ => return None,
        };
        return Some(Ins { n: n.into(), ops: vec![Op::En(8 + rb)], campo: None, largo: 2, w: 0 });
    }
    let (n, ops): (String, Vec<Op>) = match p >> 6 & 7 {
        0 => {
            let e = l.pal()?;
            let (x, y, o) = (e >> 10 & 7, (e >> 7 & 7) as usize, e & 0x7f);
            let formato = |x: u32| Some([(4, 'l'), (4, 's'), (12, 'x'), (12, 'p'), (2, 'w'), (8, 'd'), (1, 'b'), (12, 'p')][x as usize]);
            match e >> 13 {
                2 if x == 7 => { if m != 0 { return None } ("fmovecr.x".into(), vec![Op::Inm(o), Op::Real(y)]) }
                k @ (0 | 2) => {
                    if k == 0 && m != 0 || k == 2 && modo == 1 { return None }
                    let (s, x) = if k == 0 { ('x', Op::Real(x as usize)) } else {
                        let (w, s) = formato(x)?;
                        if modo == 0 && w > 4 { return None }
                        ancho = w;
                        (s, l.ea(m, w)?)
                    };
                    // En el 68040, con redondeo a `float` o a `double`.
                    let n = match o { 0x40 => "fsmove", 0x44 => "fdmove", 0x41 => "fssqrt", 0x45 => "fdsqrt", 0x58 => "fsabs", 0x5c => "fdabs", 0x5a => "fsneg", 0x5e => "fdneg", 0x60 => "fsdiv", 0x64 => "fddiv", 0x62 => "fsadd", 0x66 => "fdadd", 0x63 => "fsmul", 0x67 => "fdmul", 0x68 => "fssub", 0x6c => "fdsub", 0..64 => F_OPS[o as usize], _ => "" };
                    if n.is_empty() { return None }
                    let mut v = vec![x];
                    if o != 0x3a { if o >> 3 == 6 { v.push(Op::Real((o & 7) as usize)) } v.push(Op::Real(y)) }
                    (format!("{n}.{s}"), v)
                }
                3 => {
                    let (w, s) = formato(x)?;
                    if modo == 1 || !escribible(m) || modo == 0 && w > 4 { return None }
                    ancho = w;
                    (format!("fmove.{s}"), vec![Op::Real(y), l.ea(m, w)?])
                }
                k @ (4 | 5) => {
                    let r = x;
                    if r == 0 || e & 0x3ff != 0 { return None }
                    ancho = 4 * r.count_ones();
                    if k == 5 && !escribible(m) || modo == 0 && r.count_ones() > 1 || modo == 1 && r != 1 { return None }
                    let n = Op::Nombre(["", "fpiar", "fpsr", "fpsr/fpiar", "fpcr", "fpcr/fpiar", "fpcr/fpsr", "fpcr/fpsr/fpiar"][r as usize]);
                    let x = l.ea(m, ancho)?;
                    (if r.count_ones() > 1 { "fmovem.l" } else { "fmove.l" }.into(), if k == 4 { vec![x, n] } else { vec![n, x] })
                }
                k @ (6 | 7) => {
                    if e & 0x700 != 0 || !(control(m) && (k == 6 || escribible(m)) || modo == if k == 6 { 3 } else { 4 }) { return None }
                    let baja = e >> 12 & 1 == 0;
                    if baja != (modo == 4) { return None }
                    ancho = 12;
                    let v = if e >> 11 & 1 == 1 { Op::Reg((e >> 4 & 7) as usize) } else { Op::Reales(if baja { u32::from((e as u8).reverse_bits()) } else { e & 0xff }) };
                    let x = l.ea(m, 12)?;
                    ("fmovem.x".into(), if k == 6 { vec![x, v] } else { vec![v, x] })
                }
                _ => return None,
            }
        }
        1 => {
            let c = l.pal()?;
            let c = FCC.get(c as usize)?;
            match modo {
                1 => { let a = l.aqui(); (format!("fdb{c}"), vec![Op::Reg(rb), Op::Destino(a.wrapping_add(l.corta()? as u32))]) }
                7 if (2..=4).contains(&rb) => {
                    let n = format!("ftrap{c}");
                    match rb { 2 => (n + ".w", vec![Op::Inm(l.pal()?)]), 3 => (n + ".l", vec![Op::Inm(l.larga()?)]), _ => (n, vec![]) }
                }
                _ => { if !escribible(m) { return None } ancho = 1; (format!("fs{c}"), vec![l.ea(m, 1)?]) }
            }
        }
        k @ (2 | 3) => {
            let a = l.aqui();
            let d = if k == 2 { l.corta()? as u32 } else { l.larga()? };
            if m == 0 && d == 0 && k == 2 { ("fnop".into(), vec![]) } else { (format!("fb{}.{}", FCC.get(m as usize)?, if k == 2 { 'w' } else { 'l' }), vec![Op::Destino(a.wrapping_add(d))]) }
        }
        k @ (4 | 5) => {
            if !(control(m) && (k == 5 || escribible(m)) || modo == if k == 4 { 4 } else { 3 }) { return None }
            (if k == 4 { "fsave" } else { "frestore" }.into(), vec![l.ea(m, 4)?])
        }
        _ => return None,
    };
    Some(Ins { n, ops, campo: None, largo: l.i, w: ancho })
}

const M32: u64 = 0xffff_ffff;
/// Base más desplazamiento, si se conoce la base.
fn valor_base(r: &Registros, b: Base, k: i32) -> Option<Valor> {
    match b {
        Base::Nada => Some(Valor::Const(u64::from(k as u32))),
        Base::Pc(a) => Some(Valor::Const(u64::from(a.wrapping_add(k as u32)))),
        Base::Dir(n) => r.suma_k(r.val(n), k.into()),
    }
}
/// Dirección de un operando de memoria.
fn direccion(cx: &Contexto, r: &Registros, o: Op) -> Option<Valor> {
    // Sin escala, el índice puede ser el desplazamiento leído de una tabla; con ella no hay forma de conocerlo.
    let indice = |i: Option<Indice>| match i { None => Some(Valor::Const(0)), Some(i) if i.escala == 1 => r.val(i.reg), _ => None };
    match o {
        Op::En(n) | Op::Sube(n) => r.val(n),
        Op::Desp(n, k) => r.suma_k(r.val(n), k.into()),
        Op::Abs(d) | Op::Pc(d) => Some(Valor::Const(d.into())),
        Op::Con { base, i, k } => r.suma(valor_base(r, base, k), indice(i)),
        Op::Doble { base, i, k, tras, k2 } => {
            let a = valor_base(r, base, k);
            let a = if tras { a } else { r.suma(a, indice(i)) };
            let v = r.lee(cx, a, 0, 4, false);
            let v = if tras { r.suma(v, indice(i)) } else { v };
            r.suma_k(v, k2.into())
        }
        _ => None,
    }
}
fn leido(cx: &Contexto, r: &Registros, o: Op, w: u32) -> Option<Valor> {
    match o {
        Op::Reg(n) => r.val(n),
        Op::Inm(k) => Some(Valor::Const(k.into())),
        _ => r.lee(cx, direccion(cx, r, o), 0, w as u8, true),
    }
}

pub(crate) fn paso(cx: &Contexto, b: &[u8], dir: u64, r: &mut Registros, tablas: &mut Vec<Tabla>) -> Paso {
    let mut x = Paso { largo: 2, ..Default::default() };
    // Los ceros se leen como `ori.b #0, d0`, que nadie escribe.
    let Some(i) = decodifica(b, dir as u32).filter(|_| b.get(..4) != Some(&[0; 4][..])) else { x.flujo = Flujo::Invalida; return x };
    x.largo = i.largo as u32;
    let raiz = i.n.split('.').next().unwrap_or("");
    let (a, d) = (i.ops.first().copied(), i.ops.last().copied());
    // Lo que se sube o se baja la pila de paso, y las direcciones que forma cualquier operando.
    for (k, o) in i.ops.iter().enumerate() {
        let n = match i.ops[1 - k.min(1)..].first() {
            Some(Op::Lista(e)) if raiz == "movem" => i.w * e.count_ones(),
            Some(Op::Reales(e)) => 12 * e.count_ones(),
            _ => i.w,
        };
        let n = i64::from(if n == 1 { 2 } else { n });
        match *o {
            Op::Baja(SP) => x.pila = Pila::Mueve(n),
            Op::Sube(SP) => x.pila = if let Pila::Mueve(m) = x.pila { Pila::Mueve(m - n) } else { Pila::Mueve(-n) },
            Op::Baja(m) | Op::Sube(m) => r.pon(m, None),
            Op::Abs(v) | Op::Pc(v) | Op::Con { base: Base::Pc(v), i: None, .. } if !matches!(raiz, "jsr" | "jmp") => x.cita = Some(u64::from(if let Op::Con { k, .. } = *o { v.wrapping_add(k as u32) } else { v })),
            Op::Inm(v) if i.w == 4 && matches!(raiz, "move" | "movea" | "cmpi" | "cmpa" | "cmp" | "addi" | "adda" | "subi" | "suba") => x.cita = Some(v.into()),
            _ => {}
        }
    }
    let salta = |r: &Registros, o: Op, tablas: &mut Vec<Tabla>| r.salta(cx, direccion(cx, r, o), tablas);
    match raiz {
        "rts" | "rtd" | "rtr" | "rte" | "rtm" => { x.flujo = Flujo::Retorno; return x }
        "illegal" | "bgnd" | "stop" => { x.flujo = Flujo::Fin; x.rara = raiz != "illegal"; return x }
        // `trap #7` es como el compilador detiene el programa; los demás son del sistema.
        "trap" => { if a == Some(Op::Inm(7)) { x.flujo = Flujo::Fin } else { r.llamada(VOLATILES) } return x }
        "jsr" => {
            let v = a.and_then(|a| direccion(cx, r, a));
            x.flujo = r.llama(cx, v);
            r.llamada(VOLATILES);
            return x;
        }
        "jmp" => { if let Some(a) = a { x.flujo = salta(r, a, tablas) } if x.flujo == Flujo::SaltoIndirecto { r.anota(None) } return x }
        _ => {}
    }
    if let Some(Op::Destino(d)) = d {
        let d = u64::from(d);
        x.flujo = match raiz {
            "bra" | "fbt" => Flujo::Salto(d),
            "bsr" => { r.llamada(VOLATILES); Flujo::Llamada(d) }
            "dbt" | "fbf" => Flujo::Sigue,
            _ => Flujo::Condicional(d),
        };
        if let Some(Op::Reg(n)) = a { r.pon(n, None) }
        if matches!(x.flujo, Flujo::Salto(_) | Flujo::Condicional(_)) { r.anota(Some(d)) }
        return x;
    }
    // La comprobación de límites de una tabla: contra un número o contra un registro que lo tiene.
    if matches!(raiz, "cmpi" | "cmp") {
        let masc = if i.w == 4 { M32 } else { (1 << (8 * i.w)) - 1 };
        let k = [a, d].into_iter().flatten().find_map(|o| if let Some(Valor::Const(v)) = leido(cx, r, o, i.w).filter(|_| matches!(o, Op::Inm(_) | Op::Reg(_))) { Some(v & masc) } else { None });
        r.cota = k.and_then(|k| u32::try_from(k).ok()).and_then(|k| k.checked_add(1));
        return x;
    }
    match raiz {
        "pea" => { x.pila = Pila::Mueve(4); return x }
        "link" => {
            let Some(Op::Inm(k)) = d else { return x };
            x.pila = Pila::Mueve(4 - i64::from(k as i32));
            r.pon(A6, None);
            return x;
        }
        "unlk" => { x.pila = if a == Some(Op::Reg(A6)) { Pila::Cierra } else { Pila::Desconocida }; if let Some(Op::Reg(n)) = a { r.pon(n, None) } return x }
        "tst" | "btst" | "cmpa" | "cmpm" | "cmp2" | "chk" | "chk2" | "bftst" | "nop" | "ftst" | "fcmp" | "fnop" => return x,
        "movem" | "fmovem" => {
            if let Some(Op::Lista(e)) = d { r.llamada(e & !(1 << SP)); if e >> SP & 1 == 1 { x.pila = Pila::Desconocida } }
            return x;
        }
        "exg" => {
            if let (Some(Op::Reg(m)), Some(Op::Reg(n))) = (a, d) {
                let (v, w) = (r.val(m), r.val(n));
                r.pon(m, w);
                r.pon(n, v);
                if m == SP || n == SP { x.pila = Pila::Desconocida }
            }
            return x;
        }
        "movec" | "moves" | "fsave" | "frestore" | "reset" => x.rara = true,
        _ => {}
    }
    let (Some(a), Some(destino)) = (a, d) else { return x };
    if let Op::Par(m, n) = destino { r.pon(m, None); r.pon(n, None); return x }
    let Op::Reg(n) = destino else { return x };
    let constante = |v: Option<Valor>| if let Some(Valor::Const(v)) = v { Some(v) } else { None };
    let propio = r.val(n);
    // Un `move.w` a un registro de datos deja la mitad alta como estaba: solo sirve como desplazamiento de una tabla.
    let nuevo = match raiz {
        "moveq" | "movea" => leido(cx, r, a, i.w).filter(|_| i.w == 4 || !matches!(a, Op::Reg(_) | Op::Inm(_))),
        "move" => leido(cx, r, a, i.w).filter(|v| i.w == 4 || matches!(v, Valor::Carga { .. })),
        "clr" if i.w == 4 => Some(Valor::Const(0)),
        "lea" => direccion(cx, r, a),
        "ext" | "extb" => propio.filter(|v| matches!(v, Valor::Carga { .. })),
        "add" | "adda" | "addq" | "addi" if i.w == 4 || n > 7 => r.suma(propio, leido(cx, r, a, i.w)),
        "sub" | "suba" | "subq" | "subi" if i.w == 4 || n > 7 => { let k = constante(leido(cx, r, a, i.w)); k.and_then(|k| r.suma_k(propio, (k as i64).wrapping_neg())) }
        _ => None,
    };
    if n == SP {
        let k = match (raiz, a) {
            ("lea", Op::Desp(SP, k)) => Some(-i64::from(k)),
            ("addq" | "adda" | "addi", _) => constante(leido(cx, r, a, i.w)).map(|k| -i64::from(k as i32)),
            ("subq" | "suba" | "subi", _) => constante(leido(cx, r, a, i.w)).map(|k| (k as i32).into()),
            _ => None,
        };
        x.pila = k.map_or(Pila::Desconocida, Pila::Mueve);
        return x;
    }
    if matches!(raiz, "lea" | "adda" | "movea" | "add" | "addi") && let Some(Valor::Const(v)) = nuevo && v > 0xfff { x.cita = Some(v) }
    r.pon(n, nuevo);
    x
}

/// Bytes de relleno entre funciones que empiezan en `b`: `nop` y ceros.
pub(crate) fn relleno(b: &[u8]) -> usize {
    if matches!(b, [0x4e, 0x71, ..] | [0, 0, ..]) { 2 } else { 0 }
}
/// ¿Puede empezar aquí una función? Detrás de algo que no continúa, de relleno, o al principio de una sección.
pub(crate) fn parece_inicio(bin: &Binario, dir: u64) -> bool {
    let en = |k: u64| bin.u16(dir.wrapping_sub(k)).unwrap_or(0);
    dir & 1 == 0
        && (bin.region(dir).is_some_and(|r| r.dir == dir)
            || matches!(en(2), 0x4e75 | 0x4e71 | 0 | 0x4e47 | 0x4afc | 0x4ed0..=0x4ed7 | 0x6001..=0x60fe)
            || matches!(en(4), 0x6000 | 0x4e74 | 0x4efa)
            || matches!(en(6), 0x60ff | 0x4ef9))
}
/// Entrada de la PLT: `jmp ([ranura, pc])`.
pub(crate) fn es_plt(bin: &Binario, dir: u64) -> bool {
    bin.u32(dir) == Some(0x4efb_0171)
}

fn hexa(v: i64) -> String {
    if v.unsigned_abs() < 10 { v.to_string() } else if v < 0 { format!("-0x{:x}", v.unsigned_abs()) } else { format!("0x{v:x}") }
}
fn registro(n: usize) -> String {
    match n { SP => "sp".into(), 8.. => format!("a{}", n - 8), _ => format!("d{n}") }
}
/// Listas de registros: `d2-d7/a2-a5`.
fn lista(e: u32, total: usize, nombre: &dyn Fn(usize) -> String) -> String {
    let mut v = vec![];
    let mut k = 0;
    while k < total {
        let mut f = k;
        if e >> k & 1 == 1 {
            // Los de datos y los de direcciones no se juntan.
            while f + 1 < total && f + 1 != 8 && e >> (f + 1) & 1 == 1 { f += 1 }
            v.push(if f > k { format!("{}-{}", nombre(k), nombre(f)) } else { nombre(k) });
        }
        k = f + 1;
    }
    v.join("/")
}
impl Op {
    fn texto(self, signo: bool) -> String {
        let des = |k: i32| hexa(k.into());
        let base = |b: Base, k: i32| -> Vec<String> {
            match b {
                Base::Pc(a) => vec![format!("0x{:x}", a.wrapping_add(k as u32)), "pc".into()],
                _ => (k != 0 || b == Base::Nada).then(|| des(k)).into_iter().chain(if let Base::Dir(n) = b { Some(registro(n)) } else { None }).collect(),
            }
        };
        let indice = |i: Option<Indice>| i.map(|i| format!("{}.{}{}", registro(i.reg), if i.largo { 'l' } else { 'w' }, if i.escala > 1 { format!("*{}", i.escala) } else { String::new() }));
        match self {
            Op::Reg(n) => registro(n),
            Op::En(n) => format!("({})", registro(n)),
            Op::Sube(n) => format!("({})+", registro(n)),
            Op::Baja(n) => format!("-({})", registro(n)),
            Op::Desp(n, k) => format!("({}, {})", des(k), registro(n)),
            Op::Abs(d) => format!("(0x{d:x})"),
            Op::Pc(d) => format!("(0x{d:x}, pc)"),
            Op::Con { base: b, i, k } => format!("({})", base(b, k).into_iter().chain(indice(i)).collect::<Vec<_>>().join(", ")),
            Op::Doble { base: b, i, k, tras, k2 } => {
                let (dentro, fuera) = if tras { (None, indice(i)) } else { (indice(i), None) };
                let d = format!("[{}]", base(b, k).into_iter().chain(dentro).collect::<Vec<_>>().join(", "));
                format!("({})", [d].into_iter().chain(fuera).chain((k2 != 0).then(|| des(k2))).collect::<Vec<_>>().join(", "))
            }
            Op::Inm(k) => format!("#{}", if signo { hexa((k as i32).into()) } else { hexa(k.into()) }),
            Op::Crudo(v, n) => format!("#0x{}", v[..n as usize].iter().map(|x| format!("{x:08x}")).collect::<String>()),
            Op::Lista(e) => lista(e, 16, &registro),
            Op::Real(n) => format!("fp{n}"),
            // El bit de más peso es fp0.
            Op::Reales(e) => lista(e.reverse_bits() >> 24, 8, &|n| format!("fp{n}")),
            Op::Par(a, b) => format!("{}:{}", registro(a), registro(b)),
            Op::Destino(d) => format!("0x{d:x}"),
            Op::Nombre(n) => n.into(),
        }
    }
}
/// Desensambla la instrucción que empieza en `b`, y cuántos bytes ocupa; lo que no se reconoce queda como `.word`.
pub fn texto(dir: u64, b: &[u8]) -> (Texto, usize) {
    let Some(i) = decodifica(b, dir as u32) else {
        let p = b.iter().chain(&[0, 0]).take(2).fold(0, |a, x| a << 8 | u32::from(*x));
        return (Texto { nemonico: ".WORD".into(), operandos: format!("0x{p:04x}"), ..Default::default() }, 2);
    };
    let raiz = i.n.split('.').next().unwrap_or("");
    let signo = matches!(raiz, "moveq" | "link" | "rtd");
    let mut o: Vec<String> = i.ops.iter().map(|o| o.texto(signo)).collect();
    if let Some((k, w)) = i.campo {
        let de = |x: u32, w: u32| if x >> 5 & 1 == 1 { registro(x as usize & 7) } else if x & 31 == 0 { w.to_string() } else { (x & 31).to_string() };
        let c = format!(" {{{}:{}}}", de(k, 0), de(w, 32));
        let sitio = if raiz == "bfins" { 1 } else { 0 };
        if let Some(x) = o.get_mut(sitio) { x.push_str(&c) }
    }
    let destino = match (i.ops.last(), raiz) { (Some(Op::Destino(d)), _) | (Some(Op::Abs(d) | Op::Pc(d)), "jsr" | "jmp") => Some(u64::from(*d)), _ => None };
    let salta = matches!(raiz, "rts" | "rtd" | "rtr" | "rte" | "jmp" | "illegal") || matches!(i.ops.last(), Some(Op::Destino(_))) && raiz != "bsr";
    (Texto { nemonico: i.n.to_uppercase(), operandos: o.join(", "), destino, termina_bloque: salta }, i.largo)
}

#[cfg(test)]
mod pruebas {
    use super::*;

    #[test]
    fn textos() {
        for (b, n, o) in [
            (&[0x4e, 0x56, 0xff, 0x1c][..], "LINK.W", "a6, #-0xe4"),
            (&[0x48, 0xe7, 0x3f, 0x3c], "MOVEM.L", "d2-d7/a2-a5, -(sp)"),
            (&[0x4c, 0xdf, 0x04, 0x0c], "MOVEM.L", "(sp)+, d2-d3/a2"),
            (&[0x2d, 0x6e, 0, 0x0c, 0xff, 0x24], "MOVE.L", "(0xc, a6), (-0xdc, a6)"),
            (&[0x4e, 0xfb, 0x01, 0x71, 0, 0x0e, 0x93, 0x6a], "JMP", "([0xe936c, pc])"),
            (&[0x4b, 0xfb, 0x01, 0x70, 0, 0x13, 0xc0, 0x2c], "LEA.L", "(0x13c02e, pc), a5"),
            (&[0x30, 0x3b, 0x2a, 0x06], "MOVE.W", "(0x1008, pc, d2.l*2), d0"),
            (&[0x70, 0xff], "MOVEQ", "#-1, d0"),
            (&[0x66, 0, 0x02, 0x78], "BNE.W", "0x127a"),
            (&[0x4e, 0x75], "RTS", ""),
            (&[0xe9, 0xc0, 0x11, 0x08], "BFEXTU", "d0 {4:8}, d1"),
            (&[0xf2, 0x2e, 0x54, 0, 0, 8], "FMOVE.D", "(8, a6), fp0"),
            (&[0xf2, 0x27, 0xe0, 0x3f], "FMOVEM.X", "fp0-fp5, -(sp)"),
            (&[0x4c, 0x01, 0x08, 0], "MULS.L", "d1, d0"),
        ] {
            // Las direcciones relativas de los ejemplos cuentan desde 0x1000, salvo las de 32 bits.
            let dir = if matches!(b[0], 0x4b) || b[1] == 0xfb { 0 } else { 0x1000 };
            let (t, l) = texto(dir, b);
            assert_eq!((t.nemonico.as_str(), t.operandos.as_str(), l), (n, o, b.len()), "{b:02x?}");
        }
        assert!(texto(0, &[0x4e, 0x75]).0.termina_bloque && !texto(0, &[0x61, 2]).0.termina_bloque);
        for i in 0..2_000_000u64 {
            let b = i.wrapping_mul(0x9e37_79b9_7f4a_7c15).to_le_bytes();
            let b = [b, i.wrapping_mul(0xbf58_476d_1ce4_e5b9).to_be_bytes()].concat();
            let n = i as usize % 17;
            let (_, l) = texto(u64::MAX - 7, &b[..n]);
            assert!(l == 2 || l <= n);
        }
    }
}
