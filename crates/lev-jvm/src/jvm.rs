//! Bytecode de la JVM a representación intermedia.
use crate::clase::*;
use crate::ir::*;
use crate::lector::*;
use crate::modelo::*;
use crate::tipos::*;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

const MAX_BLOQUES: usize = 60_000;
const MAX_INSTS: usize = 1_000_000;

fn i2(c: &[u8], p: usize) -> R<i32> {
    c.get(p..p + 2).map(|b| i16::from_be_bytes([b[0], b[1]]) as i32).ok_or_else(|| "código truncado".into())
}
fn i4(c: &[u8], p: usize) -> R<i32> {
    c.get(p..p + 4).map(|b| i32::from_be_bytes([b[0], b[1], b[2], b[3]])).ok_or_else(|| "código truncado".into())
}
fn u1(c: &[u8], p: usize) -> R<u32> {
    c.get(p).map(|b| *b as u32).ok_or_else(|| "código truncado".into())
}

/// Longitud de la instrucción en `p`.
pub fn largo(c: &[u8], p: usize) -> R<usize> {
    let op = u1(c, p)?;
    Ok(match op {
        0x10 | 0x12 | 0x15..=0x19 | 0x36..=0x3a | 0xa9 | 0xbc => 2,
        0x11 | 0x13 | 0x14 | 0x84 | 0x99..=0xa8 | 0xb2..=0xb8 | 0xbb | 0xbd | 0xc0 | 0xc1 | 0xc6 | 0xc7 => 3,
        0xc5 => 4,
        0xb9 | 0xba | 0xc8 | 0xc9 => 5,
        0xc4 => {
            if u1(c, p + 1)? == 0x84 { 6 } else { 4 }
        }
        0xaa => {
            let q = (p + 4) & !3;
            let (lo, hi) = (i4(c, q + 4)? as i64, i4(c, q + 8)? as i64);
            if hi < lo || hi - lo > 70_000 {
                return Err("tableswitch no válido".into());
            }
            q + 12 + 4 * (hi - lo + 1) as usize - p
        }
        0xab => {
            let q = (p + 4) & !3;
            let n = i4(c, q + 4)?;
            if !(0..=70_000).contains(&n) {
                return Err("lookupswitch no válido".into());
            }
            q + 8 + 8 * n as usize - p
        }
        0xca..=0xff => return Err(format!("código de operación {op:#x} desconocido")),
        _ => 1,
    })
}

/// Destinos de salto y si la ejecución puede seguir a la instrucción siguiente.
fn destinos(c: &[u8], p: usize) -> R<(Vec<usize>, bool)> {
    let op = u1(c, p)?;
    let d = |o: i32| usize::try_from(p as i64 + o as i64).map_err(|_| "salto fuera del método".to_string());
    Ok(match op {
        0x99..=0xa6 | 0xc6 | 0xc7 | 0xa8 => (vec![d(i2(c, p + 1)?)?], true),
        0xa7 => (vec![d(i2(c, p + 1)?)?], false),
        0xc8 => (vec![d(i4(c, p + 1)?)?], false),
        0xc9 => (vec![d(i4(c, p + 1)?)?], true),
        0xaa => {
            let n = largo(c, p)?;
            let q = (p + 4) & !3;
            let mut v = vec![d(i4(c, q)?)?];
            let mut i = q + 12;
            while i < p + n {
                v.push(d(i4(c, i)?)?);
                i += 4;
            }
            (v, false)
        }
        0xab => {
            let n = largo(c, p)?;
            let q = (p + 4) & !3;
            let mut v = vec![d(i4(c, q)?)?];
            let mut i = q + 12;
            while i < p + n {
                v.push(d(i4(c, i)?)?);
                i += 8;
            }
            (v, false)
        }
        0xac..=0xb1 | 0xbf | 0xa9 => (vec![], false),
        0xc4 if u1(c, p + 1)? == 0xa9 => (vec![], false),
        _ => (vec![], true),
    })
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Hueco {
    V(Reg, bool),
    /// Objeto creado por `new` en esa posición y aún sin construir.
    NoIni(usize),
    Este,
    Ret,
}

#[derive(Clone, Debug, PartialEq)]
struct Estado {
    pila: Vec<Hueco>,
    /// Locales que guardan un objeto sin construir (código poco habitual).
    loc_noini: Vec<(Reg, usize)>,
    este_ini: bool,
}

type Clave = (usize, Vec<usize>);

struct Trad<'a> {
    c: &'a CodigoJvm,
    ir: Ir,
    ids: HashMap<Clave, usize>,
    estados: Vec<Option<Estado>>,
    claves: Vec<Clave>,
    pend: Vec<usize>,
    lideres: BTreeSet<usize>,
    // Bloque actual
    insts: Vec<Inst>,
    e: Estado,
    sig: u32,
    total: usize,
    aterrizajes: HashMap<(usize, Vec<usize>), usize>,
    contextos: HashMap<Vec<usize>, usize>,
}

pub fn a_ir(c: &CodigoJvm, m: &Metodo) -> R<Ir> {
    let code = &c.codigo[..];
    if code.is_empty() || code.len() > 65535 {
        return Err("código vacío o demasiado largo".into());
    }
    // Líderes de bloque por recorrido del código alcanzable.
    let mut lideres: BTreeSet<usize> = [0].into();
    let mut visto = vec![false; code.len()];
    let mut pend = vec![0usize];
    let mut este_escrito = false;
    for (a, b, h, _) in &c.tabla {
        if a >= b || *b as usize > code.len() || *h as usize >= code.len() {
            return Err("tabla de excepciones no válida".into());
        }
        lideres.extend([*a as usize, *b as usize, *h as usize]);
        pend.push(*h as usize);
    }
    while let Some(mut p) = pend.pop() {
        loop {
            if p >= code.len() {
                return Err("la ejecución sale del método".into());
            }
            if std::mem::replace(&mut visto[p], true) {
                break;
            }
            let n = largo(code, p)?;
            if p + n > code.len() {
                return Err("código truncado".into());
            }
            let op = code[p];
            este_escrito |= matches!(op, 0x3b | 0x3f | 0x43 | 0x47 | 0x4b) || matches!(op, 0x36..=0x3a) && code[p + 1] == 0;
            let (d, sigue) = destinos(code, p)?;
            if !d.is_empty() || !sigue {
                lideres.insert(p + n);
            }
            for x in d {
                lideres.insert(x);
                pend.push(x);
            }
            if !sigue {
                break;
            }
            p += n;
        }
    }
    let nloc = c.max_loc;
    let mut t = Trad {
        c,
        ir: Ir { nloc, ncanon: nloc + c.max_pila + 1, vars: c.vars.clone(), ..Default::default() },
        ids: HashMap::new(),
        estados: vec![],
        claves: vec![],
        pend: vec![],
        lideres,
        insts: vec![],
        e: Estado { pila: vec![], loc_noini: vec![], este_ini: &*m.nombre != "<init>" || este_escrito },
        sig: nloc + c.max_pila + 1,
        total: 0,
        aterrizajes: HashMap::new(),
        contextos: HashMap::new(),
    };
    // Bloque de entrada con los parámetros.
    let mut r = 0;
    let mut ent = vec![];
    if !m.es(acc::STATIC) {
        ent.push(Inst { dst: Some(0), op: Op::Este, args: vec![], pos: 0 });
        r = 1;
    }
    for (i, a) in m.tipo.args.iter().enumerate() {
        ent.push(Inst { dst: Some(r), op: Op::Param(i as u32), args: vec![], pos: 0 });
        r += if a.ancho() { 2 } else { 1 };
    }
    if r > nloc {
        return Err("faltan variables locales para los parámetros".into());
    }
    t.ir.bloques.push(BloqueIr { insts: ent, term: Term::Ir(1), pos: 0, cubre: vec![] });
    t.estados.push(None);
    t.claves.push((usize::MAX, vec![]));
    t.bloque((0, vec![]), t.e.clone())?;
    while let Some(b) = t.pend.pop() {
        t.traducir(b)?;
    }
    t.ir.nregs = t.sig;
    // El aterrizaje de una excepción pertenece a las mismas zonas que el código del manejador.
    let mut at: Vec<usize> = t.aterrizajes.values().copied().collect();
    at.sort_unstable();
    for a in at {
        if let Term::Ir(d) = t.ir.bloques[a].term {
            let cubre: Vec<usize> = t.ir.bloques[d].cubre.iter().copied().filter(|z| t.ir.zonas[*z].manejador != a).collect();
            t.ir.bloques[a].cubre = cubre;
        }
    }
    Ok(t.ir)
}

impl Trad<'_> {
    fn bloque(&mut self, k: Clave, e: Estado) -> R<usize> {
        if let Some(b) = self.ids.get(&k) {
            if self.estados[*b].as_ref().is_some_and(|x| x.pila.len() != e.pila.len() || x.pila.iter().zip(&e.pila).any(|(a, b)| std::mem::discriminant(a) != std::mem::discriminant(b))) {
                return Err("pila incoherente entre caminos".into());
            }
            return Ok(*b);
        }
        if self.ir.bloques.len() > MAX_BLOQUES || k.1.len() > 8 {
            return Err("método demasiado grande".into());
        }
        let b = self.ir.bloques.len();
        self.ir.bloques.push(BloqueIr { insts: vec![], term: Term::Ret(None), pos: k.0 as u32, cubre: vec![] });
        self.estados.push(Some(e));
        self.ids.insert(k.clone(), b);
        self.claves.push(k);
        self.pend.push(b);
        Ok(b)
    }

    fn emitir(&mut self, dst: Option<Reg>, op: Op, args: Vec<Reg>, pos: usize) {
        self.insts.push(Inst { dst, op, args, pos: pos as u32 });
    }
    fn nuevo(&mut self) -> Reg {
        self.sig += 1;
        self.sig - 1
    }
    fn meter(&mut self, op: Op, args: Vec<Reg>, ancho: bool, pos: usize) {
        let t = self.nuevo();
        self.emitir(Some(t), op, args, pos);
        self.e.pila.push(Hueco::V(t, ancho));
    }
    fn sacar(&mut self) -> R<Hueco> {
        self.e.pila.pop().ok_or_else(|| "pila vacía".into())
    }
    fn valor(&mut self, h: Hueco, pos: usize) -> R<Reg> {
        match h {
            Hueco::V(r, _) => Ok(r),
            Hueco::Este => {
                let t = self.nuevo();
                self.emitir(Some(t), Op::Este, vec![], pos);
                Ok(t)
            }
            _ => Err("uso de un objeto sin construir".into()),
        }
    }
    fn arg(&mut self, pos: usize) -> R<Reg> {
        let h = self.sacar()?;
        self.valor(h, pos)
    }
    fn args(&mut self, n: usize, pos: usize) -> R<Vec<Reg>> {
        let mut v = vec![];
        for _ in 0..n {
            v.push(self.arg(pos)?);
        }
        v.reverse();
        Ok(v)
    }
    fn local(&self, i: u32) -> R<Reg> {
        if i < self.ir.nloc { Ok(i) } else { Err("variable local fuera de rango".into()) }
    }
    fn cargar(&mut self, i: u32, ancho: bool, sig: usize) -> R<()> {
        let r = self.local(i)?;
        if i == 0 && !self.e.este_ini {
            self.e.pila.push(Hueco::Este);
        } else if let Some((_, p)) = self.e.loc_noini.iter().find(|x| x.0 == r) {
            self.e.pila.push(Hueco::NoIni(*p));
        } else {
            self.meter(Op::Mover, vec![r], ancho, sig);
        }
        Ok(())
    }
    fn guardar(&mut self, i: u32, sig: usize) -> R<()> {
        let r = self.local(i)?;
        let h = self.sacar()?;
        self.e.loc_noini.retain(|x| x.0 != r);
        match h {
            Hueco::Ret => {}
            Hueco::NoIni(p) => self.e.loc_noini.push((r, p)),
            h => {
                let v = self.valor(h, sig)?;
                self.emitir(Some(r), Op::Mover, vec![v], sig);
            }
        }
        Ok(())
    }

    /// Prepara el paso a otro bloque: vuelca la pila a sus registros canónicos.
    fn volcar(&mut self, pos: usize) -> Estado {
        let mut s = self.e.clone();
        for (i, h) in s.pila.iter_mut().enumerate() {
            if let Hueco::V(t, a) = *h {
                let r = self.ir.nloc + i as u32;
                self.emitir(Some(r), Op::Mover, vec![t], pos);
                *h = Hueco::V(r, a);
            }
        }
        s
    }

    fn traducir(&mut self, b: usize) -> R<()> {
        let (ini, ctx) = self.claves[b].clone();
        let est = self.estados[b].clone().ok_or("estado perdido")?;
        self.insts = vec![];
        self.e = est.clone();
        // Zonas que cubren el bloque.
        let mut cubre = vec![];
        for (i, (a, f, h, _)) in self.c.tabla.iter().enumerate() {
            if (*a as usize) <= ini && ini < *f as usize {
                cubre.push((i, *h as usize));
            }
        }
        let mut cub_ids = vec![];
        for (i, h) in cubre {
            let e = Estado { pila: vec![Hueco::V(self.ir.nloc, false)], loc_noini: vec![], este_ini: est.este_ini };
            let destino = self.bloque((h, ctx.clone()), e)?;
            // Un aterrizaje por zona y contexto.
            let k = (i, ctx.clone());
            let at = match self.aterrizajes.get(&k) {
                Some(a) => *a,
                None => {
                    let a = self.ir.bloques.len();
                    let exc = self.nuevo();
                    let r = self.ir.nloc;
                    self.ir.bloques.push(BloqueIr {
                        insts: vec![
                            Inst { dst: Some(exc), op: Op::Excepcion, args: vec![], pos: h as u32 },
                            Inst { dst: Some(r), op: Op::Mover, args: vec![exc], pos: h as u32 },
                        ],
                        term: Term::Ir(destino),
                        pos: h as u32,
                        cubre: vec![],
                    });
                    self.estados.push(None);
                    self.claves.push((usize::MAX, vec![]));
                    self.aterrizajes.insert(k, a);
                    a
                }
            };
            // Cada contexto de subrutina tiene su propia copia de la tabla.
            let n = self.contextos.len();
            let kc = *self.contextos.entry(ctx.clone()).or_insert(n);
            while self.ir.zonas.len() < (kc + 1) * self.c.tabla.len() {
                let tipo = &self.c.tabla[self.ir.zonas.len() % self.c.tabla.len()].3;
                self.ir.zonas.push(ZonaIr { tipos: tipo.iter().cloned().collect(), manejador: 0, clase: ClaseZona::Captura });
            }
            let z = kc * self.c.tabla.len() + i;
            self.ir.zonas[z].manejador = at;
            cub_ids.push(z);
        }
        cub_ids.sort_unstable();
        self.ir.bloques[b].cubre = cub_ids;
        // La pila de entrada se copia a temporales para que el volcado final no se pise.
        for i in 0..self.e.pila.len() {
            if let Hueco::V(r, a) = self.e.pila[i] {
                let t = self.nuevo();
                self.emitir(Some(t), Op::Mover, vec![r], ini);
                self.e.pila[i] = Hueco::V(t, a);
            }
        }
        let mut p = ini;
        let term = loop {
            if p != ini && self.lideres.contains(&p) {
                let e = self.volcar(p);
                break Term::Ir(self.bloque((p, ctx.clone()), e)?);
            }
            let sig = p + largo(&self.c.codigo, p)?;
            if let Some(t) = self.instr(p, sig, &ctx)? {
                break t;
            }
            p = sig;
            self.total += 1;
            if self.total > MAX_INSTS || self.e.pila.len() > self.c.max_pila as usize {
                return Err("pila desbordada o método demasiado grande".into());
            }
        };
        self.ir.bloques[b].insts = std::mem::take(&mut self.insts);
        self.ir.bloques[b].term = term;
        Ok(())
    }

    fn constante(&mut self, i: u16, sig: usize) -> R<()> {
        let k = self.c.cons.constante(i, 0)?;
        let (op, ancho) = match k {
            Constante::Lit(l) => {
                let a = matches!(l, Lit::Long(_) | Lit::Double(_));
                (Op::Const(l), a)
            }
            Constante::Dinamica(d) => {
                let a = matches!(&*d.desc, "J" | "D");
                (Op::ConstDin(d), a)
            }
            k => (Op::ConstAsa(k), false),
        };
        self.meter(op, vec![], ancho, sig);
        Ok(())
    }

    fn instr(&mut self, p: usize, sig: usize, ctx: &[usize]) -> R<Option<Term>> {
        use Tipo::*;
        let cons = self.c.cons.clone();
        let code = &self.c.codigo;
        let op = code[p];
        let idx = || i2(code, p + 1).map(|v| v as u16);
        let tipos_i = [Int, Long, Float, Double];
        match op {
            0 => {}
            1 => self.meter(Op::Const(Lit::Nulo), vec![], false, sig),
            2..=8 => self.meter(Op::Const(Lit::Int(op as i32 - 3)), vec![], false, sig),
            9 | 10 => self.meter(Op::Const(Lit::Long(op as i64 - 9)), vec![], true, sig),
            11..=13 => self.meter(Op::Const(Lit::Float((op as f32 - 11.0).to_bits())), vec![], false, sig),
            14 | 15 => self.meter(Op::Const(Lit::Double((op as f64 - 14.0).to_bits())), vec![], true, sig),
            0x10 => self.meter(Op::Const(Lit::Int(code[p + 1] as i8 as i32)), vec![], false, sig),
            0x11 => self.meter(Op::Const(Lit::Int(i2(code, p + 1)?)), vec![], false, sig),
            0x12 => self.constante(code[p + 1] as u16, sig)?,
            0x13 | 0x14 => self.constante(idx()?, sig)?,
            0x15..=0x19 => self.cargar(code[p + 1] as u32, matches!(op, 0x16 | 0x18), sig)?,
            0x1a..=0x2d => {
                let k = op - 0x1a;
                self.cargar((k % 4) as u32, matches!(k / 4, 1 | 3), sig)?
            }
            0x2e..=0x35 => {
                let e = [Some(Int), Some(Long), Some(Float), Some(Double), None, Some(Byte), Some(Char), Some(Short)][op as usize - 0x2e].clone();
                let a = self.args(2, sig)?;
                let ancho = e.as_ref().is_some_and(|t| t.ancho());
                self.meter(Op::ArrLee(e), a, ancho, sig);
            }
            0x36..=0x3a => self.guardar(code[p + 1] as u32, sig)?,
            0x3b..=0x4e => self.guardar(((op - 0x3b) % 4) as u32, sig)?,
            0x4f..=0x56 => {
                let e = [Some(Int), Some(Long), Some(Float), Some(Double), None, Some(Byte), Some(Char), Some(Short)][op as usize - 0x4f].clone();
                let a = self.args(3, sig)?;
                self.emitir(None, Op::ArrEsc(e), a, sig);
            }
            0x57 => {
                self.sacar()?;
            }
            0x58 => {
                if !ancho(self.sacar()?) {
                    self.sacar()?;
                }
            }
            0x59 => {
                let a = self.sacar()?;
                self.e.pila.extend([a, a]);
            }
            0x5a => {
                let (a, b) = (self.sacar()?, self.sacar()?);
                self.e.pila.extend([a, b, a]);
            }
            0x5b => {
                let (a, b) = (self.sacar()?, self.sacar()?);
                if ancho(b) {
                    self.e.pila.extend([a, b, a]);
                } else {
                    let c = self.sacar()?;
                    self.e.pila.extend([a, c, b, a]);
                }
            }
            0x5c => {
                let a = self.sacar()?;
                if ancho(a) {
                    self.e.pila.extend([a, a]);
                } else {
                    let b = self.sacar()?;
                    self.e.pila.extend([b, a, b, a]);
                }
            }
            0x5d => {
                let (a, b) = (self.sacar()?, self.sacar()?);
                if ancho(a) {
                    self.e.pila.extend([a, b, a]);
                } else {
                    let c = self.sacar()?;
                    self.e.pila.extend([b, a, c, b, a]);
                }
            }
            0x5e => {
                let (a, b) = (self.sacar()?, self.sacar()?);
                if ancho(a) && ancho(b) {
                    self.e.pila.extend([a, b, a]);
                } else if ancho(a) {
                    let c = self.sacar()?;
                    self.e.pila.extend([a, c, b, a]);
                } else {
                    let c = self.sacar()?;
                    if ancho(c) {
                        self.e.pila.extend([b, a, c, b, a]);
                    } else {
                        let d = self.sacar()?;
                        self.e.pila.extend([b, a, d, c, b, a]);
                    }
                }
            }
            0x5f => {
                let (a, b) = (self.sacar()?, self.sacar()?);
                self.e.pila.extend([a, b]);
            }
            0x60..=0x73 => {
                let t = tipos_i[(op as usize - 0x60) % 4].clone();
                let o = [OpBin::Sum, OpBin::Res, OpBin::Mul, OpBin::Div, OpBin::Mod][(op as usize - 0x60) / 4];
                let a = self.args(2, sig)?;
                let an = t.ancho();
                self.meter(Op::Bin(o, t), a, an, sig);
            }
            0x74..=0x77 => {
                let t = tipos_i[op as usize - 0x74].clone();
                let a = self.args(1, sig)?;
                let an = t.ancho();
                self.meter(Op::Neg(t), a, an, sig);
            }
            0x78..=0x83 => {
                let k = op as usize - 0x78;
                let t = tipos_i[k % 2].clone();
                let o = [OpBin::Shl, OpBin::Shr, OpBin::Ushr, OpBin::Y, OpBin::O, OpBin::Xor][k / 2];
                let a = self.args(2, sig)?;
                let an = t.ancho();
                self.meter(Op::Bin(o, t), a, an, sig);
            }
            0x84 => self.incremento(code[p + 1] as u32, code[p + 2] as i8 as i32, sig)?,
            0x85..=0x90 => {
                let k = op as usize - 0x85;
                let de = tipos_i[k / 3].clone();
                let a = tipos_i.iter().filter(|t| **t != de).nth(k % 3).cloned().unwrap_or(Int);
                let x = self.args(1, sig)?;
                let an = a.ancho();
                self.meter(Op::Conv(de, a), x, an, sig);
            }
            0x91..=0x93 => {
                let x = self.args(1, sig)?;
                self.meter(Op::Conv(Int, [Byte, Char, Short][op as usize - 0x91].clone()), x, false, sig);
            }
            0x94..=0x98 => {
                let x = self.args(2, sig)?;
                let (t, n) = [(Long, 0), (Float, -1), (Float, 1), (Double, -1), (Double, 1)][op as usize - 0x94].clone();
                self.meter(Op::Cmp(t, n), x, false, sig);
            }
            0x99..=0xa6 | 0xc6 | 0xc7 => {
                const R1: [Rel; 6] = [Rel::Ig, Rel::No, Rel::Me, Rel::MaI, Rel::Ma, Rel::MeI];
                let (rel, dos) = match op {
                    0x99..=0x9e => (R1[op as usize - 0x99], false),
                    0x9f..=0xa4 => (R1[op as usize - 0x9f], true),
                    0xa5 | 0xa6 => (R1[op as usize - 0xa5], true),
                    _ => (R1[op as usize - 0xc6], false),
                };
                let d = (p as i64 + i2(code, p + 1)? as i64) as usize;
                let (a, b) = if dos {
                    let v = self.args(2, sig)?;
                    (v[0], Some(v[1]))
                } else {
                    (self.arg(sig)?, None)
                };
                let e = self.volcar(sig);
                let si = self.bloque((d, ctx.to_vec()), e.clone())?;
                let no = self.bloque((sig, ctx.to_vec()), e)?;
                return Ok(Some(if si == no { Term::Ir(si) } else { Term::Si(rel, a, b, si, no) }));
            }
            0xa7 | 0xc8 => {
                let d = if op == 0xa7 { i2(code, p + 1)? } else { i4(code, p + 1)? };
                let e = self.volcar(sig);
                return Ok(Some(Term::Ir(self.bloque(((p as i64 + d as i64) as usize, ctx.to_vec()), e)?)));
            }
            0xa8 | 0xc9 => {
                let d = if op == 0xa8 { i2(code, p + 1)? } else { i4(code, p + 1)? };
                self.e.pila.push(Hueco::Ret);
                let e = self.volcar(sig);
                let mut c2 = ctx.to_vec();
                c2.push(sig);
                return Ok(Some(Term::Ir(self.bloque(((p as i64 + d as i64) as usize, c2), e)?)));
            }
            0xa9 => {
                let mut c2 = ctx.to_vec();
                let r = c2.pop().ok_or("ret sin subrutina")?;
                let e = self.volcar(sig);
                return Ok(Some(Term::Ir(self.bloque((r, c2), e)?)));
            }
            0xaa | 0xab => {
                let v = self.arg(sig)?;
                let e = self.volcar(sig);
                let q = (p + 4) & !3;
                let d = |o: i32| (p as i64 + o as i64) as usize;
                let defecto = self.bloque((d(i4(code, q)?), ctx.to_vec()), e.clone())?;
                let mut casos = vec![];
                let mut i = if op == 0xaa { q + 12 } else { q + 8 };
                let mut k = i4(code, q + 4)?;
                while i < sig {
                    let (val, des) = if op == 0xaa {
                        i += 4;
                        k = k.wrapping_add(1);
                        (k.wrapping_sub(1), i4(code, i - 4)?)
                    } else {
                        i += 8;
                        (i4(code, i - 8)?, i4(code, i - 4)?)
                    };
                    let b = self.bloque((d(des), ctx.to_vec()), e.clone())?;
                    // Los huecos de tableswitch van al caso por defecto.
                    if op == 0xab || b != defecto {
                        casos.push((val, b));
                    }
                }
                return Ok(Some(Term::Switch(v, casos, defecto)));
            }
            0xac..=0xb0 => {
                let v = self.arg(sig)?;
                return Ok(Some(Term::Ret(Some(v))));
            }
            0xb1 => return Ok(Some(Term::Ret(None))),
            0xb2 | 0xb4 => {
                let f = Arc::new(cons.campo(idx()?)?);
                let a = if op == 0xb4 { self.args(1, sig)? } else { vec![] };
                let an = f.tipo.ancho();
                self.meter(Op::CampoLee(f, op == 0xb2), a, an, sig);
            }
            0xb3 | 0xb5 => {
                let f = Arc::new(cons.campo(idx()?)?);
                let a = self.args(if op == 0xb5 { 2 } else { 1 }, sig)?;
                self.emitir(None, Op::CampoEsc(f, op == 0xb3), a, sig);
            }
            0xb6..=0xb9 => {
                let m = Arc::new(cons.metodo(idx()?)?);
                let mut a = self.args(m.tipo.args.len(), sig)?;
                if op == 0xb7 && &*m.nombre == "<init>" {
                    let o = self.sacar()?;
                    match o {
                        Hueco::NoIni(q) => {
                            let t = self.nuevo();
                            let vivos = self.e.pila.iter().any(|h| *h == Hueco::NoIni(q)) || self.e.loc_noini.iter().any(|x| x.1 == q);
                            self.emitir(vivos.then_some(t), Op::NuevoObj(m), a, sig);
                            self.e.pila.iter_mut().filter(|h| **h == Hueco::NoIni(q)).for_each(|h| *h = Hueco::V(t, false));
                            for (r, q2) in std::mem::take(&mut self.e.loc_noini) {
                                if q2 == q {
                                    self.emitir(Some(r), Op::Mover, vec![t], sig);
                                } else {
                                    self.e.loc_noini.push((r, q2));
                                }
                            }
                        }
                        o => {
                            let r = self.valor(o, sig)?;
                            a.insert(0, r);
                            self.emitir(None, Op::Llamar(KLl::Especial, m), a, sig);
                            self.e.este_ini = true;
                        }
                    }
                    return Ok(None);
                }
                if op != 0xb8 {
                    let o = self.arg(sig)?;
                    a.insert(0, o);
                }
                let k = match op {
                    0xb8 => KLl::Estatica,
                    0xb7 => KLl::Especial,
                    _ => KLl::Virtual,
                };
                let t = m.tipo.ret.clone();
                if t == Void {
                    self.emitir(None, Op::Llamar(k, m), a, sig);
                } else {
                    self.meter(Op::Llamar(k, m), a, t.ancho(), sig);
                }
            }
            0xba => {
                let d = Arc::new(cons.dinamica(idx()?, 0)?);
                let t = metodo_desc(&d.desc).ok_or("descriptor de invokedynamic")?;
                let a = self.args(t.args.len(), sig)?;
                if t.ret == Void {
                    self.emitir(None, Op::Din(d), a, sig);
                } else {
                    self.meter(Op::Din(d), a, t.ret.ancho(), sig);
                }
            }
            0xbb => self.e.pila.push(Hueco::NoIni(p)),
            0xbc => {
                let t = match code[p + 1] {
                    4 => Bool,
                    5 => Char,
                    6 => Float,
                    7 => Double,
                    8 => Byte,
                    9 => Short,
                    10 => Int,
                    11 => Long,
                    _ => return Err("newarray no válido".into()),
                };
                let a = self.args(1, sig)?;
                self.meter(Op::NuevoArr(t.arreglo()), a, false, sig);
            }
            0xbd => {
                let t = tipo_de_ref(&*cons.clase(idx()?)?).ok_or("clase no válida")?;
                let a = self.args(1, sig)?;
                self.meter(Op::NuevoArr(t.arreglo()), a, false, sig);
            }
            0xbe => {
                let a = self.args(1, sig)?;
                self.meter(Op::Longitud, a, false, sig);
            }
            0xbf => {
                let v = self.arg(sig)?;
                return Ok(Some(Term::Lanzar(v)));
            }
            0xc0 | 0xc1 => {
                let t = tipo_de_ref(&*cons.clase(idx()?)?).ok_or("clase no válida")?;
                let a = self.args(1, sig)?;
                self.meter(if op == 0xc0 { Op::Cast(t) } else { Op::Es(t) }, a, false, sig);
            }
            0xc2 | 0xc3 => {
                let a = self.args(1, sig)?;
                self.emitir(None, if op == 0xc2 { Op::MonEnt } else { Op::MonSal }, a, sig);
            }
            0xc4 => {
                let n = i2(code, p + 2)? as u16 as u32;
                match code[p + 1] {
                    o @ 0x15..=0x19 => self.cargar(n, matches!(o, 0x16 | 0x18), sig)?,
                    0x36..=0x3a => self.guardar(n, sig)?,
                    0x84 => self.incremento(n, i2(code, p + 4)?, sig)?,
                    0xa9 => {
                        let mut c2 = ctx.to_vec();
                        let r = c2.pop().ok_or("ret sin subrutina")?;
                        let e = self.volcar(sig);
                        return Ok(Some(Term::Ir(self.bloque((r, c2), e)?)));
                    }
                    _ => return Err("wide no válido".into()),
                }
            }
            0xc5 => {
                let t = tipo_de_ref(&*cons.clase(idx()?)?).ok_or("clase no válida")?;
                let n = code[p + 3] as usize;
                let mut prof = 0;
                let mut x = &t;
                while let Some(e) = x.elem() {
                    prof += 1;
                    x = e;
                }
                if n == 0 || n > prof {
                    return Err("multianewarray no válido".into());
                }
                let a = self.args(n, sig)?;
                self.meter(Op::NuevoArr(t), a, false, sig);
            }
            _ => return Err(format!("código de operación {op:#x} desconocido")),
        }
        Ok(None)
    }

    fn incremento(&mut self, i: u32, n: i32, sig: usize) -> R<()> {
        let r = self.local(i)?;
        let (a, b) = (self.nuevo(), self.nuevo());
        self.emitir(Some(a), Op::Mover, vec![r], sig);
        self.emitir(Some(b), Op::Const(Lit::Int(n)), vec![], sig);
        self.emitir(Some(r), Op::Bin(OpBin::Sum, Tipo::Int), vec![a, b], sig);
        Ok(())
    }
}

fn ancho(h: Hueco) -> bool {
    matches!(h, Hueco::V(_, true))
}

/// Desensamblado legible, para los métodos que no se pueden recuperar.
pub fn desensamblar(c: &CodigoJvm) -> Vec<String> {
    let mut v = vec![];
    let code = &c.codigo;
    let mut p = 0;
    let mut vistos: HashSet<usize> = HashSet::new();
    while p < code.len() && v.len() < 20_000 && vistos.insert(p) {
        let op = code[p];
        let n = match largo(code, p) {
            Ok(n) if p + n <= code.len() => n,
            _ => {
                v.push(format!("{p}: bytes no reconocidos desde {op:#04x}"));
                break;
            }
        };
        let i16b = || i2(code, p + 1).unwrap_or(0);
        let det = match op {
            0x10 => format!(" {}", code[p + 1] as i8),
            0x11 => format!(" {}", i16b()),
            0x12 => cte(c, code[p + 1] as u16),
            0x13 | 0x14 => cte(c, i16b() as u16),
            0x15..=0x19 | 0x36..=0x3a | 0xa9 | 0xbc => format!(" {}", code[p + 1]),
            0x84 => format!(" {} {}", code[p + 1], code[p + 2] as i8),
            0x99..=0xa8 | 0xc6..=0xc9 | 0xaa | 0xab => {
                format!(" {}", destinos(code, p).map(|d| d.0.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")).unwrap_or_default())
            }
            0xb2..=0xb5 => c.cons.campo(i16b() as u16).map(|f| format!(" {}.{}", f.clase, f.nombre)).unwrap_or_default(),
            0xb6..=0xb9 => c.cons.metodo(i16b() as u16).map(|m| format!(" {}.{}{}", m.clase.nombre_clase().map(|s| s.to_string()).unwrap_or_default(), m.nombre, m.desc)).unwrap_or_default(),
            0xba => c.cons.dinamica(i16b() as u16, 0).map(|m| format!(" {}{}", m.nombre, m.desc)).unwrap_or_default(),
            0xbb | 0xbd | 0xc0 | 0xc1 | 0xc5 => c.cons.clase(i16b() as u16).map(|m| format!(" {m}")).unwrap_or_default(),
            _ => String::new(),
        };
        v.push(format!("{p}: {}{det}", MNEM.get(op as usize).copied().unwrap_or("?")));
        p += n;
    }
    for (a, b, h, t) in &c.tabla {
        v.push(format!("excepción [{a}, {b}) -> {h}: {}", t.as_deref().unwrap_or("cualquiera")));
    }
    v
}

fn cte(c: &CodigoJvm, i: u16) -> String {
    match c.cons.constante(i, 0) {
        Ok(Constante::Lit(Lit::Cadena(s))) => format!(" {:?}", String::from_utf16_lossy(&s)),
        Ok(Constante::Lit(Lit::Float(f))) => format!(" {}f", f32::from_bits(f)),
        Ok(Constante::Lit(Lit::Double(f))) => format!(" {}", f64::from_bits(f)),
        Ok(Constante::Lit(Lit::Int(f))) => format!(" {f}"),
        Ok(Constante::Lit(Lit::Long(f))) => format!(" {f}L"),
        Ok(k) => format!(" {k:?}"),
        Err(e) => format!(" ({e})"),
    }
}

const MNEM: [&str; 202] = [
    "nop", "aconst_null", "iconst_m1", "iconst_0", "iconst_1", "iconst_2", "iconst_3", "iconst_4", "iconst_5", "lconst_0", "lconst_1", "fconst_0",
    "fconst_1", "fconst_2", "dconst_0", "dconst_1", "bipush", "sipush", "ldc", "ldc_w", "ldc2_w", "iload", "lload", "fload", "dload", "aload",
    "iload_0", "iload_1", "iload_2", "iload_3", "lload_0", "lload_1", "lload_2", "lload_3", "fload_0", "fload_1", "fload_2", "fload_3", "dload_0",
    "dload_1", "dload_2", "dload_3", "aload_0", "aload_1", "aload_2", "aload_3", "iaload", "laload", "faload", "daload", "aaload", "baload", "caload",
    "saload", "istore", "lstore", "fstore", "dstore", "astore", "istore_0", "istore_1", "istore_2", "istore_3", "lstore_0", "lstore_1", "lstore_2",
    "lstore_3", "fstore_0", "fstore_1", "fstore_2", "fstore_3", "dstore_0", "dstore_1", "dstore_2", "dstore_3", "astore_0", "astore_1", "astore_2",
    "astore_3", "iastore", "lastore", "fastore", "dastore", "aastore", "bastore", "castore", "sastore", "pop", "pop2", "dup", "dup_x1", "dup_x2",
    "dup2", "dup2_x1", "dup2_x2", "swap", "iadd", "ladd", "fadd", "dadd", "isub", "lsub", "fsub", "dsub", "imul", "lmul", "fmul", "dmul", "idiv",
    "ldiv", "fdiv", "ddiv", "irem", "lrem", "frem", "drem", "ineg", "lneg", "fneg", "dneg", "ishl", "lshl", "ishr", "lshr", "iushr", "lushr", "iand",
    "land", "ior", "lor", "ixor", "lxor", "iinc", "i2l", "i2f", "i2d", "l2i", "l2f", "l2d", "f2i", "f2l", "f2d", "d2i", "d2l", "d2f", "i2b", "i2c",
    "i2s", "lcmp", "fcmpl", "fcmpg", "dcmpl", "dcmpg", "ifeq", "ifne", "iflt", "ifge", "ifgt", "ifle", "if_icmpeq", "if_icmpne", "if_icmplt",
    "if_icmpge", "if_icmpgt", "if_icmple", "if_acmpeq", "if_acmpne", "goto", "jsr", "ret", "tableswitch", "lookupswitch", "ireturn", "lreturn",
    "freturn", "dreturn", "areturn", "return", "getstatic", "putstatic", "getfield", "putfield", "invokevirtual", "invokespecial", "invokestatic",
    "invokeinterface", "invokedynamic", "new", "newarray", "anewarray", "arraylength", "athrow", "checkcast", "instanceof", "monitorenter",
    "monitorexit", "wide", "multianewarray", "ifnull", "ifnonnull", "goto_w", "jsr_w",
];
