//! De instrucciones a sentencias sobre registros, sin perder el orden de evaluación.

use crate::ir::*;
use crate::leer::{Proto, Trozo, Ver};

pub type R<T> = Result<T, String>;

/// Bucle `for` reconocido por sus instrucciones.
#[derive(Clone, Debug)]
pub struct Para {
    /// Instrucción que lo prepara; el cuerpo empieza en la siguiente.
    pub prep: u32,
    /// Fin del cuerpo y primera instrucción posterior al bucle.
    pub fin: u32,
    pub salida: u32,
    pub num: bool,
    pub cabeza: Vec<E>,
    pub vars: Vec<V>,
}

#[derive(Default)]
pub struct Crudo {
    pub ops: Vec<Vec<S>>,
    pub paras: Vec<Para>,
}

macro_rules! ops {
    ($($n:ident)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[allow(clippy::upper_case_acronyms)]
        pub enum Op { $($n),* }
        impl Op { pub fn nombre(self) -> &'static str { match self { $(Op::$n => stringify!($n)),* } } }
    };
}
ops! {
    MOVE LOADI LOADF LOADK LOADKX LOADBOOL LOADFALSE LFALSESKIP LOADTRUE LOADNIL GETUPVAL SETUPVAL GETGLOBAL SETGLOBAL GETTABUP GETTABLE GETI GETFIELD
    SETTABUP SETTABLE SETI SETFIELD NEWTABLE SELF ADDI ADDK SUBK MULK MODK POWK DIVK IDIVK BANDK BORK BXORK SHRI SHLI ADD SUB MUL MOD POW DIV IDIV BAND BOR BXOR SHL SHR
    MMBIN MMBINI MMBINK UNM BNOT NOT LEN CONCAT CLOSE TBC JMP EQ LT LE EQK EQI LTI LEI GTI GEI TEST TESTSET CALL TAILCALL RETURN RETURN0 RETURN1
    FORLOOP FORPREP TFORPREP TFORCALL TFORLOOP SETLIST CLOSURE VARARG GETVARG ERRNNIL VARARGPREP EXTRAARG
    ISLT ISGE ISLE ISGT ISEQV ISNEV ISEQS ISNES ISEQN ISNEN ISEQP ISNEP ISTC ISFC IST ISF ISTYPE ISNUM MOV ADDVN SUBVN MULVN DIVVN MODVN ADDNV SUBNV MULNV DIVNV MODNV
    ADDVV SUBVV MULVV DIVVV MODVV CAT KSTR KCDATA KSHORT KNUM KPRI KNIL UGET USETV USETS USETN USETP UCLO FNEW TNEW TDUP GGET GSET TGETV TGETS TGETB TGETR
    TSETV TSETS TSETB TSETM TSETR CALLM CALLMT CALLT ITERC ITERN VARG ISNEXT RETM RET RET0 RET1 FORI JFORI FORL IFORL JFORL ITERL IITERL JITERL LOOP ILOOP JLOOP BSAR
}
use Op::*;

const T51: &[Op] = &[
    MOVE, LOADK, LOADBOOL, LOADNIL, GETUPVAL, GETGLOBAL, GETTABLE, SETGLOBAL, SETUPVAL, SETTABLE, NEWTABLE, SELF, ADD, SUB, MUL, DIV, MOD, POW, UNM, NOT, LEN, CONCAT, JMP, EQ, LT, LE, TEST, TESTSET, CALL, TAILCALL,
    RETURN, FORLOOP, FORPREP, TFORLOOP, SETLIST, CLOSE, CLOSURE, VARARG,
];
const T52: &[Op] = &[
    MOVE, LOADK, LOADKX, LOADBOOL, LOADNIL, GETUPVAL, GETTABUP, GETTABLE, SETTABUP, SETUPVAL, SETTABLE, NEWTABLE, SELF, ADD, SUB, MUL, DIV, MOD, POW, UNM, NOT, LEN, CONCAT, JMP, EQ, LT, LE, TEST, TESTSET, CALL,
    TAILCALL, RETURN, FORLOOP, FORPREP, TFORCALL, TFORLOOP, SETLIST, CLOSURE, VARARG, EXTRAARG,
];
const T53: &[Op] = &[
    MOVE, LOADK, LOADKX, LOADBOOL, LOADNIL, GETUPVAL, GETTABUP, GETTABLE, SETTABUP, SETUPVAL, SETTABLE, NEWTABLE, SELF, ADD, SUB, MUL, MOD, POW, DIV, IDIV, BAND, BOR, BXOR, SHL, SHR, UNM, BNOT, NOT, LEN, CONCAT, JMP,
    EQ, LT, LE, TEST, TESTSET, CALL, TAILCALL, RETURN, FORLOOP, FORPREP, TFORCALL, TFORLOOP, SETLIST, CLOSURE, VARARG, EXTRAARG,
];
const T54: &[Op] = &[
    MOVE, LOADI, LOADF, LOADK, LOADKX, LOADFALSE, LFALSESKIP, LOADTRUE, LOADNIL, GETUPVAL, SETUPVAL, GETTABUP, GETTABLE, GETI, GETFIELD, SETTABUP, SETTABLE, SETI, SETFIELD, NEWTABLE, SELF, ADDI, ADDK, SUBK, MULK, MODK,
    POWK, DIVK, IDIVK, BANDK, BORK, BXORK, SHRI, SHLI, ADD, SUB, MUL, MOD, POW, DIV, IDIV, BAND, BOR, BXOR, SHL, SHR, MMBIN, MMBINI, MMBINK, UNM, BNOT, NOT, LEN, CONCAT, CLOSE, TBC, JMP, EQ, LT, LE, EQK, EQI, LTI, LEI,
    GTI, GEI, TEST, TESTSET, CALL, TAILCALL, RETURN, RETURN0, RETURN1, FORLOOP, FORPREP, TFORPREP, TFORCALL, TFORLOOP, SETLIST, CLOSURE, VARARG, VARARGPREP, EXTRAARG,
];
const JIT: &[Op] = &[
    ISLT, ISGE, ISLE, ISGT, ISEQV, ISNEV, ISEQS, ISNES, ISEQN, ISNEN, ISEQP, ISNEP, ISTC, ISFC, IST, ISF, ISTYPE, ISNUM, MOV, NOT, UNM, LEN, ADDVN, SUBVN, MULVN, DIVVN, MODVN, ADDNV, SUBNV, MULNV, DIVNV, MODNV, ADDVV,
    SUBVV, MULVV, DIVVV, MODVV, POW, CAT, KSTR, KCDATA, KSHORT, KNUM, KPRI, KNIL, UGET, USETV, USETS, USETN, USETP, UCLO, FNEW, TNEW, TDUP, GGET, GSET, TGETV, TGETS, TGETB, TGETR, TSETV, TSETS, TSETB, TSETM, TSETR, CALLM,
    CALL, CALLMT, CALLT, ITERC, ITERN, VARG, ISNEXT, RETM, RET, RET0, RET1, FORI, JFORI, FORL, IFORL, JFORL, ITERL, IITERL, JITERL, LOOP, ILOOP, JLOOP, JMP,
    // Extensión de las compilaciones recientes: operadores de bits.
    BNOT, BAND, BOR, BXOR, SHL, SHR, BSAR,
];

pub fn operacion(ver: Ver, i: u32) -> Option<Op> {
    match ver {
        Ver::L51 => T51.get((i & 63) as usize),
        Ver::L52 => T52.get((i & 63) as usize),
        Ver::L53 => T53.get((i & 63) as usize),
        Ver::L54 => T54.get((i & 127) as usize),
        Ver::L55 => match i & 127 {
            // 5.5 cambia estas dos de sitio e intercala GETVARG y ERRNNIL.
            32 => Some(&SHLI),
            33 => Some(&SHRI),
            81 => Some(&GETVARG),
            82 => Some(&ERRNNIL),
            83 => Some(&VARARGPREP),
            84 => Some(&EXTRAARG),
            n => T54.get(n as usize),
        },
        Ver::Jit(v, _) => {
            // LuaJIT 2.0 no tiene ISTYPE, ISNUM, TGETR ni TSETR.
            let n = (i & 255) as usize;
            if v == 2 { JIT.get(n) } else { JIT.iter().filter(|o| !matches!(o, ISTYPE | ISNUM | TGETR | TSETR)).nth(n) }
        }
    }
    .copied()
}

fn b(x: E) -> Box<E> {
    Box::new(x)
}
fn r(n: u32) -> E {
    E::Var(n)
}

/// Llamada, `...` o lista abierta que consume la instrucción siguiente.
struct Abierta {
    desde: u32,
    e: E,
}

pub struct Elev<'a> {
    pub t: &'a Trozo,
    pub f: &'a Proto,
    /// Qué valores superiores son la tabla de globales.
    pub env: &'a [bool],
    c: Crudo,
    abierta: Option<Abierta>,
    /// Instrucciones ya consumidas por otra anterior.
    hechas: Vec<bool>,
    /// Destinos de salto.
    metas: std::collections::HashSet<u32>,
}

pub fn eleva(t: &Trozo, f: &Proto, env: &[bool]) -> R<Crudo> {
    let n = f.codigo.len();
    let mut e = Elev { t, f, env, c: Crudo { ops: vec![vec![]; n], paras: vec![] }, abierta: None, hechas: vec![false; n], metas: Default::default() };
    let jit = matches!(t.ver, Ver::Jit(..));
    if !jit {
        e.busca_paras()?;
    }
    for pc in 0..n {
        if e.hechas[pc] {
            continue;
        }
        let op = operacion(t.ver, f.codigo[pc]).ok_or_else(|| format!("instrucción {} desconocida", f.codigo[pc] & 127))?;
        if jit { e.jit(pc, op)? } else { e.puc(pc, op)? }
    }
    if e.abierta.is_some() {
        return Err("lista de valores sin destino".into());
    }
    e.booleanos();
    Ok(e.c)
}

struct Campos {
    a: u32,
    b: u32,
    c: u32,
    k: bool,
    bx: u32,
    sbx: i64,
}

fn campos(ver: Ver, i: u32) -> Campos {
    match ver {
        Ver::Jit(..) => Campos { a: i >> 8 & 255, b: i >> 24, c: i >> 16 & 255, k: false, bx: i >> 16, sbx: (i >> 16) as i64 - 0x8000 },
        Ver::L54 | Ver::L55 => Campos { a: i >> 7 & 255, b: i >> 16 & 255, c: i >> 24, k: i >> 15 & 1 != 0, bx: i >> 15, sbx: (i >> 15) as i64 - 65535 },
        _ => Campos { a: i >> 6 & 255, b: i >> 23, c: i >> 14 & 511, k: false, bx: i >> 14, sbx: (i >> 14) as i64 - 131_071 },
    }
}

fn evento(n: u32) -> Option<Bo> {
    Some(match n {
        6 => Bo::Mas,
        7 => Bo::Menos,
        8 => Bo::Por,
        9 => Bo::Mod,
        10 => Bo::Pot,
        11 => Bo::Div,
        12 => Bo::DivE,
        13 => Bo::Y,
        14 => Bo::O,
        15 => Bo::X,
        16 => Bo::Izq,
        17 => Bo::Der,
        _ => return None,
    })
}

impl Elev<'_> {
    fn cam(&self, pc: usize) -> Campos {
        campos(self.t.ver, self.f.codigo[pc])
    }
    fn op(&self, pc: usize) -> Option<Op> {
        operacion(self.t.ver, *self.f.codigo.get(pc)?)
    }
    fn pon(&mut self, pc: usize, s: S) {
        self.c.ops[pc].push(s);
    }
    fn asigna(&mut self, pc: usize, a: u32, x: E) {
        self.pon(pc, S::Pon(a, x, pc as u32));
    }
    fn destino(&self, pc: usize, d: i64) -> R<u32> {
        let t = pc as i64 + 1 + d;
        if t < 0 || t >= self.f.codigo.len() as i64 { Err("salto fuera de la función".into()) } else { Ok(t as u32) }
    }
    fn k(&self, i: u32) -> R<E> {
        self.f.k.get(i as usize).cloned().ok_or_else(|| "constante inexistente".into())
    }
    fn texto(&self, i: u32) -> R<Texto> {
        match self.f.k.get(i as usize) {
            Some(E::Str(s)) => Ok(s.clone()),
            _ => Err("se esperaba una cadena constante".into()),
        }
    }
    /// Registro o constante (5.1 a 5.3).
    fn rk(&self, x: u32) -> R<E> {
        if x & 256 != 0 { self.k(x & 255) } else { Ok(r(x)) }
    }
    fn extra(&mut self, pc: usize) -> R<u32> {
        if self.op(pc + 1) != Some(EXTRAARG) {
            return Err("falta el argumento de la instrucción".into());
        }
        self.hechas[pc + 1] = true;
        let i = self.f.codigo[pc + 1];
        Ok(if matches!(self.t.ver, Ver::L54 | Ver::L55) { i >> 7 } else { i >> 6 })
    }

    fn abre(&mut self, desde: u32, e: E) -> R<()> {
        if self.abierta.is_some() {
            return Err("dos listas de valores abiertas".into());
        }
        self.abierta = Some(Abierta { desde, e: E::Todos(b(e)) });
        Ok(())
    }

    /// Valores de `n` registros desde `a`; sin `n`, hasta la lista abierta.
    fn valores(&mut self, a: u32, n: Option<u32>) -> R<Vec<E>> {
        match n {
            Some(n) if n > 512 => Err("lista de valores imposible".into()),
            Some(n) => Ok((a..a + n).map(r).collect()),
            None => {
                let x = self.abierta.take().ok_or("falta la lista de valores")?;
                if x.desde < a {
                    return Err("lista de valores incoherente".into());
                }
                Ok((a..x.desde).map(r).chain([x.e]).collect())
            }
        }
    }

    /// Resultado de una llamada o `...`: `c` valores más uno; 0, todos.
    fn resultados(&mut self, pc: usize, a: u32, c: u32, x: E) -> R<()> {
        match c {
            0 => self.abre(a, x)?,
            1 if x == E::Puntos => {}
            1 => self.pon(pc, S::Haz(x)),
            2 => self.asigna(pc, a, x),
            n => self.pon(pc, S::PonV((a..a + n - 1).collect(), x)),
        }
        Ok(())
    }

    /// `if cond then <instrucción siguiente>`; la siguiente es normalmente un salto.
    fn si_sigue(&mut self, pc: usize, cond: E, asigna: Option<(u32, E)>) -> R<()> {
        if self.op(pc + 1) != Some(JMP) {
            return Err("comparación sin salto".into());
        }
        let c = self.cam(pc + 1);
        let d = match self.t.ver {
            Ver::L54 | Ver::L55 => (self.f.codigo[pc + 1] >> 7) as i64 - 0xff_ffff,
            _ => c.sbx,
        };
        let t = self.destino(pc + 1, d)?;
        self.hechas[pc + 1] = true;
        let mut v: Vec<S> = asigna.map(|(a, x)| S::Pon(a, x, pc as u32)).into_iter().collect();
        if c.a > 0 && matches!(self.t.ver, Ver::L52 | Ver::L53) {
            v.push(S::Cierra(c.a - 1));
        }
        v.push(S::Salta(t));
        self.pon(pc, S::Si(cond, v, vec![]));
        Ok(())
    }

    fn busca_paras(&mut self) -> R<()> {
        for pc in 0..self.f.codigo.len() {
            let c = self.cam(pc);
            // En 5.1 el número de lote de una lista larga ocupa una instrucción entera.
            if pc > 0 && self.t.ver == Ver::L51 && self.op(pc - 1) == Some(SETLIST) && self.cam(pc - 1).c == 0 {
                continue;
            }
            if self.op(pc) == Some(JMP) {
                let d = if matches!(self.t.ver, Ver::L54 | Ver::L55) { (self.f.codigo[pc] >> 7) as i64 - 0xff_ffff } else { c.sbx };
                self.metas.extend(self.destino(pc, d));
            }
            match (self.op(pc), self.t.ver) {
                (Some(FORPREP), v) => {
                    let nuevo = matches!(v, Ver::L54 | Ver::L55);
                    let l = self.destino(pc, if nuevo { c.bx as i64 } else { c.sbx })?;
                    if self.op(l as usize) != Some(FORLOOP) || self.cam(l as usize).a != c.a || l as usize <= pc {
                        return Err("bucle for mal formado".into());
                    }
                    let var = c.a + if v == Ver::L55 { 2 } else { 3 };
                    self.para(Para { prep: pc as u32, fin: l, salida: l + 1, num: true, cabeza: (c.a..c.a + 3).map(r).collect(), vars: vec![var] })?;
                }
                (Some(TFORPREP), v) => {
                    let l = self.destino(pc, c.bx as i64)?;
                    let d = self.cam(l as usize);
                    if self.op(l as usize) != Some(TFORCALL) || self.op(l as usize + 1) != Some(TFORLOOP) || d.a != c.a || l as usize <= pc || d.c == 0 {
                        return Err("bucle for mal formado".into());
                    }
                    let var = c.a + if v == Ver::L55 { 3 } else { 4 };
                    self.para(Para { prep: pc as u32, fin: l, salida: l + 2, num: false, cabeza: (c.a..c.a + 4).map(r).collect(), vars: (var..var + d.c).collect() })?;
                }
                (Some(TFORCALL), Ver::L52 | Ver::L53) | (Some(TFORLOOP), Ver::L51) => {
                    let o = if self.t.ver == Ver::L51 { JMP } else { TFORLOOP };
                    if self.op(pc + 1) != Some(o) || c.c == 0 {
                        return Err("bucle for mal formado".into());
                    }
                    let cuerpo = self.destino(pc + 1, self.cam(pc + 1).sbx)?;
                    let prep = cuerpo.checked_sub(1).filter(|p| (*p as usize) < pc && self.op(*p as usize) == Some(JMP)).ok_or("bucle for mal formado")?;
                    if self.destino(prep as usize, self.cam(prep as usize).sbx)? != pc as u32 {
                        return Err("bucle for mal formado".into());
                    }
                    self.para(Para { prep, fin: pc as u32, salida: pc as u32 + 2, num: false, cabeza: (c.a..c.a + 3).map(r).collect(), vars: (c.a + 3..c.a + 3 + c.c).collect() })?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn para(&mut self, p: Para) -> R<()> {
        if p.salida as usize >= self.f.codigo.len() {
            return Err("bucle for sin salida".into());
        }
        self.hechas[p.prep as usize] = true;
        (p.fin..p.salida).for_each(|i| self.hechas[i as usize] = true);
        self.c.paras.push(p);
        Ok(())
    }

    /// Función interior con lo que captura.
    fn cierre(&mut self, pc: usize, a: u32, hijo: u32) -> R<()> {
        let f = self.t.protos.get(hijo as usize).ok_or("función interior inexistente")?;
        let mut caps = vec![];
        if self.t.ver == Ver::L51 {
            // Una pseudoinstrucción por valor capturado.
            for i in 1..=f.sup.len() {
                let c = match self.op(pc + i) {
                    Some(MOVE) => Cap::Var(self.cam(pc + i).b),
                    Some(GETUPVAL) => Cap::Sup(self.cam(pc + i).b),
                    _ => return Err("captura de variables mal formada".into()),
                };
                self.hechas[pc + i] = true;
                caps.push(c);
            }
        } else {
            caps.extend(f.sup.iter().map(|(l, i)| if *l { Cap::Var(*i as u32) } else { Cap::Sup(*i as u32) }));
        }
        self.asigna(pc, a, E::Fn(hijo, caps));
        Ok(())
    }

    fn global(&self, u: u32, k: E) -> E {
        match k {
            E::Str(s) if self.env.get(u as usize) == Some(&true) => E::Glob(s),
            k => E::Ind(b(E::Sup(u)), b(k)),
        }
    }

    /// Operación aritmética; en 5.4 la instrucción siguiente dice cuál era en el código fuente.
    fn aritmetica(&mut self, pc: usize, a: u32, o: Bo, x: E, y: E) -> R<()> {
        let mut e = E::Bin(o, b(x), b(y));
        let c = if pc + 1 < self.f.codigo.len() { self.cam(pc + 1) } else { return Err("función cortada".into()) };
        if matches!(self.t.ver, Ver::L54 | Ver::L55) {
            let y = match self.op(pc + 1) {
                Some(MMBIN) => Some(r(c.b)),
                Some(MMBINI) => Some(E::Int(c.b as i64 - 127)),
                Some(MMBINK) => Some(self.k(c.b)?),
                _ => None,
            };
            if let Some(y) = y {
                let o = evento(c.c).ok_or("operación desconocida")?;
                let (x, y) = if c.k { (y, r(c.a)) } else { (r(c.a), y) };
                e = E::Bin(o, b(x), b(y));
                self.hechas[pc + 1] = true;
            }
        }
        self.asigna(pc, a, e);
        Ok(())
    }

    fn puc(&mut self, pc: usize, op: Op) -> R<()> {
        let ver = self.t.ver;
        let nuevo = matches!(ver, Ver::L54 | Ver::L55);
        let Campos { a, b: bb, c, k, bx, sbx } = self.cam(pc);
        let cierto = |v: bool, x: E| if v { x } else { niega(x) };
        // Tercer operando de las escrituras de 5.4: constante o registro.
        let kc = |s: &Self| if k { s.k(c) } else { Ok(r(c)) };
        match op {
            MOVE => self.asigna(pc, a, r(bb)),
            LOADI => self.asigna(pc, a, E::Int(sbx)),
            LOADF => self.asigna(pc, a, E::num(sbx as f64)),
            LOADK => {
                let x = self.k(bx)?;
                self.asigna(pc, a, x);
            }
            LOADKX => {
                let i = self.extra(pc)?;
                let x = self.k(i)?;
                self.asigna(pc, a, x);
            }
            LOADBOOL => {
                self.asigna(pc, a, E::Bool(bb != 0));
                if c != 0 {
                    let t = self.destino(pc, 1)?;
                    self.pon(pc, S::Salta(t));
                }
            }
            LOADFALSE => self.asigna(pc, a, E::Bool(false)),
            LOADTRUE => self.asigna(pc, a, E::Bool(true)),
            LFALSESKIP => {
                self.asigna(pc, a, E::Bool(false));
                let t = self.destino(pc, 1)?;
                self.pon(pc, S::Salta(t));
            }
            LOADNIL => {
                let fin = if ver == Ver::L51 { bb } else { a + bb };
                (a..=fin.min(a + 256)).for_each(|i| self.asigna(pc, i, E::Nil));
            }
            GETUPVAL => self.asigna(pc, a, E::Sup(bb)),
            SETUPVAL => self.pon(pc, S::PonSup(bb, r(a))),
            GETGLOBAL => {
                let s = self.texto(bx)?;
                self.asigna(pc, a, E::Glob(s));
            }
            SETGLOBAL => {
                let s = self.texto(bx)?;
                self.pon(pc, S::PonGlob(s, r(a)));
            }
            GETTABUP => {
                let i = if nuevo { self.k(c)? } else { self.rk(c)? };
                let x = self.global(bb, i);
                self.asigna(pc, a, x);
            }
            GETTABLE => {
                let i = if nuevo { r(c) } else { self.rk(c)? };
                self.asigna(pc, a, E::Ind(b(r(bb)), b(i)));
            }
            GETI => self.asigna(pc, a, E::Ind(b(r(bb)), b(E::Int(c as i64)))),
            GETFIELD => {
                let i = self.k(c)?;
                self.asigna(pc, a, E::Ind(b(r(bb)), b(i)));
            }
            SETTABUP => {
                let (i, x) = if nuevo { (self.k(bb)?, kc(self)?) } else { (self.rk(bb)?, self.rk(c)?) };
                match self.global(a, i) {
                    E::Glob(s) => self.pon(pc, S::PonGlob(s, x)),
                    E::Ind(t, i) => self.pon(pc, S::PonInd(*t, *i, x, pc as u32)),
                    _ => {}
                }
            }
            SETTABLE | SETI | SETFIELD => {
                let (i, x) = match op {
                    SETI => (E::Int(bb as i64), kc(self)?),
                    SETFIELD => (self.k(bb)?, kc(self)?),
                    _ if nuevo => (r(bb), kc(self)?),
                    _ => (self.rk(bb)?, self.rk(c)?),
                };
                self.pon(pc, S::PonInd(r(a), i, x, pc as u32));
            }
            NEWTABLE => {
                if nuevo {
                    self.extra(pc)?;
                }
                self.asigna(pc, a, E::Tab(vec![]));
            }
            SELF => {
                let i = match ver {
                    Ver::L55 => self.k(c)?,
                    Ver::L54 => if k { self.k(c)? } else { r(c) },
                    _ => self.rk(c)?,
                };
                // Nombre que no cabía como constante: la instrucción anterior lo deja en un registro.
                let previo = pc.checked_sub(1).filter(|p| !self.metas.contains(&(pc as u32)) && !self.hechas[*p]);
                let i = match previo.map(|p| (p, &self.c.ops[p][..])) {
                    Some((p, [S::Pon(v, k @ E::Str(_), _)])) if i == r(*v) => {
                        let k = k.clone();
                        self.c.ops[p].clear();
                        k
                    }
                    _ => i,
                };
                match i {
                    E::Str(s) => self.pon(pc, S::Metodo(a, a + 1, r(bb), s)),
                    i => {
                        if i == r(a + 1) || a == bb {
                            return Err("llamada a método con nombre dinámico".into());
                        }
                        self.asigna(pc, a + 1, r(bb));
                        self.asigna(pc, a, E::Ind(b(r(bb)), b(i)));
                    }
                }
            }
            ADDI => self.aritmetica(pc, a, Bo::Mas, r(bb), E::Int(c as i64 - 127))?,
            SHRI => self.aritmetica(pc, a, Bo::Der, r(bb), E::Int(c as i64 - 127))?,
            SHLI => self.aritmetica(pc, a, Bo::Izq, E::Int(c as i64 - 127), r(bb))?,
            ADDK | SUBK | MULK | MODK | POWK | DIVK | IDIVK | BANDK | BORK | BXORK => {
                let o = [Bo::Mas, Bo::Menos, Bo::Por, Bo::Mod, Bo::Pot, Bo::Div, Bo::DivE, Bo::Y, Bo::O, Bo::X][op as usize - ADDK as usize];
                let y = self.k(c)?;
                self.aritmetica(pc, a, o, r(bb), y)?;
            }
            ADD | SUB | MUL | MOD | POW | DIV | IDIV | BAND | BOR | BXOR | SHL | SHR => {
                let o = [Bo::Mas, Bo::Menos, Bo::Por, Bo::Mod, Bo::Pot, Bo::Div, Bo::DivE, Bo::Y, Bo::O, Bo::X, Bo::Izq, Bo::Der][op as usize - ADD as usize];
                let (x, y) = if nuevo { (r(bb), r(c)) } else { (self.rk(bb)?, self.rk(c)?) };
                self.aritmetica(pc, a, o, x, y)?;
            }
            UNM => self.asigna(pc, a, E::Un(Uo::Menos, b(r(bb)))),
            BNOT => self.asigna(pc, a, E::Un(Uo::NoBit, b(r(bb)))),
            LEN => self.asigna(pc, a, E::Un(Uo::Largo, b(r(bb)))),
            NOT => self.asigna(pc, a, E::No(b(r(bb)))),
            CONCAT => {
                let (i, n) = if nuevo { (a, bb) } else { (bb, (c + 1).checked_sub(bb).ok_or("concatenación imposible")?) };
                if n < 2 {
                    return Err("concatenación imposible".into());
                }
                self.asigna(pc, a, E::Junta((i..i + n).map(r).collect()));
            }
            CLOSE => self.pon(pc, S::Cierra(a)),
            TBC => self.pon(pc, S::PorCerrar(a)),
            JMP => {
                let d = if nuevo { (self.f.codigo[pc] >> 7) as i64 - 0xff_ffff } else { sbx };
                let t = self.destino(pc, d)?;
                if a > 0 && matches!(ver, Ver::L52 | Ver::L53) {
                    self.pon(pc, S::Cierra(a - 1));
                }
                self.pon(pc, S::Salta(t));
            }
            EQ | LT | LE => {
                let o = [Bo::Ig, Bo::Me, Bo::MeI][op as usize - EQ as usize];
                let (x, y, v) = if nuevo { (r(a), r(bb), k) } else { (self.rk(bb)?, self.rk(c)?, a != 0) };
                self.si_sigue(pc, cierto(v, E::Bin(o, b(x), b(y))), None)?;
            }
            EQK | EQI | LTI | LEI | GTI | GEI => {
                // C distinto de 0: el inmediato era un número con decimales.
                let i = bb as i64 - 127;
                let y = if op == EQK { self.k(bb)? } else if c != 0 { E::num(i as f64) } else { E::Int(i) };
                let o = match op {
                    LTI => Bo::Me,
                    LEI => Bo::MeI,
                    GTI => Bo::Ma,
                    GEI => Bo::MaI,
                    _ => Bo::Ig,
                };
                self.si_sigue(pc, cierto(k, E::Bin(o, b(r(a)), b(y))), None)?;
            }
            TEST => self.si_sigue(pc, cierto(if nuevo { k } else { c != 0 }, r(a)), None)?,
            TESTSET => self.si_sigue(pc, cierto(if nuevo { k } else { c != 0 }, r(bb)), Some((a, r(bb))))?,
            CALL => {
                let v = self.valores(a + 1, bb.checked_sub(1))?;
                self.resultados(pc, a, c, E::Llama(b(r(a)), v))?;
            }
            TAILCALL => {
                let v = self.valores(a + 1, bb.checked_sub(1))?;
                self.abre(a, E::Llama(b(r(a)), v))?;
                if self.op(pc + 1) != Some(RETURN) {
                    return Err("llamada final sin retorno".into());
                }
            }
            RETURN => {
                let v = self.valores(a, bb.checked_sub(1))?;
                self.pon(pc, S::Retorna(v));
            }
            RETURN0 => self.pon(pc, S::Retorna(vec![])),
            RETURN1 => self.pon(pc, S::Retorna(vec![r(a)])),
            SETLIST => {
                let (n, i) = match ver {
                    Ver::L51 => {
                        let g = if c == 0 {
                            self.hechas.get_mut(pc + 1).map(|h| *h = true).ok_or("función cortada")?;
                            self.f.codigo[pc + 1]
                        } else {
                            c
                        };
                        (bb, (g as i64 - 1) * 50)
                    }
                    Ver::L52 | Ver::L53 => (bb, (if c == 0 { self.extra(pc)? } else { c } as i64 - 1) * 50),
                    Ver::L54 => (bb, c as i64 + if k { self.extra(pc)? as i64 * 256 } else { 0 }),
                    _ => {
                        let i = self.f.codigo[pc];
                        (i >> 16 & 63, (i >> 22) as i64 + if k { self.extra(pc)? as i64 * 1024 } else { 0 })
                    }
                };
                let v = self.valores(a + 1, if n == 0 { None } else { Some(n) })?;
                self.pon(pc, S::Lista(a, i + 1, v));
            }
            CLOSURE => {
                let h = *self.f.hijos.get(bx as usize).ok_or("función interior inexistente")?;
                self.cierre(pc, a, h)?;
            }
            VARARG => self.resultados(pc, a, if nuevo { c } else { bb }, E::Puntos)?,
            GETVARG => self.asigna(pc, a, E::Ind(b(r(bb)), b(r(c)))),
            ERRNNIL => {
                let s = self.texto(bx.checked_sub(1).ok_or("global sin nombre")?)?;
                self.pon(pc, S::NoDefinida(s, r(a)));
            }
            VARARGPREP => {}
            _ => return Err(format!("instrucción {} fuera de lugar", op.nombre())),
        }
        Ok(())
    }

    /// Una comparación usada como valor salta a uno de dos `r = false; r = true` seguidos: se lleva la asignación al salto.
    fn booleanos(&mut self) {
        let mut a: std::collections::HashMap<u32, (S, u32)> = Default::default();
        for i in 0..self.c.ops.len().saturating_sub(1) {
            let [x @ S::Pon(r, E::Bool(false), _), resto @ ..] = &self.c.ops[i][..] else { continue };
            // LuaJIT pone el salto aparte.
            let (j, fin) = match (resto, &self.c.ops[i + 1][..]) {
                ([S::Salta(t)], _) => (i + 1, *t),
                ([], [S::Salta(t)]) => (i + 2, *t),
                _ => continue,
            };
            if fin as usize == j + 1
                && let Some([y @ S::Pon(q, E::Bool(true), _)]) = self.c.ops.get(j).map(|v| &v[..])
                && q == r
            {
                a.insert(i as u32, (x.clone(), fin));
                a.insert(j as u32, (y.clone(), fin));
            }
        }
        if a.is_empty() {
            return;
        }
        for s in self.c.ops.iter_mut().flatten() {
            if let S::Si(_, v, _) = s
                && let Some(S::Salta(t)) = v.last()
                && let Some((x, fin)) = a.get(t)
            {
                v.pop();
                v.extend([x.clone(), S::Salta(*fin)]);
            }
        }
    }

    // ---------- LuaJIT ----------

    fn jit(&mut self, pc: usize, op: Op) -> R<()> {
        let Campos { a, b: bb, c, bx: d, sbx, .. } = self.cam(pc);
        let fr2 = matches!(self.t.ver, Ver::Jit(_, true)) as u32;
        let pri = |n: u32| match n {
            0 => Ok(E::Nil),
            1 => Ok(E::Bool(false)),
            2 => Ok(E::Bool(true)),
            _ => Err("valor primitivo desconocido".to_string()),
        };
        let kn = |s: &Self, i: u32| s.f.kn.get(i as usize).cloned().ok_or_else(|| "constante inexistente".to_string());
        let no = niega;
        let bin = |o: Bo, x: E, y: E| E::Bin(o, b(x), b(y));
        match op {
            // Las formas «mayor» son la negación de las «menor», también con NaN.
            ISLT => self.si_sigue(pc, bin(Bo::Me, r(a), r(d)), None)?,
            ISGE => self.si_sigue(pc, no(bin(Bo::Me, r(a), r(d))), None)?,
            ISLE => self.si_sigue(pc, bin(Bo::MeI, r(a), r(d)), None)?,
            ISGT => self.si_sigue(pc, no(bin(Bo::MeI, r(a), r(d))), None)?,
            ISEQV => self.si_sigue(pc, bin(Bo::Ig, r(a), r(d)), None)?,
            ISNEV => self.si_sigue(pc, bin(Bo::Dis, r(a), r(d)), None)?,
            ISEQS | ISNES => {
                let k = E::Str(self.texto(d)?);
                self.si_sigue(pc, bin(if op == ISEQS { Bo::Ig } else { Bo::Dis }, r(a), k), None)?;
            }
            ISEQN | ISNEN => {
                let k = kn(self, d)?;
                self.si_sigue(pc, bin(if op == ISEQN { Bo::Ig } else { Bo::Dis }, r(a), k), None)?;
            }
            ISEQP | ISNEP => self.si_sigue(pc, bin(if op == ISEQP { Bo::Ig } else { Bo::Dis }, r(a), pri(d)?), None)?,
            ISTC => self.si_sigue(pc, r(d), Some((a, r(d))))?,
            ISFC => self.si_sigue(pc, no(r(d)), Some((a, r(d))))?,
            IST => self.si_sigue(pc, r(d), None)?,
            ISF => self.si_sigue(pc, no(r(d)), None)?,
            MOV => {
                // Llamada a un método: `MOV f+1 obj; TGETS f obj "nombre"`.
                if let (Some(TGETS), Some(f)) = (self.op(pc + 1), a.checked_sub(1 + fr2)) {
                    let g = self.cam(pc + 1);
                    if g.a == f && g.b == d {
                        let s = self.texto(g.c)?;
                        self.hechas[pc + 1] = true;
                        // Las dos asignaciones ocurren juntas: se anota donde está la primera.
                        self.pon(pc, S::Metodo(f, a, r(d), s));
                        return Ok(());
                    }
                }
                self.asigna(pc, a, r(d));
            }
            NOT => self.asigna(pc, a, no(r(d))),
            UNM => self.asigna(pc, a, E::Un(Uo::Menos, b(r(d)))),
            LEN => self.asigna(pc, a, E::Un(Uo::Largo, b(r(d)))),
            ADDVN | SUBVN | MULVN | DIVVN | MODVN | ADDNV | SUBNV | MULNV | DIVNV | MODNV | ADDVV | SUBVV | MULVV | DIVVV | MODVV => {
                let i = op as usize - ADDVN as usize;
                let o = [Bo::Mas, Bo::Menos, Bo::Por, Bo::Div, Bo::Mod][i % 5];
                let (x, y) = match i / 5 {
                    0 => (r(bb), kn(self, c)?),
                    1 => (kn(self, c)?, r(bb)),
                    _ => (r(bb), r(c)),
                };
                self.asigna(pc, a, bin(o, x, y));
            }
            POW => self.asigna(pc, a, bin(Bo::Pot, r(bb), r(c))),
            BNOT => self.asigna(pc, a, E::Un(Uo::NoBit, b(r(d)))),
            BAND | BOR | BXOR | SHL | SHR | BSAR => {
                let o = match op {
                    BAND => Bo::Y,
                    BOR => Bo::O,
                    BXOR => Bo::X,
                    SHL => Bo::Izq,
                    SHR => Bo::Der,
                    _ => Bo::DerS,
                };
                self.asigna(pc, a, bin(o, r(bb), r(c)));
            }
            CAT => {
                if c <= bb {
                    return Err("concatenación imposible".into());
                }
                self.asigna(pc, a, E::Junta((bb..=c).map(r).collect()));
            }
            KSTR => {
                let s = self.texto(d)?;
                self.asigna(pc, a, E::Str(s));
            }
            KCDATA => match self.k(d)? {
                x @ E::Cdata(_) => self.asigna(pc, a, x),
                _ => return Err("constante de otro tipo".into()),
            },
            KSHORT => self.asigna(pc, a, E::num(d as u16 as i16 as f64)),
            KNUM => {
                let x = kn(self, d)?;
                self.asigna(pc, a, x);
            }
            KPRI => self.asigna(pc, a, pri(d)?),
            KNIL => (a..=d.min(a + 256)).for_each(|i| self.asigna(pc, i, E::Nil)),
            UGET => self.asigna(pc, a, E::Sup(d)),
            USETV => self.pon(pc, S::PonSup(a, r(d))),
            USETS => {
                let s = self.texto(d)?;
                self.pon(pc, S::PonSup(a, E::Str(s)));
            }
            USETN => {
                let x = kn(self, d)?;
                self.pon(pc, S::PonSup(a, x));
            }
            USETP => self.pon(pc, S::PonSup(a, pri(d)?)),
            UCLO => {
                let t = self.destino(pc, sbx)?;
                self.pon(pc, S::Cierra(a));
                if self.abierta.is_some()
                    && t as usize > pc
                    && let Some(o @ (RETM | CALLMT)) = self.op(t as usize)
                {
                    // El retorno está al final de la función, solo para este salto.
                    self.jit(t as usize, o)?;
                    let v = std::mem::take(&mut self.c.ops[t as usize]);
                    self.c.ops[pc].extend(v);
                    self.hechas[t as usize] = true;
                    return Ok(());
                }
                self.pon(pc, S::Salta(t));
            }
            FNEW => {
                let h = *self.f.hijos.get(d as usize).filter(|h| **h != u32::MAX).ok_or("función interior inexistente")?;
                self.cierre(pc, a, h)?;
            }
            TNEW => self.asigna(pc, a, E::Tab(vec![])),
            TDUP => match self.k(d)? {
                x @ E::Tab(_) => self.asigna(pc, a, x),
                _ => return Err("constante de otro tipo".into()),
            },
            GGET => {
                let s = self.texto(d)?;
                self.asigna(pc, a, E::Glob(s));
            }
            GSET => {
                let s = self.texto(d)?;
                self.pon(pc, S::PonGlob(s, r(a)));
            }
            TGETV | TGETR | TGETS | TGETB | TSETV | TSETR | TSETS | TSETB => {
                let i = match op {
                    TGETS | TSETS => E::Str(self.texto(c)?),
                    TGETB | TSETB => E::num(c as f64),
                    _ => r(c),
                };
                if matches!(op, TGETV | TGETR | TGETS | TGETB) { self.asigna(pc, a, E::Ind(b(r(bb)), b(i))) } else { self.pon(pc, S::PonInd(r(bb), i, r(a), pc as u32)) }
            }
            TSETM => {
                let E::Num(n) = kn(self, d)? else { return Err("índice de lista no numérico".into()) };
                let v = self.valores(a, None)?;
                self.pon(pc, S::Lista(a.checked_sub(1).ok_or("lista sin tabla")?, (n & 0xffff_ffff) as i64, v));
            }
            CALL | CALLM | CALLT | CALLMT => {
                let n = match op {
                    CALL => Some(c.checked_sub(1).ok_or("llamada imposible")?),
                    CALLT => Some(d.checked_sub(1).ok_or("llamada imposible")?),
                    _ => None,
                };
                // Con lista abierta, C o D cuentan los argumentos fijos que la preceden.
                let v = self.valores(a + 1 + fr2, n)?;
                let x = E::Llama(b(r(a)), v);
                if matches!(op, CALLT | CALLMT) {
                    self.pon(pc, S::Retorna(vec![E::Todos(b(x))]));
                } else {
                    self.resultados(pc, a, bb, x)?;
                }
            }
            VARG => self.resultados(pc, a, bb, E::Puntos)?,
            RETM => {
                let v = self.valores(a, None)?;
                self.pon(pc, S::Retorna(v));
            }
            RET => {
                let v = self.valores(a, Some(d.checked_sub(1).ok_or("retorno imposible")?))?;
                self.pon(pc, S::Retorna(v));
            }
            RET0 => self.pon(pc, S::Retorna(vec![])),
            RET1 => self.pon(pc, S::Retorna(vec![r(a)])),
            FORI | JFORI => {
                let salida = self.destino(pc, sbx)?;
                let l = salida.checked_sub(1).filter(|l| *l as usize > pc && matches!(self.op(*l as usize), Some(FORL | IFORL | JFORL)) && self.cam(*l as usize).a == a).ok_or("bucle for mal formado")?;
                self.para(Para { prep: pc as u32, fin: l, salida, num: true, cabeza: (a..a + 3).map(r).collect(), vars: vec![a + 3] })?;
            }
            ISNEXT => self.jit_generico(pc, sbx)?,
            JMP => {
                let t = self.destino(pc, sbx)?;
                if matches!(self.op(t as usize), Some(ITERC | ITERN)) && t as usize > pc && self.op(t as usize + 1).is_some() && self.destino(t as usize + 1, self.cam(t as usize + 1).sbx)? == pc as u32 + 1 {
                    return self.jit_generico(pc, sbx);
                }
                self.pon(pc, S::Salta(t));
            }
            LOOP | ILOOP => {}
            _ => return Err(format!("instrucción {} fuera de lugar", op.nombre())),
        }
        Ok(())
    }

    fn jit_generico(&mut self, pc: usize, d: i64) -> R<()> {
        let l = self.destino(pc, d)?;
        let c = self.cam(l as usize);
        let bien = l as usize > pc && matches!(self.op(l as usize), Some(ITERC | ITERN)) && matches!(self.op(l as usize + 1), Some(ITERL | IITERL)) && c.a >= 3 && c.b >= 2;
        if !bien {
            return Err("bucle for mal formado".into());
        }
        self.para(Para { prep: pc as u32, fin: l, salida: l + 2, num: false, cabeza: (c.a - 3..c.a).map(r).collect(), vars: (c.a..c.a + c.b - 1).collect() })
    }
}

/// Listado de instrucciones para lo que no se puede reconstruir.
pub fn desensambla(t: &Trozo, f: &Proto) -> Vec<String> {
    let mut v = vec![];
    for (pc, i) in f.codigo.iter().enumerate() {
        let c = campos(t.ver, *i);
        let n = operacion(t.ver, *i).map_or("?", Op::nombre);
        v.push(format!("{:5} {n:<10} {} {} {}{} ({i:08x})", pc + 1, c.a, c.b, c.c, if c.k { " k" } else { "" }));
    }
    for (i, k) in f.k.iter().chain(&f.kn).enumerate() {
        if let E::Str(s) = k {
            v.push(format!("constante {i}: {:?}", String::from_utf8_lossy(s)));
        } else if k.cte() {
            v.push(format!("constante {i}: {}", crate::imprimir::constante(k, t.ver)));
        }
    }
    v
}

