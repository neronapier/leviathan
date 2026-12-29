//! Semántica de x86-64. Lo que no se conoce con exactitud se rechaza: nunca se aproxima.
use crate::ir::*;
use iced_x86::{Code, CodeSize, ConditionCode, EncodingKind, Instruction, Mnemonic as M, OpKind, Register};

mod avx;
mod ia32;
mod x87;

/// Instrucción sin semántica definida todavía.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NoSoportada(pub Mnemonico);
pub type Mnemonico = M;
type R<T> = Result<T, NoSoportada>;

struct T<'a> {
    g: &'a mut Grafo,
    i: &'a Instruction,
    ef: Vec<Efecto>,
    regs: Vec<(Reg, Id)>,
    /// Mnemónico sin la V inicial en las VEX.
    m: M,
    vex: Option<Vex>,
    /// Usa registros u operaciones que solo entrega `traducir_ampliado`.
    ampliada: bool,
    /// FPREM que el programa repite mientras no termina.
    repite: bool,
}

/// Las VEX repiten la operación SSE en cada carril de 128 bits.
struct Vex {
    carril: u8,
    carriles: u8,
    /// El primer origen no es el destino: los operandos se desplazan un lugar.
    tres: bool,
    salida: Vec<(Id, Id)>,
}

fn general(r: Register) -> Option<(Reg, u8, bool)> {
    if !r.is_gpr() {
        return None;
    }
    let alto = matches!(r, Register::AH | Register::BH | Register::CH | Register::DH);
    Some((Reg(r.full_register().number() as u8), r.size() as u8 * 8, alto))
}

impl T<'_> {
    fn no<X>(&self) -> R<X> {
        Err(NoSoportada(self.i.mnemonic()))
    }
    fn actual(&mut self, r: Reg) -> Id {
        self.regs.iter().find(|x| x.0 == r).map(|x| x.1).unwrap_or_else(|| self.g.reg(r))
    }
    fn pon(&mut self, r: Reg, v: Id) {
        debug_assert_eq!(self.g.w(v), r.ancho());
        match self.regs.iter_mut().find(|x| x.0 == r) {
            Some(x) => x.1 = v,
            None => self.regs.push((r, v)),
        }
    }
    fn lee_reg(&mut self, r: Register) -> R<Id> {
        let Some((x, w, alto)) = general(r) else { return self.no() };
        let v = self.g.reg(x);
        let v = if alto {
            let k = self.g.k(8, 64);
            self.g.bin(B::Shr, v, k)
        } else {
            v
        };
        Ok(self.g.un(U::Trunc, v, w))
    }
    fn pon_reg(&mut self, r: Register, v: Id) -> R<()> {
        let Some((x, w, alto)) = general(r) else { return self.no() };
        let e = self.g.un(U::Zext, v, 64);
        let n = if w >= 32 {
            e
        } else {
            let d = if alto { 8 } else { 0 };
            let ant = self.actual(x);
            let m = self.g.k(!(masc(w) << d), 64);
            let ant = self.g.bin(B::And, ant, m);
            let kd = self.g.k(d, 64);
            let e = self.g.bin(B::Shl, e, kd);
            self.g.bin(B::Or, ant, e)
        };
        self.pon(x, n);
        Ok(())
    }
    /// Dirección efectiva, sin el segmento.
    fn efectiva(&mut self) -> R<Id> {
        let i = self.i;
        if self.es32() {
            return self.efectiva32();
        }
        let (b, x) = (i.memory_base(), i.memory_index());
        if i.is_ip_rel_memory_operand() {
            return Ok(self.g.k(i.ip_rel_memory_address(), 64));
        }
        let mut s = self.g.k(i.memory_displacement64(), 64);
        let corta = [b, x].iter().any(|r| r.is_gpr32());
        for (r, esc) in [(b, 1), (x, i.memory_index_scale())] {
            if r == Register::None {
                continue;
            }
            if !r.is_gpr64() && !r.is_gpr32() {
                return self.no();
            }
            let v = self.lee_reg(r)?;
            let v = self.g.un(U::Zext, v, 64);
            let k = self.g.k(esc.trailing_zeros() as u64, 64);
            let v = self.g.bin(B::Shl, v, k);
            s = self.g.bin(B::Add, v, s);
        }
        if corta {
            let t = self.g.un(U::Trunc, s, 32);
            s = self.g.un(U::Zext, t, 64);
        }
        Ok(s)
    }
    fn dir(&mut self) -> R<Id> {
        let s = self.efectiva()?;
        if self.es32() && matches!(self.i.memory_segment(), Register::FS | Register::GS) {
            // La suma con la base también es de 32 bits.
            let b = self.lee_ptr(if self.i.memory_segment() == Register::FS { Reg::FS } else { Reg::GS });
            let s = self.g.un(U::Trunc, s, 32);
            let s = self.g.bin(B::Add, b, s);
            return Ok(self.g.un(U::Zext, s, 64));
        }
        Ok(match self.i.memory_segment() {
            Register::FS => {
                let b = self.g.reg(Reg::FS);
                self.g.bin(B::Add, b, s)
            }
            Register::GS => {
                let b = self.g.reg(Reg::GS);
                self.g.bin(B::Add, b, s)
            }
            _ => s,
        })
    }
    fn mem(&mut self, dir: Id, w: u8) -> Id {
        let (t, v) = self.g.tmp(w);
        self.ef.push(Efecto::Leer { t, w, dir });
        v
    }
    fn guarda(&mut self, dir: Id, val: Id) {
        self.ef.push(Efecto::Escribir { w: self.g.w(val), dir, val });
    }
    fn mas(&mut self, a: Id, k: u64) -> Id {
        let k = self.g.k(k, 64);
        self.g.bin(B::Add, a, k)
    }
    fn es_mem(&self, n: u32) -> bool {
        self.i.op_kind(n) == OpKind::Memory
    }
    /// Ancho del operando en bits.
    fn ancho(&self, n: u32) -> R<u8> {
        let b = match self.i.op_kind(n) {
            OpKind::Register => self.i.op_register(n).size(),
            OpKind::Memory => self.i.memory_size().size(),
            _ => return self.ancho(0),
        };
        if [1, 2, 4, 8].contains(&b) { Ok(b as u8 * 8) } else { self.no() }
    }
    fn lee(&mut self, n: u32) -> R<Id> {
        let w = self.ancho(n)?;
        match self.i.op_kind(n) {
            OpKind::Register => self.lee_reg(self.i.op_register(n)),
            OpKind::Memory => {
                let d = self.dir()?;
                Ok(self.mem(d, w))
            }
            _ => match self.i.try_immediate(n) {
                Ok(v) => Ok(self.g.k(v, w)),
                Err(_) => self.no(),
            },
        }
    }
    fn pon_op(&mut self, n: u32, v: Id) -> R<()> {
        match self.i.op_kind(n) {
            OpKind::Register => self.pon_reg(self.i.op_register(n), v),
            OpKind::Memory => {
                let d = self.dir()?;
                self.guarda(d, v);
                Ok(())
            }
            _ => self.no(),
        }
    }
    fn neg1(&mut self, v: Id) -> Id {
        let c = self.g.k(0, self.g.w(v));
        self.g.bin(B::Slt, v, c)
    }
    fn cero(&mut self, v: Id) -> Id {
        let c = self.g.k(0, self.g.w(v));
        self.g.bin(B::Eq, v, c)
    }
    fn zsp(&mut self, r: Id) {
        let z = self.cero(r);
        let s = self.neg1(r);
        let b = self.g.un(U::Trunc, r, 8);
        let n = self.g.un(U::Popcnt, b, 8);
        let i = self.g.un(U::Trunc, n, 1);
        let p = self.g.no(i);
        self.pon(Reg::ZF, z);
        self.pon(Reg::SF, s);
        self.pon(Reg::PF, p);
    }
    fn logicas(&mut self, r: Id) {
        let f = self.g.k(0, 1);
        self.pon(Reg::CF, f);
        self.pon(Reg::OF, f);
        self.zsp(r);
    }
    fn indefinir(&mut self, rs: &[Reg]) {
        for r in rs {
            let v = self.g.indef(1);
            self.pon(*r, v);
        }
    }
    fn suma(&mut self, a: Id, b: Id, c: Option<Id>, cf: bool) -> Id {
        let w = self.g.w(a);
        let mut r = self.g.bin(B::Add, a, b);
        if let Some(c) = c {
            let c = self.g.un(U::Zext, c, w);
            r = self.g.bin(B::Add, r, c);
        }
        if cf {
            let mut f = self.g.bin(B::Ult, r, a);
            if let Some(c) = c {
                let ig = self.g.bin(B::Eq, r, a);
                let x = self.g.bin(B::And, c, ig);
                f = self.g.bin(B::Or, f, x);
            }
            self.pon(Reg::CF, f);
        }
        let (x, y) = (self.g.bin(B::Xor, a, r), self.g.bin(B::Xor, b, r));
        let o = self.g.bin(B::And, x, y);
        let o = self.neg1(o);
        self.pon(Reg::OF, o);
        self.zsp(r);
        r
    }
    fn resta(&mut self, a: Id, b: Id, c: Option<Id>, cf: bool) -> Id {
        let w = self.g.w(a);
        let mut r = self.g.bin(B::Sub, a, b);
        if let Some(c) = c {
            let c = self.g.un(U::Zext, c, w);
            r = self.g.bin(B::Sub, r, c);
        }
        if cf {
            let mut f = self.g.bin(B::Ult, a, b);
            if let Some(c) = c {
                let ig = self.g.bin(B::Eq, a, b);
                let x = self.g.bin(B::And, c, ig);
                f = self.g.bin(B::Or, f, x);
            }
            self.pon(Reg::CF, f);
        }
        let (x, y) = (self.g.bin(B::Xor, a, b), self.g.bin(B::Xor, a, r));
        let o = self.g.bin(B::And, x, y);
        let o = self.neg1(o);
        self.pon(Reg::OF, o);
        self.zsp(r);
        r
    }
    fn condicion(&mut self, c: ConditionCode) -> R<Id> {
        use ConditionCode as C;
        let (cf, zf, sf, of, pf) = (self.g.reg(Reg::CF), self.g.reg(Reg::ZF), self.g.reg(Reg::SF), self.g.reg(Reg::OF), self.g.reg(Reg::PF));
        let (base, niega) = match c {
            C::o => (of, false),
            C::no => (of, true),
            C::b => (cf, false),
            C::ae => (cf, true),
            C::e => (zf, false),
            C::ne => (zf, true),
            C::be => (self.g.bin(B::Or, cf, zf), false),
            C::a => (self.g.bin(B::Or, cf, zf), true),
            C::s => (sf, false),
            C::ns => (sf, true),
            C::p => (pf, false),
            C::np => (pf, true),
            C::l => (self.g.bin(B::Xor, sf, of), false),
            C::ge => (self.g.bin(B::Xor, sf, of), true),
            C::le | C::g => {
                let l = self.g.bin(B::Xor, sf, of);
                (self.g.bin(B::Or, zf, l), c == C::g)
            }
            C::None => return self.no(),
        };
        Ok(if niega { self.g.no(base) } else { base })
    }
    /// Bit `n` de `a` (0 si queda fuera).
    fn bit(&mut self, a: Id, n: Id) -> Id {
        let s = self.g.bin(B::Shr, a, n);
        self.g.un(U::Trunc, s, 1)
    }
    fn resta_k(&mut self, k: u64, n: Id) -> Id {
        let w = self.g.w(n);
        let k = self.g.k(k, w);
        self.g.bin(B::Sub, k, n)
    }
    /// Banderas tras un desplazamiento: no cambian si la cuenta es 0.
    fn si_cuenta(&mut self, n: Id, nuevas: &[(Reg, Id)]) {
        let z = self.cero(n);
        for &(r, v) in nuevas {
            let ant = self.g.reg(r);
            let v = self.g.si(z, ant, v);
            self.pon(r, v);
        }
    }
    fn desplaza(&mut self, m: M) -> R<()> {
        let a = self.lee(0)?;
        let w = self.g.w(a);
        let cuenta = if self.i.op_count() < 2 {
            self.g.k(1, 8)
        } else {
            match self.i.op_kind(1) {
                OpKind::Register => self.lee_reg(self.i.op_register(1))?,
                _ => self.g.k(self.i.immediate8() as u64, 8),
            }
        };
        let km = self.g.k(if w == 64 { 63 } else { 31 }, 8);
        let n8 = self.g.bin(B::And, cuenta, km);
        let n = self.g.un(U::Zext, n8, w);
        let uno = self.g.k(1, w);
        let es1 = self.g.bin(B::Eq, n, uno);
        let ind = self.g.indef(1);
        let (r, cf, of1);
        match m {
            M::Shl | M::Sal => {
                r = self.g.bin(B::Shl, a, n);
                let d = self.resta_k(w as u64, n);
                cf = self.bit(a, d);
                let s = self.neg1(r);
                of1 = self.g.bin(B::Xor, s, cf);
            }
            M::Shr | M::Sar => {
                r = self.g.bin(if m == M::Shr { B::Shr } else { B::Sar }, a, n);
                let d = self.g.bin(B::Sub, n, uno);
                let p = self.g.bin(if m == M::Shr { B::Shr } else { B::Sar }, a, d);
                cf = self.g.un(U::Trunc, p, 1);
                of1 = if m == M::Shr { self.neg1(a) } else { self.g.k(0, 1) };
            }
            _ => {
                let mw = self.g.k(w as u64 - 1, w);
                let k = self.g.bin(B::And, n, mw);
                let c = self.resta_k(w as u64, k);
                let (x, y) = if m == M::Rol { (k, c) } else { (c, k) };
                let (x, y) = (self.g.bin(B::Shl, a, x), self.g.bin(B::Shr, a, y));
                r = self.g.bin(B::Or, x, y);
                let alto = self.neg1(r);
                if m == M::Rol {
                    cf = self.g.un(U::Trunc, r, 1);
                    of1 = self.g.bin(B::Xor, alto, cf);
                } else {
                    cf = alto;
                    let k2 = self.g.k(w as u64 - 2, w);
                    let b2 = self.bit(r, k2);
                    of1 = self.g.bin(B::Xor, alto, b2);
                }
            }
        }
        let of = self.g.si(es1, of1, ind);
        let rota = matches!(m, M::Rol | M::Ror);
        // Con cuentas mayores que el ancho (8 y 16 bits), CF queda indefinido.
        let cf = if w < 32 && !rota {
            let k = self.g.k(w as u64, w);
            let pasa = self.g.bin(B::Ult, k, n);
            let ind = self.g.indef(1);
            self.g.si(pasa, ind, cf)
        } else {
            cf
        };
        let mut b = vec![(Reg::CF, cf), (Reg::OF, of)];
        if !rota {
            self.zsp(r);
            for f in [Reg::ZF, Reg::SF, Reg::PF] {
                b.push((f, self.actual(f)));
            }
        }
        self.si_cuenta(n, &b);
        self.pon_op(0, r)
    }
    fn desplaza_doble(&mut self, izq: bool) -> R<()> {
        let (a, b) = (self.lee(0)?, self.lee(1)?);
        let w = self.g.w(a);
        if w == 16 {
            return self.no();
        }
        let c = if self.i.op_kind(2) == OpKind::Register { self.lee_reg(Register::CL)? } else { self.g.k(self.i.immediate8() as u64, 8) };
        let km = self.g.k(w as u64 - 1, 8);
        let n = self.g.bin(B::And, c, km);
        let n = self.g.un(U::Zext, n, w);
        let d = self.resta_k(w as u64, n);
        let uno = self.g.k(1, w);
        let (r, cf) = if izq {
            let (x, y) = (self.g.bin(B::Shl, a, n), self.g.bin(B::Shr, b, d));
            (self.g.bin(B::Or, x, y), self.bit(a, d))
        } else {
            let (x, y) = (self.g.bin(B::Shr, a, n), self.g.bin(B::Shl, b, d));
            let ant = self.g.bin(B::Sub, n, uno);
            (self.g.bin(B::Or, x, y), self.bit(a, ant))
        };
        self.zsp(r);
        let es1 = self.g.bin(B::Eq, n, uno);
        let cambio = self.g.bin(B::Xor, a, r);
        let cambio = self.neg1(cambio);
        let ind = self.g.indef(1);
        let of = self.g.si(es1, cambio, ind);
        let mut fs = vec![(Reg::CF, cf), (Reg::OF, of)];
        for f in [Reg::ZF, Reg::SF, Reg::PF] {
            fs.push((f, self.actual(f)));
        }
        self.si_cuenta(n, &fs);
        self.pon_op(0, r)
    }
    fn apila(&mut self, v: Id) {
        let sp = self.g.reg(Reg::RSP);
        let n = self.mas(sp, (-8i64) as u64);
        self.guarda(n, v);
        self.pon(Reg::RSP, n);
    }
    fn objetivo(&mut self) -> R<Id> {
        match self.i.op_kind(0) {
            OpKind::NearBranch64 => Ok(self.g.k(self.i.near_branch64(), 64)),
            OpKind::Register | OpKind::Memory => self.lee(0),
            _ => self.no(),
        }
    }

    // ---- SSE ----
    /// Operando real del origen `n` de la forma SSE.
    fn f(&self, n: u32) -> u32 {
        n + self.vex.as_ref().is_some_and(|v| v.tres) as u32
    }
    fn carril(&self) -> u8 {
        self.vex.as_ref().map_or(0, |v| v.carril)
    }
    /// 128 bits del carril dado.
    fn xmm(&mut self, r: Register, carril: u8) -> R<(Id, Id)> {
        if !(r.is_xmm() && carril == 0 || r.is_ymm()) || r.number() > 15 {
            return self.no();
        }
        let n = r.number() as u8;
        let x = |h| if carril == 0 { Reg::xmm(n, h) } else { Reg::ymm(n, h) };
        Ok((self.g.reg(x(false)), self.g.reg(x(true))))
    }
    /// Escribe el destino; sin `hi`, la mitad alta es la del primer origen.
    fn pon_xmm(&mut self, lo: Id, hi: Option<Id>) -> R<()> {
        let r = self.i.op_register(0);
        if !(r.is_xmm() || r.is_ymm() && self.vex.is_some()) || r.number() > 15 {
            return self.no();
        }
        if self.vex.is_some() {
            let hi = match hi { Some(h) => h, None => self.lee_x(0)?.1 };
            self.vex.as_mut().unwrap().salida.push((lo, hi));
            return Ok(());
        }
        self.pon(Reg::xmm(r.number() as u8, false), lo);
        if let Some(h) = hi {
            self.pon(Reg::xmm(r.number() as u8, true), h);
        }
        Ok(())
    }
    /// Dirección del carril actual de un operando de memoria completo.
    fn dir_x(&mut self) -> R<Id> {
        let n = self.vex.as_ref().map_or(1, |v| v.carriles as usize);
        if self.i.memory_size().size() != 16 * n {
            return self.no();
        }
        let d = self.dir()?;
        Ok(self.mas(d, 16 * self.carril() as u64))
    }
    fn mem_x(&mut self, d: Id) -> (Id, Id) {
        let a = self.mem(d, 64);
        let d = self.mas(d, 8);
        (a, self.mem(d, 64))
    }
    /// Origen de 128 bits.
    fn lee_x(&mut self, n: u32) -> R<(Id, Id)> {
        let n = self.f(n);
        if self.es_mem(n) {
            let d = self.dir_x()?;
            Ok(self.mem_x(d))
        } else {
            self.xmm(self.i.op_register(n), self.carril())
        }
    }
    /// Elemento bajo de `w` bits de un XMM o de memoria.
    fn lee_bajo(&mut self, n: u32, w: u8) -> R<Id> {
        let n = self.f(n);
        if self.es_mem(n) {
            let d = self.dir()?;
            return Ok(self.mem(d, w));
        }
        let r = self.i.op_register(n);
        if r.is_gpr() {
            let v = self.lee_reg(r)?;
            return if self.g.w(v) == w { Ok(v) } else { self.no() };
        }
        let (lo, _) = self.xmm(r, 0)?;
        Ok(self.g.un(U::Trunc, lo, w))
    }
    /// Sustituye los `w` bits bajos de `lo`.
    fn mezcla(&mut self, lo: Id, v: Id) -> Id {
        let w = self.g.w(v);
        let m = self.g.k(!masc(w), 64);
        let a = self.g.bin(B::And, lo, m);
        let v = self.g.un(U::Zext, v, 64);
        self.g.bin(B::Or, a, v)
    }
    fn partes(&mut self, x: (Id, Id), w: u8) -> Vec<Id> {
        let mut v = vec![];
        for h in [x.0, x.1] {
            for d in (0..64).step_by(w as usize) {
                let k = self.g.k(d, 64);
                let s = self.g.bin(B::Shr, h, k);
                v.push(self.g.un(U::Trunc, s, w));
            }
        }
        v
    }
    fn junta(&mut self, v: &[Id]) -> (Id, Id) {
        let w = self.g.w(v[0]);
        let n = 64 / w as usize;
        let mut mitad = |v: &[Id]| {
            let mut r = self.g.k(0, 64);
            for (i, x) in v.iter().enumerate() {
                let x = self.g.un(U::Zext, *x, 64);
                let k = self.g.k(i as u64 * w as u64, 64);
                let x = self.g.bin(B::Shl, x, k);
                r = self.g.bin(B::Or, r, x);
            }
            r
        };
        (mitad(&v[..n]), mitad(&v[n..]))
    }
    /// Aplica una operación elemento a elemento.
    fn vector(&mut self, w: u8, f: impl Fn(&mut Self, Id, Id) -> Id) -> R<()> {
        let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
        let (a, b) = (self.partes(a, w), self.partes(b, w));
        let v: Vec<_> = a.into_iter().zip(b).map(|(x, y)| f(self, x, y)).collect();
        let (lo, hi) = self.junta(&v);
        self.pon_xmm(lo, Some(hi))
    }
    fn escalar(&mut self, w: u8, f: impl Fn(&mut Self, Id, Id) -> Id) -> R<()> {
        let a = self.lee_bajo(0, w)?;
        let b = self.lee_bajo(1, w)?;
        let r = f(self, a, b);
        let (lo, _) = self.lee_x(0)?;
        let lo = self.mezcla(lo, r);
        self.pon_xmm(lo, None)
    }
    fn bits(&mut self, f: impl Fn(&mut Grafo, Id, Id) -> Id) -> R<()> {
        let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
        let lo = f(self.g, a.0, b.0);
        let hi = f(self.g, a.1, b.1);
        self.pon_xmm(lo, Some(hi))
    }
    fn mascara(&mut self, c: Id, w: u8) -> Id {
        self.g.un(U::Sext, c, w)
    }
    fn compara_f(&mut self, p: u8, a: Id, b: Id) -> Id {
        let w = self.g.w(a);
        // 16-31 solo cambian qué comparaciones avisan de un NaN.
        if p & 8 != 0 {
            let (l, m) = (self.g.bin(B::FLt, a, b), self.g.bin(B::FLt, b, a));
            let (e, u) = (self.g.bin(B::FEq, a, b), self.g.bin(B::FDesord, a, b));
            let c = match p & 7 {
                0 => self.g.bin(B::Or, e, u),
                1 => self.g.bin(B::Or, l, u),
                2 => { let x = self.g.bin(B::Or, l, e); self.g.bin(B::Or, x, u) }
                3 => self.g.k(0, 1),
                4 => self.g.bin(B::Or, l, m),
                5 => self.g.bin(B::Or, m, e),
                6 => m,
                _ => self.g.k(1, 1),
            };
            return self.mascara(c, w);
        }
        let c = match p & 3 {
            0 => self.g.bin(B::FEq, a, b),
            1 => self.g.bin(B::FLt, a, b),
            2 => {
                let (x, y) = (self.g.bin(B::FLt, a, b), self.g.bin(B::FEq, a, b));
                self.g.bin(B::Or, x, y)
            }
            _ => self.g.bin(B::FDesord, a, b),
        };
        let c = if p & 4 != 0 { self.g.no(c) } else { c };
        self.mascara(c, w)
    }
    fn desplaza_vector(&mut self, w: u8, op: B) -> R<()> {
        let a = self.lee_x(0)?;
        if self.i.op_kind(self.f(1)) != OpKind::Immediate8 {
            // La cuenta son los 64 bits bajos de un XMM, la misma en todos los carriles.
            let c = if self.es_mem(self.f(1)) {
                if self.i.memory_size().size() != 16 {
                    return self.no();
                }
                let d = self.dir()?;
                self.mem_x(d).0
            } else {
                self.lee_bajo(1, 64)?
            };
            let v: Vec<_> = self.partes(a, w).into_iter().map(|x| self.desplaza_todo(op, x, c)).collect();
            let (lo, hi) = self.junta(&v);
            return self.pon_xmm(lo, Some(hi));
        }
        let n = (self.i.immediate8()).min(w) as u64;
        let v: Vec<_> = self.partes(a, w).into_iter().map(|x| { let k = self.g.k(n, w); self.g.bin(op, x, k) }).collect();
        let (lo, hi) = self.junta(&v);
        self.pon_xmm(lo, Some(hi))
    }
    /// Desplaza `x` una cuenta sin reducir: si llega al ancho no queda ningún bit.
    fn desplaza_todo(&mut self, op: B, x: Id, c: Id) -> Id {
        let (w, wc) = (self.g.w(x), self.g.w(c));
        let k = self.g.k(w as u64, wc);
        let cabe = self.g.bin(B::Ult, c, k);
        let n = self.g.si(cabe, c, k);
        let n = self.g.un(if wc < w { U::Zext } else { U::Trunc }, n, w);
        self.g.bin(op, x, n)
    }
    fn entrelaza(&mut self, w: u8, alta: bool) -> R<()> {
        let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
        let (a, b) = (self.partes(a, w), self.partes(b, w));
        let n = a.len() / 2;
        let o = if alta { n } else { 0 };
        let v: Vec<_> = (0..n).flat_map(|k| [a[o + k], b[o + k]]).collect();
        let (lo, hi) = self.junta(&v);
        self.pon_xmm(lo, Some(hi))
    }
    fn sse(&mut self) -> R<()> {
        let i = self.i;
        let m = self.m;
        match m {
            M::Movntpd | M::Movntdqa | M::Movaps | M::Movups | M::Movapd | M::Movupd | M::Movdqa | M::Movdqu | M::Lddqu | M::Movntdq | M::Movntps => {
                let v = self.lee_x(1)?;
                if self.es_mem(0) {
                    let d = self.dir_x()?;
                    self.guarda(d, v.0);
                    let d = self.mas(d, 8);
                    self.guarda(d, v.1);
                    Ok(())
                } else {
                    self.pon_xmm(v.0, Some(v.1))
                }
            }
            M::Movss | M::Movsd => {
                let w = if m == M::Movss { 32 } else { 64 };
                let v = self.lee_bajo(1, w)?;
                if self.es_mem(0) {
                    self.pon_op(0, v)
                } else if self.es_mem(1) {
                    let (lo, z) = (self.g.un(U::Zext, v, 64), self.g.k(0, 64));
                    self.pon_xmm(lo, Some(z))
                } else {
                    let (lo, _) = self.lee_x(0)?;
                    let lo = self.mezcla(lo, v);
                    self.pon_xmm(lo, None)
                }
            }
            M::Movd | M::Movq => {
                let w = if m == M::Movq { 64 } else { 32 };
                let v = self.lee_bajo(1, w)?;
                if self.es_mem(0) || i.op_register(0).is_gpr() {
                    self.pon_op(0, v)
                } else {
                    let (lo, z) = (self.g.un(U::Zext, v, 64), self.g.k(0, 64));
                    self.pon_xmm(lo, Some(z))
                }
            }
            M::Movhps | M::Movhpd | M::Movlps | M::Movlpd => {
                let alta = matches!(m, M::Movhps | M::Movhpd);
                if self.es_mem(0) {
                    let (lo, hi) = self.lee_x(1)?;
                    return self.pon_op(0, if alta { hi } else { lo });
                }
                let v = self.lee_bajo(1, 64)?;
                let (lo, _) = self.lee_x(0)?;
                if alta { self.pon_xmm(lo, Some(v)) } else { self.pon_xmm(v, None) }
            }
            M::Movhlps => {
                let (_, h) = self.lee_x(1)?;
                self.pon_xmm(h, None)
            }
            M::Movlhps => {
                let ((a, _), (b, _)) = (self.lee_x(0)?, self.lee_x(1)?);
                self.pon_xmm(a, Some(b))
            }
            M::Pxor | M::Xorps | M::Xorpd => self.bits(|g, a, b| g.bin(B::Xor, a, b)),
            M::Pand | M::Andps | M::Andpd => self.bits(|g, a, b| g.bin(B::And, a, b)),
            M::Por | M::Orps | M::Orpd => self.bits(|g, a, b| g.bin(B::Or, a, b)),
            M::Pandn | M::Andnps | M::Andnpd => self.bits(|g, a, b| { let n = g.no(a); g.bin(B::And, n, b) }),
            M::Addss | M::Addsd | M::Subss | M::Subsd | M::Mulss | M::Mulsd | M::Divss | M::Divsd | M::Minss | M::Minsd | M::Maxss | M::Maxsd => {
                let (op, w) = aritmetica_f(m);
                self.escalar(w, |s, a, b| s.g.bin(op, a, b))
            }
            M::Addps | M::Addpd | M::Subps | M::Subpd | M::Mulps | M::Mulpd | M::Divps | M::Divpd | M::Minps | M::Minpd | M::Maxps | M::Maxpd => {
                let (op, w) = aritmetica_f(m);
                self.vector(w, |s, a, b| s.g.bin(op, a, b))
            }
            M::Sqrtss | M::Sqrtsd => {
                let w = if m == M::Sqrtss { 32 } else { 64 };
                self.escalar(w, |s, _, b| s.g.un(U::FSqrt, b, w))
            }
            M::Cmpss | M::Cmpsd | M::Cmpps | M::Cmppd => {
                let p = i.immediate8();
                if p > if self.vex.is_some() { 31 } else { 7 } {
                    return self.no();
                }
                match m {
                    M::Cmpss => self.escalar(32, |s, a, b| s.compara_f(p, a, b)),
                    M::Cmpsd => self.escalar(64, |s, a, b| s.compara_f(p, a, b)),
                    M::Cmpps => self.vector(32, |s, a, b| s.compara_f(p, a, b)),
                    _ => self.vector(64, |s, a, b| s.compara_f(p, a, b)),
                }
            }
            M::Ucomiss | M::Comiss | M::Ucomisd | M::Comisd => {
                let w = if matches!(m, M::Ucomiss | M::Comiss) { 32 } else { 64 };
                let (a, b) = (self.lee_bajo(0, w)?, self.lee_bajo(1, w)?);
                let u = self.g.bin(B::FDesord, a, b);
                let (e, l) = (self.g.bin(B::FEq, a, b), self.g.bin(B::FLt, a, b));
                let (z, c, f) = (self.g.bin(B::Or, e, u), self.g.bin(B::Or, l, u), self.g.k(0, 1));
                for (r, v) in [(Reg::ZF, z), (Reg::PF, u), (Reg::CF, c), (Reg::OF, f), (Reg::SF, f)] {
                    self.pon(r, v);
                }
                Ok(())
            }
            M::Cvtsi2sd | M::Cvtsi2ss => {
                let v = self.lee(self.f(1))?;
                let r = self.g.un(U::DeInt, v, if m == M::Cvtsi2sd { 64 } else { 32 });
                let (lo, _) = self.lee_x(0)?;
                let lo = self.mezcla(lo, r);
                self.pon_xmm(lo, None)
            }
            M::Cvttsd2si | M::Cvttss2si | M::Cvtsd2si | M::Cvtss2si => {
                let v = self.lee_bajo(1, if matches!(m, M::Cvttsd2si | M::Cvtsd2si) { 64 } else { 32 })?;
                let w = self.ancho(0)?;
                let r = self.g.un(if matches!(m, M::Cvttsd2si | M::Cvttss2si) { U::AInt } else { U::AIntRedondeo }, v, w);
                self.pon_op(0, r)
            }
            M::Cvtss2sd | M::Cvtsd2ss => {
                let (a, d) = if m == M::Cvtss2sd { (32, 64) } else { (64, 32) };
                let v = self.lee_bajo(1, a)?;
                let r = self.g.un(U::FConv, v, d);
                let (lo, _) = self.lee_x(0)?;
                let lo = self.mezcla(lo, r);
                self.pon_xmm(lo, None)
            }
            M::Cvtdq2ps => {
                let v = self.lee_x(1)?;
                let v: Vec<_> = self.partes(v, 32).into_iter().map(|x| self.g.un(U::DeInt, x, 32)).collect();
                let (lo, hi) = self.junta(&v);
                self.pon_xmm(lo, Some(hi))
            }
            M::Cvtdq2pd | M::Cvtps2pd => {
                let op = if m == M::Cvtdq2pd { U::DeInt } else { U::FConv };
                let v: Vec<_> = self.lee_corto(32, 2)?.into_iter().map(|x| self.g.un(op, x, 64)).collect();
                self.pon_xmm(v[0], Some(v[1]))
            }
            M::Paddb | M::Paddw | M::Paddd | M::Paddq => self.vector(entero(m), |s, a, b| s.g.bin(B::Add, a, b)),
            M::Psubb | M::Psubw | M::Psubd | M::Psubq => self.vector(entero(m), |s, a, b| s.g.bin(B::Sub, a, b)),
            M::Pmullw | M::Pmulld => self.vector(entero(m), |s, a, b| s.g.bin(B::Mul, a, b)),
            M::Pmulhuw => self.vector(16, |s, a, b| s.g.bin(B::MulHU, a, b)),
            M::Pmulhw => self.vector(16, |s, a, b| s.g.bin(B::MulHS, a, b)),
            M::Pmuludq => {
                let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                let mut f = |a: Id, b: Id| {
                    let k = self.g.k(0xffff_ffff, 64);
                    let (a, b) = (self.g.bin(B::And, a, k), self.g.bin(B::And, b, k));
                    self.g.bin(B::Mul, a, b)
                };
                let (lo, hi) = (f(a.0, b.0), f(a.1, b.1));
                self.pon_xmm(lo, Some(hi))
            }
            M::Pcmpeqb | M::Pcmpeqw | M::Pcmpeqd | M::Pcmpeqq => {
                let w = entero(m);
                self.vector(w, |s, a, b| { let c = s.g.bin(B::Eq, a, b); s.mascara(c, w) })
            }
            M::Pcmpgtb | M::Pcmpgtw | M::Pcmpgtd | M::Pcmpgtq => {
                let w = entero(m);
                self.vector(w, |s, a, b| { let c = s.g.bin(B::Slt, b, a); s.mascara(c, w) })
            }
            M::Pminub | M::Pminud | M::Pminuw => self.vector(entero(m), |s, a, b| { let c = s.g.bin(B::Ult, a, b); s.g.si(c, a, b) }),
            M::Pmaxub | M::Pmaxud | M::Pmaxuw => self.vector(entero(m), |s, a, b| { let c = s.g.bin(B::Ult, a, b); s.g.si(c, b, a) }),
            M::Pminsb | M::Pminsd | M::Pminsw => self.vector(entero(m), |s, a, b| { let c = s.g.bin(B::Slt, a, b); s.g.si(c, a, b) }),
            M::Pmaxsb | M::Pmaxsd | M::Pmaxsw => self.vector(entero(m), |s, a, b| { let c = s.g.bin(B::Slt, a, b); s.g.si(c, b, a) }),
            M::Psllw | M::Pslld | M::Psllq => self.desplaza_vector(entero(m), B::Shl),
            M::Psrlw | M::Psrld | M::Psrlq => self.desplaza_vector(entero(m), B::Shr),
            M::Psraw | M::Psrad => self.desplaza_vector(entero(m), B::Sar),
            M::Pslldq | M::Psrldq => {
                let n = i.immediate8().min(16) as usize;
                let a = self.lee_x(0)?;
                let b = self.partes(a, 8);
                let z = self.g.k(0, 8);
                let v: Vec<_> = (0..16).map(|k| if m == M::Psrldq { b.get(k + n).copied().unwrap_or(z) } else if k >= n { b[k - n] } else { z }).collect();
                let (lo, hi) = self.junta(&v);
                self.pon_xmm(lo, Some(hi))
            }
            M::Punpcklbw | M::Punpcklwd | M::Punpckldq | M::Punpcklqdq | M::Unpcklps | M::Unpcklpd => self.entrelaza(ancho_mezcla(m), false),
            M::Punpckhbw | M::Punpckhwd | M::Punpckhdq | M::Punpckhqdq | M::Unpckhps | M::Unpckhpd => self.entrelaza(ancho_mezcla(m), true),
            M::Pshufd => {
                let (b, p) = (self.lee_x(1)?, i.immediate8());
                let b = self.partes(b, 32);
                let v: Vec<_> = (0..4).map(|k| b[(p >> (2 * k) & 3) as usize]).collect();
                let (lo, hi) = self.junta(&v);
                self.pon_xmm(lo, Some(hi))
            }
            M::Pshuflw | M::Pshufhw => {
                let (b, p) = (self.lee_x(1)?, i.immediate8());
                let b = self.partes(b, 16);
                let o = if m == M::Pshufhw { 4 } else { 0 };
                let v: Vec<_> = (0..8).map(|k| if (o..o + 4).contains(&k) { b[o + (p >> (2 * (k - o)) & 3) as usize] } else { b[k] }).collect();
                let (lo, hi) = self.junta(&v);
                self.pon_xmm(lo, Some(hi))
            }
            M::Shufps | M::Shufpd => {
                let (a, b, p) = (self.lee_x(0)?, self.lee_x(1)?, (i.immediate8() >> if m == M::Shufpd { 2 * self.carril() } else { 0 }) as usize);
                let v: Vec<_> = if m == M::Shufps {
                    let (a, b) = (self.partes(a, 32), self.partes(b, 32));
                    vec![a[p & 3], a[p >> 2 & 3], b[p >> 4 & 3], b[p >> 6 & 3]]
                } else {
                    vec![if p & 1 == 0 { a.0 } else { a.1 }, if p & 2 == 0 { b.0 } else { b.1 }]
                };
                let (lo, hi) = self.junta(&v);
                self.pon_xmm(lo, Some(hi))
            }
            M::Pmovmskb | M::Movmskps | M::Movmskpd => {
                let w = match m { M::Pmovmskb => 8, M::Movmskps => 32, _ => 64 };
                let b: Vec<_> = self.lee_todo(1)?.into_iter().flat_map(|b| self.partes(b, w)).collect();
                let mut r = self.g.k(0, 32);
                for (k, x) in b.into_iter().enumerate() {
                    let s = self.neg1(x);
                    let s = self.g.un(U::Zext, s, 32);
                    let k = self.g.k(k as u64, 32);
                    let s = self.g.bin(B::Shl, s, k);
                    r = self.g.bin(B::Or, r, s);
                }
                let r = self.g.un(U::Zext, r, self.ancho(0)?);
                self.pon_op(0, r)
            }
            _ => self.sse_mas(),
        }
    }

    /// Instrucciones de cadena: una iteración.
    fn cadena(&mut self, m: M, w: u8) -> R<()> {
        let (si, di, df) = (self.lee_ptr(Reg::RSI), self.lee_ptr(Reg::RDI), self.g.reg(Reg::DF));
        let n = w as u64 / 8;
        let wp = self.g.w(si);
        let (men, mas) = (self.g.k(n.wrapping_neg() & masc(wp), wp), self.g.k(n, wp));
        let paso = self.g.si(df, men, mas);
        let (si2, di2) = (self.g.bin(B::Add, si, paso), self.g.bin(B::Add, di, paso));
        let (si, di) = (self.g.un(U::Zext, si, 64), self.g.un(U::Zext, di, 64));
        let ac = |s: &mut Self| { let a = s.g.reg(Reg::RAX); s.g.un(U::Trunc, a, w) };
        match m {
            M::Movsb => {
                let v = self.mem(si, w);
                self.guarda(di, v);
                self.pon_ptr(Reg::RSI, si2);
                self.pon_ptr(Reg::RDI, di2);
            }
            M::Stosb => {
                let v = ac(self);
                self.guarda(di, v);
                self.pon_ptr(Reg::RDI, di2);
            }
            M::Lodsb => {
                let v = self.mem(si, w);
                let r = [Register::AL, Register::AX, Register::EAX, Register::RAX][n.trailing_zeros() as usize];
                self.pon_reg(r, v)?;
                self.pon_ptr(Reg::RSI, si2);
            }
            M::Scasb => {
                let (a, v) = (ac(self), self.mem(di, w));
                self.resta(a, v, None, true);
                self.pon_ptr(Reg::RDI, di2);
            }
            M::Cmpsb => {
                let (a, v) = (self.mem(si, w), self.mem(di, w));
                self.resta(a, v, None, true);
                self.pon_ptr(Reg::RSI, si2);
                self.pon_ptr(Reg::RDI, di2);
            }
            _ => return self.no(),
        }
        Ok(())
    }

    fn general(&mut self) -> R<Option<Fin>> {
        let i = self.i;
        let sigue = i.next_ip();
        let m = i.mnemonic();
        if self.es32() && let Some(f) = self.propia32()? {
            return Ok(f);
        }
        if i.condition_code() != ConditionCode::None {
            let c = self.condicion(i.condition_code())?;
            if i.is_jcc_short_or_near() {
                return Ok(Some(Fin::Rama { c, si: Destino(i.near_branch64(), 0), no: Destino(sigue, 0) }));
            }
            if i.op_count() > 2 || i.code().encoding() != EncodingKind::Legacy {
                // CMPccXADD también lleva condición.
                return self.no();
            }
            if i.op_count() == 1 {
                let v = self.g.un(U::Zext, c, 8);
                self.pon_op(0, v)?;
            } else {
                let (a, b) = (self.lee(0)?, self.lee(1)?);
                let v = self.g.si(c, b, a);
                self.pon_op(0, v)?;
            }
            return Ok(None);
        }
        let cf = self.g.reg(Reg::CF);
        match m {
            M::Nop | M::Endbr64 | M::Pause | M::Prefetchnta | M::Prefetcht0 | M::Prefetcht1 | M::Prefetcht2 | M::Prefetchw | M::Lfence | M::Sfence | M::Mfence => {}
            M::Mov => {
                let v = self.lee(1)?;
                self.pon_op(0, v)?;
            }
            M::Movzx | M::Movsx | M::Movsxd => {
                let (v, w) = (self.lee(1)?, self.ancho(0)?);
                let v = self.g.un(if m == M::Movzx { U::Zext } else { U::Sext }, v, w);
                self.pon_op(0, v)?;
            }
            M::Lea => {
                let (d, w) = (self.efectiva()?, self.ancho(0)?);
                let v = self.g.un(U::Trunc, d, w);
                self.pon_op(0, v)?;
            }
            M::Add | M::Adc => {
                let (a, b) = (self.lee(0)?, self.lee(1)?);
                let r = self.suma(a, b, (m == M::Adc).then_some(cf), true);
                self.pon_op(0, r)?;
            }
            M::Sub | M::Sbb | M::Cmp => {
                let (a, b) = (self.lee(0)?, self.lee(1)?);
                let r = self.resta(a, b, (m == M::Sbb).then_some(cf), true);
                if m != M::Cmp {
                    self.pon_op(0, r)?;
                }
            }
            M::Inc | M::Dec => {
                let a = self.lee(0)?;
                let u = self.g.k(1, self.g.w(a));
                let r = if m == M::Inc { self.suma(a, u, None, false) } else { self.resta(a, u, None, false) };
                self.pon_op(0, r)?;
            }
            M::Neg => {
                let a = self.lee(0)?;
                let z = self.g.k(0, self.g.w(a));
                self.resta(z, a, None, true);
                let r = self.g.un(U::Neg, a, self.g.w(a));
                self.pon_op(0, r)?;
            }
            M::Not => {
                let a = self.lee(0)?;
                let r = self.g.no(a);
                self.pon_op(0, r)?;
            }
            M::And | M::Or | M::Xor | M::Test => {
                let (a, b) = (self.lee(0)?, self.lee(1)?);
                let r = self.g.bin(match m { M::Or => B::Or, M::Xor => B::Xor, _ => B::And }, a, b);
                self.logicas(r);
                if m != M::Test {
                    self.pon_op(0, r)?;
                }
            }
            M::Andn => {
                let (a, b) = (self.lee(1)?, self.lee(2)?);
                let n = self.g.no(a);
                let r = self.g.bin(B::And, n, b);
                self.logicas(r);
                self.indefinir(&[Reg::PF]);
                self.pon_op(0, r)?;
            }
            M::Blsr | M::Blsi | M::Blsmsk => {
                let a = self.lee(1)?;
                let w = self.g.w(a);
                let z = self.cero(a);
                let r = if m == M::Blsi {
                    let n = self.resta_k(0, a);
                    self.g.bin(B::And, a, n)
                } else {
                    let k = self.g.k(1, w);
                    let b = self.g.bin(B::Sub, a, k);
                    self.g.bin(if m == M::Blsr { B::And } else { B::Xor }, a, b)
                };
                self.logicas(r);
                let c = if m == M::Blsi { self.g.no(z) } else { z };
                self.pon(Reg::CF, c);
                self.indefinir(&[Reg::PF]);
                self.pon_op(0, r)?;
            }
            M::Bzhi | M::Bextr => {
                let (a, c) = (self.lee(1)?, self.lee(2)?);
                let w = self.g.w(a);
                let byte = |s: &mut Self, n: u64| {
                    let (k, m) = (s.g.k(n, w), s.g.k(0xff, w));
                    let x = s.g.bin(B::Shr, c, k);
                    s.g.bin(B::And, x, m)
                };
                // BZHI conserva los n bits bajos; BEXTR, los n que hay a partir de una posición.
                let (a, n) = if m == M::Bzhi { (a, byte(self, 0)) } else {
                    let d = byte(self, 0);
                    (self.g.bin(B::Shr, a, d), byte(self, 8))
                };
                let k = self.g.k(w as u64, w);
                let corta = self.g.bin(B::Ult, n, k);
                let (uno, todo) = (self.g.k(1, w), self.g.k(masc(w), w));
                let p = self.g.bin(B::Shl, uno, n);
                let mascara = self.g.bin(B::Sub, p, uno);
                let mascara = self.g.si(corta, mascara, todo);
                let r = self.g.bin(B::And, a, mascara);
                self.logicas(r);
                if m == M::Bzhi {
                    let c = self.g.no(corta);
                    self.pon(Reg::CF, c);
                    self.indefinir(&[Reg::PF]);
                } else {
                    self.indefinir(&[Reg::SF, Reg::PF]);
                }
                self.pon_op(0, r)?;
            }
            M::Mulx => {
                let b = self.lee(2)?;
                let w = self.g.w(b);
                let a = self.g.reg(Reg::RDX);
                let a = self.g.un(U::Trunc, a, w);
                let (lo, hi) = (self.g.bin(B::Mul, a, b), self.g.bin(B::MulHU, a, b));
                // Si los dos destinos coinciden, queda la mitad alta.
                self.pon_op(1, lo)?;
                self.pon_op(0, hi)?;
            }
            M::Shl | M::Sal | M::Shr | M::Sar | M::Rol | M::Ror => self.desplaza(m)?,
            M::Shld | M::Shrd => self.desplaza_doble(m == M::Shld)?,
            M::Shlx | M::Shrx | M::Sarx | M::Rorx => {
                let a = self.lee(1)?;
                let w = self.g.w(a);
                let n = if m == M::Rorx { self.g.k(i.immediate8() as u64, w) } else { self.lee(2)? };
                let k = self.g.k(w as u64 - 1, w);
                let n = self.g.bin(B::And, n, k);
                let r = match m {
                    M::Shlx => self.g.bin(B::Shl, a, n),
                    M::Shrx => self.g.bin(B::Shr, a, n),
                    M::Sarx => self.g.bin(B::Sar, a, n),
                    _ => {
                        let c = self.resta_k(w as u64, n);
                        let (x, y) = (self.g.bin(B::Shr, a, n), self.g.bin(B::Shl, a, c));
                        self.g.bin(B::Or, x, y)
                    }
                };
                self.pon_op(0, r)?;
            }
            M::Imul if i.op_count() > 1 => {
                let n = i.op_count();
                let (a, b) = (self.lee(n - 2)?, self.lee(n - 1)?);
                let w = self.g.w(a);
                let (r, h) = (self.g.bin(B::Mul, a, b), self.g.bin(B::MulHS, a, b));
                let k = self.g.k(w as u64 - 1, w);
                let s = self.g.bin(B::Sar, r, k);
                let ig = self.g.bin(B::Eq, h, s);
                let o = self.g.no(ig);
                self.pon(Reg::CF, o);
                self.pon(Reg::OF, o);
                self.indefinir(&[Reg::ZF, Reg::SF, Reg::PF]);
                self.pon_op(0, r)?;
            }
            M::Mul | M::Imul => {
                let b = self.lee(0)?;
                let w = self.g.w(b);
                let a = self.g.reg(Reg::RAX);
                let a = self.g.un(U::Trunc, a, w);
                let r = self.g.bin(B::Mul, a, b);
                let h = self.g.bin(if m == M::Mul { B::MulHU } else { B::MulHS }, a, b);
                let normal = if m == M::Mul { self.g.k(0, w) } else { let k = self.g.k(w as u64 - 1, w); self.g.bin(B::Sar, r, k) };
                let ig = self.g.bin(B::Eq, h, normal);
                let o = self.g.no(ig);
                self.pon(Reg::CF, o);
                self.pon(Reg::OF, o);
                self.indefinir(&[Reg::ZF, Reg::SF, Reg::PF]);
                self.par(w, r, h)?;
            }
            M::Div | M::Idiv => {
                let d = self.lee(0)?;
                let w = self.g.w(d);
                let (a, x) = (self.g.reg(Reg::RAX), self.g.reg(Reg::RDX));
                let lo = self.g.un(U::Trunc, a, w);
                let hi = if w == 8 {
                    let k = self.g.k(8, 64);
                    let h = self.g.bin(B::Shr, a, k);
                    self.g.un(U::Trunc, h, 8)
                } else {
                    self.g.un(U::Trunc, x, w)
                };
                let ((q, vq), (r, vr)) = (self.g.tmp(w), self.g.tmp(w));
                self.ef.push(Efecto::Dividir { q, r, w, signo: m == M::Idiv, hi, lo, d });
                self.indefinir(&[Reg::CF, Reg::PF, Reg::ZF, Reg::SF, Reg::OF]);
                self.par(w, vq, vr)?;
            }
            M::Cbw | M::Cwde | M::Cdqe => {
                let (r, d) = match m { M::Cbw => (Register::AL, Register::AX), M::Cwde => (Register::AX, Register::EAX), _ => (Register::EAX, Register::RAX) };
                let v = self.lee_reg(r)?;
                let v = self.g.un(U::Sext, v, d.size() as u8 * 8);
                self.pon_reg(d, v)?;
            }
            M::Cwd | M::Cdq | M::Cqo => {
                let (r, d) = match m { M::Cwd => (Register::AX, Register::DX), M::Cdq => (Register::EAX, Register::EDX), _ => (Register::RAX, Register::RDX) };
                let v = self.lee_reg(r)?;
                let k = self.g.k(self.g.w(v) as u64 - 1, self.g.w(v));
                let v = self.g.bin(B::Sar, v, k);
                self.pon_reg(d, v)?;
            }
            M::Bt | M::Bts | M::Btr | M::Btc => {
                if self.es_mem(0) && i.op_kind(1) == OpKind::Register {
                    return self.no();
                }
                let a = self.lee(0)?;
                let w = self.g.w(a);
                let n = if i.op_kind(1) == OpKind::Register { self.lee(1)? } else { self.g.k(i.immediate8() as u64, w) };
                let k = self.g.k(w as u64 - 1, w);
                let n = self.g.bin(B::And, n, k);
                let c = self.bit(a, n);
                self.pon(Reg::CF, c);
                self.indefinir(&[Reg::OF, Reg::SF, Reg::PF]);
                if m != M::Bt {
                    let u = self.g.k(1, w);
                    let b = self.g.bin(B::Shl, u, n);
                    let r = match m {
                        M::Bts => self.g.bin(B::Or, a, b),
                        M::Btc => self.g.bin(B::Xor, a, b),
                        _ => { let b = self.g.no(b); self.g.bin(B::And, a, b) }
                    };
                    self.pon_op(0, r)?;
                }
            }
            M::Bsf | M::Bsr | M::Tzcnt | M::Lzcnt => {
                let a = self.lee(1)?;
                let w = self.g.w(a);
                let z = self.cero(a);
                let r = if matches!(m, M::Bsf | M::Tzcnt) { self.g.un(U::Ctz, a, w) } else { self.g.un(U::Clz, a, w) };
                if matches!(m, M::Tzcnt | M::Lzcnt) {
                    self.pon(Reg::CF, z);
                    let rz = self.cero(r);
                    self.pon(Reg::ZF, rz);
                    self.indefinir(&[Reg::OF, Reg::SF, Reg::PF]);
                    self.pon_op(0, r)?;
                } else {
                    // Con origen 0, el destino de 64 bits no cambia; con 32, la mitad alta depende del procesador.
                    let r = if m == M::Bsr { self.resta_k(w as u64 - 1, r) } else { r };
                    let d = general(i.op_register(0)).map(|x| x.0);
                    self.pon_op(0, r)?;
                    if let Some(d) = d {
                        let n = self.actual(d);
                        let v = if w == 64 || self.es32() { self.g.reg(d) } else { self.g.indef(64) };
                        let f = self.g.si(z, v, n);
                        self.pon(d, f);
                    }
                    self.pon(Reg::ZF, z);
                    self.indefinir(&[Reg::CF, Reg::OF, Reg::SF, Reg::PF]);
                }
            }
            M::Popcnt => {
                let a = self.lee(1)?;
                let r = self.g.un(U::Popcnt, a, self.g.w(a));
                let (f, z) = (self.g.k(0, 1), self.cero(a));
                for x in [Reg::CF, Reg::OF, Reg::SF, Reg::PF] {
                    self.pon(x, f);
                }
                self.pon(Reg::ZF, z);
                self.pon_op(0, r)?;
            }
            M::Bswap => {
                let a = self.lee(0)?;
                if self.g.w(a) < 32 {
                    return self.no();
                }
                let r = self.g.un(U::Bswap, a, self.g.w(a));
                self.pon_op(0, r)?;
            }
            M::Xchg | M::Xadd => {
                let (a, b) = (self.lee(0)?, self.lee(1)?);
                let n = if m == M::Xadd { self.suma(a, b, None, true) } else { b };
                self.pon_op(1, a)?;
                self.pon_op(0, n)?;
            }
            M::Cmpxchg => {
                let (a, b) = (self.lee(0)?, self.lee(1)?);
                let w = self.g.w(a);
                let ax = self.g.reg(Reg::RAX);
                let ac = self.g.un(U::Trunc, ax, w);
                self.resta(ac, a, None, true);
                let e = self.g.bin(B::Eq, ac, a);
                let mem = self.es_mem(0);
                let v = self.g.si(e, b, a);
                let r = [Register::AL, Register::AX, Register::EAX, Register::RAX][(w / 8).trailing_zeros() as usize];
                self.pon_reg(r, a)?;
                let n = self.actual(Reg::RAX);
                let n = self.g.si(e, ax, n);
                self.pon(Reg::RAX, n);
                if !mem && general(i.op_register(0)).is_some_and(|x| x.0 == Reg::RAX) {
                    return self.no();
                }
                self.pon_op(0, v)?;
            }
            M::Push => {
                let v = if i.op_kind(0) == OpKind::Register || self.es_mem(0) {
                    self.lee(0)?
                } else {
                    let v = i.try_immediate(0).map_err(|_| NoSoportada(m))?;
                    self.g.k(v, 64)
                };
                if self.g.w(v) != 64 {
                    return self.no();
                }
                self.apila(v);
            }
            M::Pop => {
                let sp = self.g.reg(Reg::RSP);
                if self.ancho(0)? != 64 || self.es_mem(0) {
                    return self.no();
                }
                let v = self.mem(sp, 64);
                let n = self.mas(sp, 8);
                self.pon(Reg::RSP, n);
                self.pon_op(0, v)?;
            }
            M::Leave => {
                let bp = self.g.reg(Reg::RBP);
                let v = self.mem(bp, 64);
                let n = self.mas(bp, 8);
                self.pon(Reg::RSP, n);
                self.pon(Reg::RBP, v);
            }
            M::Cld | M::Std => {
                let v = self.g.k((m == M::Std) as u64, 1);
                self.pon(Reg::DF, v);
            }
            M::Clc | M::Stc => {
                let v = self.g.k((m == M::Stc) as u64, 1);
                self.pon(Reg::CF, v);
            }
            M::Call => {
                let a = self.objetivo()?;
                let v = self.g.k(sigue, 64);
                self.apila(v);
                return Ok(Some(Fin::Llama { a, vuelve: sigue }));
            }
            M::Jmp => {
                let a = self.objetivo()?;
                return Ok(Some(match self.g.constante(a) {
                    Some(d) if i.op_kind(0) == OpKind::NearBranch64 => Fin::Sigue(Destino(d, 0)),
                    _ => Fin::Indirecto(a),
                }));
            }
            M::Ret => {
                let sp = self.g.reg(Reg::RSP);
                let extra = if i.op_count() == 1 { i.immediate16() as u64 } else { 0 };
                let n = self.mas(sp, 8 + extra);
                self.pon(Reg::RSP, n);
                return Ok(Some(Fin::Retorna));
            }
            M::Ud2 | M::Hlt | M::Int3 | M::Ud1 => return Ok(Some(Fin::Trampa)),
            _ => match i.code().encoding() {
                EncodingKind::VEX => self.avx()?,
                
                EncodingKind::Legacy => self.sse()?,
                _ => return self.no(),
            },
        }
        Ok(None)
    }
    /// Escribe el resultado doble en AX o en RDX:RAX.
    fn par(&mut self, w: u8, lo: Id, hi: Id) -> R<()> {
        let k = (w / 8).trailing_zeros() as usize;
        if w == 8 {
            self.pon_reg(Register::AL, lo)?;
            return self.pon_reg(Register::AH, hi);
        }
        self.pon_reg([Register::AL, Register::AX, Register::EAX, Register::RAX][k], lo)?;
        self.pon_reg([Register::DL, Register::DX, Register::EDX, Register::RDX][k], hi)
    }
}

fn aritmetica_f(m: M) -> (B, u8) {
    let op = match m {
        M::Addss | M::Addsd | M::Addps | M::Addpd => B::FAdd,
        M::Subss | M::Subsd | M::Subps | M::Subpd => B::FSub,
        M::Mulss | M::Mulsd | M::Mulps | M::Mulpd => B::FMul,
        M::Divss | M::Divsd | M::Divps | M::Divpd => B::FDiv,
        M::Minss | M::Minsd | M::Minps | M::Minpd => B::FMin,
        _ => B::FMax,
    };
    let corto = matches!(m, M::Addss | M::Addps | M::Subss | M::Subps | M::Mulss | M::Mulps | M::Divss | M::Divps | M::Minss | M::Minps | M::Maxss | M::Maxps);
    (op, if corto { 32 } else { 64 })
}
fn entero(m: M) -> u8 {
    match format!("{m:?}").as_bytes().last() {
        Some(b'b') => 8,
        Some(b'w') => 16,
        Some(b'd') => 32,
        _ => 64,
    }
}
fn ancho_mezcla(m: M) -> u8 {
    match m {
        M::Punpcklbw | M::Punpckhbw => 8,
        M::Punpcklwd | M::Punpckhwd => 16,
        M::Punpckldq | M::Punpckhdq | M::Unpcklps | M::Unpckhps => 32,
        _ => 64,
    }
}

/// Traduce una instrucción, de 64 o de 32 bits según `code_size()`, que fija el decodificador
/// (véase `ia32` para lo que cambia). Las repetidas (REP) dan dos partes, que forman un bucle.
///
/// Rechaza AVX, FMA3, x87 y ROUNDxx, que usan registros por encima de `Reg::N` u operaciones que quien
/// recorre el grafo debe conocer: para ellas, `traducir_ampliado`.
pub fn traducir(g: &mut Grafo, i: &Instruction) -> R<Vec<Paso>> {
    let (p, ampliada) = traduce(g, i, false)?;
    if ampliada { Err(NoSoportada(i.mnemonic())) } else { Ok(p) }
}
/// Como `traducir`, con `Reg::ymm`, `Reg::st` y sus auxiliares, `Nodo::Fma`, `Nodo::Real80` y los redondeos de `U`.
#[cfg(feature = "ampliado")]
pub fn traducir_ampliado(g: &mut Grafo, i: &Instruction) -> R<Vec<Paso>> {
    traduce(g, i, false).map(|x| x.0)
}
/// Como `traducir_ampliado`, con el bucle ya hecho si es un FPREM que se repite mientras C2 sea 1. `cod` empieza en él.
#[cfg(feature = "ampliado")]
pub fn traducir_seguido(g: &mut Grafo, i: &Instruction, cod: &[u8]) -> R<Vec<Paso>> {
    traduce(g, i, i.mnemonic() == M::Fprem && prem_en_bucle(i, cod)).map(|x| x.0)
}
/// `fprem; fnstsw ax` y, detrás, `sahf; jp` o `test` de C2 con `jne`, que vuelven al FPREM.
#[cfg(feature = "ampliado")]
fn prem_en_bucle(i: &Instruction, cod: &[u8]) -> bool {
    let modo = if i.code_size() == CodeSize::Code32 { 32 } else { 64 };
    let mut v = iced_x86::Decoder::with_ip(modo, cod, i.ip(), iced_x86::DecoderOptions::NONE).into_iter().skip(1).filter(|x| x.mnemonic() != M::Wait);
    let (Some(e), Some(p), Some(s)) = (v.next(), v.next(), v.next()) else { return false };
    let salta = match p.mnemonic() {
        M::Sahf => s.mnemonic() == M::Jp,
        M::Test if p.op1_kind() == OpKind::Immediate8 && p.op0_kind() == OpKind::Register => s.mnemonic() == M::Jne && p.op0_register() == Register::AH && p.immediate8() == 4,
        M::Test => s.mnemonic() == M::Jne && p.op0_kind() == OpKind::Register && matches!(p.op0_register(), Register::AX | Register::EAX) && p.op1_kind() != OpKind::Register && p.immediate(1) == 0x400,
        _ => false,
    };
    matches!(e.code(), Code::Fnstsw_AX | Code::Fstsw_AX) && salta && s.near_branch_target() == i.ip()
}
fn traduce(g: &mut Grafo, i: &Instruction, repite: bool) -> R<(Vec<Paso>, bool)> {
    let aqui = i.ip();
    let sigue = Fin::Sigue(Destino(i.next_ip(), 0));
    if i.code() == Code::INVALID || i.code_size() == CodeSize::Code16 || i.has_xacquire_prefix() || i.has_xrelease_prefix() {
        return Err(NoSoportada(i.mnemonic()));
    }
    let mut t = T { g, i, ef: vec![], regs: vec![], m: i.mnemonic(), vex: None, ampliada: false, repite };
    let cad = match i.mnemonic() {
        M::Movsb | M::Movsw | M::Movsq => Some(M::Movsb),
        M::Movsd if i.is_string_instruction() => Some(M::Movsb),
        M::Stosb | M::Stosw | M::Stosd | M::Stosq => Some(M::Stosb),
        M::Lodsb | M::Lodsw | M::Lodsd | M::Lodsq => Some(M::Lodsb),
        M::Scasb | M::Scasw | M::Scasd | M::Scasq => Some(M::Scasb),
        M::Cmpsb | M::Cmpsw | M::Cmpsq => Some(M::Cmpsb),
        M::Cmpsd if i.is_string_instruction() => Some(M::Cmpsb),
        _ => None,
    };
    if let Some(m) = cad {
        let seg = i.segment_prefix();
        let larga = (0..i.op_count()).all(|k| match i.op_kind(k) {
            OpKind::MemorySegESI | OpKind::MemoryESEDI => t.es32(),
            OpKind::MemorySegSI | OpKind::MemoryESDI => false,
            _ => true,
        });
        if !larga || seg == Register::FS || seg == Register::GS {
            return t.no();
        }
        let w = i.memory_size().size() as u8 * 8;
        t.cadena(m, w)?;
        if !i.has_rep_prefix() && !i.has_repne_prefix() {
            return Ok((vec![Paso { efectos: t.ef, regs: t.regs, fin: sigue }], false));
        }
        let cx = t.lee_ptr(Reg::RCX);
        let n = t.suma_ptr(cx, u64::MAX);
        t.pon_ptr(Reg::RCX, n);
        let fin = if matches!(m, M::Scasb | M::Cmpsb) {
            let z = t.actual(Reg::ZF);
            let sale = if i.has_repne_prefix() { z } else { t.g.no(z) };
            Fin::Rama { c: sale, si: Destino(i.next_ip(), 0), no: Destino(aqui, 0) }
        } else {
            Fin::Sigue(Destino(aqui, 0))
        };
        let cuerpo = Paso { efectos: t.ef, regs: t.regs, fin };
        let z = g.k(0, g.w(cx));
        let c = g.bin(B::Eq, cx, z);
        let cab = Paso { efectos: vec![], regs: vec![], fin: Fin::Rama { c, si: Destino(i.next_ip(), 0), no: Destino(aqui, 1) } };
        return Ok((vec![cab, cuerpo], false));
    }
    let fin = t.general()?.unwrap_or(sigue);
    Ok((vec![Paso { efectos: t.ef, regs: t.regs, fin }], t.ampliada))
}
