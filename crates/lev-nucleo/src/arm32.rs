//! Semántica de ARM de 32 bits (A32 y Thumb-2, hasta ARMv7 con división, VFPv4 y NEON). Decodificador propio.
//!
//! El bit 0 de toda dirección de código indica Thumb, como en BX: en `dir`, en los destinos y en LR.
//! Un bloque IT se traduce entero, como una sola instrucción con partes: a mitad de él no se puede saltar. También
//! las seguidas con la misma condición que mueven la pila (`addeq sp, sp, #16; popeq {r11, pc}`): por separado, tras
//! la primera no se sabría dónde queda. Y `mov lr, pc` con el salto que le sigue, que es una llamada.
//!
//! Registros: r0-r14 son `Reg::x`, con la mitad alta a cero (SP es `Reg::x(13)`); d0-d31, `d`; las
//! banderas N, Z, C y V son SF, ZF, CF y OF; GE y las banderas de FPSCR, `ge` y `fcc`.
//!
//! Supuestos: FPSCR = 0 salvo sus banderas (al más cercano, sin aplastar subnormales en VFP; NEON sí los
//! aplasta), sin observar Q (leerlo se rechaza) ni las banderas acumuladas, salvo con VMRS y VMSR (`ir::estado_fp`), sin fijar la carga útil de los
//! NaN, un solo hilo, y alineación donde la exige la instrucción (si no, el procesador falla). Lo que el
//! manual llama UNPREDICTABLE se rechaza.
use crate::arm64::{NoSoportada, Redondeo, T};
use crate::ir::*;

mod a32;
mod neon;
mod t32;
mod vfp;

type R<X> = Result<X, NoSoportada>;

/// d0-d31; q(n) son d(2n) y d(2n+1).
pub fn d(n: u32) -> Reg { Reg::v(n as u8 / 2, n & 1 == 1) }
/// GE0-GE3, que consulta SEL.
pub fn ge(n: u32) -> Reg { Reg::vacio(n as u8) }
/// N, Z, C y V de FPSCR.
pub fn fcc(n: u32) -> Reg { Reg::cc(n as u8) }

struct A<'a> {
    t: T<'a>,
    thumb: bool,
    en_it: bool,
    /// Dirección de la instrucción, sin el bit de Thumb.
    aqui: u64,
    largo: u64,
    fin: Option<Fin>,
}
impl<'a> std::ops::Deref for A<'a> {
    type Target = T<'a>;
    fn deref(&self) -> &T<'a> { &self.t }
}
impl std::ops::DerefMut for A<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.t }
}

const AND: u32 = 0;
const EOR: u32 = 1;
const SUB: u32 = 2;
const RSB: u32 = 3;
const ADD: u32 = 4;
const ADC: u32 = 5;
const SBC: u32 = 6;
const RSC: u32 = 7;
const TST: u32 = 8;
const TEQ: u32 = 9;
const CMP: u32 = 10;
const CMN: u32 = 11;
const ORR: u32 = 12;
const MOV: u32 = 13;
const BIC: u32 = 14;
const MVN: u32 = 15;
const ORN: u32 = 16;

/// Acceso a memoria de un registro: `carga`, ancho, signo; suma o resta; antes o después; actualiza la base.
#[derive(Clone, Copy)]
struct Acceso { carga: bool, w: u8, signo: bool, suma: bool, antes: bool, act: bool }

impl A<'_> {
    // Propias, y no las de `T`, para que sus argumentos puedan leer de `self`.
    fn k(&mut self, v: u64, w: u8) -> Id { self.t.k(v, w) }
    fn opk(&mut self, o: B, a: Id, k: u64) -> Id { self.t.opk(o, a, k) }
    fn pc(&self) -> u64 {
        (self.aqui + if self.thumb { 4 } else { 8 }) & 0xffff_ffff
    }
    fn sigue(&self) -> u64 {
        (self.aqui + self.largo) & 0xffff_ffff | self.thumb as u64
    }
    /// Registro de 32 bits; r15 es la dirección adelantada.
    fn r15(&mut self, n: u32) -> Id {
        if n == 15 {
            let v = self.pc();
            return self.k(v, 32);
        }
        self.x(n, 32)
    }
    fn r(&mut self, n: u32) -> R<Id> {
        self.exige(n != 15, "r15 donde no se admite")?;
        Ok(self.x(n, 32))
    }
    fn pr(&mut self, n: u32, v: Id) -> R<()> {
        self.exige(n != 15, "r15 donde no se admite")?;
        self.pon_x(n, v);
        Ok(())
    }
    /// Salto a un valor calculado; con `cambia`, el bit 0 elige el modo, y sin él sigue el actual.
    fn salta(&mut self, v: Id, cambia: bool, retorno: bool) {
        let v = if self.thumb && !cambia { self.opk(B::Or, v, 1) } else { v };
        let v = self.g.un(U::Zext, v, 64);
        self.fin = Some(if retorno { Fin::RetornaA(v) } else { Fin::Indirecto(v) });
    }
    fn destino(&self, d: u64, thumb: bool) -> Destino {
        Destino(d & 0xffff_fffe | thumb as u64, 0)
    }
    fn llama(&mut self, a: Id) {
        let vuelve = self.sigue();
        let v = self.k(vuelve, 32);
        self.pon_x(14, v);
        self.fin = Some(Fin::Llama { a, vuelve });
    }
    fn dir64(&mut self, d: Id) -> Id { self.g.un(U::Zext, d, 64) }
    fn bit(&mut self, a: Id, i: u64) -> Id {
        let v = self.opk(B::Shr, a, i);
        self.g.un(U::Trunc, v, 1)
    }
    fn parte(&mut self, a: Id, i: u64, w: u8) -> Id {
        let v = self.opk(B::Shr, a, i);
        self.g.un(U::Trunc, v, w)
    }
    /// Une dos mitades en un valor del doble de ancho.
    fn une(&mut self, bajo: Id, alto: Id) -> Id {
        let w = self.g.w(bajo);
        let (x, y) = (self.g.un(U::Zext, bajo, 2 * w), self.g.un(U::Zext, alto, 2 * w));
        let y = self.opk(B::Shl, y, w as u64);
        self.op(B::Or, x, y)
    }

    // ---- Operandos ----
    /// Desplazamiento por inmediato y acarreo que deja.
    fn desp_imm(&mut self, a: Id, tipo: u32, n: u32) -> (Id, Id) {
        let c = self.g.reg(Reg::CF);
        match (tipo, n) {
            (0, 0) => (a, c),
            (0, _) => (self.opk(B::Shl, a, n as u64), self.bit(a, 32 - n as u64)),
            (1, 0) => (self.k(0, 32), self.bit(a, 31)),
            (1, _) => (self.opk(B::Shr, a, n as u64), self.bit(a, n as u64 - 1)),
            (2, 0) => (self.opk(B::Sar, a, 31), self.bit(a, 31)),
            (2, _) => (self.opk(B::Sar, a, n as u64), self.bit(a, n as u64 - 1)),
            (_, 0) => {
                let (x, y) = (self.opk(B::Shr, a, 1), self.g.un(U::Zext, c, 32));
                let y = self.opk(B::Shl, y, 31);
                (self.op(B::Or, x, y), self.bit(a, 0))
            }
            _ => (self.rota(a, n), self.bit(a, n as u64 - 1)),
        }
    }
    fn rota(&mut self, a: Id, n: u32) -> Id {
        if n == 0 {
            return a;
        }
        let (x, y) = (self.opk(B::Shr, a, n as u64), self.opk(B::Shl, a, 32 - n as u64));
        self.op(B::Or, x, y)
    }
    /// Desplazamiento por el byte bajo de un registro.
    fn desp_reg(&mut self, a: Id, tipo: u32, s: Id) -> (Id, Id) {
        let c = self.g.reg(Reg::CF);
        let n = self.opk(B::And, s, 0xff);
        let nulo = self.cero(n);
        let n64 = self.g.un(U::Zext, n, 64);
        let (v, ac) = match tipo {
            0 => {
                let z = self.g.un(U::Zext, a, 64);
                let z = self.op(B::Shl, z, n64);
                (self.op(B::Shl, a, n), self.bit(z, 32))
            }
            1 | 2 => {
                let z = self.g.un(if tipo == 1 { U::Zext } else { U::Sext }, a, 64);
                let z = self.opk(B::Shl, z, 1);
                let o = if tipo == 1 { B::Shr } else { B::Sar };
                let z = self.op(o, z, n64);
                (self.op(o, a, n), self.bit(z, 0))
            }
            _ => {
                let m = self.opk(B::And, n, 31);
                let v = self.desplaza(3, a, m);
                (v, self.bit(v, 31))
            }
        };
        (v, self.g.si(nulo, c, ac))
    }

    // ---- Enteros ----
    /// Proceso de datos. `c` es el acarreo del operando, que solo usan las operaciones lógicas.
    fn dp(&mut self, op: u32, s: bool, rd: u32, rn: u32, b: Id, c: Id) -> R<()> {
        let compara = matches!(op, TST..=CMN);
        self.exige(!(s && rd == 15 && !compara), "retorno de excepción")?;
        let a = if op == MOV || op == MVN { b } else { self.r15(rn) };
        let cf = self.g.reg(Reg::CF);
        let v = match op {
            AND | TST => self.op(B::And, a, b),
            EOR | TEQ => self.op(B::Xor, a, b),
            SUB | CMP => self.resta(a, b, s),
            RSB => self.resta(b, a, s),
            ADD | CMN => self.suma(a, b, None, s),
            ADC => self.suma(a, b, Some(cf), s),
            SBC => { let n = self.g.un(U::Not, b, 32); self.suma(a, n, Some(cf), s) }
            RSC => { let n = self.g.un(U::Not, a, 32); self.suma(b, n, Some(cf), s) }
            ORR => self.op(B::Or, a, b),
            MOV => b,
            BIC => { let n = self.g.un(U::Not, b, 32); self.op(B::And, a, n) }
            MVN => self.g.un(U::Not, b, 32),
            _ => { let n = self.g.un(U::Not, b, 32); self.op(B::Or, a, n) }
        };
        if s && !matches!(op, SUB | CMP | RSB | ADD | CMN | ADC | SBC | RSC) {
            self.nz(v);
            self.pon(Reg::CF, c);
        }
        if compara {
            return Ok(());
        }
        if rd == 15 {
            let lr = self.x(14, 32);
            let cambia = !self.thumb;
            self.salta(v, cambia, op == MOV && b == lr);
            return Ok(());
        }
        self.pr(rd, v)
    }
    fn nz(&mut self, v: Id) {
        let (n, z) = (self.neg1(v), self.cero(v));
        self.pon(Reg::SF, n);
        self.pon(Reg::ZF, z);
    }
    /// MUL y, con `ra`, MLA.
    fn mul(&mut self, s: bool, rd: u32, rn: u32, rm: u32, ra: Option<u32>, resta: bool) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let mut v = self.op(B::Mul, a, b);
        if let Some(ra) = ra {
            let c = self.r(ra)?;
            v = self.op(if resta { B::Sub } else { B::Add }, c, v);
        }
        if s {
            self.nz(v);
        }
        self.pr(rd, v)
    }
    fn mul_larga(&mut self, signo: bool, acumula: bool, s: bool, lo: u32, hi: u32, rn: u32, rm: u32) -> R<()> {
        let o = if signo { U::Sext } else { U::Zext };
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let (a, b) = (self.g.un(o, a, 64), self.g.un(o, b, 64));
        let v = self.op(B::Mul, a, b);
        self.pon_larga(v, acumula, s, lo, hi)
    }
    fn pon_larga(&mut self, mut v: Id, acumula: bool, s: bool, lo: u32, hi: u32) -> R<()> {
        self.exige(lo != hi, "mismo destino dos veces")?;
        if acumula {
            let (x, y) = (self.r(lo)?, self.r(hi)?);
            let c = self.une(x, y);
            v = self.op(B::Add, v, c);
        }
        if s {
            self.nz(v);
        }
        let (x, y) = (self.g.un(U::Trunc, v, 32), self.parte(v, 32, 32));
        self.pr(lo, x)?;
        self.pr(hi, y)
    }
    fn umaal(&mut self, lo: u32, hi: u32, rn: u32, rm: u32) -> R<()> {
        let v = [self.r(rn)?, self.r(rm)?, self.r(lo)?, self.r(hi)?].map(|x| self.t.g.un(U::Zext, x, 64));
        let p = self.op(B::Mul, v[0], v[1]);
        let p = self.op(B::Add, p, v[2]);
        let p = self.op(B::Add, p, v[3]);
        self.pon_larga(p, false, false, lo, hi)
    }
    /// Mitad de 16 bits con signo, extendida a `w`.
    fn mitad16(&mut self, r: Id, alta: bool, w: u8) -> Id {
        let v = self.parte(r, 16 * alta as u64, 16);
        self.g.un(U::Sext, v, w)
    }
    /// SMULxy, SMLAxy y SMLALxy (con `lo` y `hi`).
    fn mul16(&mut self, rd: u32, rn: u32, rm: u32, x: bool, y: bool, ra: Option<u32>) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let (a, b) = (self.mitad16(a, x, 32), self.mitad16(b, y, 32));
        let mut v = self.op(B::Mul, a, b);
        if let Some(ra) = ra {
            let c = self.r(ra)?;
            v = self.op(B::Add, v, c);
        }
        self.pr(rd, v)
    }
    fn mul16_larga(&mut self, lo: u32, hi: u32, rn: u32, rm: u32, x: bool, y: bool) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let (a, b) = (self.mitad16(a, x, 64), self.mitad16(b, y, 64));
        let v = self.op(B::Mul, a, b);
        self.pon_larga(v, true, false, lo, hi)
    }
    /// SMULWy y SMLAWy: 32 bits altos de un producto de 48.
    fn mulw(&mut self, rd: u32, rn: u32, rm: u32, y: bool, ra: Option<u32>) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let (a, b) = (self.g.un(U::Sext, a, 64), self.mitad16(b, y, 64));
        let v = self.op(B::Mul, a, b);
        let mut v = self.parte(v, 16, 32);
        if let Some(ra) = ra {
            let c = self.r(ra)?;
            v = self.op(B::Add, v, c);
        }
        self.pr(rd, v)
    }
    /// Dos productos de 16 bits, sumados o restados, en 64.
    fn doble16(&mut self, rn: u32, rm: u32, cruza: bool, resta: bool) -> R<Id> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let (a0, a1, b0, b1) = (self.mitad16(a, false, 64), self.mitad16(a, true, 64), self.mitad16(b, cruza, 64), self.mitad16(b, !cruza, 64));
        let (x, y) = (self.op(B::Mul, a0, b0), self.op(B::Mul, a1, b1));
        Ok(self.op(if resta { B::Sub } else { B::Add }, x, y))
    }
    fn smlad(&mut self, rd: u32, rn: u32, rm: u32, ra: u32, cruza: bool, resta: bool) -> R<()> {
        let v = self.doble16(rn, rm, cruza, resta)?;
        let mut v = self.g.un(U::Trunc, v, 32);
        if ra != 15 {
            let c = self.r(ra)?;
            v = self.op(B::Add, v, c);
        }
        self.pr(rd, v)
    }
    /// SMMUL, SMMLA y SMMLS.
    fn smmla(&mut self, rd: u32, rn: u32, rm: u32, ra: u32, redondea: bool, resta: bool) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let (a, b) = (self.g.un(U::Sext, a, 64), self.g.un(U::Sext, b, 64));
        let mut v = self.op(B::Mul, a, b);
        if ra != 15 || resta {
            let c = self.r(ra)?;
            let z = self.k(0, 32);
            let c = self.une(z, c);
            v = self.op(if resta { B::Sub } else { B::Add }, c, v);
        }
        if redondea {
            v = self.opk(B::Add, v, 1 << 31);
        }
        let v = self.parte(v, 32, 32);
        self.pr(rd, v)
    }
    fn div(&mut self, rd: u32, rn: u32, rm: u32, signo: bool) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let v = self.divide(a, b, signo);
        self.pr(rd, v)
    }
    fn usada8(&mut self, rd: u32, rn: u32, rm: u32, ra: u32) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let mut v = if ra == 15 { self.k(0, 32) } else { self.r(ra)? };
        for i in 0..4 {
            let (x, y) = (self.parte(a, 8 * i, 8), self.parte(b, 8 * i, 8));
            let d = self.diferencia(x, y, true);
            let d = self.g.un(U::Zext, d, 32);
            v = self.op(B::Add, v, d);
        }
        self.pr(rd, v)
    }
    /// SXTB y familia: `tipo` 0 = dos bytes, 2 = byte, 3 = media palabra; `rn` = 15 si no se suma.
    fn extension(&mut self, tipo: u32, sin: bool, rd: u32, rn: u32, rm: u32, rot: u32) -> R<()> {
        let m = self.r(rm)?;
        let m = self.rota(m, 8 * rot);
        let o = if sin { U::Zext } else { U::Sext };
        if tipo == 0 {
            let mut v = [m; 2];
            for (i, v) in v.iter_mut().enumerate() {
                let x = self.parte(m, 16 * i as u64, 8);
                *v = self.g.un(o, x, 16);
                if rn != 15 {
                    let a = self.r(rn)?;
                    let a = self.parte(a, 16 * i as u64, 16);
                    *v = self.op(B::Add, *v, a);
                }
            }
            let v = self.une(v[0], v[1]);
            return self.pr(rd, v);
        }
        self.exige(tipo != 1, "sin asignar")?;
        let x = self.g.un(U::Trunc, m, if tipo == 2 { 8 } else { 16 });
        let mut v = self.g.un(o, x, 32);
        if rn != 15 {
            let a = self.r(rn)?;
            v = self.op(B::Add, v, a);
        }
        self.pr(rd, v)
    }
    /// REV, REV16, RBIT y REVSH, en el orden de Thumb.
    fn invierte(&mut self, o: u32, rd: u32, rm: u32) -> R<()> {
        let a = self.r(rm)?;
        let v = match o {
            0 => self.g.un(U::Bswap, a, 32),
            1 => self.invierte_bytes(a, 16),
            2 => self.invierte_bits(a),
            _ => {
                let x = self.g.un(U::Bswap, a, 32);
                self.opk(B::Sar, x, 16)
            }
        };
        self.pr(rd, v)
    }
    fn clz(&mut self, rd: u32, rm: u32) -> R<()> {
        let a = self.r(rm)?;
        let v = self.g.un(U::Clz, a, 32);
        self.pr(rd, v)
    }
    fn bfx(&mut self, rd: u32, rn: u32, lsb: u32, ancho: u32, sin: bool) -> R<()> {
        self.exige(lsb + ancho <= 32, "campo de bits fuera del registro")?;
        let a = self.r(rn)?;
        let v = self.opk(B::Shl, a, (32 - lsb - ancho) as u64);
        let v = self.opk(if sin { B::Shr } else { B::Sar }, v, (32 - ancho) as u64);
        self.pr(rd, v)
    }
    /// BFI, y BFC con `rn` = 15.
    fn bfi(&mut self, rd: u32, rn: u32, lsb: u32, msb: u32) -> R<()> {
        self.exige(msb >= lsb, "campo de bits fuera del registro")?;
        let m = masc((msb - lsb + 1) as u8) << lsb;
        let a = self.r(rd)?;
        let mut v = self.opk(B::And, a, !m & 0xffff_ffff);
        if rn != 15 {
            let n = self.r(rn)?;
            let n = self.opk(B::Shl, n, lsb as u64);
            let n = self.opk(B::And, n, m);
            v = self.op(B::Or, v, n);
        }
        self.pr(rd, v)
    }
    /// Recorta un valor con signo a [bajo, alto].
    fn recorta(&mut self, v: Id, bajo: i64, alto: i64) -> Id {
        let w = self.g.w(v);
        let (b, a) = (self.k(bajo as u64 & masc(w), w), self.k(alto as u64, w));
        let (x, y) = (self.op(B::Slt, v, b), self.op(B::Slt, a, v));
        let r = self.g.si(y, a, v);
        self.g.si(x, b, r)
    }
    /// SSAT, USAT y, con `partes`, SSAT16 y USAT16. `n` es el campo tal cual.
    fn sat(&mut self, rd: u32, v: Id, n: u32, sin: bool, partes: bool) -> R<()> {
        let (bajo, alto) = if sin { (0, (1i64 << n) - 1) } else { (-(1i64 << n), (1i64 << n) - 1) };
        let r = if partes {
            let (x, y) = (self.mitad16(v, false, 32), self.mitad16(v, true, 32));
            let (x, y) = (self.recorta(x, bajo, alto), self.recorta(y, bajo, alto));
            let (x, y) = (self.g.un(U::Trunc, x, 16), self.g.un(U::Trunc, y, 16));
            self.une(x, y)
        } else {
            self.recorta(v, bajo, alto)
        };
        self.pr(rd, r)
    }
    /// QADD, QSUB, QDADD y QDSUB (bits: 0 = resta, 1 = dobla).
    fn qadd(&mut self, o: u32, rd: u32, rm: u32, rn: u32) -> R<()> {
        let (a, mut b) = (self.r(rm)?, self.r(rn)?);
        if o & 2 != 0 {
            b = self.satura_suma(b, b, false);
        }
        let v = if o & 1 == 0 { self.satura_suma(a, b, false) } else { self.satura_resta(a, b, false) };
        self.pr(rd, v)
    }
    fn pkh(&mut self, rd: u32, rn: u32, rm: u32, tb: bool, n: u32) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let (b, _) = self.desp_imm(b, 2 * tb as u32, n);
        let (bajo, alto) = if tb { (b, a) } else { (a, b) };
        let (x, y) = (self.opk(B::And, bajo, 0xffff), self.opk(B::And, alto, 0xffff_0000));
        let v = self.op(B::Or, x, y);
        self.pr(rd, v)
    }
    fn sel(&mut self, rd: u32, rn: u32, rm: u32) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let mut v = self.k(0, 32);
        for i in 0..4 {
            let c = self.g.reg(ge(i));
            let m = 0xffu64 << (8 * i);
            let (x, y) = (self.opk(B::And, a, m), self.opk(B::And, b, m));
            let z = self.g.si(c, x, y);
            v = self.op(B::Or, v, z);
        }
        self.pr(rd, v)
    }
    /// Suma y resta por partes. `modo`: 0 normal, 1 satura, 2 mitad. `o`: 0 ADD16, 1 ASX, 2 SAX, 3 SUB16, 4 ADD8, 7 SUB8.
    fn paralela(&mut self, modo: u32, sin: bool, o: u32, rd: u32, rn: u32, rm: u32) -> R<()> {
        let (a, b) = (self.r(rn)?, self.r(rm)?);
        let e = if o >= 4 { 8u8 } else { 16 };
        let n = 32 / e as u32;
        let mut r = self.k(0, 32);
        for i in 0..n {
            let cruza = o == 1 || o == 2;
            let resta = match o { 0 | 4 => false, 3 | 7 => true, 1 => i == 0, _ => i == 1 };
            let j = if cruza { 1 - i } else { i };
            let (x, y) = (self.parte(a, (i * e as u32) as u64, e), self.parte(b, (j * e as u32) as u64, e));
            let v = if modo == 1 {
                if resta { self.satura_resta(x, y, sin) } else { self.satura_suma(x, y, sin) }
            } else {
                let ex = if sin { U::Zext } else { U::Sext };
                let (x, y) = (self.g.un(ex, x, 32), self.g.un(ex, y, 32));
                let v = self.op(if resta { B::Sub } else { B::Add }, x, y);
                if modo == 2 {
                    self.parte(v, 1, e)
                } else {
                    let c = if sin && !resta { self.bit(v, e as u64) } else { let m = self.neg1(v); self.g.no(m) };
                    for q in 0..e as u32 / 8 {
                        self.pon(ge(i * e as u32 / 8 + q), c);
                    }
                    self.g.un(U::Trunc, v, e)
                }
            };
            let v = self.g.un(U::Zext, v, 32);
            let v = self.opk(B::Shl, v, (i * e as u32) as u64);
            r = self.op(B::Or, r, v);
        }
        self.pr(rd, r)
    }
    fn movt(&mut self, rd: u32, imm: u32) -> R<()> {
        let a = self.r(rd)?;
        let v = self.opk(B::And, a, 0xffff);
        let v = self.opk(B::Or, v, (imm as u64) << 16);
        self.pr(rd, v)
    }

    // ---- Memoria ----
    fn mas(&mut self, a: Id, k: i64) -> Id { self.opk(B::Add, a, k as u64 & 0xffff_ffff) }
    fn lee(&mut self, d: Id, w: u8) -> Id {
        let d = self.dir64(d);
        self.lee_mem(d, w)
    }
    fn escribe(&mut self, d: Id, v: Id) {
        let d = self.dir64(d);
        self.guarda(d, v);
    }
    fn accede(&mut self, a: Acceso, rt: u32, rn: u32, off: Id) -> R<()> {
        self.exige(!a.act || rn != 15 && rn != rt, "base sin valor definido")?;
        let base = if rn == 15 { let p = self.pc() & !3; self.k(p, 32) } else { self.x(rn, 32) };
        let nueva = self.op(if a.suma { B::Add } else { B::Sub }, base, off);
        let d = if a.antes { nueva } else { base };
        if a.carga {
            let v = self.lee(d, a.w);
            if rt == 15 {
                self.exige(a.w == 32, "r15 donde no se admite")?;
                self.salta(v, true, a.act && rn == 13);
            } else {
                let v = self.g.un(if a.signo { U::Sext } else { U::Zext }, v, 32);
                self.pr(rt, v)?;
            }
        } else {
            self.exige(rt != 15 || a.w == 32 && !self.thumb, "r15 donde no se admite")?;
            let v = self.r15(rt);
            let v = self.g.un(U::Trunc, v, a.w);
            self.escribe(d, v);
        }
        if a.act { self.pr(rn, nueva) } else { Ok(()) }
    }
    fn accede_par(&mut self, a: Acceso, rt: u32, rt2: u32, rn: u32, off: Id) -> R<()> {
        self.exige(!a.act || rn != 15 && rn != rt && rn != rt2, "base sin valor definido")?;
        self.exige(rt != 15 && rt2 != 15 && !(a.carga && rt == rt2), "registros de la pareja")?;
        let base = if rn == 15 { let p = self.pc() & !3; self.k(p, 32) } else { self.x(rn, 32) };
        let nueva = self.op(if a.suma { B::Add } else { B::Sub }, base, off);
        let d = if a.antes { nueva } else { base };
        let d4 = self.mas(d, 4);
        for (d, r) in [(d, rt), (d4, rt2)] {
            if a.carga {
                let v = self.lee(d, 32);
                self.pr(r, v)?;
            } else {
                let v = self.r(r)?;
                self.escribe(d, v);
            }
        }
        if a.act { self.pr(rn, nueva) } else { Ok(()) }
    }
    /// LDM y STM: hacia arriba o abajo, antes o después.
    fn multiple(&mut self, carga: bool, sube: bool, antes: bool, act: bool, rn: u32, lista: u32) -> R<()> {
        let n = lista.count_ones() as i64;
        self.exige(rn != 15 && n > 0, "lista o base sin definir")?;
        if act && lista >> rn & 1 == 1 {
            // Solo se define guardar la base, y si es el primer registro.
            self.exige(!carga && lista.trailing_zeros() == rn, "base sin valor definido")?;
        }
        let base = self.x(rn, 32);
        let mut k = match (sube, antes) { (true, false) => 0, (true, true) => 4, (false, true) => -4 * n, _ => 4 - 4 * n };
        for i in (0..16).filter(|i| lista >> i & 1 == 1) {
            let d = self.mas(base, k);
            k += 4;
            if carga {
                let v = self.lee(d, 32);
                if i == 15 {
                    self.salta(v, true, rn == 13 && act);
                } else {
                    self.pon_x(i, v);
                }
            } else {
                self.exige(i != 15 || !self.thumb, "r15 donde no se admite")?;
                let v = self.r15(i);
                self.escribe(d, v);
            }
        }
        if act {
            let v = self.mas(base, if sube { 4 * n } else { -4 * n });
            self.pr(rn, v)?;
        }
        Ok(())
    }
    /// LDREX, LDAEX, LDA y sus anchos; `rt2` solo con 64 bits.
    fn carga_excl(&mut self, w: u8, rt: u32, rt2: u32, rn: u32, k: u32, excl: bool) -> R<()> {
        let b = self.r(rn)?;
        let d = self.mas(b, k as i64);
        let d = self.dir64(d);
        let v = self.lee_mem(d, w);
        if w == 64 {
            self.exige(rt != rt2, "registros de la pareja")?;
            let (x, y) = (self.g.un(U::Trunc, v, 32), self.parte(v, 32, 32));
            self.pr(rt, x)?;
            self.pr(rt2, y)?;
        } else {
            let v = self.g.un(U::Zext, v, 32);
            self.pr(rt, v)?;
        }
        if excl {
            let tam = self.k(w as u64 / 8, 64);
            self.pon(Reg::MON_DIR, d);
            self.pon(Reg::MON_TAM, tam);
        }
        Ok(())
    }
    /// STREX y sus variantes; sin `rd`, STL.
    fn guarda_excl(&mut self, w: u8, rd: Option<u32>, rt: u32, rt2: u32, rn: u32, k: u32) -> R<()> {
        let b = self.r(rn)?;
        let d = self.mas(b, k as i64);
        let d = self.dir64(d);
        let x = self.r(rt)?;
        let v = if w == 64 { let y = self.r(rt2)?; self.une(x, y) } else { self.g.un(U::Trunc, x, w) };
        let Some(rd) = rd else {
            self.guarda(d, v);
            return Ok(());
        };
        self.exige(rd != rn && rd != rt && (w != 64 || rd != rt2), "estado sobre un operando")?;
        let (md, mt) = (self.g.reg(Reg::MON_DIR), self.g.reg(Reg::MON_TAM));
        let (x, y) = (self.op(B::Eq, md, d), self.opk(B::Eq, mt, w as u64 / 8));
        let c = self.op(B::And, x, y);
        let ant = self.lee_mem(d, w);
        let v = self.g.si(c, v, ant);
        self.guarda(d, v);
        let f = self.g.no(c);
        let f = self.g.un(U::Zext, f, 32);
        self.pr(rd, f)?;
        self.clrex();
        Ok(())
    }
    fn clrex(&mut self) {
        let z = self.k(0, 64);
        self.pon(Reg::MON_TAM, z);
    }
}

/// Partes de una instrucción: con condición, o se eligen los registros o se salta por encima.
fn condiciona(g: &mut Grafo, c: Option<Id>, efectos: Vec<Efecto>, regs: Vec<(Reg, Id)>, fin: Option<Fin>, dir: u64, sigue: Destino, pasos: &mut Vec<Paso>) {
    let ir = Fin::Sigue(sigue);
    match c {
        None => pasos.push(Paso { efectos, regs, fin: fin.unwrap_or(ir) }),
        Some(c) if efectos.is_empty() && fin.is_none() => {
            let regs = regs.into_iter().map(|(r, v)| { let a = g.reg(r); (r, g.si(c, v, a)) }).collect();
            pasos.push(Paso { efectos, regs, fin: ir });
        }
        Some(c) => {
            let cuerpo = Destino(dir, pasos.len() as u8 + 1);
            pasos.push(Paso { efectos: vec![], regs: vec![], fin: Fin::Rama { c, si: cuerpo, no: sigue } });
            pasos.push(Paso { efectos, regs, fin: fin.unwrap_or(ir) });
        }
    }
}

fn media(b: &[u8], i: usize) -> Option<u32> {
    Some(u16::from_le_bytes([*b.get(i)?, *b.get(i + 1)?]) as u32)
}
fn es_larga(h: u32) -> bool { h >> 11 >= 0x1d }
/// Palabra de Thumb en `i` (la primera mitad arriba si es de 32 bits) y bytes que ocupa.
fn palabra_t(b: &[u8], i: usize) -> Option<(u32, usize)> {
    let h = media(b, i)?;
    if es_larga(h) { Some((h << 16 | media(b, i + 2)?, 4)) } else { Some((h, 2)) }
}
/// Condición y máscara de IT, si lo es.
fn es_it(h: u32) -> Option<(u32, u32)> {
    (h >> 8 == 0xbf && h & 15 != 0).then_some((h >> 4 & 15, h & 15))
}

/// ¿Es `add sp, sp, #n`, `pop` o `vpop` de A32 con condición, sin saltar?
fn mueve_pila(p: u32) -> bool {
    p >> 28 < 14 && (p & 0x0fff_f000 == 0x028d_d000 || p & 0x0fff_8000 == 0x08bd_0000 || p & 0x0fbf_0e00 == 0x0cbd_0a00)
}
/// `mov lr, pc` deja la dirección que sigue al salto de detrás (`b`, `bx r`, `mov pc, r` o `ldr pc, …`): es una llamada.
fn llama_a_mano(p: u32, q: u32) -> bool {
    p == 0xe1a0_e00f && (q >> 24 == 0xea || q & 0xffff_fff0 == 0xe12f_ff10 || q & 0xffff_fff0 == 0xe1a0_f000 || q & 0xfc10_f000 == 0xe410_f000) && q & 0x0fff_ffff != 0x012f_ff1e
}
/// Bytes de la instrucción (o del bloque IT entero) que empieza en `bytes`; `None` si están incompletos.
pub fn largo(dir: u64, bytes: &[u8]) -> Option<u8> {
    if dir & 1 == 0 {
        let p = |k: usize| bytes.get(4 * k..4 * k + 4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
        let mut n = 1;
        let mut esta = p(0)?;
        if p(1).is_some_and(|q| llama_a_mano(esta, q)) {
            return Some(8);
        }
        while let Some(q) = p(n).filter(|q| n < 4 && mueve_pila(esta) && q >> 28 == esta >> 28) {
            esta = q;
            n += 1;
        }
        return Some(4 * n as u8);
    }
    let (h, mut n) = palabra_t(bytes, 0)?;
    if n == 2 {
        if let Some((_, m)) = es_it(h) {
            for _ in 0..4 - m.trailing_zeros() {
                n += palabra_t(bytes, n)?.1;
            }
        }
    }
    Some(n as u8)
}

/// Primera parte de varias instrucciones con una sola condición: si no se cumple, se saltan todas.
fn entrada(g: &mut Grafo, pasos: &mut Vec<Paso>, cond: u32, dir: u64, sigue: u64) {
    let mut a = A { t: T::nueva(g, dir & 0xffff_fffe, 0), thumb: false, en_it: false, aqui: 0, largo: 0, fin: None };
    let c = a.condicion(cond);
    pasos.push(Paso { efectos: vec![], regs: vec![], fin: Fin::Rama { c, si: Destino(dir & 0xffff_ffff, 1), no: Destino(sigue & 0xffff_ffff, 0) } });
}
/// ¿Alguna del bloque, sin ser la última, mueve la pila (`add sp, #n`, `pop` o `vpop`), y todas esas dejan las banderas?
fn it_pila(b: &[u8], cuantas: u32) -> bool {
    let (mut i, mut hay) = (2, false);
    for _ in 1..cuantas {
        let Some((p, n)) = palabra_t(b, i) else { return false };
        let mueve = if n == 2 { p >> 7 == 0x160 || p >> 8 == 0xbc } else { matches!(p & 0xffff_8000, 0xf10d_0000 | 0xe8bd_0000) && (p >> 16 == 0xe8bd || p >> 8 & 15 == 13) || p & 0xffbf_0e00 == 0xecbd_0a00 };
        // CMP, CMN y TST de 16 bits cambian las banderas aun dentro del bloque, y las largas, si llevan S.
        if !mueve && (n == 4 || p >> 11 == 5 || matches!(p >> 6, 0x108 | 0x10a | 0x10b) || p >> 8 == 0x45) {
            return false;
        }
        hay |= mueve;
        i += n;
    }
    hay
}

/// Traduce la instrucción de `bytes`, que está en `dir` (bit 0 a uno: Thumb).
pub fn traducir(g: &mut Grafo, dir: u64, bytes: &[u8]) -> R<Vec<Paso>> {
    let total = largo(dir, bytes).ok_or(NoSoportada(0, "instrucción incompleta"))? as u64;
    let base = dir & 0xffff_fffe;
    let (mut pasos, mut fundida) = (vec![], false);
    let mut una = |g: &mut Grafo, pasos: &mut Vec<Paso>, aqui: u64, p: u32, largo: u64, cond: Option<u32>, sigue: Option<()>, dentro: bool| -> R<()> {
        let thumb = dir & 1 == 1;
        let mut a = A { t: T::nueva(g, aqui, p), thumb, en_it: cond.is_some(), aqui, largo, fin: None };
        let propia = if !thumb { a.a32()? } else if largo == 4 { a.t32()? } else { a.t16()? };
        let cond = cond.or(propia).filter(|c| *c < 14);
        let c = cond.filter(|_| !dentro).map(|c| a.condicion(c));
        fundida |= a.t.fundida;
        let (ef, regs, fin) = (a.t.ef, a.t.regs, a.fin);
        // El siguiente dentro del bloque es la parte que se añadirá después.
        let partes = if c.is_some() && !(ef.is_empty() && fin.is_none()) { 2 } else { 1 };
        let sigue = match sigue {
            Some(()) => Destino(dir & 0xffff_ffff, pasos.len() as u8 + partes),
            None => Destino((base + total) & 0xffff_ffff | thumb as u64, 0),
        };
        condiciona(g, c, ef, regs, fin, dir & 0xffff_ffff, sigue, pasos);
        Ok(())
    };
    if dir & 1 == 0 {
        if dir & 2 != 0 {
            return Err(NoSoportada(0, "dirección sin alinear"));
        }
        let p = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        if total == 4 {
            una(g, &mut pasos, base, p, 4, None, None, false)?;
        } else if p == 0xe1a0_e00f {
            let q = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
            una(g, &mut pasos, base + 4, q, 4, None, None, true)?;
            let vuelve = (base + 8) & 0xffff_ffff;
            let lr = g.k(vuelve, 64);
            if let Some(u) = pasos.last_mut() {
                let a = match u.fin { Fin::Sigue(d) => g.k(d.0, 64), Fin::Indirecto(a) | Fin::RetornaA(a) => a, _ => return Err(NoSoportada(q, "salto tras MOV LR, PC")) };
                u.regs.retain(|x| x.0 != Reg::x(14));
                u.regs.push((Reg::x(14), lr));
                u.fin = Fin::Llama { a, vuelve };
            }
        } else {
            entrada(g, &mut pasos, p >> 28, dir, base + total);
            for k in (0..total).step_by(4) {
                let b = &bytes[k as usize..];
                una(g, &mut pasos, base + k, u32::from_le_bytes([b[0], b[1], b[2], b[3]]), 4, None, (k + 4 < total).then_some(()), true)?;
            }
        }
    } else {
        let falta = NoSoportada(0, "instrucción incompleta");
        let (p, n) = palabra_t(bytes, 0).ok_or(falta)?;
        if let (2, Some((c, m))) = (n, es_it(p)) {
            let cuantas = 4 - m.trailing_zeros();
            if c == 15 || c == 14 && m.count_ones() != 1 {
                return Err(NoSoportada(p, "bloque IT sin definir"));
            }
            let mut i = 2;
            // Con una sola condición, y si solo la última puede cambiar las banderas, se salta por encima de todas.
            let solo = c < 14 && (0..cuantas - 1).all(|j| m >> (3 - j) & 1 == c & 1);
            let solo = solo && cuantas > 1 && it_pila(bytes, cuantas);
            if solo {
                entrada(g, &mut pasos, c, dir, base + total | 1);
            }
            for j in 0..cuantas {
                let (q, n) = palabra_t(bytes, i).ok_or(falta)?;
                // El bit bajo de la condición de cada una está en la máscara.
                let cj = if j == 0 { c } else { c & 14 | m >> (4 - j) & 1 };
                let ultima = j + 1 == cuantas;
                una(g, &mut pasos, base + i as u64, q, n as u64, Some(cj), (!ultima).then_some(()), solo)?;
                let salta = pasos.last().is_some_and(|p| !matches!(p.fin, Fin::Sigue(_)));
                if salta && !ultima {
                    return Err(NoSoportada(q, "salto dentro de un bloque IT"));
                }
                i += n;
            }
        } else {
            una(g, &mut pasos, base, p, n as u64, None, None, false)?;
        }
    }
    if fundida && !cfg!(feature = "ampliado") {
        return Err(NoSoportada(0, "producto y suma fundidos: exige la característica «ampliado»"));
    }
    Ok(pasos)
}
/// Inmediato de doce bits de las operaciones de Thumb-2.
pub(crate) fn expande(i: u32) -> u32 {
    let b = i & 0xff;
    match i >> 8 {
        0 => b,
        1 => b << 16 | b,
        2 => b << 24 | b << 8,
        3 => b * 0x0101_0101,
        _ => (0x80 | b).rotate_right(i >> 7),
    }
}
