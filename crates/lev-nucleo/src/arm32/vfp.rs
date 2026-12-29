//! Coma flotante escalar (VFP) y transferencias con registros generales. Mismos campos en A32 y Thumb.
use super::*;

/// Constante de 8 bits de VMOV.
pub(super) fn constante(i: u32, w: u8) -> u64 {
    let (s, b, r) = ((i >> 7 & 1) as u64, (i >> 6 & 1) as u64, (i & 0x3f) as u64);
    if w == 32 {
        s << 31 | (1 ^ b) << 30 | (b * 0x1f) << 25 | r << 19
    } else {
        s << 63 | (1 ^ b) << 62 | (b * 0xff) << 54 | r << 48
    }
}

/// Bits de FPSCR que no son banderas ni están reservados.
const RESTO_FPSCR: u64 = 0x0ff7_9f9f;

impl A<'_> {
    /// Número de registro real: el bit suelto va arriba si es doble y abajo si es simple.
    fn nf(&self, hi: u32, bit: u32, w: u8) -> u32 {
        let (v, x) = (self.c(hi, hi - 3), self.c(bit, bit));
        if w == 64 { x << 4 | v } else { v << 1 | x }
    }
    fn s(&mut self, n: u32) -> Id {
        let v = self.g.reg(d(n / 2));
        self.parte(v, 32 * (n as u64 & 1), 32)
    }
    fn pon_s(&mut self, n: u32, v: Id) {
        let r = d(n / 2);
        // Varias escrituras a mitades del mismo registro se acumulan.
        let a = match self.regs.iter().find(|x| x.0 == r) { Some(x) => x.1, None => self.g.reg(r) };
        let k = 32 * (n as u64 & 1);
        let a = self.opk(B::And, a, !(0xffff_ffff << k));
        let v = self.g.un(U::Zext, v, 64);
        let v = self.opk(B::Shl, v, k);
        let v = self.op(B::Or, a, v);
        self.pon(r, v);
    }
    fn f(&mut self, n: u32, w: u8) -> Id {
        if w == 64 { self.g.reg(d(n)) } else { self.s(n) }
    }
    fn pon_f(&mut self, n: u32, v: Id) {
        if self.g.w(v) == 64 { self.pon(d(n), v) } else { self.pon_s(n, v) }
    }

    pub(super) fn coprocesador(&mut self) -> R<()> {
        let v8 = self.c(31, 28) == 15;
        match self.c(11, 8) {
            10 | 11 => {}
            9 => return self.no("media precisión"),
            15 if !v8 && self.c(27, 24) == 14 && self.b(4) => return self.cp15(),
            _ => return self.no("coprocesador"),
        }
        let w = if self.b(8) { 64 } else { 32 };
        if !self.b(25) {
            self.exige(!v8, "sin asignar")?;
            return self.memoria_f(w);
        }
        match (self.b(4), v8) {
            (true, false) => self.transferencia(),
            (true, true) => self.no("sin asignar"),
            (false, false) => self.calculo(w),
            (false, true) => self.calculo_v8(w),
        }
    }
    fn cp15(&mut self) -> R<()> {
        // Registro del hilo de solo lectura, y barreras al modo antiguo.
        match self.p & 0x0fff_0fff {
            0x0e1d_0f70 => {
                let v = self.g.reg(Reg::TPIDR);
                let v = self.g.un(U::Trunc, v, 32);
                self.pr(self.c(15, 12), v)
            }
            0x0e07_0fba | 0x0e07_0f9a | 0x0e07_0f95 => Ok(()),
            _ => self.no("registro de sistema"),
        }
    }
    fn memoria_f(&mut self, w: u8) -> R<()> {
        let (rn, i, carga, sube, act) = (self.c(19, 16), self.c(7, 0), self.b(20), self.b(23), self.b(21));
        if self.c(24, 21) == 2 {
            return self.dos_generales(w);
        }
        self.exige(self.c(24, 21) != 0, "sin asignar")?;
        let n = self.nf(15, 22, w);
        let base = if rn == 15 { let p = self.pc() & !3; self.k(p, 32) } else { self.x(rn, 32) };
        if self.b(24) && !act {
            let a = self.mas(base, if sube { 4 * i as i64 } else { -4 * (i as i64) });
            return self.mueve_f(a, n, w, carga);
        }
        // P y U: antes y hacia abajo con actualización, o después y hacia arriba.
        self.exige(self.b(24) != sube, "sin asignar")?;
        // Con cuenta impar es FLDMX, en desuso.
        let m = if w == 64 { self.exige(i & 1 == 0, "FLDMX o FSTMX")?; i / 2 } else { i };
        self.exige(m > 0 && n + m <= 32 && (w == 32 || m <= 16) && (rn != 15 || !act && !self.thumb), "lista sin definir")?;
        let base = if rn == 15 { let p = self.pc(); self.k(p, 32) } else { base };
        let ini = if sube { base } else { self.mas(base, -4 * (i as i64)) };
        for j in 0..m {
            let a = self.mas(ini, (j * w as u32 / 8) as i64);
            self.mueve_f(a, n + j, w, carga)?;
        }
        if act {
            let v = if sube { self.mas(base, 4 * i as i64) } else { ini };
            self.pr(rn, v)?;
        }
        Ok(())
    }
    fn mueve_f(&mut self, a: Id, n: u32, w: u8, carga: bool) -> R<()> {
        if carga {
            let v = self.lee(a, w);
            self.pon_f(n, v);
        } else {
            let v = self.f(n, w);
            self.escribe(a, v);
        }
        Ok(())
    }
    /// VMOV entre dos registros generales y uno doble o dos simples seguidos.
    fn dos_generales(&mut self, w: u8) -> R<()> {
        self.exige(self.b(22) && self.c(7, 6) == 0 && self.b(4), "sin asignar")?;
        let (r, r2, m) = (self.c(15, 12), self.c(19, 16), self.nf(3, 5, w));
        self.exige(w == 64 || m < 31, "registro fuera de rango")?;
        if self.b(20) {
            self.exige(r != r2, "mismo destino dos veces")?;
            let (x, y) = if w == 64 { let v = self.f(m, 64); (self.g.un(U::Trunc, v, 32), self.parte(v, 32, 32)) } else { (self.s(m), self.s(m + 1)) };
            self.pr(r, x)?;
            return self.pr(r2, y);
        }
        let (x, y) = (self.r(r)?, self.r(r2)?);
        if w == 64 {
            let v = self.une(x, y);
            self.pon(d(m), v);
        } else {
            self.pon_s(m, x);
            self.pon_s(m + 1, y);
        }
        Ok(())
    }
    fn transferencia(&mut self) -> R<()> {
        let (rt, carga, o) = (self.c(15, 12), self.b(20), self.c(23, 21));
        if !self.b(8) {
            self.exige(self.c(3, 0) == 0 && self.c(6, 5) == 0, "campo reservado")?;
            if o == 7 {
                self.exige(!self.b(7), "campo reservado")?;
                self.exige(self.c(19, 16) == 1, "otro registro de coma flotante")?;
                if rt != 15 {
                    // Las banderas van en sus registros; el resto, en la palabra de estado.
                    if carga {
                        let v = self.lee_estado(32);
                        let mut v = self.opk(B::And, v, RESTO_FPSCR);
                        for i in 0..4 {
                            let f = self.g.reg(fcc(i));
                            let f = self.g.un(U::Zext, f, 32);
                            let f = self.opk(B::Shl, f, 31 - i as u64);
                            v = self.op(B::Or, v, f);
                        }
                        return self.pr(rt, v);
                    }
                    let v = self.x(rt, 32);
                    for i in 0..4 {
                        let f = self.opk(B::Shr, v, 31 - i as u64);
                        let f = self.g.un(U::Trunc, f, 1);
                        self.pon(fcc(i), f);
                    }
                    let v = self.opk(B::And, v, RESTO_FPSCR);
                    self.pon_estado(32, v);
                    return Ok(());
                }
                self.exige(carga, "registro 15 como origen")?;
                for (i, r) in [Reg::SF, Reg::ZF, Reg::CF, Reg::OF].into_iter().enumerate() {
                    let v = self.g.reg(fcc(i as u32));
                    self.pon(r, v);
                }
                return Ok(());
            }
            self.exige(o == 0, "media precisión o sin asignar")?;
            let n = self.nf(19, 7, 32);
            if carga {
                let v = self.s(n);
                return self.pr(rt, v);
            }
            let v = self.r(rt)?;
            self.pon_s(n, v);
            return Ok(());
        }
        self.exige(self.c(3, 0) == 0, "campo reservado")?;
        let n = self.nf(19, 7, 64);
        let (o1, o2) = (self.c(22, 21), self.c(6, 5));
        if self.b(23) && !carga {
            // VDUP desde un registro general.
            self.exige(o2 & 2 == 0 && !(self.b(22) && self.b(5)), "sin asignar")?;
            let e = if self.b(22) { 8 } else if self.b(5) { 16 } else { 32 };
            self.exige(!self.b(21) || n & 1 == 0, "registro Q impar")?;
            let v = self.r(rt)?;
            let v = self.g.un(U::Trunc, v, e);
            let v = self.repite(v);
            for i in 0..=self.c(21, 21) {
                self.pon(d(n + i), v);
            }
            return Ok(());
        }
        let (e, i) = match (o1, o2) {
            (2.., _) => (8u8, (o1 & 1) << 2 | o2),
            (_, 1 | 3) => (16, (o1 & 1) << 1 | o2 >> 1),
            (_, 0) => (32, o1 & 1),
            _ => return self.no("sin asignar"),
        };
        let (a, k) = (self.g.reg(d(n)), (i * e as u32) as u64);
        if carga {
            self.exige(e != 32 || !self.b(23), "sin asignar")?;
            let v = self.parte(a, k, e);
            let o = if self.b(23) { U::Zext } else { U::Sext };
            let v = self.g.un(o, v, 32);
            return self.pr(rt, v);
        }
        let v = self.r(rt)?;
        let v = self.g.un(U::Trunc, v, e);
        let v = self.cambia(a, k, v);
        self.pon(d(n), v);
        Ok(())
    }
    /// `a` con los bits desde `k` cambiados por `v`.
    pub(super) fn cambia(&mut self, a: Id, k: u64, v: Id) -> Id {
        let m = masc(self.g.w(v)) << k;
        let a = self.opk(B::And, a, !m);
        let v = self.g.un(U::Zext, v, 64);
        let v = self.opk(B::Shl, v, k);
        self.op(B::Or, a, v)
    }
    /// 64 bits con copias de `v`.
    pub(super) fn repite(&mut self, v: Id) -> Id {
        let n = 64 / self.g.w(v) as usize;
        self.junta(&vec![v; n])
    }
    fn calculo(&mut self, w: u8) -> R<()> {
        let (nd, nn, nm, op) = (self.nf(15, 22, w), self.nf(19, 7, w), self.nf(3, 5, w), self.b(6));
        let o = self.c(23, 23) << 2 | self.c(21, 20);
        if o == 7 {
            return self.otros(w);
        }
        let (mut a, b, mut c) = (self.f(nn, w), self.f(nm, w), self.f(nd, w));
        let v = match o {
            0 | 1 => {
                // VMLA, VMLS, VNMLS y VNMLA: dos redondeos.
                let mut p = self.op(B::FMul, a, b);
                if op { p = self.fneg(p); }
                if o == 1 { c = self.fneg(c); }
                self.op(B::FAdd, c, p)
            }
            2 => { let p = self.op(B::FMul, a, b); if op { self.fneg(p) } else { p } }
            3 => self.op(if op { B::FSub } else { B::FAdd }, a, b),
            4 => { self.exige(!op, "sin asignar")?; self.op(B::FDiv, a, b) }
            _ => {
                if op { a = self.fneg(a); }
                if o == 5 { c = self.fneg(c); }
                self.fma(a, b, c)
            }
        };
        self.pon_f(nd, v);
        Ok(())
    }
    fn otros(&mut self, w: u8) -> R<()> {
        let (nd, nm, o, t) = (self.nf(15, 22, w), self.nf(3, 5, w), self.c(19, 16), self.b(7));
        if !self.b(6) {
            self.exige(self.c(7, 4) == 0, "campo reservado")?;
            let v = self.k(constante(o << 4 | self.c(3, 0), w), w);
            self.pon_f(nd, v);
            return Ok(());
        }
        let v = match (o, t) {
            (0, false) => self.f(nm, w),
            (0, true) => { let a = self.f(nm, w); self.fabs(a) }
            (1, false) => { let a = self.f(nm, w); self.fneg(a) }
            (1, true) => { let a = self.f(nm, w); self.g.un(U::FSqrt, a, w) }
            (4 | 5, _) => {
                let a = self.f(nd, w);
                let b = if o == 4 { self.f(nm, w) } else { self.exige(self.c(3, 0) == 0 && !self.b(5), "campo reservado")?; self.k(0, w) };
                let (n, z, v) = (self.op(B::FLt, a, b), self.op(B::FEq, a, b), self.op(B::FDesord, a, b));
                let c = self.g.no(n);
                for (i, x) in [n, z, c, v].into_iter().enumerate() {
                    self.pon(fcc(i as u32), x);
                }
                return Ok(());
            }
            (6, _) | (7, false) => {
                let a = self.f(nm, w);
                self.redondea(a, if o == 6 && t { Redondeo::Cero } else { Redondeo::Par })
            }
            (7, true) => {
                let a = self.f(nm, w);
                let (nd, w2) = (self.nf(15, 22, 96 - w), 96 - w);
                let v = self.g.un(U::FConv, a, w2);
                self.pon_f(nd, v);
                return Ok(());
            }
            (8, _) => { let nm = self.nf(3, 5, 32); let a = self.s(nm); self.de_entero(a, w, t) }
            (12 | 13, _) => {
                let a = self.f(nm, w);
                let v = self.a_entero(a, 32, o == 13, if t { Redondeo::Cero } else { Redondeo::Par });
                let nd = self.nf(15, 22, 32);
                self.pon_s(nd, v);
                return Ok(());
            }
            (10 | 11 | 14 | 15, _) => {
                let (n, sin) = (if t { 32u8 } else { 16 }, o & 1 == 1);
                let k = n as i32 - (self.c(3, 0) << 1 | self.c(5, 5)) as i32;
                self.exige(k >= 0, "sin asignar")?;
                let a = self.f(nd, w);
                if o < 12 {
                    let a = self.g.un(U::Trunc, a, n);
                    let v = self.de_entero(a, w, !sin);
                    self.escala(v, -k)
                } else {
                    let a = self.escala(a, k);
                    let v = self.a_entero(a, n, !sin, Redondeo::Cero);
                    self.g.un(if sin { U::Zext } else { U::Sext }, v, w)
                }
            }
            _ => return self.no("media precisión o sin asignar"),
        };
        self.pon_f(nd, v);
        Ok(())
    }
    /// Las que ARMv8 añadió a A32: VSEL, VMAXNM, VMINNM, VRINT y VCVT con redondeo propio.
    fn calculo_v8(&mut self, w: u8) -> R<()> {
        let (nd, nn, nm, op) = (self.nf(15, 22, w), self.nf(19, 7, w), self.nf(3, 5, w), self.b(6));
        if !self.b(23) {
            self.exige(!op, "sin asignar")?;
            let c = [0, 6, 10, 12][self.c(21, 20) as usize];
            let c = self.condicion(c);
            let (a, b) = (self.f(nn, w), self.f(nm, w));
            let v = self.g.si(c, a, b);
            self.pon_f(nd, v);
            return Ok(());
        }
        if self.c(21, 20) == 0 {
            let (a, b) = (self.f(nn, w), self.f(nm, w));
            let v = self.fextremo(a, b, !op, true);
            self.pon_f(nd, v);
            return Ok(());
        }
        self.exige(self.c(21, 20) == 3 && self.b(19) && op, "sin asignar")?;
        let m = [Redondeo::Lejos, Redondeo::Par, Redondeo::Arriba, Redondeo::Abajo][self.c(17, 16) as usize];
        let a = self.f(nm, w);
        if self.b(18) {
            let signo = self.b(7);
            let v = self.a_entero(a, 32, signo, m);
            let nd = self.nf(15, 22, 32);
            self.pon_s(nd, v);
        } else {
            self.exige(!self.b(7), "sin asignar")?;
            let v = self.redondea(a, m);
            self.pon_f(nd, v);
        }
        Ok(())
    }
}
