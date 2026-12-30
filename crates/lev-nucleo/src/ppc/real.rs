//! Coma flotante escalar. Un registro real contiene siempre un f64, también tras operar en simple.
use super::*;

/// OX, UX, ZX, XX y las causas de operación no válida.
const EXCEPCIONES: u64 = 0x1ff8_0700;

impl V<'_> {
    pub(super) fn f(&mut self, n: u32) -> Id { self.t.g.reg(vsr(n, 0)) }
    /// Escribe un real (o un entero en un registro real); la otra mitad del vector queda sin definir.
    pub(super) fn pon_f(&mut self, n: u32, v: Id) {
        self.pon(vsr(n, 0), v);
        if self.w == 64 {
            let i = self.indef(64);
            self.pon(vsr(n, 1), i);
        }
    }
    /// Simple a doble sin callar los NaN, como hacen las lecturas de memoria.
    pub(super) fn a_doble(&mut self, a: Id) -> Id {
        if self.g.w(a) == 64 {
            return a;
        }
        let v = self.un(U::FConv, a, 64);
        let x = self.un(U::Zext, a, 64);
        let (s, m) = (self.opk(B::And, x, 1 << 31), self.opk(B::And, x, 0x7f_ffff));
        let (s, m) = (self.opk(B::Shl, s, 32), self.opk(B::Shl, m, 29));
        let n = self.op(B::Or, s, m);
        let n = self.opk(B::Or, n, 0x7ff << 52);
        let c = self.nan(a);
        self.si(c, n, v)
    }
    /// Doble, que debe ser representable en simple, a simple.
    pub(super) fn a_simple(&mut self, a: Id) -> Id {
        let v = self.un(U::FConv, a, 32);
        let (s, m) = (self.opk(B::Shr, a, 63), self.opk(B::Shr, a, 29));
        let s = self.opk(B::Shl, s, 31);
        let m = self.opk(B::And, m, 0x7f_ffff);
        let n = self.op(B::Or, s, m);
        let n = self.opk(B::Or, n, 0x7f80_0000);
        let n = self.un(U::Trunc, n, 32);
        let c = self.nan(a);
        self.si(c, n, v)
    }
    /// Operando de una operación en simple.
    fn simple(&mut self, a: Id) -> Id { self.un(U::FConv, a, 32) }
    /// Fuera de rango satura; un NaN da el mínimo con signo y 0 sin él.
    pub(super) fn a_int(&mut self, a: Id, w: u8, signo: bool, m: Redondeo) -> Id {
        let v = self.a_entero(a, w, signo, m);
        if !signo {
            return v;
        }
        let (c, k) = (self.nan(a), self.k(1 << (w - 1), w));
        self.si(c, k, v)
    }
    /// Suma, resta, producto, división y las que multiplican y suman con un solo redondeo.
    /// `o`: 0-3; 4 a*c+b, 5 a*c-b, 6 -(a*c+b), 7 -(a*c-b).
    pub(super) fn opera(&mut self, o: u32, a: Id, b: Id, c: Id) -> Id {
        if o < 4 {
            return self.op([B::FAdd, B::FSub, B::FMul, B::FDiv][o as usize], a, b);
        }
        let b = if o & 1 == 1 { self.fneg(b) } else { b };
        let v = self.fma(a, c, b);
        if o >= 6 { self.fneg(v) } else { v }
    }
    /// Lo mismo entre registros dobles, redondeando a simple si `!d`.
    pub(super) fn opera_en(&mut self, d: bool, o: u32, a: Id, b: Id, c: Id) -> Id {
        if d {
            return self.opera(o, a, b, c);
        }
        let (a, b, c) = (self.simple(a), self.simple(b), self.simple(c));
        let v = self.opera(o, a, b, c);
        self.un(U::FConv, v, 64)
    }
    pub(super) fn compara_f(&mut self, campo: u32, a: Id, b: Id) {
        let v = [self.op(B::FLt, a, b), self.op(B::FLt, b, a), self.op(B::FEq, a, b), self.op(B::FDesord, a, b)];
        self.campo(campo, v);
    }
    pub(super) fn copia_signo(&mut self, s: Id, a: Id) -> Id {
        let m = 1 << (self.g.w(a) - 1);
        let (s, a) = (self.opk(B::And, s, m), self.opk(B::And, a, m - 1));
        self.op(B::Or, s, a)
    }
    /// Lee o cambia el FPSCR. FEX y VX no se guardan: resumen otros bits.
    fn estado(&mut self, x: u32, b: Id) -> R<()> {
        self.exige(!self.b(0), "registra el estado de coma flotante")?;
        let (w, bt) = (self.w, 1u64 << (31 - self.rt()));
        let v = self.lee_estado(w);
        let nuevo = match x {
            583 => {
                self.exige(self.ra() == 0 && self.rb() == 0, "variante de mffs")?;
                let v = self.resumen(v);
                let v = self.un(U::Zext, v, 64);
                self.pon_f(self.rt(), v);
                return Ok(());
            }
            711 => {
                self.exige(!self.b(16), "mitad alta del FPSCR")?;
                let campos = if self.b(25) { 0xff } else { self.c(24, 17) as u64 };
                let m = (0..8).filter(|i| campos >> i & 1 != 0).fold(0, |m, i| m | 0xf << (4 * i));
                let b = self.un(U::Trunc, b, 32);
                let (b, v) = (self.opk(B::And, b, m), self.opk(B::And, v, !m & 0xffff_ffff));
                self.op(B::Or, b, v)
            }
            // La mitad alta (el redondeo decimal) se supone a cero, y así la da `mffs`: ponerla a cero no cambia nada.
            134 if self.ra() == 1 && self.c(15, 11) == 0 && self.rt() & 3 == 0 => return Ok(()),
            134 => {
                self.exige(self.ra() == 0 && !self.b(11) && self.rt() & 3 == 0, "campo reservado o mitad alta del FPSCR")?;
                let n = 28 - self.rt();
                let v = self.opk(B::And, v, !(0xf << n) & 0xffff_ffff);
                self.opk(B::Or, v, (self.c(15, 12) as u64) << n)
            }
            64 => {
                self.exige(self.rt() & 3 == 0 && self.ra() & 3 == 0 && self.rb() == 0, "campo reservado")?;
                let n = 28 - self.ra() as u64;
                let r = self.resumen(v);
                let r = self.opk(B::Shr, r, n);
                let c = [3, 2, 1, 0].map(|i| { let x = self.opk(B::Shr, r, i); self.un(U::Trunc, x, 1) });
                self.campo(self.rt() >> 2, c);
                self.opk(B::And, v, !(0xf << n & (0x8000_0000 | EXCEPCIONES)) & 0xffff_ffff)
            }
            _ => {
                self.exige(self.ra() == 0 && self.rb() == 0, "campo reservado")?;
                if x == 70 {
                    self.opk(B::And, v, !bt & 0xffff_ffff)
                } else {
                    // Una excepción nueva pone también FX.
                    let ya = self.opk(B::And, v, bt);
                    let ya = self.opk(B::Eq, ya, 0);
                    let con = self.opk(B::Or, v, bt);
                    let fx = self.opk(B::Or, con, 0x8000_0000);
                    if bt & EXCEPCIONES != 0 { self.g.si(ya, fx, con) } else { con }
                }
            }
        };
        // El bit 52 está reservado: se lee cero.
        let v = self.opk(B::And, nuevo, 0x9fff_f7ff);
        self.pon_estado(w, v);
        Ok(())
    }
    /// El FPSCR con VX (alguna operación no válida) y FEX (alguna excepción habilitada).
    fn resumen(&mut self, v: Id) -> Id {
        let v = self.opk(B::And, v, 0x9fff_ffff);
        let vx = self.opk(B::And, v, 0x01f8_0700);
        let (con, cero) = (self.opk(B::Or, v, 0x2000_0000), self.k(0, 32));
        let no = self.op(B::Eq, vx, cero);
        let v = self.g.si(no, v, con);
        let e = self.opk(B::Shr, v, 22);
        let e = self.op(B::And, e, v);
        let e = self.opk(B::And, e, 0xf8);
        let no = self.op(B::Eq, e, cero);
        let con = self.opk(B::Or, v, 0x4000_0000);
        self.g.si(no, v, con)
    }
    pub(super) fn reales(&mut self, d: bool) -> R<()> {
        let (t, ra, rb, rc) = (self.rt(), self.ra(), self.rb(), self.c(10, 6));
        let (a, b, c) = (self.f(ra), self.f(rb), self.f(rc));
        let xo = self.c(5, 1);
        let libre = match xo { 18 | 20 | 21 => Some(rc), 25 => Some(rb), 28..=31 => Some(0), _ => None };
        if let Some(l) = libre {
            self.exige(l == 0, "campo reservado")?;
            self.exige(!self.b(0), "registra el estado de coma flotante")?;
            let v = match xo {
                21 => self.opera_en(d, 0, a, b, c),
                20 => self.opera_en(d, 1, a, b, c),
                25 => self.opera_en(d, 2, a, c, c),
                18 => self.opera_en(d, 3, a, b, c),
                29 => self.opera_en(d, 4, a, b, c),
                28 => self.opera_en(d, 5, a, b, c),
                31 => self.opera_en(d, 6, a, b, c),
                _ => self.opera_en(d, 7, a, b, c),
            };
            self.pon_f(t, v);
            return Ok(());
        }
        let x = self.c(10, 1);
        if d && matches!(x, 0 | 32) {
            self.exige(t & 3 == 0 && !self.b(0), "campo reservado")?;
            self.compara_f(t >> 2, a, b);
            return Ok(());
        }
        if d && matches!(x, 38 | 64 | 70 | 134 | 583 | 711) {
            return self.estado(x, b);
        }
        self.exige(!self.b(0), "registra el estado de coma flotante")?;
        let v = match (xo, x) {
            (22, _) if ra == 0 && rc == 0 => {
                if d { self.un(U::FSqrt, b, 64) } else { let b = self.simple(b); let v = self.un(U::FSqrt, b, 32); self.un(U::FConv, v, 64) }
            }
            (23, _) if d => {
                let z = self.k(0, 64);
                let (l, n) = (self.op(B::FLt, a, z), self.nan(a));
                let m = self.op(B::Or, l, n);
                self.si(m, b, c)
            }
            (24 | 26, _) => return self.no("estimaciones recíprocas"),
            (_, 846 | 974) if ra == 0 => {
                if d { self.de_entero(b, 64, x == 846) } else { let v = self.de_entero(b, 32, x == 846); self.un(U::FConv, v, 64) }
            }
            (_, 8) if d => self.copia_signo(a, b),
            _ if !d => return self.no("sin asignar"),
            _ if ra != 0 => return self.no("precisión cuádruple, decimal o sin asignar"),
            (_, 12) => { let v = self.simple(b); self.un(U::FConv, v, 64) }
            (_, 14 | 15 | 142 | 143) => {
                let v = self.a_int(b, 32, x < 100, if x & 1 == 1 { Redondeo::Cero } else { Redondeo::Par });
                let i = self.indef(32);
                self.junta(&[v, i])
            }
            (_, 814 | 815 | 942 | 943) => self.a_int(b, 64, x < 900, if x & 1 == 1 { Redondeo::Cero } else { Redondeo::Par }),
            (_, 40) => self.fneg(b),
            (_, 72) => b,
            (_, 136) => { let v = self.fabs(b); self.fneg(v) }
            (_, 264) => self.fabs(b),
            (_, 392) => self.redondea(b, Redondeo::Lejos),
            (_, 424) => self.redondea(b, Redondeo::Cero),
            (_, 456) => self.redondea(b, Redondeo::Arriba),
            (_, 488) => self.redondea(b, Redondeo::Abajo),
            _ => return self.no("precisión cuádruple, decimal o sin asignar"),
        };
        self.pon_f(t, v);
        Ok(())
    }
}
