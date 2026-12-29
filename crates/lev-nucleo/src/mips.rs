//! Semántica de MIPS (MIPS32 y MIPS64, hasta la versión 2; la 6 cambia códigos y no vale aquí), en los dos
//! órdenes de bytes. Decodificador propio.
//!
//! Un salto y su ranura de retardo se traducen juntos, como una instrucción de 8 bytes; los saltos «likely»
//! y las trampas condicionales dan varias partes.
//!
//! Registros: r0-r31 son `Reg::x`, `HI`, `LO`, `fcc` y f0-f31, `Reg::v(n, false)`. Con 32 bits, los generales
//! tienen a cero la mitad alta. Sin `fr` (registros reales de 32 bits) un f64 ocupa dos, y la pareja va entera en
//! el `Reg::v` del par: el impar es su mitad alta.
//!
//! Supuestos: FCSR al más cercano y sin excepciones (leerlo o cambiarlo: `ir::estado_fp`), un solo hilo, direcciones alineadas
//! donde se exige, operandos de 32 bits con el signo extendido si los registros son de 64 (lo exige el
//! manual), y sin fijar la carga útil ni el signo de los NaN que da la aritmética. Lo que el manual
//! llama UNPREDICTABLE se rechaza o queda indefinido.
use crate::arm64::{NoSoportada, Redondeo, T};
use crate::ir::*;

type R<X> = Result<X, NoSoportada>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Modo {
    /// Registros y direcciones de 64 bits.
    pub x64: bool,
    pub mayor: bool,
    /// Registros reales de 64 bits (bit FR; siempre en n64, y en o32 según el binario).
    pub fr: bool,
    /// Conversión a entero de IEEE 754-2008 (EF_MIPS_NAN2008).
    pub nan2008: bool,
}

pub const HI: Reg = Reg(160);
pub const LO: Reg = Reg(161);
/// Condiciones de coma flotante 0-7.
pub fn fcc(n: u32) -> Reg { Reg::vacio(n as u8) }

struct V<'a> {
    t: T<'a>,
    m: Modo,
    w: u8,
    /// Condición que hace saltar una trampa antes de todo lo demás.
    trampa: Option<Id>,
    /// Encima de un `float` quedan ceros, y no algo sin definir.
    ceros: bool,
}
impl<'a> std::ops::Deref for V<'a> {
    type Target = T<'a>;
    fn deref(&self) -> &T<'a> { &self.t }
}
impl std::ops::DerefMut for V<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.t }
}

struct Salto {
    /// `None`: siempre.
    c: Option<Id>,
    destino: Result<u64, Id>,
    retorno: bool,
    enlaza: bool,
    probable: bool,
}

impl V<'_> {
    // Propias, para que sus argumentos puedan leer de `self`.
    fn k(&mut self, v: u64, w: u8) -> Id { self.t.k(v, w) }
    fn opk(&mut self, o: B, a: Id, k: u64) -> Id { self.t.opk(o, a, k) }
    fn un(&mut self, o: U, a: Id, w: u8) -> Id { self.t.g.un(o, a, w) }
    fn rs(&self) -> u32 { self.c(25, 21) }
    fn rt(&self) -> u32 { self.c(20, 16) }
    fn rd(&self) -> u32 { self.c(15, 11) }
    fn sa(&self) -> u32 { self.c(10, 6) }

    /// Valor actual: ve el enlace que escribe un salto antes de su ranura.
    fn lee(&mut self, n: u32, w: u8) -> Id {
        if n == 0 {
            return self.k(0, w);
        }
        let r = Reg::x(n as u8);
        let v = match self.regs.iter().find(|x| x.0 == r) { Some(x) => x.1, None => self.t.g.reg(r) };
        self.un(U::Trunc, v, w)
    }
    /// Extiende con signo hasta el ancho de los registros.
    fn ext(&mut self, v: Id) -> Id {
        let v = self.un(U::Sext, v, self.w);
        self.un(U::Zext, v, 64)
    }
    fn escribe(&mut self, n: u32, v: Id) {
        if n != 0 {
            let v = self.ext(v);
            self.pon(Reg::x(n as u8), v);
        }
    }
    fn escribe_sin(&mut self, n: u32, v: Id) {
        let v = self.un(U::Zext, v, self.w);
        self.escribe(n, v);
    }
    fn hilo(&mut self, r: Reg) -> Id {
        let v = self.t.g.reg(r);
        self.un(U::Trunc, v, self.w)
    }
    fn pon_hilo(&mut self, hi: Id, lo: Id) {
        let (hi, lo) = (self.ext(hi), self.ext(lo));
        self.pon(HI, hi);
        self.pon(LO, lo);
    }
    fn si(&mut self, c: Id, a: Id, b: Id) -> Id { self.t.g.si(c, a, b) }

    // ---- Memoria ----
    // Las lecturas y escrituras son en el orden del programa: quien ejecuta la IR sabe cuál es.
    fn base(&mut self) -> Id {
        let b = self.lee(self.rs(), self.w);
        let i = self.cs(15, 0) as u64 & masc(self.w);
        let d = self.opk(B::Add, b, i);
        self.un(U::Zext, d, 64)
    }
    fn indexada(&mut self) -> Id {
        let (a, b) = (self.lee(self.rs(), self.w), self.lee(self.rt(), self.w));
        let d = self.op(B::Add, a, b);
        self.un(U::Zext, d, 64)
    }
    fn carga(&mut self, d: Id, w: u8) -> Id {
        self.lee_mem(d, w)
    }
    fn descarga(&mut self, d: Id, v: Id) {
        self.guarda(d, v);
    }
    /// LWL, LWR y sus parejas: parte de la palabra alineada que contiene la dirección. `izq` toma la alta.
    fn parcial(&mut self, w: u8, izq: bool, escribe: bool) {
        let d = self.base();
        let n = w as u64 / 8;
        let (al, b) = (self.opk(B::And, d, !(n - 1)), self.opk(B::And, d, n - 1));
        // Bytes que faltan por el lado que no se toma.
        let b = if izq == self.m.mayor { b } else { self.opk(B::Xor, b, n - 1) };
        let s = self.opk(B::Shl, b, 3);
        let mem = self.carga(al, w);
        let r = self.lee(self.rt(), w);
        let unos = self.k(masc(w), w);
        let s = self.un(U::Trunc, s, w);
        let (ida, vuelta) = if izq { (B::Shl, B::Shr) } else { (B::Shr, B::Shl) };
        if escribe {
            let (v, m) = (self.op(vuelta, r, s), self.op(vuelta, unos, s));
            let m = self.un(U::Not, m, w);
            let q = self.op(B::And, mem, m);
            let v = self.op(B::Or, q, v);
            self.descarga(al, v);
        } else {
            let (v, m) = (self.op(ida, mem, s), self.op(ida, unos, s));
            let m = self.un(U::Not, m, w);
            let q = self.op(B::And, r, m);
            let v = self.op(B::Or, q, v);
            self.escribe(self.rt(), v);
        }
    }

    // ---- Coma flotante ----
    /// Registro que contiene al real `n`, y si es en su mitad alta.
    fn sitio_f(&self, n: u32) -> (Reg, bool) {
        if self.m.fr { (Reg::v(n as u8, false), false) } else { (Reg::v(n as u8 & !1, false), n & 1 == 1) }
    }
    fn f32(&mut self, n: u32) -> Id {
        let (r, alta) = self.sitio_f(n);
        let v = self.t.g.reg(r);
        let v = if alta { self.opk(B::Shr, v, 32) } else { v };
        self.un(U::Trunc, v, 32)
    }
    fn lee_f(&mut self, n: u32, w: u8) -> R<Id> {
        if w == 32 {
            return Ok(self.f32(n));
        }
        self.exige(self.m.fr || n & 1 == 0, "registro real impar")?;
        Ok(self.t.g.reg(Reg::v(n as u8, false)))
    }
    fn escribe_f(&mut self, n: u32, v: Id) -> R<()> {
        if self.g.w(v) == 32 {
            // Con registros de 64 bits, la mitad alta queda sin definir.
            let (r, alta) = self.sitio_f(n);
            let v = if self.m.fr {
                if self.ceros { self.un(U::Zext, v, 64) } else { let i = self.t.g.indef(32); self.junta(&[v, i]) }
            } else {
                let otra = self.f32(n ^ 1);
                self.junta(&if alta { [otra, v] } else { [v, otra] })
            };
            self.pon(r, v);
        } else {
            self.exige(self.m.fr || n & 1 == 0, "registro real impar")?;
            self.pon(Reg::v(n as u8, false), v);
        }
        Ok(())
    }
    /// Un entero de 64 bits en un registro real pide `fr`.
    fn ancho64(&self) -> R<()> {
        self.exige(self.m.fr, "entero de 64 bits sin registros reales de 64")
    }
    fn a_int(&mut self, a: Id, w: u8, m: Redondeo) -> Id {
        let v = self.a_entero(a, w, true, m);
        if self.m.nan2008 {
            return v;
        }
        // Antes de 2008, todo lo que no cabe da el máximo, también los NaN y lo muy negativo.
        let (f, r) = (self.g.w(a), self.redondea(a, m));
        let min = self.real(-(2f64.powi(w as i32 - 1)), f);
        let (x, y) = (self.op(B::FLt, r, min), self.nan(a));
        let (c, max) = (self.op(B::Or, x, y), self.k(masc(w - 1), w));
        self.si(c, max, v)
    }
    fn cond_f(&mut self, n: u32, si: bool) -> Id {
        let c = self.t.g.reg(fcc(n));
        if si { c } else { self.t.g.no(c) }
    }
    /// CFC1 y CTC1: FCSR entero o una de sus vistas. Las condiciones van en sus registros; el resto, en la palabra de
    /// estado.
    fn control(&mut self, rt: u32, fs: u32, pone: bool) -> R<()> {
        /// Modo, banderas, habilitadas, causas y FS.
        const RESTO: u64 = 0x0103_ffff;
        // Bits de la palabra que se ven y si se ven las condiciones, juntas (FCCR) o en su sitio.
        let (m, junta) = match fs {
            25 => (0, true),
            26 => (0x0003_f07c, false),
            28 => (0x0000_0f83, false),
            31 => (RESTO, false),
            _ => return self.no("registro de control de coma flotante"),
        };
        let sitio = |i: u64| if junta { i } else if i == 0 { 23 } else { 24 + i };
        let w = self.w;
        let v = self.lee_estado(w);
        let v = self.opk(B::And, v, RESTO);
        if !pone {
            let mut v = self.opk(B::And, v, m);
            if fs == 28 {
                // FS se ve en el bit 2.
                let t = self.lee_estado(w);
                let t = self.opk(B::Shr, t, 22);
                let t = self.opk(B::And, t, 4);
                v = self.op(B::Or, v, t);
            }
            if junta || fs == 31 {
                for i in 0..8 {
                    let c = self.t.g.reg(fcc(i));
                    let c = self.un(U::Zext, c, 32);
                    let c = self.opk(B::Shl, c, sitio(i as u64));
                    v = self.op(B::Or, v, c);
                }
            }
            if fs == 31 && self.m.nan2008 { v = self.opk(B::Or, v, 0x000c_0000) }
            self.escribe(rt, v);
            return Ok(());
        }
        let x = self.lee(rt, 32);
        if junta || fs == 31 {
            for i in 0..8 {
                let c = self.opk(B::Shr, x, sitio(i as u64));
                let c = self.un(U::Trunc, c, 1);
                self.pon(fcc(i), c);
            }
        }
        if !junta {
            let mut n = self.opk(B::And, x, m);
            let mut quita = m;
            if fs == 28 {
                let t = self.opk(B::And, x, 4);
                let t = self.opk(B::Shl, t, 22);
                n = self.op(B::Or, n, t);
                quita |= 1 << 24;
            }
            let v = self.opk(B::And, v, RESTO & !quita);
            let v = self.op(B::Or, v, n);
            self.pon_estado(w, v);
        }
        Ok(())
    }
    fn cop1(&mut self) -> R<()> {
        let (fmt, ft, fs, fd, fun) = (self.rs(), self.rt(), self.rd(), self.sa(), self.c(5, 0));
        if fmt < 8 {
            self.exige(self.c(10, 0) == 0, "campo reservado")?;
            match fmt {
                0 => { let v = self.f32(fs); self.escribe(ft, v) }
                1 => { self.exige(self.w == 64, "sin asignar")?; let v = self.lee_f(fs, 64)?; self.escribe(ft, v) }
                3 => { let v = self.lee_f(fs, 64)?; let v = self.opk(B::Shr, v, 32); let v = self.un(U::Trunc, v, 32); self.escribe(ft, v) }
                4 => { let v = self.lee(ft, 32); self.escribe_f(fs, v)? }
                5 => { self.exige(self.w == 64, "sin asignar")?; let v = self.lee(ft, 64); self.escribe_f(fs, v)? }
                7 => {
                    let v = self.lee(ft, 32);
                    self.exige(self.m.fr || fs & 1 == 0, "registro real impar")?;
                    let a = self.f32(fs);
                    let v = self.junta(&[a, v]);
                    self.pon(Reg::v(fs as u8, false), v);
                }
                2 | 6 => return self.control(ft, fs, fmt == 6),
                _ => return self.no("sin asignar"),
            }
            return Ok(());
        }
        let w = match fmt { 16 => 32, 17 => 64, 20 => 32, 21 => { self.ancho64()?; 64 } 22 => return self.no("parejas de reales"), _ => return self.no("sin asignar") };
        if fmt >= 20 {
            self.exige(ft == 0 && (fun == 32 || fun == 33), "sin asignar")?;
            let a = self.lee_f(fs, w)?;
            let v = self.de_entero(a, if fun == 32 { 32 } else { 64 }, true);
            return self.escribe_f(fd, v);
        }
        if !matches!(fun, 0..=3 | 17..=19 | 48..) {
            self.exige(ft == 0, "campo reservado")?;
        }
        let a = self.lee_f(fs, w)?;
        let modos = [Redondeo::Par, Redondeo::Cero, Redondeo::Arriba, Redondeo::Abajo];
        let v = match fun {
            0..=3 => { let b = self.lee_f(ft, w)?; self.op([B::FAdd, B::FSub, B::FMul, B::FDiv][fun as usize], a, b) }
            4 => self.un(U::FSqrt, a, w),
            5 => self.fabs(a),
            6 => a,
            7 => self.fneg(a),
            8..=11 => { self.ancho64()?; self.a_int(a, 64, modos[fun as usize & 3]) }
            12..=15 => self.a_int(a, 32, modos[fun as usize & 3]),
            17 => {
                self.exige(ft & 2 == 0, "sin asignar")?;
                let (c, d) = (self.cond_f(ft >> 2, ft & 1 == 1), self.lee_f(fd, w)?);
                self.si(c, a, d)
            }
            18 | 19 => {
                let (b, d) = (self.lee(ft, self.w), self.lee_f(fd, w)?);
                let z = self.cero(b);
                if fun == 18 { self.si(z, a, d) } else { self.si(z, d, a) }
            }
            32 | 33 => { let n = if fun == 32 { 32 } else { 64 }; self.exige(n != w, "sin asignar")?; self.un(U::FConv, a, n) }
            36 => self.a_int(a, 32, Redondeo::Par),
            37 => { self.ancho64()?; self.a_int(a, 64, Redondeo::Par) }
            48.. => {
                self.exige(fd & 3 == 0, "campo reservado")?;
                let b = self.lee_f(ft, w)?;
                let mut c = self.k(0, 1);
                for (i, o) in [B::FDesord, B::FEq, B::FLt].into_iter().enumerate() {
                    if fun >> i & 1 == 1 {
                        let x = self.op(o, a, b);
                        c = self.op(B::Or, c, x);
                    }
                }
                self.pon(fcc(fd >> 2), c);
                return Ok(());
            }
            21 | 22 => return self.no("estimaciones recíprocas"),
            _ => return self.no("sin asignar"),
        };
        self.escribe_f(fd, v)
    }
    fn cop1x(&mut self) -> R<()> {
        let (fr, ft, fs, fd, fun) = (self.rs(), self.rt(), self.rd(), self.sa(), self.c(5, 0));
        match fun {
            0 | 1 | 5 | 8 | 9 | 13 => {
                let carga = fun < 8;
                self.exige(if carga { fs == 0 } else { fd == 0 }, "campo reservado")?;
                let w = if fun & 7 == 0 { 32 } else { 64 };
                let mut d = self.indexada();
                if fun & 7 == 5 {
                    self.ancho64()?;
                    d = self.opk(B::And, d, !7);
                }
                if carga { let v = self.carga(d, w); self.escribe_f(fd, v) } else { let v = self.lee_f(fs, w)?; self.descarga(d, v); Ok(()) }
            }
            15 => Ok(()),
            32..=63 if fun & 7 < 2 => {
                // Dos redondeos, no uno.
                let w = if fun & 1 == 0 { 32 } else { 64 };
                let (a, b, c) = (self.lee_f(fs, w)?, self.lee_f(ft, w)?, self.lee_f(fr, w)?);
                let p = self.op(B::FMul, a, b);
                let v = self.op(if fun & 8 == 0 { B::FAdd } else { B::FSub }, p, c);
                let v = if fun & 16 != 0 { self.fneg(v) } else { v };
                self.escribe_f(fd, v)
            }
            _ => self.no("parejas de reales o sin asignar"),
        }
    }

    // ---- Enteros ----
    fn tramp(&mut self, c: Id) { self.trampa = Some(c) }
    fn aritmetica(&mut self, a: Id, b: Id, resta: bool, trampa: bool) -> Id {
        let r = self.op(if resta { B::Sub } else { B::Add }, a, b);
        if trampa {
            let x = self.op(B::Xor, a, r);
            let y = if resta { self.op(B::Xor, a, b) } else { self.op(B::Xor, b, r) };
            let o = self.op(B::And, x, y);
            let c = self.neg1(o);
            self.tramp(c);
        }
        r
    }
    fn producto(&mut self, w: u8, signo: bool) -> (Id, Id) {
        let (a, b) = (self.lee(self.rs(), w), self.lee(self.rt(), w));
        (self.op(if signo { B::MulHS } else { B::MulHU }, a, b), self.op(B::Mul, a, b))
    }
    /// Dividir por cero no falla: deja HI y LO sin definir. El mínimo entre -1 da el mínimo y resto 0.
    fn division(&mut self, w: u8, signo: bool) {
        let (a, b) = (self.lee(self.rs(), w), self.lee(self.rt(), w));
        let z = self.cero(b);
        let mut evita = z;
        let hi = if signo {
            let (x, y) = (self.opk(B::Eq, a, 1 << (w - 1)), self.opk(B::Eq, b, masc(w)));
            let d = self.op(B::And, x, y);
            evita = self.op(B::Or, z, d);
            self.opk(B::Sar, a, w as u64 - 1)
        } else {
            self.k(0, w)
        };
        let uno = self.k(1, w);
        let d = self.si(evita, uno, b);
        let ((q, vq), (r, vr)) = (self.t.g.tmp(w), self.t.g.tmp(w));
        self.ef.push(Efecto::Dividir { q, r, w, signo, hi, lo: a, d });
        let (i, j) = (self.t.g.indef(w), self.t.g.indef(w));
        let (vq, vr) = (self.si(z, i, vq), self.si(z, j, vr));
        self.pon_hilo(vr, vq);
    }
    fn compara_trampa(&mut self, o: u32, a: Id, b: Id) {
        // 0 GE, 1 GEU, 2 LT, 3 LTU, 4 EQ, 6 NE.
        let c = self.op(match o { 0 | 2 => B::Slt, 1 | 3 => B::Ult, _ => B::Eq }, a, b);
        let c = if matches!(o, 0 | 1 | 6) { self.t.g.no(c) } else { c };
        self.tramp(c);
    }
    fn especial(&mut self) -> R<()> {
        let (rs, rt, rd, sa, fun, w) = (self.rs(), self.rt(), self.rd(), self.sa(), self.c(5, 0), self.w);
        // Ancho de la operación: las de 64 bits solo existen con registros de 64.
        let doble = matches!(fun, 0x14..=0x17 | 0x1c..=0x1f | 0x2c..=0x2f | 0x38..=0x3f);
        self.exige(!doble || w == 64, "sin asignar")?;
        let e: u8 = if doble { 64 } else { 32 };
        match fun {
            0 | 2 | 3 | 0x38 | 0x3a | 0x3b | 0x3c | 0x3e | 0x3f => {
                let rota = matches!(fun, 2 | 0x3a | 0x3e) && rs == 1;
                self.exige(rs == 0 || rota, "campo reservado")?;
                let n = sa as u64 + if fun >= 0x3c { 32 } else { 0 };
                let a = self.lee(rt, e);
                let v = if rota { let n = self.k(n, e); self.desplaza(3, a, n) } else { self.opk([B::Shl, B::Shl, B::Shr, B::Sar][fun as usize & 3], a, n) };
                self.escribe(rd, v);
            }
            4 | 6 | 7 | 0x14 | 0x16 | 0x17 => {
                let rota = fun & 7 == 6 && sa == 1;
                self.exige(sa == 0 || rota, "campo reservado")?;
                let (a, n) = (self.lee(rt, e), self.lee(rs, e));
                let n = self.opk(B::And, n, e as u64 - 1);
                let v = self.desplaza(if rota { 3 } else { [0, 0, 1, 2][fun as usize & 3] }, a, n);
                self.escribe(rd, v);
            }
            1 => {
                self.exige(sa == 0 && rt & 2 == 0, "campo reservado")?;
                let (c, a, d) = (self.cond_f(rt >> 2, rt & 1 == 1), self.lee(rs, w), self.lee(rd, w));
                let v = self.si(c, a, d);
                self.escribe(rd, v);
            }
            0xa | 0xb => {
                self.exige(sa == 0, "campo reservado")?;
                let (a, b, d) = (self.lee(rs, w), self.lee(rt, w), self.lee(rd, w));
                let z = self.cero(b);
                let v = if fun == 0xa { self.si(z, a, d) } else { self.si(z, d, a) };
                self.escribe(rd, v);
            }
            0xc => return self.no("llamada al sistema"),
            0xd => { let c = self.k(1, 1); self.tramp(c) }
            0xf => {}
            0x10 | 0x12 => {
                self.exige(rs == 0 && rt == 0 && sa == 0, "campo reservado")?;
                let v = self.hilo(if fun == 0x10 { HI } else { LO });
                self.escribe(rd, v);
            }
            0x11 | 0x13 => {
                self.exige(rt == 0 && rd == 0 && sa == 0, "campo reservado")?;
                let v = self.lee(rs, w);
                let v = self.ext(v);
                self.pon(if fun == 0x11 { HI } else { LO }, v);
            }
            0x18..=0x1f => {
                self.exige(rd == 0 && sa == 0, "campo reservado")?;
                if fun & 2 == 0 {
                    let (h, l) = self.producto(e, fun & 1 == 0);
                    self.pon_hilo(h, l);
                } else {
                    self.division(e, fun & 1 == 0);
                }
            }
            0x20..=0x23 | 0x2c..=0x2f => {
                self.exige(sa == 0, "campo reservado")?;
                let (a, b) = (self.lee(rs, e), self.lee(rt, e));
                let v = self.aritmetica(a, b, fun & 2 != 0, fun & 1 == 0);
                self.escribe(rd, v);
            }
            0x24..=0x27 | 0x2a | 0x2b => {
                self.exige(sa == 0, "campo reservado")?;
                let (a, b) = (self.lee(rs, w), self.lee(rt, w));
                let v = match fun {
                    0x24 => self.op(B::And, a, b),
                    0x25 => self.op(B::Or, a, b),
                    0x26 => self.op(B::Xor, a, b),
                    0x27 => { let v = self.op(B::Or, a, b); self.un(U::Not, v, w) }
                    _ => { let c = self.op(if fun == 0x2a { B::Slt } else { B::Ult }, a, b); self.un(U::Zext, c, w) }
                };
                self.escribe(rd, v);
            }
            0x30..=0x34 | 0x36 => { let (a, b) = (self.lee(rs, w), self.lee(rt, w)); self.compara_trampa(fun & 7, a, b) }
            _ => return self.no("sin asignar"),
        }
        Ok(())
    }
    fn especial2(&mut self) -> R<()> {
        let (rs, rt, rd, sa, fun) = (self.rs(), self.rt(), self.rd(), self.sa(), self.c(5, 0));
        match fun {
            0 | 1 | 4 | 5 => {
                self.exige(rd == 0 && sa == 0, "campo reservado")?;
                let o = if fun & 1 == 0 { U::Sext } else { U::Zext };
                let (a, b) = (self.lee(rs, 32), self.lee(rt, 32));
                let (a, b) = (self.un(o, a, 64), self.un(o, b, 64));
                let p = self.op(B::Mul, a, b);
                let (h, l) = (self.hilo(HI), self.hilo(LO));
                let (h, l) = (self.un(U::Trunc, h, 32), self.un(U::Trunc, l, 32));
                let ac = self.junta(&[l, h]);
                let v = self.op(if fun < 4 { B::Add } else { B::Sub }, ac, p);
                let (l, h) = (self.un(U::Trunc, v, 32), self.opk(B::Shr, v, 32));
                let h = self.un(U::Trunc, h, 32);
                self.pon_hilo(h, l);
            }
            2 => {
                self.exige(sa == 0, "campo reservado")?;
                let (_, v) = self.producto(32, true);
                self.escribe(rd, v);
                // HI y LO quedan sin definir.
                let (i, j) = (self.t.g.indef(32), self.t.g.indef(32));
                self.pon_hilo(i, j);
            }
            0x20 | 0x21 | 0x24 | 0x25 => {
                self.exige(sa == 0 && rt == rd && (fun < 0x24 || self.w == 64), "campo reservado")?;
                let e = if fun < 0x24 { 32 } else { 64 };
                let a = self.lee(rs, e);
                let a = if fun & 1 == 1 { self.un(U::Not, a, e) } else { a };
                let v = self.un(U::Clz, a, e);
                self.escribe(rd, v);
            }
            0x3f => { let c = self.k(1, 1); self.tramp(c) }
            _ => return self.no("sin asignar"),
        }
        Ok(())
    }
    fn especial3(&mut self) -> R<()> {
        let (rs, rt, rd, sa, fun) = (self.rs(), self.rt(), self.rd(), self.sa(), self.c(5, 0));
        match fun {
            0..=7 => {
                self.exige(fun & 3 == 0 || self.w == 64, "sin asignar")?;
                let e: u8 = if fun & 3 == 0 { 32 } else { 64 };
                let ins = fun >= 4;
                // DEXTM y DINSM alargan el tamaño; DEXTU y DINSU, la posición.
                let lsb = sa + if fun & 3 == 2 { 32 } else { 0 };
                let tam = if ins {
                    let msb = rd + if matches!(fun & 3, 1 | 2) { 32 } else { 0 };
                    self.exige(msb >= lsb, "campo de bits sin definir")?;
                    msb - lsb + 1
                } else {
                    rd + 1 + if fun & 3 == 1 { 32 } else { 0 }
                };
                self.exige(lsb + tam <= e as u32, "campo de bits sin definir")?;
                let a = self.lee(rs, e);
                let m = masc(tam as u8);
                let v = if ins {
                    let d = self.lee(rt, e);
                    let (d, a) = (self.opk(B::And, d, !(m << lsb) & masc(e)), self.opk(B::And, a, m));
                    let a = self.opk(B::Shl, a, lsb as u64);
                    self.op(B::Or, d, a)
                } else {
                    let a = self.opk(B::Shr, a, lsb as u64);
                    self.opk(B::And, a, m)
                };
                self.escribe(rt, v);
            }
            0x20 | 0x24 => {
                self.exige(rs == 0 && (fun == 0x20 || self.w == 64), "campo reservado")?;
                let e = if fun == 0x20 { 32 } else { 64 };
                let a = self.lee(rt, e);
                let v = match (fun, sa) {
                    (_, 2) => self.intercambia(a, 8, 16),
                    (0x24, 5) => self.intercambia(a, 16, 64),
                    (0x20, 16 | 24) => { let v = self.un(U::Trunc, a, sa as u8 - 8); let v = if sa == 16 { self.un(U::Trunc, v, 8) } else { v }; self.un(U::Sext, v, 32) }
                    _ => return self.no("sin asignar"),
                };
                self.escribe(rd, v);
            }
            0x3b => {
                self.exige(rs == 0 && sa == 0 && rd == 29, "registro del procesador")?;
                let v = self.hilo(Reg::TPIDR);
                self.escribe(rt, v);
            }
            _ => return self.no("DSP o sin asignar"),
        }
        Ok(())
    }
    /// Cualquier instrucción que no salte.
    fn una(&mut self) -> R<()> {
        let (rs, rt, op, w) = (self.rs(), self.rt(), self.c(31, 26), self.w);
        let i = self.cs(15, 0) as u64;
        // Las de 64 bits enteras.
        self.exige(w == 64 || !matches!(op, 0x18..=0x1b | 0x27 | 0x2c | 0x2d | 0x34 | 0x37 | 0x3c | 0x3f), "sin asignar")?;
        match op {
            0 => self.especial()?,
            1 if matches!(rt, 8..=12 | 14) => { let (a, b) = (self.lee(rs, w), self.k(i & masc(w), w)); self.compara_trampa(rt & 7, a, b) }
            // SYNCI no cambia nada que se vea aquí.
            1 if rt == 31 => {}
            8 | 9 | 0x18 | 0x19 => {
                let e = if op < 0x18 { 32 } else { 64 };
                let (a, b) = (self.lee(rs, e), self.k(i & masc(e), e));
                let v = self.aritmetica(a, b, false, op & 1 == 0);
                self.escribe(rt, v);
            }
            0xa | 0xb => {
                let a = self.lee(rs, w);
                let c = self.opk(if op == 0xa { B::Slt } else { B::Ult }, a, i & masc(w));
                self.escribe_sin(rt, c);
            }
            0xc..=0xe => { let a = self.lee(rs, w); let v = self.opk([B::And, B::Or, B::Xor][op as usize - 0xc], a, i & 0xffff); self.escribe(rt, v) }
            0xf => { self.exige(rs == 0, "campo reservado")?; let v = self.k((i & 0xffff) << 16, 32); self.escribe(rt, v) }
            0x11 => self.cop1()?,
            0x13 => self.cop1x()?,
            0x1c => self.especial2()?,
            0x1f => self.especial3()?,
            0x20 | 0x21 | 0x23 | 0x24 | 0x25 | 0x27 | 0x37 | 0x30 | 0x34 => {
                let e = match op { 0x20 | 0x24 => 8, 0x21 | 0x25 => 16, 0x23 | 0x27 | 0x30 => 32, _ => 64 };
                let d = self.base();
                let v = self.carga(d, e);
                if matches!(op, 0x24 | 0x25 | 0x27) { self.escribe_sin(rt, v) } else { self.escribe(rt, v) }
                if op == 0x30 || op == 0x34 {
                    let t = self.k(e as u64 / 8, 64);
                    self.pon(Reg::MON_DIR, d);
                    self.pon(Reg::MON_TAM, t);
                }
            }
            0x22 | 0x26 => self.parcial(32, op == 0x22, false),
            0x2a | 0x2e => self.parcial(32, op == 0x2a, true),
            0x1a | 0x1b => self.parcial(64, op == 0x1a, false),
            0x2c | 0x2d => self.parcial(64, op == 0x2c, true),
            0x28 | 0x29 | 0x2b | 0x3f => {
                let d = self.base();
                let v = self.lee(rt, match op { 0x28 => 8, 0x29 => 16, 0x2b => 32, _ => 64 });
                self.descarga(d, v);
            }
            0x31 | 0x35 => { let d = self.base(); let v = self.carga(d, if op == 0x31 { 32 } else { 64 }); self.escribe_f(rt, v)? }
            0x39 | 0x3d => { let d = self.base(); let v = self.lee_f(rt, if op == 0x39 { 32 } else { 64 })?; self.descarga(d, v) }
            0x33 => {}
            0x38 | 0x3c => {
                let e = if op == 0x38 { 32u8 } else { 64 };
                let d = self.base();
                let (md, mt) = (self.t.g.reg(Reg::MON_DIR), self.t.g.reg(Reg::MON_TAM));
                let (x, y) = (self.op(B::Eq, md, d), self.opk(B::Eq, mt, e as u64 / 8));
                let c = self.op(B::And, x, y);
                let (ant, n) = (self.carga(d, e), self.lee(rt, e));
                let v = self.si(c, n, ant);
                self.descarga(d, v);
                self.escribe_sin(rt, c);
                let z = self.k(0, 64);
                self.pon(Reg::MON_TAM, z);
            }
            0x10 => return self.no("instrucción de sistema"),
            0x1d => return self.no("cambio a instrucciones de 16 bits"),
            0x1e => return self.no("MSA"),
            _ => return self.no("sin asignar"),
        }
        Ok(())
    }

    /// Salto de la palabra actual, si lo es.
    fn salto(&mut self) -> R<Option<Salto>> {
        let (rs, rt, rd, op, w) = (self.rs(), self.rt(), self.rd(), self.c(31, 26), self.w);
        let cerca = self.dir.wrapping_add(4).wrapping_add((self.cs(15, 0) << 2) as u64) & masc(w);
        let mut s = Salto { c: None, destino: Ok(cerca), retorno: false, enlaza: false, probable: false };
        match op {
            0 if self.c(5, 0) == 8 || self.c(5, 0) == 9 => {
                let enlaza = self.c(5, 0) == 9;
                // Con el bit alto de `sa`, barrera de instrucciones: aquí no cambia nada.
                self.exige(rt == 0 && (enlaza || rd == 0) && self.c(9, 6) == 0, "campo reservado")?;
                // El destino del enlace no puede ser otro registro que RA: no sería una llamada corriente.
                self.exige(!enlaza || rd == 31 && rs != 31 || rd == 0, "enlace en otro registro")?;
                let a = self.lee(rs, w);
                s.destino = Err(self.un(U::Zext, a, 64));
                s.enlaza = enlaza && rd == 31;
                s.retorno = !s.enlaza && rs == 31;
            }
            1 if matches!(rt, 0..=3 | 16..=19) => {
                s.enlaza = rt >= 16;
                self.exige(!s.enlaza || rs != 31, "enlace sobre un operando")?;
                s.probable = rt & 2 != 0;
                let a = self.lee(rs, w);
                // Con r0, BGEZAL salta siempre: es BAL.
                if rs != 0 || rt & 1 == 0 {
                    let c = self.neg1(a);
                    s.c = Some(if rt & 1 == 1 { self.t.g.no(c) } else { c });
                }
            }
            2 | 3 => {
                let d = self.dir.wrapping_add(4) & !0xfff_ffff | (self.c(25, 0) << 2) as u64;
                s.destino = Ok(d & masc(w));
                s.enlaza = op == 3;
            }
            4..=7 | 0x14..=0x17 => {
                s.probable = op >= 0x14;
                let (a, o) = (self.lee(rs, w), op & 3);
                let c = if o < 2 {
                    if rs == rt && o == 0 {
                        return Ok(Some(s));
                    }
                    let b = self.lee(rt, w);
                    self.op(B::Eq, a, b)
                } else {
                    self.exige(rt == 0, "campo reservado")?;
                    let z = self.k(0, w);
                    let c = self.op(B::Slt, z, a);
                    self.t.g.no(c)
                };
                s.c = Some(if o & 1 == 1 { self.t.g.no(c) } else { c });
            }
            0x11 if rs == 8 => {
                s.probable = self.b(17);
                s.c = Some(self.cond_f(rt >> 2, self.b(16)));
            }
            _ => return Ok(None),
        }
        Ok(Some(s))
    }
}

/// Palabra de `i`, en el orden de bytes del modo.
pub fn palabra(b: &[u8], i: usize, m: Modo) -> Option<u32> {
    let b: [u8; 4] = b.get(i..i + 4)?.try_into().ok()?;
    Some(if m.mayor { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) })
}
fn es_salto(p: u32) -> bool {
    let (op, rt) = (p >> 26, p >> 16 & 31);
    match op {
        0 => matches!(p & 63, 8 | 9),
        1 => matches!(rt, 0..=3 | 16..=19),
        2..=7 | 0x14..=0x17 => true,
        0x11 => p >> 21 & 31 == 8,
        _ => false,
    }
}
/// 4 bytes, u 8 si es un salto, con su ranura; `None` si están incompletos.
pub fn largo(bytes: &[u8], m: Modo) -> Option<u8> {
    let n = if es_salto(palabra(bytes, 0, m)?) { 8 } else { 4 };
    (bytes.len() >= n).then_some(n as u8)
}

/// Traduce la instrucción de `bytes`, que está en `dir`, y su ranura de retardo si salta.
pub fn traducir(g: &mut Grafo, dir: u64, bytes: &[u8], m: Modo) -> R<Vec<Paso>> {
    traducir_con(g, dir, bytes, m, false)
}
/// Con `ceros`, la mitad alta de un registro de 64 bits que recibe un `float` es 0: UNPREDICTABLE según el manual, así que
/// ningún programa correcto la mira, y sin definir no se vería que la función devuelve un `float`.
pub fn traducir_con(g: &mut Grafo, dir: u64, bytes: &[u8], m: Modo, ceros: bool) -> R<Vec<Paso>> {
    let falta = NoSoportada(0, "instrucción incompleta");
    let w = if m.x64 { 64 } else { 32 };
    let dir = dir & masc(w);
    if dir & 3 != 0 {
        return Err(NoSoportada(0, "dirección sin alinear"));
    }
    let p = palabra(bytes, 0, m).ok_or(falta)?;
    let mut v = V { t: T::nueva(g, dir, p), m, w, trampa: None, ceros };
    let salto = v.salto()?;
    let n = if salto.is_some() { 8 } else { 4 };
    let sigue = Destino(dir.wrapping_add(n) & masc(w), 0);
    let mut enlace = vec![];
    if let Some(s) = &salto {
        let r = palabra(bytes, 4, m).ok_or(falta)?;
        if es_salto(r) {
            return Err(NoSoportada(r, "salto en una ranura de retardo"));
        }
        if s.enlaza {
            let k = v.k(sigue.0 & masc(w), 64);
            v.pon(Reg::x(31), k);
        }
        if s.probable {
            // La ranura solo se ejecuta si se salta, pero el enlace se escribe siempre.
            enlace = v.regs.clone();
        }
        v.t.p = r;
    }
    v.una()?;
    let (ef, regs, trampa) = (std::mem::take(&mut v.t.ef), std::mem::take(&mut v.t.regs), v.trampa);
    let mut pasos: Vec<Paso> = vec![];
    let fin = match &salto {
        None => Fin::Sigue(sigue),
        Some(s) => {
            let ir = match s.destino {
                // Saltar a lo que sigue solo sirve para conocer la dirección.
                Ok(d) if s.enlaza && s.c.is_none() && d != sigue.0 => { let a = g.k(d, 64); Fin::Llama { a, vuelve: sigue.0 } }
                Ok(d) => Fin::Sigue(Destino(d, 0)),
                Err(a) if s.enlaza => Fin::Llama { a, vuelve: sigue.0 },
                Err(a) if s.retorno => Fin::RetornaA(a),
                Err(a) => Fin::Indirecto(a),
            };
            match (s.c, ir) {
                (None, ir) => ir,
                (Some(_), _) if s.enlaza => return Err(NoSoportada(p, "llamada condicional")),
                (Some(c), Fin::Sigue(d)) if s.probable => {
                    pasos.push(Paso { efectos: vec![], regs: enlace, fin: Fin::Rama { c, si: Destino(dir, 1), no: sigue } });
                    Fin::Sigue(d)
                }
                (Some(c), Fin::Sigue(d)) => Fin::Rama { c, si: d, no: sigue },
                _ => return Err(NoSoportada(p, "sin asignar")),
            }
        }
    };
    if let Some(c) = trampa {
        let k = pasos.len() as u8;
        if g.constante(c) == Some(1) {
            pasos.push(Paso { efectos: vec![], regs: vec![], fin: Fin::Trampa });
            return Ok(pasos);
        }
        pasos.push(Paso { efectos: vec![], regs: vec![], fin: Fin::Rama { c, si: Destino(dir, k + 1), no: Destino(dir, k + 2) } });
        pasos.push(Paso { efectos: vec![], regs: vec![], fin: Fin::Trampa });
    }
    pasos.push(Paso { efectos: ef, regs, fin });
    Ok(pasos)
}
