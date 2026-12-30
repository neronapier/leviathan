//! Semántica de PowerPC: 32 bits, y 64 bits hasta POWER9 en los dos órdenes de bytes. Decodificador propio.
//!
//! Registros: r0-r31 son `Reg::x`; un real n es la mitad primera de `vsr(n)`. La mitad 0 de un vector es la
//! más significativa, y los elementos se numeran desde ella. `Reg` no tiene sitio para tantos registros de 1
//! bit: parte de los de CR van en números más anchos, extendidos con ceros. Por eso se accede con `cr`, `vsr`…
//!
//! Supuestos: FPSCR al más cercano, con la mitad alta a cero y sin excepciones (leerlo o cambiarlo: `ir::estado_fp`), LR y CTR múltiplos de 4 al saltar,
//! un solo hilo, reales representables en simple donde el manual lo exige, y sin fijar la carga útil ni el
//! signo de los NaN que da la aritmética. Lo que el manual deja sin definir es `Indef` o se rechaza.
use crate::arm64::{NoSoportada, Redondeo, T};
use crate::ir::*;
mod real;
mod vector;

type R<X> = Result<X, NoSoportada>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Modo {
    /// Registros y direcciones de 64 bits.
    pub x64: bool,
    pub mayor: bool,
}

pub const LR: Reg = Reg(190);
pub const CTR: Reg = Reg(191);
/// Acarreo, desbordamiento y desbordamiento acumulado de XER.
pub const CA: Reg = Reg(20);
pub const SO: Reg = Reg(21);
pub const OV: Reg = Reg(184);
/// Bit `n` de CR, contado desde el más significativo: campo n / 4; dentro, LT, GT, EQ y SO.
pub const fn cr(n: u32) -> Reg {
    const N: [u8; 32] = [16, 17, 18, 19, 186, 187, 188, 189, 172, 173, 174, 175, 195, 196, 197, 198, 199, 166, 167, 185, 168, 169, 170, 171, 180, 181, 182, 183, 176, 177, 178, 179];
    Reg(N[n as usize & 31])
}
/// Mitad 0 (más significativa) o 1 de un registro vectorial; 0-31 contienen los reales y 32-63 son v0-v31.
pub const fn vsr(n: u32, mitad: u32) -> Reg {
    let (n, m) = (n & 63, mitad & 1);
    if n < 32 {
        return Reg::v(n as u8, m == 1);
    }
    let i = (2 * (n - 32) + m) as u8;
    // El 24 es `Reg::CANARIO`, con un sentido propio en el resto del crate.
    Reg(match i { 0..32 => 32 + i, 32..48 => i - 32, 50 => 192, 48..58 => i - 26, _ => i + 102 })
}

struct V<'a> {
    t: T<'a>,
    m: Modo,
    w: u8,
    trampa: Option<Id>,
}
impl<'a> std::ops::Deref for V<'a> {
    type Target = T<'a>;
    fn deref(&self) -> &T<'a> { &self.t }
}
impl std::ops::DerefMut for V<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.t }
}

/// Acceso a memoria de un registro general.
#[derive(Clone, Copy, PartialEq)]
enum Acceso { Lee, LeeSigno, Escribe, LeeReal, EscribeReal }

impl V<'_> {
    // Propias, para que sus argumentos puedan leer de `self`.
    fn k(&mut self, v: u64, w: u8) -> Id { self.t.k(v, w) }
    fn opk(&mut self, o: B, a: Id, k: u64) -> Id { self.t.opk(o, a, k) }
    fn un(&mut self, o: U, a: Id, w: u8) -> Id { self.t.g.un(o, a, w) }
    fn si(&mut self, c: Id, a: Id, b: Id) -> Id { self.t.g.si(c, a, b) }
    fn not(&mut self, a: Id) -> Id { self.t.g.no(a) }
    fn indef(&mut self, w: u8) -> Id { self.t.g.indef(w) }
    fn rt(&self) -> u32 { self.c(25, 21) }
    fn ra(&self) -> u32 { self.c(20, 16) }
    fn rb(&self) -> u32 { self.c(15, 11) }

    fn lee(&mut self, n: u32, w: u8) -> Id {
        let v = self.t.g.reg(Reg::x(n as u8));
        self.un(U::Trunc, v, w)
    }
    /// En las direcciones y en algunas sumas, r0 como primer operando es el cero.
    fn lee0(&mut self, n: u32) -> Id { if n == 0 { self.k(0, self.w) } else { self.lee(n, self.w) } }
    fn pon_r(&mut self, n: u32, v: Id) {
        let v = self.un(U::Zext, v, 64);
        self.pon(Reg::x(n as u8), v);
    }
    fn pon_s(&mut self, n: u32, v: Id) {
        let v = self.un(U::Sext, v, self.w);
        self.pon_r(n, v);
    }
    /// Resultado de 32 bits cuya mitad alta no está definida.
    fn pon_32(&mut self, n: u32, v: Id) -> Id {
        let v = if self.w == 64 { let i = self.indef(32); self.junta(&[v, i]) } else { v };
        self.pon_r(n, v);
        v
    }
    fn lee_bit(&mut self, r: Reg) -> Id {
        let v = self.t.g.reg(r);
        self.un(U::Trunc, v, 1)
    }
    fn pon_bit(&mut self, r: Reg, v: Id) {
        let v = self.un(U::Zext, v, r.ancho());
        self.pon(r, v);
    }
    fn hilo(&mut self, r: Reg) -> Id {
        let v = self.t.g.reg(r);
        self.un(U::Trunc, v, self.w)
    }
    fn campo(&mut self, n: u32, b: [Id; 4]) {
        (0..4).for_each(|i| self.pon_bit(cr(4 * n + i), b[i as usize]));
    }
    fn compara(&mut self, campo: u32, a: Id, b: Id, signo: bool) {
        let o = if signo { B::Slt } else { B::Ult };
        let so = self.lee_bit(SO);
        let v = [self.op(o, a, b), self.op(o, b, a), self.op(B::Eq, a, b), so];
        self.campo(campo, v);
    }
    /// CR0 según el resultado, con la SO que deja la propia instrucción.
    fn registra(&mut self, v: Id) {
        let z = self.k(0, self.g.w(v));
        let so = match self.regs.iter().find(|x| x.0 == SO) { Some(x) => x.1, None => self.t.g.reg(SO) };
        let b = [self.op(B::Slt, v, z), self.op(B::Slt, z, v), self.op(B::Eq, v, z), so];
        self.campo(0, b);
    }
    fn si_registra(&mut self, v: Id) {
        if self.b(0) {
            let v = self.un(U::Zext, v, self.w);
            self.registra(v);
        }
    }
    fn desborda(&mut self, o: Id) {
        let so = self.t.g.reg(SO);
        let so = self.op(B::Or, so, o);
        self.pon_bit(OV, o);
        self.pon(SO, so);
    }
    fn solo64(&self) -> R<()> { self.exige(self.w == 64, "instrucción de 64 bits") }

    // ---- Memoria ----
    fn dir_d(&mut self, i: i64) -> Id {
        let a = self.lee0(self.ra());
        let i = i as u64 & masc(self.w);
        let d = self.opk(B::Add, a, i);
        self.un(U::Zext, d, 64)
    }
    fn dir_x(&mut self) -> Id {
        let (a, b) = (self.lee0(self.ra()), self.lee(self.rb(), self.w));
        let d = self.op(B::Add, a, b);
        self.un(U::Zext, d, 64)
    }
    fn mas(&mut self, d: Id, n: u64) -> Id {
        let v = self.opk(B::Add, d, n);
        if self.w == 32 { self.opk(B::And, v, 0xffff_ffff) } else { v }
    }
    fn vuelta(&mut self, v: Id) -> Id {
        let w = self.g.w(v);
        if w > 8 { self.un(U::Bswap, v, w) } else { v }
    }
    // Las lecturas y escrituras son en el orden del programa: quien ejecuta la IR sabe cuál es.
    fn carga(&mut self, d: Id, w: u8) -> Id {
        self.lee_mem(d, w)
    }
    fn descarga(&mut self, d: Id, v: Id) {
        self.guarda(d, v);
    }
    fn accede(&mut self, d: Id, a: Acceso, w: u8, actualiza: bool) -> R<()> {
        let (t, b) = (self.rt(), self.ra());
        if actualiza {
            self.exige(b != 0 && (b != t || !matches!(a, Acceso::Lee | Acceso::LeeSigno)), "actualización no válida")?;
        }
        match a {
            Acceso::Lee | Acceso::LeeSigno => { let v = self.carga(d, w); if a == Acceso::Lee { self.pon_r(t, v) } else { self.pon_s(t, v) } }
            Acceso::Escribe => { let v = self.lee(t, w); self.descarga(d, v) }
            Acceso::LeeReal => { let v = self.carga(d, w); let v = self.a_doble(v); self.pon_f(t, v) }
            Acceso::EscribeReal => { let v = self.f(t); let v = if w == 32 { self.a_simple(v) } else { v }; self.descarga(d, v) }
        }
        if actualiza {
            self.pon_r(b, d);
        }
        Ok(())
    }
    fn reserva(&mut self, w: u8, escribe: bool) -> R<()> {
        self.exige(w < 64 || self.w == 64, "instrucción de 64 bits")?;
        let d = self.dir_x();
        if !escribe {
            let v = self.carga(d, w);
            self.pon_r(self.rt(), v);
            let n = self.k(w as u64 / 8, 64);
            self.pon(Reg::MON_DIR, d);
            self.pon(Reg::MON_TAM, n);
            return Ok(());
        }
        self.exige(self.b(0), "sin asignar")?;
        let (md, mt) = (self.t.g.reg(Reg::MON_DIR), self.t.g.reg(Reg::MON_TAM));
        let (x, y) = (self.op(B::Eq, md, d), self.opk(B::Eq, mt, w as u64 / 8));
        let c = self.op(B::And, x, y);
        let (ant, n) = (self.carga(d, w), self.lee(self.rt(), w));
        let v = self.si(c, n, ant);
        self.descarga(d, v);
        let (z, so, cero) = (self.k(0, 1), self.lee_bit(SO), self.k(0, 64));
        self.campo(0, [z, z, c, so]);
        self.pon(Reg::MON_TAM, cero);
        Ok(())
    }

    // ---- Enteros ----
    /// a + b + c, y el acarreo.
    fn suma_c(&mut self, a: Id, b: Id, c: Option<Id>) -> (Id, Id) {
        let s = self.op(B::Add, a, b);
        let x = self.op(B::Ult, s, a);
        let Some(c) = c else { return (s, x) };
        let c = self.un(U::Zext, c, self.w);
        let r = self.op(B::Add, s, c);
        let y = self.op(B::Ult, r, s);
        (r, self.op(B::Or, x, y))
    }
    fn desborda_suma(&mut self, a: Id, b: Id, r: Id) {
        let (x, y) = (self.op(B::Xor, a, r), self.op(B::Xor, b, r));
        let o = self.op(B::And, x, y);
        let o = self.neg1(o);
        self.desborda(o);
    }
    fn division(&mut self, w: u8, signo: bool, resto: bool) -> R<()> {
        let (a, b) = (self.lee(self.ra(), w), self.lee(self.rb(), w));
        let mut mal = self.cero(b);
        let hi = if signo {
            let (x, y) = (self.opk(B::Eq, a, 1 << (w - 1)), self.opk(B::Eq, b, masc(w)));
            let d = self.op(B::And, x, y);
            mal = self.op(B::Or, mal, d);
            self.opk(B::Sar, a, w as u64 - 1)
        } else {
            self.k(0, w)
        };
        let uno = self.k(1, w);
        let d = self.si(mal, uno, b);
        let ((q, vq), (r, vr)) = (self.t.g.tmp(w), self.t.g.tmp(w));
        self.ef.push(Efecto::Dividir { q, r, w, signo, hi, lo: a, d });
        let i = self.indef(w);
        let v = self.si(mal, i, if resto { vr } else { vq });
        if w == 64 || resto {
            self.exige(!resto || !self.b(0), "sin asignar")?;
            // El resto de 32 bits se extiende solo en las versiones modernas; se deja sin fijar.
            let v = if w == 32 { self.pon_32(self.rt(), v) } else { self.pon_r(self.rt(), v); v };
            self.si_registra(v);
        } else {
            let v = self.pon_32(self.rt(), v);
            self.si_registra(v);
        }
        Ok(())
    }
    /// Instrucciones aritméticas de 9 bits de código, con OE en el bit 10. `None` si no es una de ellas.
    fn aritmetica(&mut self) -> R<Option<()>> {
        let (xo, oe, w) = (self.c(9, 1), self.b(10), self.w);
        let (ra, rb) = (self.ra(), self.rb());
        if matches!(xo, 104 | 200 | 202 | 232 | 234) {
            self.exige(rb == 0, "campo reservado")?;
        }
        if matches!(xo, 9 | 73 | 233 | 457 | 489) { self.solo64()?; }
        if matches!(xo, 9 | 11 | 73 | 75) { self.exige(!oe, "sin asignar")?; }
        let v = match xo {
            40 | 8 | 136 | 200 | 232 | 266 | 10 | 138 | 202 | 234 | 104 => {
                let resta = matches!(xo, 40 | 8 | 136 | 200 | 232 | 104);
                let a = self.lee(ra, w);
                let na = if resta { self.not(a) } else { a };
                let b = match xo { 200 | 202 | 104 => self.k(0, w), 232 | 234 => self.k(masc(w), w), _ => self.lee(rb, w) };
                // Con acarreo de entrada, el de XER; en las restas simples es un 1 implícito.
                let (r, c) = match xo {
                    40 | 8 | 104 => { let r = self.op(B::Sub, b, a); let c = self.op(B::Ult, b, a); (r, self.not(c)) }
                    266 | 10 => self.suma_c(a, b, None),
                    _ => { let c = self.lee_bit(CA); self.suma_c(na, b, Some(c)) }
                };
                if !matches!(xo, 40 | 266 | 104) { self.pon(CA, c); }
                if oe { self.desborda_suma(na, b, r); }
                r
            }
            235 => {
                let (a, b) = (self.lee(ra, 32), self.lee(rb, 32));
                let lo = self.op(B::Mul, a, b);
                let r = if w == 64 { let (a, b) = (self.un(U::Sext, a, 64), self.un(U::Sext, b, 64)); self.op(B::Mul, a, b) } else { lo };
                if oe {
                    let (h, s) = (self.op(B::MulHS, a, b), self.opk(B::Sar, lo, 31));
                    let o = self.op(B::Eq, h, s);
                    let o = self.not(o);
                    self.desborda(o);
                }
                r
            }
            233 => {
                let (a, b) = (self.lee(ra, 64), self.lee(rb, 64));
                let r = self.op(B::Mul, a, b);
                if oe {
                    let (h, s) = (self.op(B::MulHS, a, b), self.opk(B::Sar, r, 63));
                    let o = self.op(B::Eq, h, s);
                    let o = self.not(o);
                    self.desborda(o);
                }
                r
            }
            11 | 75 | 9 | 73 => {
                let e = if xo & 2 != 0 { 32 } else { 64 };
                let (a, b) = (self.lee(ra, e), self.lee(rb, e));
                let v = self.op(if xo < 64 { B::MulHU } else { B::MulHS }, a, b);
                let v = if e == 32 { self.pon_32(self.rt(), v) } else { self.pon_r(self.rt(), v); v };
                self.si_registra(v);
                return Ok(Some(()));
            }
            459 | 491 | 457 | 489 => {
                self.exige(!oe, "división que registra el desbordamiento")?;
                self.division(if xo & 2 != 0 { 32 } else { 64 }, xo >= 489, false)?;
                return Ok(Some(()));
            }
            _ => return Ok(None),
        };
        self.pon_r(self.rt(), v);
        self.si_registra(v);
        Ok(Some(()))
    }
    /// Máscara de bits mb..=me contados desde el más significativo de `w`, dando la vuelta si mb > me.
    fn mascara_mb(mb: u32, me: u32, w: u8) -> u64 {
        let (a, b) = (masc(w) >> mb, masc(w) & !((masc(w) >> 1) >> me));
        if mb <= me { a & b } else { a | b }
    }
    fn rota(&mut self, a: Id, n: Id) -> Id {
        // `desplaza` rota a la derecha.
        let w = self.g.w(a);
        let n = self.un(U::Neg, n, w);
        let n = self.opk(B::And, n, w as u64 - 1);
        self.desplaza(3, a, n)
    }
    fn rota_mete(&mut self, r: Id, m: u64, mete: bool) {
        let a = self.ra();
        let v = self.opk(B::And, r, m);
        let v = if mete { let d = self.lee(a, self.w); let d = self.opk(B::And, d, !m & masc(self.w)); self.op(B::Or, d, v) } else { v };
        self.pon_r(a, v);
        self.si_registra(v);
    }
    fn rota32(&mut self, mete: bool, por_reg: bool) {
        let (n, mb, me) = (self.rb(), self.c(10, 6), self.c(5, 1));
        let a = self.lee(self.rt(), 32);
        // Con máscaras que son un desplazamiento, el desplazamiento.
        let directo = match (mete || por_reg, n) { (false, 1..) if mb == 0 && me == 31 - n => Some(B::Shl), (false, 1..) if me == 31 && mb == 32 - n => Some(B::Shr), _ => None };
        if let Some(o) = directo {
            let v = self.opk(o, a, if o == B::Shl { n } else { 32 - n } as u64);
            let v = self.un(U::Zext, v, self.w);
            self.pon_r(self.ra(), v);
            self.si_registra(v);
            return;
        }
        let n = if por_reg { let n = self.lee(n, 32); self.opk(B::And, n, 31) } else { self.k(n as u64, 32) };
        let r = self.rota(a, n);
        let (mut m, mut v) = (Self::mascara_mb(mb, me, 32), self.un(U::Zext, r, self.w));
        if self.w == 64 && mb > me {
            // La palabra girada se repite en la mitad alta.
            v = self.junta(&[r, r]);
            m |= 0xffff_ffff << 32;
        }
        self.rota_mete(v, m, mete);
    }
    fn rota64(&mut self) -> R<()> {
        self.solo64()?;
        let (sh, m) = (self.rb() | (self.b(1) as u32) << 5, self.c(10, 6) | (self.b(5) as u32) << 5);
        let a = self.lee(self.rt(), 64);
        let xo = self.c(4, 2);
        if xo >= 4 {
            self.exige(xo == 4, "sin asignar")?;
            let n = self.lee(self.rb(), 64);
            let n = self.opk(B::And, n, 63);
            let r = self.rota(a, n);
            let m = if self.b(1) { Self::mascara_mb(0, m, 64) } else { Self::mascara_mb(m, 63, 64) };
            self.rota_mete(r, m, false);
            return Ok(());
        }
        // Con máscaras que son un desplazamiento, el desplazamiento.
        let directo = match xo { 0 if sh != 0 && m == 64 - sh => Some(B::Shr), 1 if m == 63 - sh => Some(B::Shl), _ => None };
        if let Some(o) = directo {
            let v = self.opk(o, a, if o == B::Shl { sh } else { m } as u64);
            self.pon_r(self.ra(), v);
            self.si_registra(v);
            return Ok(());
        }
        if xo == 2 && sh + m < 64 {
            // Los bits de abajo, desplazados.
            let v = self.opk(B::And, a, masc((64 - sh - m) as u8));
            let v = self.opk(B::Shl, v, sh as u64);
            self.pon_r(self.ra(), v);
            self.si_registra(v);
            return Ok(());
        }
        let n = self.k(sh as u64, 64);
        let r = self.rota(a, n);
        let m = match xo { 0 => Self::mascara_mb(m, 63, 64), 1 => Self::mascara_mb(0, m, 64), _ => Self::mascara_mb(m, 63 - sh, 64) };
        self.rota_mete(r, m, xo == 3);
        Ok(())
    }
    fn trampa_si(&mut self, a: Id, b: Id) {
        let to = self.rt();
        let mut c = self.k((to == 31) as u64, 1);
        for (i, (o, vuelta)) in [(B::Ult, true), (B::Ult, false), (B::Eq, false), (B::Slt, true), (B::Slt, false)].into_iter().enumerate() {
            if to >> i & 1 == 1 {
                let x = if vuelta { self.op(o, b, a) } else { self.op(o, a, b) };
                c = self.op(B::Or, c, x);
            }
        }
        self.trampa = Some(c);
    }
    /// Desplazamiento a la derecha con signo: CA indica si un negativo pierde unos.
    fn sar(&mut self, a: Id, n: Id) {
        let w = self.g.w(a);
        let v = self.op(B::Sar, a, n);
        let unos = self.k(masc(w), w);
        let m = self.op(B::Shl, unos, n);
        let m = self.un(U::Not, m, w);
        let p = self.op(B::And, a, m);
        let (z, s) = (self.cero(p), self.neg1(a));
        let nz = self.not(z);
        let c = self.op(B::And, s, nz);
        self.pon(CA, c);
        let v = self.un(U::Sext, v, self.w);
        self.pon_r(self.ra(), v);
        self.si_registra(v);
    }
    fn popcnt(&mut self, a: Id, e: u8) -> Id {
        let w = self.g.w(a);
        let v: Vec<Id> = (0..w / e).map(|i| { let x = self.opk(B::Shr, a, (i * e) as u64); let x = self.un(U::Trunc, x, e); self.un(U::Popcnt, x, e) }).collect();
        self.junta(&v)
    }
    fn op31(&mut self) -> R<()> {
        use Acceso::*;
        if self.c(5, 1) == 15 {
            let c = self.lee_bit(cr(self.c(10, 6)));
            let (a, b) = (self.lee0(self.ra()), self.lee(self.rb(), self.w));
            let v = self.si(c, a, b);
            self.exige(!self.b(0), "sin asignar")?;
            self.pon_r(self.rt(), v);
            return Ok(());
        }
        if self.aritmetica()?.is_some() {
            return Ok(());
        }
        let (rt, ra, rb, xo, w, rc) = (self.rt(), self.ra(), self.rb(), self.c(10, 1), self.w, self.b(0));
        if self.c(10, 2) == 413 {
            self.solo64()?;
            let a = self.lee(rt, 64);
            let n = self.k((rb | (self.b(1) as u32) << 5) as u64, 64);
            self.sar(a, n);
            return Ok(());
        }
        if self.c(10, 2) == 445 {
            self.solo64()?;
            let a = self.lee(rt, 32);
            let a = self.un(U::Sext, a, 64);
            let v = self.opk(B::Shl, a, (rb | (self.b(1) as u32) << 5) as u64);
            self.pon_r(ra, v);
            self.si_registra(v);
            return Ok(());
        }
        // Lecturas y escrituras indexadas: (tipo, ancho, actualiza).
        let mem = match xo {
            21 | 53 => Some((Lee, 64)), 23 | 55 => Some((Lee, 32)), 87 | 119 => Some((Lee, 8)), 279 | 311 => Some((Lee, 16)),
            343 | 375 => Some((LeeSigno, 16)), 341 | 373 => Some((LeeSigno, 32)),
            149 | 181 => Some((Escribe, 64)), 151 | 183 => Some((Escribe, 32)), 215 | 247 => Some((Escribe, 8)), 407 | 439 => Some((Escribe, 16)),
            535 | 567 => Some((LeeReal, 32)), 599 | 631 => Some((LeeReal, 64)), 663 | 695 => Some((EscribeReal, 32)), 727 | 759 => Some((EscribeReal, 64)),
            _ => None,
        };
        // Las que admiten Rc (en las reservas, una pista).
        let con_rc = matches!(xo, 20 | 52 | 84 | 116 | 24 | 26..=28 | 58 | 60 | 124 | 284 | 316 | 412 | 444 | 476 | 536 | 538 | 539 | 570 | 792 | 794 | 824 | 922 | 954 | 986 | 150 | 214 | 694 | 726);
        self.exige(!rc || con_rc || self.es_vectorial(xo), "campo reservado")?;
        if let Some((a, e)) = mem {
            if (e == 64 && matches!(a, Lee | Escribe)) || (a == LeeSigno && e == 32) { self.solo64()?; }
            let d = self.dir_x();
            return self.accede(d, a, e, xo & 32 != 0);
        }
        match xo {
            0 | 32 => {
                self.exige(rt & 2 == 0 && (rt & 1 == 0 || w == 64), "sin asignar")?;
                let e = if rt & 1 == 1 { 64 } else { 32 };
                let (a, b) = (self.lee(ra, e), self.lee(rb, e));
                self.compara(rt >> 2, a, b, xo == 0);
            }
            4 | 68 => {
                let e = if xo == 4 { 32 } else { self.solo64()?; 64 };
                let (a, b) = (self.lee(ra, e), self.lee(rb, e));
                self.trampa_si(a, b);
            }
            28 | 60 | 124 | 284 | 316 | 412 | 444 | 476 => {
                let (s, b) = (self.lee(rt, w), self.lee(rb, w));
                let v = match xo {
                    28 => self.op(B::And, s, b),
                    60 => { let b = self.not(b); self.op(B::And, s, b) }
                    124 => { let v = self.op(B::Or, s, b); self.not(v) }
                    284 => { let v = self.op(B::Xor, s, b); self.not(v) }
                    316 => self.op(B::Xor, s, b),
                    412 => { let b = self.not(b); self.op(B::Or, s, b) }
                    444 => self.op(B::Or, s, b),
                    _ => { let v = self.op(B::And, s, b); self.not(v) }
                };
                self.pon_r(ra, v);
                self.si_registra(v);
            }
            24 | 536 | 27 | 539 | 792 | 794 => {
                let e = if matches!(xo, 27 | 539 | 794) { self.solo64()?; 64u8 } else { 32 };
                let (a, n) = (self.lee(rt, e), self.lee(rb, e));
                // Un bit más que el ancho: desde ahí el resultado es 0, o el signo.
                let n = self.opk(B::And, n, 2 * e as u64 - 1);
                if xo >= 792 {
                    self.sar(a, n);
                } else {
                    let v = self.op(if xo < 100 { B::Shl } else { B::Shr }, a, n);
                    self.pon_r(ra, v);
                    self.si_registra(v);
                }
            }
            824 => { let a = self.lee(rt, 32); let n = self.k(rb as u64, 32); self.sar(a, n) }
            26 | 58 | 538 | 570 | 922 | 954 | 986 | 122 | 378 | 506 | 154 | 186 => {
                self.exige(rb == 0, "campo reservado")?;
                if matches!(xo, 58 | 570 | 986 | 506 | 186) { self.solo64()?; }
                let e = if matches!(xo, 58 | 570 | 506 | 186) { 64 } else { 32 };
                let a = self.lee(rt, e);
                let v = match xo {
                    26 | 58 => self.un(U::Clz, a, e),
                    538 | 570 => self.un(U::Ctz, a, e),
                    922 | 954 | 986 => { let x = self.un(U::Trunc, a, match xo { 922 => 16, 954 => 8, _ => 32 }); self.un(U::Sext, x, w) }
                    122 | 378 => { let a = self.lee(rt, w); self.popcnt(a, if xo == 122 { 8 } else { 32 }) }
                    506 => self.un(U::Popcnt, a, 64),
                    _ => {
                        // Paridad del bit bajo de cada byte, por palabras o en total.
                        let a = self.lee(rt, w);
                        let a = self.opk(B::And, a, 0x0101_0101_0101_0101 & masc(w));
                        let v = self.popcnt(a, e);
                        self.opk(B::And, v, if e == 32 { 0x1_0000_0001 & masc(w) } else { 1 })
                    }
                };
                self.pon_r(ra, v);
                self.si_registra(v);
            }
            508 => {
                let (a, b) = (self.lee(rt, w), self.lee(rb, w));
                let v: Vec<Id> = (0..w as u64 / 8).map(|i| {
                    let (x, y) = (self.opk(B::Shr, a, 8 * i), self.opk(B::Shr, b, 8 * i));
                    let (x, y) = (self.un(U::Trunc, x, 8), self.un(U::Trunc, y, 8));
                    let c = self.op(B::Eq, x, y);
                    self.un(U::Sext, c, 8)
                }).collect();
                let v = self.junta(&v);
                self.pon_r(ra, v);
            }
            265 | 267 | 777 | 779 => {
                let e = if xo & 2 != 0 { 32 } else { self.solo64()?; 64 };
                self.division(e, xo > 512, true)?;
            }
            128 => {
                self.exige(ra & 3 == 0 && rb == 0, "campo reservado")?;
                let (l, g) = (self.lee_bit(cr(ra)), self.lee_bit(cr(ra + 1)));
                let (menos, uno, z) = (self.k(masc(w), w), self.k(1, w), self.k(0, w));
                let v = self.si(g, uno, z);
                let v = self.si(l, menos, v);
                self.pon_r(rt, v);
            }
            534 | 790 | 532 | 662 | 918 | 660 => {
                let e = match xo { 534 | 662 => 32, 790 | 918 => 16, _ => { self.solo64()?; 64 } };
                let d = self.dir_x();
                if matches!(xo, 534 | 790 | 532) {
                    let v = self.lee_mem(d, e);
                    let v = self.vuelta(v);
                    self.pon_r(rt, v);
                } else {
                    let v = self.lee(rt, e);
                    let v = self.vuelta(v);
                    self.guarda(d, v);
                }
            }
            855 | 887 => { let d = self.dir_x(); let v = self.carga(d, 32); let v = self.un(if xo == 855 { U::Sext } else { U::Zext }, v, 64); self.pon_f(rt, v) }
            983 => { let d = self.dir_x(); let v = self.f(rt); let v = self.un(U::Trunc, v, 32); self.descarga(d, v) }
            20 | 52 | 84 | 116 => self.reserva(match xo { 20 => 32, 52 => 8, 84 => 64, _ => 16 }, false)?,
            150 | 214 | 694 | 726 => self.reserva(match xo { 150 => 32, 214 => 64, 694 => 8, _ => 16 }, true)?,
            // Pistas de caché y barreras.
            246 | 278 => {}
            54 | 854 => self.exige(rt == 0 && (xo == 54 || ra | rb == 0), "campo reservado")?,
            86 => self.exige(rt < 2, "campo reservado")?,
            598 => self.exige(rt < 4 && ra | rb == 0, "campo reservado")?,
            1014 => return self.no("dcbz: depende del tamaño de línea de la caché"),
            19 => {
                let uno = self.b(20);
                let m = self.c(19, 12);
                self.exige(if uno { m.is_power_of_two() } else { ra == 0 } && self.c(12, 11) & if uno { 1 } else { 3 } == 0, "campo reservado")?;
                let v: Vec<Id> = (0..32).rev().map(|i| if uno && m >> (7 - i / 4) & 1 == 0 { self.indef(1) } else { self.lee_bit(cr(i)) }).collect();
                let v = self.junta(&v);
                self.pon_r(rt, v);
            }
            144 => {
                let m = self.c(19, 12);
                self.exige((!self.b(20) || m.is_power_of_two()) && !self.b(11), "campo reservado")?;
                let a = self.lee(rt, 32);
                for i in (0..32).filter(|i| m >> (7 - i / 4) & 1 == 1) {
                    let v = self.opk(B::Shr, a, 31 - i as u64);
                    let v = self.un(U::Trunc, v, 1);
                    self.pon_bit(cr(i), v);
                }
            }
            339 | 467 => match (ra | rb << 5, xo) {
                (8 | 9, 339) => { let v = self.hilo(if ra == 8 { LR } else { CTR }); self.pon_r(rt, v) }
                (8 | 9, _) => { let v = self.lee(rt, w); let v = self.un(U::Zext, v, 64); self.pon(if ra == 8 { LR } else { CTR }, v) }
                (1, 467) => {
                    let a = self.lee(rt, 32);
                    for (r, i) in [(SO, 31), (OV, 30), (CA, 29)] {
                        let v = self.opk(B::Shr, a, i);
                        let v = self.un(U::Trunc, v, 1);
                        self.pon_bit(r, v);
                    }
                }
                _ => return self.no("registro del procesador"),
            },
            371 | 755 | 146 | 178 | 83 => return self.no("registro del procesador"),
            _ if self.es_vectorial(xo) => return self.memoria_v(xo),
            _ => return self.no("sin asignar"),
        }
        Ok(())
    }
    /// Todo menos los saltos.
    fn una(&mut self) -> R<()> {
        use Acceso::*;
        let (rt, ra, w, op) = (self.rt(), self.ra(), self.w, self.c(31, 26));
        let (i, u) = (self.cs(15, 0), self.c(15, 0) as u64);
        match op {
            2 | 3 => {
                let e = if op == 3 { 32 } else { self.solo64()?; 64 };
                let (a, b) = (self.lee(ra, e), self.k(i as u64 & masc(e), e));
                self.trampa_si(a, b);
            }
            4 => self.vmx()?,
            7 => { let a = self.lee(ra, w); let v = self.opk(B::Mul, a, i as u64 & masc(w)); self.pon_r(rt, v) }
            8 => {
                let (a, k) = (self.lee(ra, w), self.k(i as u64 & masc(w), w));
                let (v, c) = (self.op(B::Sub, k, a), self.op(B::Ult, k, a));
                let c = self.not(c);
                self.pon(CA, c);
                self.pon_r(rt, v);
            }
            10 | 11 => {
                self.exige(rt & 2 == 0 && (rt & 1 == 0 || w == 64), "sin asignar")?;
                let e = if rt & 1 == 1 { 64 } else { 32 };
                let a = self.lee(ra, e);
                let b = self.k(if op == 10 { u } else { i as u64 } & masc(e), e);
                self.compara(rt >> 2, a, b, op == 11);
            }
            12 | 13 => {
                let (a, k) = (self.lee(ra, w), self.k(i as u64 & masc(w), w));
                let (v, c) = self.suma_c(a, k, None);
                self.pon(CA, c);
                self.pon_r(rt, v);
                if op == 13 { self.registra(v); }
            }
            14 | 15 => { let a = self.lee0(ra); let v = self.opk(B::Add, a, (if op == 15 { i << 16 } else { i }) as u64 & masc(w)); self.pon_r(rt, v) }
            19 => match self.c(10, 1) {
                0 => {
                    self.exige(rt & 3 == 0 && ra & 3 == 0 && self.rb() == 0 && !self.b(0), "campo reservado")?;
                    let v: Vec<Id> = (0..4).map(|i| self.lee_bit(cr(ra + i))).collect();
                    self.campo(rt >> 2, [v[0], v[1], v[2], v[3]]);
                }
                xo @ (33 | 129 | 193 | 225 | 257 | 289 | 417 | 449) => {
                    self.exige(!self.b(0), "campo reservado")?;
                    let (a, b) = (self.lee_bit(cr(ra)), self.lee_bit(cr(self.rb())));
                    let b = if matches!(xo, 129 | 417) { self.not(b) } else { b };
                    let v = self.op(match xo { 129 | 225 | 257 => B::And, 193 | 289 => B::Xor, _ => B::Or }, a, b);
                    let v = if matches!(xo, 33 | 225 | 289) { self.not(v) } else { v };
                    self.pon_bit(cr(rt), v);
                }
                150 => self.exige(self.c(25, 11) == 0 && !self.b(0), "campo reservado")?,
                _ if self.c(5, 1) == 2 => {
                    self.solo64()?;
                    let d = self.c(15, 6) << 6 | self.c(20, 16) << 1 | self.c(0, 0);
                    let v = self.k(self.dir.wrapping_add(4).wrapping_add((d as i16 as i64 as u64) << 16), 64);
                    self.pon_r(rt, v);
                }
                _ => return self.no("sin asignar"),
            },
            20 | 21 | 23 => self.rota32(op == 20, op == 23),
            24..=29 => {
                let k = if op & 1 == 1 { u << 16 } else { u };
                let a = self.lee(rt, w);
                let v = self.opk(match op { 24 | 25 => B::Or, 26 | 27 => B::Xor, _ => B::And }, a, k);
                self.pon_r(ra, v);
                if op >= 28 { self.registra(v); }
            }
            30 => self.rota64()?,
            31 => self.op31()?,
            32..=45 | 48..=55 => {
                let (a, e) = match op & !1 {
                    32 => (Lee, 32), 34 => (Lee, 8), 36 => (Escribe, 32), 38 => (Escribe, 8), 40 => (Lee, 16), 42 => (LeeSigno, 16), 44 => (Escribe, 16),
                    48 => (LeeReal, 32), 50 => (LeeReal, 64), 52 => (EscribeReal, 32), _ => (EscribeReal, 64),
                };
                let d = self.dir_d(i);
                self.accede(d, a, e, op & 1 == 1)?;
            }
            46 | 47 => {
                self.exige(self.m.mayor, "lectura múltiple con el orden menor")?;
                self.exige(op == 47 || ra < rt, "la base está entre los registros que se leen")?;
                let d = self.dir_d(i);
                for (j, n) in (rt..32).enumerate() {
                    let d = self.mas(d, 4 * j as u64);
                    if op == 46 { let v = self.carga(d, 32); self.pon_r(n, v) } else { let v = self.lee(n, 32); self.descarga(d, v) }
                }
            }
            58 | 62 => {
                self.solo64()?;
                let d = self.dir_d(i & !3);
                match (op, u & 3) {
                    (58, x @ 0..=1) => self.accede(d, Lee, 64, x == 1)?,
                    (58, 2) => self.accede(d, LeeSigno, 32, false)?,
                    (62, x @ 0..=1) => self.accede(d, Escribe, 64, x == 1)?,
                    _ => return self.no("acceso de 16 bytes"),
                }
            }
            57 | 61 => { self.solo64()?; self.memoria_dq(op == 61)? }
            59 | 63 => self.reales(op == 63)?,
            60 => { self.solo64()?; self.vsx()? }
            56 => return self.no("acceso de 16 bytes"),
            17 => return self.no("llamada al sistema"),
            _ => return self.no("sin asignar"),
        }
        Ok(())
    }

    fn saltos(&mut self) -> R<Option<Vec<Paso>>> {
        let (op, w, lk) = (self.c(31, 26), self.w, self.b(0));
        let sigue = self.dir.wrapping_add(4) & masc(w);
        let base = if self.b(1) { 0 } else { self.dir };
        let mut pasos = vec![];
        let (indirecto, cond) = match (op, self.c(10, 1)) {
            (18, _) => (None, false),
            (16, _) => (None, true),
            (19, 16) => (Some(LR), true),
            (19, 528) => (Some(CTR), true),
            _ => return Ok(None),
        };
        let fin = match indirecto {
            None => {
                let d = if op == 18 { self.cs(25, 2) << 2 } else { self.cs(15, 2) << 2 };
                let d = base.wrapping_add(d as u64) & masc(w);
                // Saltar a lo que sigue solo sirve para conocer la dirección.
                if lk && d != sigue { let a = self.k(d, 64); Fin::Llama { a, vuelve: sigue } } else { Fin::Sigue(Destino(d, 0)) }
            }
            Some(r) => {
                let a = self.t.g.reg(r);
                if lk { Fin::Llama { a, vuelve: sigue } } else if r == LR { Fin::RetornaA(a) } else { Fin::Indirecto(a) }
            }
        };
        let (bo, bi) = (self.rt(), self.ra());
        let mut c = self.k(1, 1);
        if cond {
            self.exige(indirecto.is_none() || self.c(15, 13) == 0, "campo reservado")?;
            if bo & 4 == 0 {
                self.exige(indirecto != Some(CTR), "cuenta y salta por CTR")?;
                let v = self.hilo(CTR);
                let v = self.opk(B::Add, v, masc(w));
                let z = self.cero(v);
                c = if bo & 2 != 0 { z } else { self.not(z) };
                let v = self.un(U::Zext, v, 64);
                self.pon(CTR, v);
            }
            if bo & 16 == 0 {
                let b = self.lee_bit(cr(bi));
                let b = if bo & 8 != 0 { b } else { self.not(b) };
                c = self.op(B::And, c, b);
            }
        }
        if lk {
            let k = self.k(sigue, 64);
            self.pon(LR, k);
        }
        let mut regs = std::mem::take(&mut self.regs);
        if self.g.constante(c) != Some(1) {
            // El enlace y la cuenta cambian aunque no se salte.
            self.exige(!(lk && indirecto == Some(LR)), "llamada condicional por LR")?;
            if let Fin::Sigue(d) = fin {
                return Ok(Some(vec![Paso { efectos: vec![], regs, fin: Fin::Rama { c, si: d, no: Destino(sigue, 0) } }]));
            }
            pasos.push(Paso { efectos: vec![], regs, fin: Fin::Rama { c, si: Destino(self.dir, 1), no: Destino(sigue, 0) } });
            regs = vec![];
        }
        pasos.push(Paso { efectos: vec![], regs, fin });
        Ok(Some(pasos))
    }
}

/// Registro base y desplazamiento de la ranura que lee un trozo de la PLT que solo salta a su contenido. `w` da sus palabras.
pub fn ranura_plt(w: impl Fn(u64) -> u32, m: Modo) -> Option<(Reg, i64)> {
    let bajo = |p: u32| (p as i16) as i64;
    if m.x64 {
        // [std r2, 24(r1)]; [addis r12, r2, n]; ld r12, n(r12); mtctr r12; bctr
        let k = u64::from(w(0) == 0xf841_0018);
        let (alto, k, base) = if w(k) >> 16 == 0x3d82 { (bajo(w(k)) << 16, k + 1, 0xe98c) } else { (0, k, 0xe982) };
        return (w(k) >> 16 == base && w(k) & 3 == 0 && w(k + 1) == 0x7d89_03a6 && w(k + 2) == 0x4e80_0420).then(|| (Reg::x(2), alto + bajo(w(k))));
    }
    // [addis r11, r30, n | lis r11, n]; lwz r11, n(r11); mtctr r11; bctr
    let (r, alto, k) = match w(0) >> 16 { 0x3d7e => (30, bajo(w(0)) << 16, 1), 0x3d60 => (0, bajo(w(0)) << 16, 1), _ => (30, 0, 0) };
    (w(k) >> 16 == if k == 1 { 0x816b } else { 0x817e } && w(k + 1) == 0x7d69_03a6 && w(k + 2) == 0x4e80_0420).then(|| (Reg::x(r), alto + bajo(w(k))))
}

/// Traduce la instrucción `palabra` (ya en el orden del procesador), que está en `dir`.
pub fn traducir(g: &mut Grafo, dir: u64, palabra: u32, m: Modo) -> R<Vec<Paso>> {
    let w = if m.x64 { 64 } else { 32 };
    let dir = dir & masc(w);
    let mut v = V { t: T::nueva(g, dir, palabra), m, w, trampa: None };
    v.exige(dir & 3 == 0, "dirección sin alinear")?;
    if let Some(p) = v.saltos()? {
        return Ok(p);
    }
    v.una()?;
    let sigue = Destino(dir.wrapping_add(4) & masc(w), 0);
    let Some(c) = v.trampa else { return v.t.termina(Fin::Sigue(sigue)) };
    let trampa = Paso { efectos: vec![], regs: vec![], fin: Fin::Trampa };
    Ok(if g.constante(c) == Some(1) {
        vec![trampa]
    } else {
        vec![Paso { efectos: vec![], regs: vec![], fin: Fin::Rama { c, si: Destino(dir, 1), no: sigue } }, trampa]
    })
}
