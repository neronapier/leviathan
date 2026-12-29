//! Semántica de SPARC: V8, V8+ (V9 en programas de 32 bits) y V9 de 64, siempre con el byte de más peso primero. Decodificador propio.
//!
//! Un salto y su ranura de retardo se traducen juntos, como una instrucción de 8 bytes; si la ranura solo se ejecuta al
//! saltar, en dos partes.
//!
//! Ventanas de registros: `save` guarda los registros locales y de entrada en el sitio que el convenio les reserva al pie de
//! la pila de quien llama (donde el sistema los deja cuando no quedan ventanas), y `restore` los recoge de ahí. Los nuevos
//! quedan sin definir. Así cada función ve sus 32 registros como en cualquier otra arquitectura.
//!
//! Registros: g0-g7, o0-o7, l0-l7 e i0-i7 son `Reg::x(0..32)`. En V9, la pila lleva un desplazamiento de 2047: aquí o6 e i6
//! se guardan ya sumados, para que las direcciones queden alineadas. El real d(2k) es `Reg::v(k, false)`, con f(2k) en la
//! mitad alta. Las condiciones de coma flotante van en cuatro registros de un bit, uno por resultado.
//!
//! Supuestos: FSR al más cercano y sin excepciones (leerlo o cambiarlo: `ir::estado_fp`), un solo hilo, direcciones
//! alineadas donde se exige, y sin fijar la carga útil ni el signo de los NaN que da la aritmética.
use crate::arm64::{NoSoportada, Redondeo, T};
use crate::ir::*;

type R<X> = Result<X, NoSoportada>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Modo {
    /// V9 con registros y direcciones de 64 bits.
    pub x64: bool,
    /// Con las instrucciones de V9; en 32 bits (V8+), salvo las que necesitan registros enteros de 64.
    pub v9: bool,
}
/// Registro Y: mitad alta de los productos y dividendos de 32 bits.
pub const Y: Reg = Reg(160);
/// Resultado `que` (0 menor, 1 mayor, 2 sin orden, 3 igual) de la condición real `n`.
pub const fn fcc(n: u32, que: u32) -> Reg { Reg(161 + 4 * n as u8 + que as u8) }
/// Condiciones de 64 bits: negativo, cero, desbordamiento y acarreo.
pub const XCC: [Reg; 4] = [Reg(186), Reg(187), Reg(188), Reg(189)];
const ICC: [Reg; 4] = [Reg::SF, Reg::ZF, Reg::OF, Reg::CF];
/// Desplazamiento de la pila en V9.
pub const SESGO: u64 = 2047;
const O6: u32 = 14;
const O7: u32 = 15;
const I6: u32 = 30;
const I7: u32 = 31;

struct V<'a> {
    t: T<'a>,
    m: Modo,
    w: u8,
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
    /// La ranura solo se ejecuta si se salta; en un salto incondicional, nunca.
    anula: bool,
    /// `return`: antes de la ranura se recupera la ventana.
    recupera: bool,
}

impl V<'_> {
    fn k(&mut self, v: u64, w: u8) -> Id { self.t.k(v, w) }
    fn opk(&mut self, o: B, a: Id, k: u64) -> Id { self.t.opk(o, a, k) }
    fn un(&mut self, o: U, a: Id, w: u8) -> Id { self.t.g.un(o, a, w) }
    fn si(&mut self, c: Id, a: Id, b: Id) -> Id { self.t.g.si(c, a, b) }
    fn n_o(&mut self, a: Id) -> Id { self.t.g.no(a) }
    /// Para lo que usa registros enteros de 64 bits.
    fn exige64(&self) -> R<()> {
        self.exige(!self.m.v9 || self.m.x64, "registros de 64 bits en un programa de 32")?;
        self.exige(self.m.x64, "sin asignar")
    }
    fn rd(&self) -> u32 { self.c(29, 25) }
    fn rs1(&self) -> u32 { self.c(18, 14) }
    fn rs2(&self) -> u32 { self.c(4, 0) }

    /// Valor actual de un registro: ve lo que ya ha escrito un salto antes de su ranura.
    fn lee(&mut self, n: u32, w: u8) -> Id {
        if n == 0 {
            return self.k(0, w);
        }
        let r = Reg::x(n as u8);
        let v = match self.regs.iter().find(|x| x.0 == r) { Some(x) => x.1, None => self.t.g.reg(r) };
        let v = if self.m.x64 && matches!(n, O6 | I6) { self.opk(B::Sub, v, SESGO) } else { v };
        self.un(U::Trunc, v, w)
    }
    /// Escribe extendiendo con ceros.
    fn escribe(&mut self, n: u32, v: Id) {
        if n == 0 {
            return;
        }
        let v = self.un(U::Zext, v, 64);
        let v = if self.m.x64 && matches!(n, O6 | I6) { self.opk(B::Add, v, SESGO) } else { v };
        self.pon(Reg::x(n as u8), v);
    }
    /// Segundo operando: registro o inmediato de 13 bits.
    fn op2(&mut self, w: u8) -> Id {
        if self.b(13) { let i = self.cs(12, 0) as u64; self.k(i & masc(w), w) } else { let n = self.rs2(); self.lee(n, w) }
    }
    fn exige_op2(&self) -> R<()> {
        self.exige(self.b(13) || self.c(12, 5) == 0, "campo reservado")
    }
    fn base(&mut self) -> R<Id> {
        self.exige_op2()?;
        let (a, b) = (self.lee(self.rs1(), self.w), self.op2(self.w));
        let d = self.op(B::Add, a, b);
        Ok(self.un(U::Zext, d, 64))
    }
    fn mas(&mut self, d: Id, k: u64) -> Id {
        let d = self.un(U::Trunc, d, self.w);
        let d = self.opk(B::Add, d, k);
        self.un(U::Zext, d, 64)
    }

    // ---- Condiciones ----
    fn anota(&mut self, donde: [Reg; 4], v: [Id; 4]) {
        donde.into_iter().zip(v).for_each(|(r, x)| self.pon(r, x));
    }
    /// Condiciones de un resultado con las dos anchuras; `f` da desbordamiento y acarreo.
    fn condiciones(&mut self, r: Id, f: impl Fn(&mut Self, u8, Id) -> (Id, Id)) {
        for (w, donde) in [(32, ICC), (64, XCC)] {
            if w > self.w {
                continue;
            }
            let x = self.un(U::Trunc, r, w);
            let (n, z) = (self.neg1(x), self.cero(x));
            let (v, c) = f(self, w, x);
            self.anota(donde, [n, z, v, c]);
        }
    }
    fn suma(&mut self, a: Id, b: Id, lleva: Option<Id>, resta: bool, anota: bool) -> Id {
        let mut r = self.op(if resta { B::Sub } else { B::Add }, a, b);
        if let Some(c) = lleva {
            let c = self.un(U::Zext, c, self.w);
            r = self.op(if resta { B::Sub } else { B::Add }, r, c);
        }
        if anota {
            self.condiciones(r, |s, w, r| {
                let (a, b) = (s.un(U::Trunc, a, w), s.un(U::Trunc, b, w));
                let mut c = if resta { s.op(B::Ult, a, b) } else { s.op(B::Ult, r, a) };
                if let Some(l) = lleva {
                    let ig = if resta { s.op(B::Eq, a, b) } else { s.op(B::Eq, r, a) };
                    let x = s.op(B::And, l, ig);
                    c = s.op(B::Or, c, x);
                }
                let x = s.op(B::Xor, a, if resta { b } else { r });
                let y = s.op(B::Xor, if resta { a } else { b }, r);
                let o = s.op(B::And, x, y);
                (s.neg1(o), c)
            });
        }
        r
    }
    fn sin_acarreo(&mut self, r: Id) {
        self.condiciones(r, |s, _, _| { let z = s.k(0, 1); (z, z) });
    }
    /// Condición entera de 4 bits sobre `icc` o `xcc`.
    fn cond(&mut self, c: u32, xcc: bool) -> Id {
        let [n, z, v, cf] = if xcc { XCC } else { ICC }.map(|r| self.t.g.reg(r));
        let x = match c & 7 {
            0 => self.k(0, 1),
            1 => z,
            2 => { let d = self.op(B::Xor, n, v); self.op(B::Or, z, d) }
            3 => self.op(B::Xor, n, v),
            4 => self.op(B::Or, cf, z),
            5 => cf,
            6 => n,
            _ => v,
        };
        if c & 8 != 0 { self.n_o(x) } else { x }
    }
    fn lee_fcc(&mut self, n: u32, que: u32) -> Id {
        let r = self.t.g.reg(fcc(n, que));
        self.un(U::Trunc, r, 1)
    }
    /// Condición de V9, con el selector de `icc`, `xcc` o una de las cuatro reales.
    fn cond9(&mut self, c: u32, cual: u32) -> R<Id> {
        match cual {
            0..=3 => Ok(self.cond_real(c, cual)),
            4 => Ok(self.cond(c, false)),
            6 => { self.exige64()?; Ok(self.cond(c, true)) }
            _ => self.no("sin asignar"),
        }
    }
    fn cond_real(&mut self, c: u32, n: u32) -> Id {
        // Los resultados que cumplen cada una de las ocho primeras (menor 1, mayor 2, sin orden 4); las otras son sus contrarias.
        let m = [0, 7, 3, 5, 1, 6, 2, 4][c as usize & 7];
        if m == 7 {
            let e = self.lee_fcc(n, 3);
            return if c & 8 != 0 { e } else { self.n_o(e) };
        }
        let mut x = self.k(0, 1);
        for i in (0..3).filter(|i| m >> i & 1 == 1) {
            let y = self.lee_fcc(n, i);
            x = self.op(B::Or, x, y);
        }
        if c & 8 != 0 { self.n_o(x) } else { x }
    }
    /// Condición sobre un registro: 1 cero, 2 menor o igual que cero, 3 menor; con el bit 2, lo contrario.
    fn cond_reg(&mut self, c: u32, a: Id) -> R<Id> {
        let x = match c & 3 {
            1 => self.cero(a),
            2 => { let z = self.k(0, 64); let m = self.op(B::Slt, z, a); self.n_o(m) }
            3 => self.neg1(a),
            _ => return self.no("sin asignar"),
        };
        Ok(if c & 4 != 0 { self.n_o(x) } else { x })
    }

    // ---- Coma flotante ----
    /// Registro doble que codifica un campo de 5 bits: en V9, el bit bajo es el 5.
    fn doble(&self, n: u32) -> R<Reg> {
        self.exige(self.m.v9 || n & 1 == 0, "registro real impar")?;
        Ok(Reg::v(((n & 0x1e | (n & 1) << 5) / 2) as u8, false))
    }
    fn lee_f(&mut self, n: u32, w: u8) -> R<Id> {
        if w == 64 {
            let r = self.doble(n)?;
            return Ok(self.t.g.reg(r));
        }
        let v = self.t.g.reg(Reg::v(n as u8 / 2, false));
        let v = if n & 1 == 0 { self.opk(B::Shr, v, 32) } else { v };
        Ok(self.un(U::Trunc, v, 32))
    }
    fn escribe_f(&mut self, n: u32, v: Id) -> R<()> {
        if self.g.w(v) == 64 {
            let r = self.doble(n)?;
            self.pon(r, v);
        } else {
            let otra = self.lee_f(n ^ 1, 32)?;
            let v = self.junta(&if n & 1 == 0 { [otra, v] } else { [v, otra] });
            self.pon(Reg::v(n as u8 / 2, false), v);
        }
        Ok(())
    }
    /// Hacia cero; lo que no cabe da el extremo de su signo, también los NaN.
    fn a_int(&mut self, a: Id, w: u8) -> Id {
        let (f, r) = (self.g.w(a), self.redondea(a, Redondeo::Cero));
        let medio = self.real(2f64.powi(w as i32 - 1), f);
        let (x, y) = (self.op(B::FLt, r, medio), self.neg1(a));
        let c = self.op(B::Or, x, y);
        let (i, max) = (self.un(U::AInt, r, w), self.k(masc(w - 1), w));
        self.si(c, i, max)
    }
    fn fpop1(&mut self) -> R<()> {
        let (rd, rs1, rs2, o) = (self.rd(), self.rs1(), self.rs2(), self.c(13, 5));
        let w = match o & 3 { 1 => 32, 2 => 64, _ => 0 };
        let v = match o {
            0x01 | 0x02 | 0x05 | 0x06 | 0x09 | 0x0a | 0x29 | 0x2a => {
                self.exige(rs1 == 0, "campo reservado")?;
                // En V8 solo existen las de un registro simple.
                self.exige(self.m.v9 || w == 32 || o > 0x20, "sin asignar")?;
                let a = self.lee_f(rs2, w)?;
                match o >> 2 { 0 => a, 1 => self.fneg(a), 2 => self.fabs(a), _ => self.un(U::FSqrt, a, w) }
            }
            0x41 | 0x42 | 0x45 | 0x46 | 0x49 | 0x4a | 0x4d | 0x4e => {
                let (a, b) = (self.lee_f(rs1, w)?, self.lee_f(rs2, w)?);
                self.op([B::FAdd, B::FSub, B::FMul, B::FDiv][o as usize >> 2 & 3], a, b)
            }
            0x69 => {
                let (a, b) = (self.lee_f(rs1, 32)?, self.lee_f(rs2, 32)?);
                let (a, b) = (self.un(U::FConv, a, 64), self.un(U::FConv, b, 64));
                self.op(B::FMul, a, b)
            }
            0x81 | 0x82 | 0x84 | 0x88 | 0xc4 | 0xc6 | 0xc8 | 0xc9 | 0xd1 | 0xd2 => {
                self.exige(rs1 == 0, "campo reservado")?;
                self.exige(self.m.v9 || o > 0x90, "sin asignar")?;
                match o {
                    0x81 | 0x82 => { let a = self.lee_f(rs2, w)?; self.a_int(a, 64) }
                    0xd1 | 0xd2 => { let a = self.lee_f(rs2, w)?; self.a_int(a, 32) }
                    0x84 | 0x88 => { let a = self.lee_f(rs2, 64)?; self.de_entero(a, if o == 0x84 { 32 } else { 64 }, true) }
                    0xc4 | 0xc8 => { let a = self.lee_f(rs2, 32)?; self.de_entero(a, if o == 0xc4 { 32 } else { 64 }, true) }
                    0xc6 => { let a = self.lee_f(rs2, 64)?; self.un(U::FConv, a, 32) }
                    _ => { let a = self.lee_f(rs2, 32)?; self.un(U::FConv, a, 64) }
                }
            }
            0x03 | 0x07 | 0x0b | 0x2b | 0x43 | 0x47 | 0x4b | 0x4f | 0x6e | 0x83 | 0x8c | 0xc7 | 0xcb | 0xcc..=0xce | 0xd3 => return self.no("coma flotante de 128 bits"),
            _ => return self.no("sin asignar"),
        };
        self.escribe_f(rd, v)
    }
    /// Operaciones lógicas de VIS: los compiladores ponen así a cero un registro real o copian uno.
    fn vis_logica(&mut self) -> R<()> {
        let o = self.c(13, 5);
        let w = if o & 1 == 1 { 32 } else { 64 };
        // Los bits del código dicen con qué pares de bits de los operandos sale un uno: (0,0), (1,0), (0,1) y (1,1).
        let k = o >> 1 & 15;
        let (niega, k) = if matches!(k, 1 | 3 | 5 | 7 | 9 | 15) { (true, 15 - k) } else { (false, k) };
        let a = if matches!(k, 0 | 12) { self.k(0, w) } else { self.lee_f(self.rs1(), w)? };
        let b = if matches!(k, 0 | 10) { self.k(0, w) } else { self.lee_f(self.rs2(), w)? };
        let (na, nb) = (self.un(U::Not, a, w), self.un(U::Not, b, w));
        let v = match k {
            2 => self.op(B::And, a, nb),
            4 => self.op(B::And, na, b),
            6 => self.op(B::Xor, a, b),
            8 => self.op(B::And, a, b),
            11 => self.op(B::Or, a, nb),
            13 => self.op(B::Or, na, b),
            14 => self.op(B::Or, a, b),
            10 => a,
            _ => b,
        };
        let v = if niega { self.un(U::Not, v, w) } else { v };
        self.escribe_f(self.rd(), v)
    }
    fn fpop2(&mut self) -> R<()> {
        let (rd, rs1, rs2, o) = (self.rd(), self.rs1(), self.rs2(), self.c(13, 5));
        let w = match o & 3 { 1 => 32, 2 => 64, _ => return self.no(if o & 3 == 3 { "coma flotante de 128 bits" } else { "sin asignar" }) };
        match o {
            0x51 | 0x52 | 0x55 | 0x56 => {
                self.exige(rd < if self.m.v9 { 4 } else { 1 }, "sin asignar")?;
                let (a, b) = (self.lee_f(rs1, w)?, self.lee_f(rs2, w)?);
                let v = [self.op(B::FLt, a, b), self.op(B::FLt, b, a), self.op(B::FDesord, a, b), self.op(B::FEq, a, b)];
                for (i, x) in v.into_iter().enumerate() {
                    let r = fcc(rd, i as u32);
                    let x = self.un(U::Zext, x, r.ancho());
                    self.pon(r, x);
                }
                return Ok(());
            }
            _ if !self.m.v9 => return self.no("sin asignar"),
            _ => {}
        }
        // Copias condicionales de V9.
        let c = if o & 0x3f < 4 && !self.b(18) {
            self.cond9(self.c(17, 14), self.c(13, 11))?
        } else if o & 0x1c == 4 && !self.b(13) {
            self.exige64()?;
            let a = self.lee(rs1, 64);
            self.cond_reg(self.c(12, 10), a)?
        } else {
            return self.no("sin asignar");
        };
        let (a, b) = (self.lee_f(rs2, w)?, self.lee_f(rd, w)?);
        let v = self.si(c, a, b);
        self.escribe_f(rd, v)
    }
    /// LDFSR y STFSR. Las condiciones van en sus registros; el resto, en la palabra de estado.
    fn estado(&mut self, d: Id, x: bool, pone: bool) -> R<()> {
        /// Excepciones, trampas habilitadas y redondeo.
        const RESTO: u64 = 0xcf80_03ff;
        self.exige(!x || self.m.v9, "sin asignar")?;
        let p = self.w;
        let cuantas = if x { 4 } else { 1 };
        let sitio = |n: u32| if n == 0 { 10 } else { 30 + 2 * n as u64 };
        if pone {
            let v = self.lee_mem(d, if x { 64 } else { 32 });
            for n in 0..cuantas {
                let q = self.opk(B::Shr, v, sitio(n));
                let q = self.opk(B::And, q, 3);
                // 0 igual, 1 menor, 2 mayor y 3 sin orden.
                for (k, que) in [(0, 3), (1, 0), (2, 1), (3, 2)] {
                    let r = fcc(n, que);
                    let c = self.opk(B::Eq, q, k);
                    let c = self.un(U::Zext, c, r.ancho());
                    self.pon(r, c);
                }
            }
            let v = self.un(U::Trunc, v, 32);
            let v = self.opk(B::And, v, RESTO);
            // La versión y demás campos del procesador no cambian.
            let fijo = self.lee_estado(p);
            let fijo = self.opk(B::And, fijo, !(RESTO | 0xc00));
            let v = self.op(B::Or, v, fijo);
            self.pon_estado(p, v);
        } else {
            let v = self.lee_estado(p);
            let v = self.opk(B::And, v, !0xc00);
            let mut v = self.un(U::Zext, v, 64);
            for n in 0..cuantas {
                let [me, ma, so] = [0, 1, 2].map(|q| self.lee_fcc(n, q));
                let (b, a) = (self.op(B::Or, me, so), self.op(B::Or, ma, so));
                for (c, k) in [(b, 0), (a, 1)] {
                    let c = self.un(U::Zext, c, 64);
                    let c = self.opk(B::Shl, c, sitio(n) + k);
                    v = self.op(B::Or, v, c);
                }
            }
            let v = if x { v } else { self.un(U::Trunc, v, 32) };
            self.guarda(d, v);
        }
        Ok(())
    }

    // ---- Enteros ----
    /// Producto completo de dos operandos de 32 bits; la mitad alta va a Y.
    fn producto(&mut self, a: Id, b: Id, signo: bool) -> Id {
        let o = if signo { U::Sext } else { U::Zext };
        let (a, b) = (self.un(U::Trunc, a, 32), self.un(U::Trunc, b, 32));
        let (a, b) = (self.un(o, a, 64), self.un(o, b, 64));
        let p = self.op(B::Mul, a, b);
        let y = self.opk(B::Shr, p, 32);
        self.pon(Y, y);
        self.un(U::Trunc, p, self.w)
    }
    /// Y:a entre un divisor de 32 bits. Lo que no cabe da el extremo; entre cero, trampa.
    fn division(&mut self, a: Id, b: Id, signo: bool, anota: bool) -> Id {
        let y = self.t.g.reg(Y);
        let y = self.un(U::Trunc, y, 32);
        let (a, b) = (self.un(U::Trunc, a, 32), self.un(U::Trunc, b, 32));
        let n = self.junta(&[a, y]);
        let d = self.un(if signo { U::Sext } else { U::Zext }, b, 64);
        let (q, fuera, tope);
        if signo {
            // El mínimo de 64 bits entre -1 no cabe ni en 64: se evita, y se sabe que da el máximo.
            let (x, z) = (self.opk(B::Eq, n, 1 << 63), self.opk(B::Eq, d, u64::MAX));
            let raro = self.op(B::And, x, z);
            let uno = self.k(1, 64);
            let d = self.si(raro, uno, d);
            let hi = self.opk(B::Sar, n, 63);
            q = self.cociente(hi, n, d, 64, true);
            let c = self.un(U::Trunc, q, 32);
            let c = self.un(U::Sext, c, 64);
            let c = self.op(B::Eq, c, q);
            let c = self.n_o(c);
            fuera = self.op(B::Or, c, raro);
            let neg = self.neg1(q);
            let no = self.n_o(raro);
            let neg = self.op(B::And, neg, no);
            let (min, max) = (self.k(1 << 31, 32), self.k(0x7fff_ffff, 32));
            tope = self.si(neg, min, max);
        } else {
            let hi = self.k(0, 64);
            q = self.cociente(hi, n, d, 64, false);
            let alto = self.opk(B::Ult, q, 1 << 32);
            fuera = self.n_o(alto);
            tope = self.k(0xffff_ffff, 32);
        }
        let c = self.un(U::Trunc, q, 32);
        let r = self.si(fuera, tope, c);
        let r = self.un(if signo { U::Sext } else { U::Zext }, r, self.w);
        if anota {
            self.condiciones(r, |s, w, _| { let z = s.k(0, 1); (if w == 32 { fuera } else { z }, z) });
        }
        r
    }
    fn cociente(&mut self, hi: Id, lo: Id, d: Id, w: u8, signo: bool) -> Id {
        let ((q, vq), (r, _)) = (self.t.g.tmp(w), self.t.g.tmp(w));
        self.ef.push(Efecto::Dividir { q, r, w, signo, hi, lo, d });
        vq
    }
    fn mulscc(&mut self, a: Id, b: Id) -> Id {
        let (a, b) = (self.un(U::Trunc, a, 32), self.un(U::Trunc, b, 32));
        let (n, v) = (self.t.g.reg(Reg::SF), self.t.g.reg(Reg::OF));
        let s = self.op(B::Xor, n, v);
        let s = self.un(U::Zext, s, 32);
        let (s, x) = (self.opk(B::Shl, s, 31), self.opk(B::Shr, a, 1));
        let x = self.op(B::Or, s, x);
        let y = self.t.g.reg(Y);
        let y = self.un(U::Trunc, y, 32);
        let bajo = self.un(U::Trunc, y, 1);
        let z = self.k(0, 32);
        let b = self.si(bajo, b, z);
        let r = self.op(B::Add, x, b);
        let c = self.op(B::Ult, r, x);
        let (p, q) = (self.op(B::Xor, x, r), self.op(B::Xor, b, r));
        let o = self.op(B::And, p, q);
        let (n, z, v) = (self.neg1(r), self.cero(r), self.neg1(o));
        self.anota(ICC, [n, z, v, c]);
        let (alto, y) = (self.opk(B::Shl, a, 31), self.opk(B::Shr, y, 1));
        let y = self.op(B::Or, alto, y);
        let y = self.un(U::Zext, y, 64);
        self.pon(Y, y);
        if self.m.x64 {
            // El manual de V9 deja sin definir las condiciones de 64 bits y la mitad alta del resultado.
            for x in XCC {
                let v = self.t.g.indef(1);
                self.pon(x, v);
            }
            let (alta, r) = (self.t.g.indef(64), self.un(U::Zext, r, 64));
            let alta = self.opk(B::Shl, alta, 32);
            return self.op(B::Or, alta, r);
        }
        r
    }
    /// Los registros locales y de entrada, en el pie de la pila de quien llama.
    fn guarda_ventana(&mut self) {
        let sp = self.t.g.reg(Reg::x(O6 as u8));
        for k in 0..16 {
            let v = self.lee(16 + k, self.w);
            let d = self.mas(sp, k as u64 * self.w as u64 / 8);
            self.guarda(d, v);
        }
        for k in 0..8 {
            let v = self.t.g.reg(Reg::x(8 + k));
            self.pon(Reg::x(24 + k), v);
        }
        for k in (8..24).filter(|k| *k != O6 as u8) {
            let v = self.t.g.indef(64);
            let v = if self.m.x64 { v } else { let v = self.un(U::Trunc, v, 32); self.un(U::Zext, v, 64) };
            self.pon(Reg::x(k), v);
        }
    }
    fn recoge_ventana(&mut self) {
        let sp = self.t.g.reg(Reg::x(I6 as u8));
        let salen: Vec<Id> = (24..32).map(|k| self.t.g.reg(Reg::x(k))).collect();
        for k in 0..16 {
            let d = self.mas(sp, k as u64 * self.w as u64 / 8);
            let w = self.w;
            let v = self.lee_mem(d, w);
            self.escribe(16 + k, v);
        }
        salen.into_iter().enumerate().for_each(|(k, v)| self.pon(Reg::x(8 + k as u8), v));
    }
    fn trampa(&mut self) -> R<Option<Fin>> {
        self.exige(self.c(12, 7) == 0 && self.b(13), "campo reservado")?;
        self.exige(!self.b(29), "campo reservado")?;
        let (c, n) = (self.c(28, 25), self.c(6, 0));
        self.exige(!self.b(11), "sin asignar")?;
        self.exige(self.rs1() == 0, "trampa de número variable")?;
        match (c, n) {
            (0, _) => Ok(None),
            // Vacía las ventanas en la pila: aquí ya están ahí.
            (8, 3) => Ok(None),
            (8, 0 | 0x08..=0x11 | 0x27 | 0x40 | 0x64..=0x6f) => self.no("llamada al sistema"),
            (8, _) => Ok(Some(Fin::Trampa)),
            _ => {
                self.exige(!matches!(n, 3 | 0x08..=0x11 | 0x6d), "trampa condicional del sistema")?;
                let c = self.cond9(c, 4 | self.c(12, 11))?;
                let d = self.dir;
                Ok(Some(Fin::Rama { c, si: Destino(d, 1), no: Destino(d.wrapping_add(4) & masc(self.w), 0) }))
            }
        }
    }
    fn aritmetica(&mut self) -> R<Option<Fin>> {
        let (rd, rs1, o, w) = (self.rd(), self.rs1(), self.c(24, 19), self.w);
        // Desplazamientos: con el bit 12, de 64 bits.
        if (0x25..=0x27).contains(&o) {
            let x = self.b(12);
            if x { self.exige64()? }
            self.exige(self.c(11, if self.b(13) { if x { 6 } else { 5 } } else { 5 }) == 0, "campo reservado")?;
            // SLL desplaza los 64 bits aunque cuente módulo 32.
            let e = if x || o == 0x25 { w } else { 32 };
            let a = self.lee(rs1, e);
            let n = if self.b(13) { self.k(self.c(5, 0) as u64, e) } else { let n = self.lee(self.rs2(), e); self.opk(B::And, n, if x { 63 } else { 31 }) };
            let v = self.op([B::Shl, B::Shr, B::Sar][o as usize - 0x25], a, n);
            let v = self.un(if o == 0x27 { U::Sext } else { U::Zext }, v, w);
            self.escribe(rd, v);
            return Ok(None);
        }
        match o {
            0x34 => { self.fpop1()?; return Ok(None) }
            0x35 => { self.fpop2()?; return Ok(None) }
            0x36 if self.m.v9 && self.c(13, 5) >> 5 == 3 => { self.vis_logica()?; return Ok(None) }
            0x36 | 0x37 => return self.no("extensión del procesador (VIS o parecida)"),
            0x3a => return self.trampa(),
            _ => {}
        }
        if !matches!(o, 0x28 | 0x2c | 0x2f) { self.exige_op2()? }
        let v = match o {
            0x00..=0x08 | 0x0a..=0x0c | 0x0e..=0x18 | 0x1a..=0x1c | 0x1e | 0x1f => {
                let (a, b, s) = (self.lee(rs1, w), self.op2(w), o & 0x10 != 0);
                match o & 0xf {
                    0 | 4 => self.suma(a, b, None, o & 4 != 0, s),
                    8 | 12 => { let c = self.t.g.reg(Reg::CF); self.suma(a, b, Some(c), o & 4 != 0, s) }
                    14 | 15 => self.division(a, b, o & 1 == 1, s),
                    l => {
                        let v = match l {
                            1 | 5 | 2 | 6 | 3 | 7 => {
                                let b = if l > 4 { self.un(U::Not, b, w) } else { b };
                                self.op([B::Xor, B::And, B::Or][l as usize % 4 % 3], a, b)
                            }
                            _ => self.producto(a, b, l == 11),
                        };
                        if s { self.sin_acarreo(v) }
                        v
                    }
                }
            }
            0x09 | 0x0d | 0x2d => {
                self.exige64()?;
                let (a, b) = (self.lee(rs1, 64), self.op2(64));
                match o {
                    9 => self.op(B::Mul, a, b),
                    0xd => { let hi = self.k(0, 64); self.cociente(hi, a, b, 64, false) }
                    _ => {
                        // El mínimo entre -1 da el mínimo.
                        let (x, z) = (self.opk(B::Eq, a, 1 << 63), self.opk(B::Eq, b, u64::MAX));
                        let (raro, uno) = (self.op(B::And, x, z), self.k(1, 64));
                        let (d, hi) = (self.si(raro, uno, b), self.opk(B::Sar, a, 63));
                        self.cociente(hi, a, d, 64, true)
                    }
                }
            }
            0x20..=0x23 => return self.no("aritmética con marcas"),
            0x24 => { let (a, b) = (self.lee(rs1, w), self.op2(w)); self.mulscc(a, b) }
            0x28 => match rs1 {
                0 => { self.exige(self.c(13, 0) == 0, "campo reservado")?; let y = self.t.g.reg(Y); self.un(U::Trunc, y, w) }
                // STBAR y MEMBAR: un solo hilo.
                15 if rd == 0 => return Ok(None),
                5 if self.m.v9 => self.k(self.dir, w),
                _ => return self.no("registro de estado"),
            },
            0x30 if rd == 0 => {
                let (a, b) = (self.lee(rs1, 32), self.op2(32));
                let v = self.op(B::Xor, a, b);
                let v = self.un(U::Zext, v, 64);
                self.pon(Y, v);
                return Ok(None);
            }
            0x30 => return self.no("registro de estado"),
            0x2b if self.m.v9 => return Ok(None),
            0x2c | 0x2f => {
                self.exige(self.m.v9, "sin asignar")?;
                let (c, b);
                if o == 0x2c {
                    c = self.cond9(self.c(17, 14), self.c(12, 11) | (self.b(18) as u32) << 2)?;
                    b = if self.b(13) { let i = self.cs(10, 0) as u64; self.k(i & masc(w), w) } else { self.exige(self.c(10, 5) == 0, "campo reservado")?; self.lee(self.rs2(), w) };
                } else {
                    self.exige64()?;
                    let a = self.lee(rs1, 64);
                    c = self.cond_reg(self.c(12, 10), a)?;
                    b = if self.b(13) { let i = self.cs(9, 0) as u64; self.k(i & masc(w), w) } else { self.exige(self.c(9, 5) == 0, "campo reservado")?; self.lee(self.rs2(), w) };
                }
                let d = self.lee(rd, w);
                self.si(c, b, d)
            }
            0x2e if self.m.v9 && rs1 == 0 => {
                self.exige64()?;
                let a = self.op2(64); self.un(U::Popcnt, a, 64) }
            0x3b => return Ok(None),
            0x3c | 0x3d => {
                let (a, b) = (self.lee(rs1, w), self.op2(w));
                let v = self.op(B::Add, a, b);
                if o == 0x3c { self.guarda_ventana() } else { self.recoge_ventana() }
                v
            }
            0x29 | 0x2a | 0x31..=0x33 | 0x3e => return self.no("instrucción de sistema"),
            _ => return self.no("sin asignar"),
        };
        self.escribe(rd, v);
        Ok(None)
    }
    fn memoria(&mut self) -> R<()> {
        let (rd, o) = (self.rd(), self.c(24, 19));
        match o {
            0x00..=0x07 | 0x0d | 0x0f | 0x20 | 0x21 | 0x23 | 0x24 | 0x25 | 0x27 | 0x09 | 0x0a => {}
            0x08 | 0x0b | 0x0e => self.exige64()?,
            0x2d => self.exige(self.m.v9, "sin asignar")?,
            0x22 | 0x26 | 0x32 | 0x36 => return self.no("coma flotante de 128 bits"),
            0x3c | 0x3e => {
                // Solo sobre la memoria corriente.
                self.exige(!self.b(13) && self.c(12, 5) == 0x80, "espacio de direcciones alternativo")?;
                self.exige(self.m.v9, "sin asignar")?;
                if o == 0x3e { self.exige64()? }
                let w = if o == 0x3c { 32 } else { 64 };
                let d = self.lee(self.rs1(), 64);
                let (ant, b, n) = (self.lee_mem(d, w), self.lee(self.rs2(), w), self.lee(rd, w));
                let c = self.op(B::Eq, ant, b);
                let v = self.si(c, n, ant);
                self.guarda(d, v);
                self.escribe(rd, ant);
                return Ok(());
            }
            0x10..=0x1f | 0x30..=0x3f => return self.no("espacio de direcciones alternativo"),
            _ => return self.no("sin asignar"),
        }
        let d = self.base()?;
        match o {
            0x00 | 0x01 | 0x02 | 0x08 | 0x09 | 0x0a | 0x0b => {
                let v = self.lee_mem(d, match o & 3 { 0 => 32, 1 => 8, 2 => 16, _ => 64 });
                let v = if o & 8 != 0 { self.un(U::Sext, v, self.w) } else { v };
                self.escribe(rd, v);
            }
            0x03 | 0x07 => {
                self.exige(rd & 1 == 0, "registro impar")?;
                for k in 0..2 {
                    let d = self.mas(d, 4 * k as u64);
                    if o == 3 { let v = self.lee_mem(d, 32); self.escribe(rd + k, v) } else { let v = self.lee(rd + k, 32); self.guarda(d, v) }
                }
            }
            0x04 | 0x05 | 0x06 | 0x0e => { let v = self.lee(rd, match o { 4 => 32, 5 => 8, 6 => 16, _ => 64 }); self.guarda(d, v) }
            0x0d => { let (v, u) = (self.lee_mem(d, 8), self.k(0xff, 8)); self.guarda(d, u); self.escribe(rd, v) }
            0x0f => { let (v, n) = (self.lee_mem(d, 32), self.lee(rd, 32)); self.guarda(d, n); self.escribe(rd, v) }
            0x20 | 0x23 => { let v = self.lee_mem(d, if o == 0x20 { 32 } else { 64 }); self.escribe_f(rd, v)? }
            0x24 | 0x27 => { let v = self.lee_f(rd, if o == 0x24 { 32 } else { 64 })?; self.guarda(d, v) }
            0x21 | 0x25 => { self.exige(rd < 2, "sin asignar")?; self.estado(d, rd == 1, o == 0x21)? }
            _ => {}
        }
        Ok(())
    }
    /// Cualquier instrucción que no salte. Una trampa condicional devuelve su final.
    fn una(&mut self) -> R<Option<Fin>> {
        match self.c(31, 30) {
            0 => match self.c(24, 22) {
                4 => { let v = self.k((self.c(21, 0) as u64) << 10, self.w); self.escribe(self.rd(), v); Ok(None) }
                0 => Ok(Some(Fin::Trampa)),
                _ => self.no("sin asignar"),
            },
            2 => self.aritmetica(),
            3 => self.memoria().map(|_| None),
            _ => self.no("sin asignar"),
        }
    }

    /// Salto de la palabra actual, si lo es.
    fn salto(&mut self) -> R<Option<Salto>> {
        let dir = self.dir;
        let cerca = |n: i64| dir.wrapping_add((n as u64) << 2) & masc(if self.m.x64 { 64 } else { 32 });
        let mut s = Salto { c: None, destino: Ok(0), retorno: false, enlaza: false, anula: self.b(29), recupera: false };
        match (self.c(31, 30), self.c(24, 22)) {
            (0, o @ (1 | 2 | 5 | 6)) => {
                let v9 = matches!(o, 1 | 5);
                self.exige(!v9 || self.m.v9, "sin asignar")?;
                let c = self.c(28, 25);
                s.destino = Ok(cerca(if v9 { self.cs(18, 0) } else { self.cs(21, 0) }));
                let cual = self.c(21, 20);
                self.exige(o != 1 || cual & 1 == 0, "sin asignar")?;
                if c == 0 {
                    // Nunca: con anulación tampoco se ejecuta la ranura.
                    s.destino = Ok(cerca(2));
                } else if c != 8 {
                    s.c = Some(match o {
                        1 => self.cond9(c, 4 | cual)?,
                        2 => self.cond(c, false),
                        5 => self.cond_real(c, cual),
                        _ => self.cond_real(c, 0),
                    });
                }
            }
            (0, 3) => {
                self.exige(!self.b(28), "sin asignar")?;
                self.exige64()?;
                s.destino = Ok(cerca(signo((self.c(21, 20) << 14 | self.c(13, 0)) as u64, 16)));
                let a = self.lee(self.rs1(), 64);
                s.c = Some(self.cond_reg(self.c(27, 25), a)?);
            }
            (1, _) => {
                s.destino = Ok(cerca(self.cs(29, 0)));
                (s.enlaza, s.anula) = (true, false);
            }
            (2, _) if matches!(self.c(24, 19), 0x38 | 0x39) => {
                s.recupera = self.b(19);
                self.exige(!s.recupera || self.m.v9, "sin asignar")?;
                s.anula = false;
                let (rd, rs1) = (if s.recupera { 0 } else { self.rd() }, self.rs1());
                self.exige(rd == 0 || rd == O7, "enlace en otro registro")?;
                s.enlaza = rd == O7;
                // Se vuelve detrás de la ranura de la llamada, o de la palabra que dice cuánto ocupa la estructura devuelta.
                s.retorno = !s.enlaza && matches!(rs1, O7 | I7) && self.b(13) && matches!(self.c(12, 0), 8 | 12);
                let a = self.base()?;
                s.destino = Err(a);
            }
            _ => return Ok(None),
        }
        Ok(Some(s))
    }
}

pub fn palabra(b: &[u8], i: usize) -> Option<u32> {
    Some(u32::from_be_bytes(b.get(i..i + 4)?.try_into().ok()?))
}
pub fn es_salto(p: u32) -> bool {
    match p >> 30 {
        0 => matches!(p >> 22 & 7, 1 | 2 | 3 | 5 | 6),
        1 => true,
        2 => matches!(p >> 19 & 63, 0x38 | 0x39),
        _ => false,
    }
}
/// ¿Es un salto incondicional que no ejecuta su ranura?
pub fn sin_ranura(p: u32) -> bool {
    p >> 30 == 0 && matches!(p >> 22 & 7, 1 | 2 | 5 | 6) && p >> 29 & 1 == 1 && p >> 25 & 7 == 0
}
/// En 32 bits, tras la ranura de una llamada que devuelve una estructura va su tamaño, y se vuelve detrás de él.
pub fn estructura(b: &[u8], m: Modo) -> bool {
    !m.x64 && palabra(b, 0).is_some_and(|p| p >> 30 == 1 || p >> 30 == 2 && p >> 19 & 63 == 0x38 && p >> 25 & 31 == O7) && palabra(b, 8).is_some_and(|p| p >> 22 == 0 && p != 0)
}
/// 4 bytes; 8 si es un salto, con su ranura, y 12 si además lleva el tamaño de una estructura. `None` si están incompletos.
pub fn largo(b: &[u8], m: Modo) -> Option<u8> {
    let p = palabra(b, 0)?;
    let n = if !es_salto(p) || sin_ranura(p) { 4 } else if estructura(b, m) { 12 } else { 8 };
    (b.len() >= n).then_some(n as u8)
}

/// Registro al que suma la dirección de la llamada `retl; add %o7, %r, %r`, si es lo que hay ahí.
pub fn suma_pc(b: &[u8]) -> Option<u8> {
    let (r, s) = (palabra(b, 0)?, palabra(b, 4)?);
    let n = s >> 25 & 31;
    (r == 0x81c3_e008 && matches!(s & !(31 << 25), x if x == 2 << 30 | O7 << 14 | n || x == 2 << 30 | n << 14 | O7) && !matches!(n, 0 | O6 | O7)).then_some(n as u8)
}

/// Traduce la instrucción de `b`, que está en `dir`, y su ranura de retardo si salta.
pub fn traducir(g: &mut Grafo, dir: u64, b: &[u8], m: Modo) -> R<Vec<Paso>> {
    let falta = NoSoportada(0, "instrucción incompleta");
    let w = if m.x64 { 64 } else { 32 };
    let dir = dir & masc(w);
    if dir & 3 != 0 {
        return Err(NoSoportada(0, "dirección sin alinear"));
    }
    let p = palabra(b, 0).ok_or(falta)?;
    let n = largo(b, m).ok_or(falta)?;
    let sigue = Destino(dir.wrapping_add(n as u64) & masc(w), 0);
    let mut v = V { t: T::nueva(g, dir, p), m, w };
    let Some(s) = v.salto()? else {
        let fin = v.una()?;
        let (ef, regs) = (std::mem::take(&mut v.t.ef), std::mem::take(&mut v.t.regs));
        let rama = matches!(fin, Some(Fin::Rama { .. }));
        let mut ps = vec![Paso { efectos: ef, regs, fin: fin.unwrap_or(Fin::Sigue(sigue)) }];
        if rama { ps.push(Paso { efectos: vec![], regs: vec![], fin: Fin::Trampa }) }
        return Ok(ps);
    };
    if sin_ranura(p) {
        let Ok(d) = s.destino else { return Err(falta) };
        return Ok(vec![Paso { efectos: vec![], regs: vec![], fin: Fin::Sigue(Destino(d, 0)) }]);
    }
    let r = palabra(b, 4).ok_or(falta)?;
    if es_salto(r) {
        return Err(NoSoportada(r, "salto en una ranura de retardo"));
    }
    let enlace = Reg::x(O7 as u8);
    if s.enlaza {
        let k = v.k(dir, 64);
        v.pon(enlace, k);
    }
    if s.recupera { v.recoge_ventana() }
    v.t.p = r;
    if v.una()?.is_some() {
        return Err(NoSoportada(r, "trampa en una ranura de retardo"));
    }
    let (ef, regs) = (std::mem::take(&mut v.t.ef), std::mem::take(&mut v.t.regs));
    // Si la ranura cambia la dirección de vuelta, no se vuelve aquí: es un salto a otra función.
    let vuelve = if s.enlaza {
        match regs.iter().find(|x| x.0 == enlace).and_then(|x| g.constante(x.1)) {
            Some(x) if x == dir => Some(sigue.0),
            Some(x) => Some(x.wrapping_add(8) & masc(w)),
            None => None,
        }
    } else {
        None
    };
    let mut pasos: Vec<Paso> = vec![];
    let fin = match (s.c, s.destino, vuelve) {
        // Llamar a lo que sigue solo sirve para conocer la dirección.
        (None, Ok(d), Some(x)) if d != sigue.0 => { let a = g.k(d, 64); Fin::Llama { a, vuelve: x } }
        (None, Ok(d), _) => Fin::Sigue(Destino(d, 0)),
        (None, Err(a), Some(x)) => Fin::Llama { a, vuelve: x },
        (None, Err(a), None) if s.retorno => Fin::RetornaA(a),
        (None, Err(a), None) => Fin::Indirecto(a),
        (Some(c), Ok(d), _) if s.anula => {
            pasos.push(Paso { efectos: vec![], regs: vec![], fin: Fin::Rama { c, si: Destino(dir, 1), no: sigue } });
            Fin::Sigue(Destino(d, 0))
        }
        (Some(c), Ok(d), _) => Fin::Rama { c, si: Destino(d, 0), no: sigue },
        _ => return Err(NoSoportada(p, "sin asignar")),
    };
    pasos.push(Paso { efectos: ef, regs, fin });
    Ok(pasos)
}
