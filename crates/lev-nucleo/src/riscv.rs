//! Semántica de RISC-V: RV32 y RV64 con las extensiones I, M, A, F, D y C. Decodificador propio.
//!
//! Registros: x0-x31 son `Reg::x`, y f0-f31, `Reg::v(n, false)`. En RV32 los enteros ocupan la mitad baja, con
//! la alta a cero. Un f32 se guarda con los 32 bits altos a uno; leer otra cosa da el NaN canónico.
//!
//! Supuestos, los de los demás traductores: redondeo dinámico al más cercano (frm = 0), sin observar
//! `fflags` salvo con las instrucciones que leen o cambian `fcsr` (`ir::estado_fp`), un solo hilo, y sin fijar la carga útil del NaN que da una operación
//! aritmética. LR, SC y las AMO suponen direcciones alineadas: si no lo están, el procesador falla.
use crate::arm64::{NoSoportada, Redondeo, T};
use crate::ir::*;

type R<X> = Result<X, NoSoportada>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Xlen { X32, X64 }

/// Bytes que ocupa la instrucción que empieza por esta palabra.
pub fn largo(palabra: u32) -> u8 {
    if palabra & 3 == 3 { 4 } else { 2 }
}

/// Instrucción de 32 bits equivalente a una comprimida; `None` si no está definida.
pub(crate) fn expande(c: u32, x64: bool) -> Option<u32> {
    let b = |hi: u32, lo: u32| c >> lo & ((1 << (hi - lo + 1)) - 1);
    let sig = |v: u32, n: u32| ((v << (32 - n)) as i32 >> (32 - n)) as u32;
    let (rd, rs2, rdc, rsc) = (b(11, 7), b(6, 2), b(4, 2) + 8, b(9, 7) + 8);
    let tipo_i = |imm: u32, rs1: u32, f3: u32, rd: u32, op: u32| (imm & 0xfff) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | op;
    let tipo_s = |imm: u32, rs2: u32, rs1: u32, f3: u32, op: u32| (imm >> 5 & 0x7f) << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | (imm & 31) << 7 | op;
    let tipo_r = |f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32, op: u32| f7 << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | op;
    let salto = |i: u32, rd: u32| (i >> 20 & 1) << 31 | (i >> 1 & 0x3ff) << 21 | (i >> 11 & 1) << 20 | (i >> 12 & 0xff) << 12 | rd << 7 | 0x6f;
    let i6 = sig(b(12, 12) << 5 | b(6, 2), 6);
    let (u4, u8_) = (b(12, 10) << 3 | b(6, 6) << 2 | b(5, 5) << 6, b(12, 10) << 3 | b(6, 5) << 6);
    let despl = b(12, 12) << 5 | b(6, 2);
    Some(match (c & 3, b(15, 13)) {
        (0, 0) => {
            let i = b(12, 11) << 4 | b(10, 7) << 6 | b(6, 6) << 2 | b(5, 5) << 3;
            if i == 0 {
                return None;
            }
            tipo_i(i, 2, 0, rdc, 0x13)
        }
        (0, 1) => tipo_i(u8_, rsc, 3, rdc, 7),
        (0, 2) => tipo_i(u4, rsc, 2, rdc, 3),
        (0, 3) if x64 => tipo_i(u8_, rsc, 3, rdc, 3),
        (0, 3) => tipo_i(u4, rsc, 2, rdc, 7),
        (0, 5) => tipo_s(u8_, rdc, rsc, 3, 0x27),
        (0, 6) => tipo_s(u4, rdc, rsc, 2, 0x23),
        (0, 7) if x64 => tipo_s(u8_, rdc, rsc, 3, 0x23),
        (0, 7) => tipo_s(u4, rdc, rsc, 2, 0x27),
        (1, 0) => tipo_i(i6, rd, 0, rd, 0x13),
        (1, 1) if x64 => {
            if rd == 0 {
                return None;
            }
            tipo_i(i6, rd, 0, rd, 0x1b)
        }
        (1, 1 | 5) => {
            let i = b(12, 12) << 11 | b(11, 11) << 4 | b(10, 9) << 8 | b(8, 8) << 10 | b(7, 7) << 6 | b(6, 6) << 7 | b(5, 3) << 1 | b(2, 2) << 5;
            salto(sig(i, 12), (b(15, 13) == 1) as u32)
        }
        (1, 2) => tipo_i(i6, 0, 0, rd, 0x13),
        (1, 3) if rd == 2 => {
            let i = sig(b(12, 12) << 9 | b(6, 6) << 4 | b(5, 5) << 6 | b(4, 3) << 7 | b(2, 2) << 5, 10);
            if i == 0 {
                return None;
            }
            tipo_i(i, 2, 0, 2, 0x13)
        }
        (1, 3) => {
            if i6 == 0 {
                return None;
            }
            i6 << 12 | rd << 7 | 0x37
        }
        (1, 4) => match b(11, 10) {
            0 | 1 => {
                if !x64 && despl >= 32 {
                    return None;
                }
                tipo_i(despl | b(10, 10) << 10, rsc, 5, rsc, 0x13)
            }
            2 => tipo_i(i6, rsc, 7, rsc, 0x13),
            _ => match (b(12, 12), b(6, 5)) {
                (0, 0) => tipo_r(0x20, rdc, rsc, 0, rsc, 0x33),
                (0, 1) => tipo_r(0, rdc, rsc, 4, rsc, 0x33),
                (0, 2) => tipo_r(0, rdc, rsc, 6, rsc, 0x33),
                (0, _) => tipo_r(0, rdc, rsc, 7, rsc, 0x33),
                (_, 0) if x64 => tipo_r(0x20, rdc, rsc, 0, rsc, 0x3b),
                (_, 1) if x64 => tipo_r(0, rdc, rsc, 0, rsc, 0x3b),
                _ => return None,
            },
        },
        (1, _) => {
            let i = sig(b(12, 12) << 8 | b(11, 10) << 3 | b(6, 5) << 6 | b(4, 3) << 1 | b(2, 2) << 5, 9);
            (i >> 12 & 1) << 31 | (i >> 5 & 0x3f) << 25 | rsc << 15 | (b(15, 13) - 6) << 12 | (i >> 1 & 15) << 8 | (i >> 11 & 1) << 7 | 0x63
        }
        (2, 0) => {
            if !x64 && despl >= 32 {
                return None;
            }
            tipo_i(despl, rd, 1, rd, 0x13)
        }
        (2, f @ 1..=3) => {
            let doble = f == 1 || f == 3 && x64;
            if (f == 2 || f == 3 && x64) && rd == 0 {
                return None;
            }
            let i = if doble { b(12, 12) << 5 | b(6, 5) << 3 | b(4, 2) << 6 } else { b(12, 12) << 5 | b(6, 4) << 2 | b(3, 2) << 6 };
            tipo_i(i, 2, if doble { 3 } else { 2 }, rd, if f == 2 || f == 3 && x64 { 3 } else { 7 })
        }
        (2, 4) => match (b(12, 12), rd, rs2) {
            (0, 0, 0) => return None,
            (0, _, 0) => tipo_i(0, rd, 0, 0, 0x67),
            (1, 0, 0) => 0x0010_0073,
            (1, _, 0) => tipo_i(0, rd, 0, 1, 0x67),
            (0, ..) => tipo_r(0, rs2, 0, 0, rd, 0x33),
            _ => tipo_r(0, rs2, rd, 0, rd, 0x33),
        },
        (2, f) => {
            let doble = f == 5 || f == 7 && x64;
            let i = if doble { b(12, 10) << 3 | b(9, 7) << 6 } else { b(12, 9) << 2 | b(8, 7) << 6 };
            tipo_s(i, rs2, 2, if doble { 3 } else { 2 }, if f == 6 || f == 7 && x64 { 0x23 } else { 0x27 })
        }
        _ => return None,
    })
}

struct V<'a> {
    t: T<'a>,
    /// Ancho de los registros enteros.
    w: u8,
    sigue: u64,
}
impl<'a> std::ops::Deref for V<'a> {
    type Target = T<'a>;
    fn deref(&self) -> &T<'a> { &self.t }
}
impl std::ops::DerefMut for V<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.t }
}

impl V<'_> {
    fn lee(&mut self, n: u32, w: u8) -> Id {
        if n == 0 {
            return self.k(0, w);
        }
        let v = self.g.reg(Reg::x(n as u8));
        self.g.un(U::Trunc, v, w)
    }
    /// Escribe extendiendo con signo hasta el ancho de los registros.
    fn escribe(&mut self, n: u32, v: Id) {
        let w = self.w;
        self.escribe_ext(n, v, U::Sext, w);
    }
    fn escribe_ext(&mut self, n: u32, v: Id, op: U, w: u8) {
        if n != 0 {
            let v = self.g.un(op, v, w);
            let v = self.g.un(U::Zext, v, 64);
            self.pon(Reg::x(n as u8), v);
        }
    }
    fn dir_mem(&mut self, rs1: u32, i: i64) -> Id {
        let w = self.w;
        let b = self.lee(rs1, w);
        let d = self.opk(B::Add, b, i as u64 & masc(w));
        self.g.un(U::Zext, d, 64)
    }
    fn destino(&self, i: i64) -> Destino {
        Destino(self.dir.wrapping_add(i as u64) & masc(self.w), 0)
    }
    fn nan_canonico(w: u8) -> u64 {
        if w == 32 { 0x7fc0_0000 } else { 0x7ff8 << 48 }
    }
    fn lee_f(&mut self, n: u32, w: u8) -> Id {
        let v = self.g.reg(Reg::v(n as u8, false));
        if w == 64 {
            return v;
        }
        let (alto, bajo) = (self.opk(B::Shr, v, 32), self.g.un(U::Trunc, v, 32));
        let (c, nan) = (self.opk(B::Eq, alto, 0xffff_ffff), self.k(Self::nan_canonico(32), 32));
        self.g.si(c, bajo, nan)
    }
    fn escribe_f(&mut self, n: u32, v: Id) {
        let v = if self.g.w(v) == 32 { let z = self.g.un(U::Zext, v, 64); self.opk(B::Or, z, 0xffff_ffff << 32) } else { v };
        self.pon(Reg::v(n as u8, false), v);
    }
    fn traduce(&mut self) -> R<Fin> {
        let (rd, f3, rs1, rs2, f7) = (self.c(11, 7), self.c(14, 12), self.c(19, 15), self.c(24, 20), self.c(31, 25));
        let (w, i) = (self.w, self.cs(31, 20));
        let sigue = Fin::Sigue(Destino(self.sigue, 0));
        let op = self.c(6, 0);
        match op {
            0x37 | 0x17 => {
                let v = (self.p & 0xffff_f000) as i32 as u64;
                let v = if op == 0x17 { self.dir.wrapping_add(v) } else { v } & masc(w);
                let v = self.k(v, w);
                self.escribe(rd, v);
            }
            0x6f => {
                let i = (self.cs(31, 31) << 20) | (self.c(19, 12) << 12 | self.c(20, 20) << 11 | self.c(30, 21) << 1) as i64;
                let d = self.destino(i);
                let s = self.sigue;
                let v = self.k(s, w);
                self.escribe(rd, v);
                if matches!(rd, 1 | 5) {
                    let a = self.k(d.0, 64);
                    return Ok(Fin::Llama { a, vuelve: self.sigue });
                }
                return Ok(Fin::Sigue(d));
            }
            0x67 => {
                self.exige(f3 == 0, "sin asignar")?;
                let a = self.dir_mem(rs1, i);
                let a = self.opk(B::And, a, !1);
                let s = self.sigue;
                let v = self.k(s, w);
                self.escribe(rd, v);
                return Ok(match rd {
                    1 | 5 => Fin::Llama { a, vuelve: self.sigue },
                    0 if matches!(rs1, 1 | 5) => Fin::RetornaA(a),
                    _ => Fin::Indirecto(a),
                });
            }
            0x63 => {
                let i = (self.cs(31, 31) << 12) | (self.c(7, 7) << 11 | self.c(30, 25) << 5 | self.c(11, 8) << 1) as i64;
                let (a, b) = (self.lee(rs1, w), self.lee(rs2, w));
                let c = match f3 >> 1 {
                    0 => self.op(B::Eq, a, b),
                    2 => self.op(B::Slt, a, b),
                    3 => self.op(B::Ult, a, b),
                    _ => return self.no("sin asignar"),
                };
                let c = if f3 & 1 == 1 { self.g.no(c) } else { c };
                return Ok(Fin::Rama { c, si: self.destino(i), no: Destino(self.sigue, 0) });
            }
            0x03 => {
                self.exige(f3 < 7 && (w == 64 || f3 != 3 && f3 != 6), "sin asignar")?;
                let d = self.dir_mem(rs1, i);
                let v = self.lee_mem(d, 8 << (f3 & 3));
                self.escribe_ext(rd, v, if f3 & 4 != 0 { U::Zext } else { U::Sext }, w);
            }
            0x23 => {
                self.exige(f3 < 3 || f3 == 3 && w == 64, "sin asignar")?;
                let d = self.dir_mem(rs1, self.cs(31, 25) << 5 | rd as i64);
                let v = self.lee(rs2, 8 << f3);
                self.guarda(d, v);
            }
            0x07 | 0x27 => {
                self.exige(f3 == 2 || f3 == 3, "vectores o media precisión")?;
                let e = 8 << f3;
                if op == 7 {
                    let d = self.dir_mem(rs1, i);
                    let v = self.lee_mem(d, e);
                    self.escribe_f(rd, v);
                } else {
                    let d = self.dir_mem(rs1, self.cs(31, 25) << 5 | rd as i64);
                    // Guardar no comprueba la mitad alta.
                    let v = self.g.reg(Reg::v(rs2 as u8, false));
                    let v = self.g.un(U::Trunc, v, e);
                    self.guarda(d, v);
                }
            }
            0x13 | 0x1b => {
                self.exige(op == 0x13 || w == 64, "sin asignar")?;
                let e = if op == 0x1b { 32 } else { w };
                let a = self.lee(rs1, e);
                let r = if f3 & 3 == 1 {
                    let n = i as u64 & (e as u64 - 1);
                    let alto = i as u64 & 0xfff & !(e as u64 - 1);
                    let o = match (f3, alto) { (1, 0) => B::Shl, (5, 0) => B::Shr, (5, 0x400) => B::Sar, _ => return self.no("extensión de bits o sin asignar") };
                    self.opk(o, a, n)
                } else {
                    self.exige(op == 0x13 || f3 == 0, "sin asignar")?;
                    let b = self.k(i as u64 & masc(e), e);
                    self.entera(f3, false, a, b)
                };
                self.escribe(rd, r);
            }
            0x33 | 0x3b => {
                self.exige(op == 0x33 || w == 64 && (matches!(f3, 0 | 1 | 5) || f7 == 1 && f3 >= 4), "sin asignar")?;
                let e = if op == 0x3b { 32 } else { w };
                let (a, b) = (self.lee(rs1, e), self.lee(rs2, e));
                let r = match (f7, f3) {
                    (0, _) | (0x20, 0 | 5) => self.entera(f3, f7 != 0, a, b),
                    (1, _) => {
                        self.exige(op == 0x33 || f3 != 1, "sin asignar")?;
                        self.multiplica(f3, a, b)
                    }
                    _ => return self.no("extensión de bits o sin asignar"),
                };
                self.escribe(rd, r);
            }
            0x0f => self.exige(f3 == 0, "FENCE.I u otra gestión de caché")?,
            0x73 => {
                // `unimp` escribe un contador de solo lectura.
                if matches!(self.p, 0x0010_0073 | 0xc000_1073) {
                    return Ok(Fin::Trampa);
                }
                self.exige(self.p != 0x73, "llamada al sistema")?;
                // fflags, frm y fcsr: dónde empiezan en fcsr y sus bits.
                let (n, bits) = match self.p >> 20 {
                    1 => (0, 0x1f),
                    2 => (5, 7),
                    3 => (0, 0xff),
                    _ => return self.no("registro o instrucción de sistema"),
                };
                self.exige(f3 & 3 != 0, "registro o instrucción de sistema")?;
                let todo = self.lee_estado(w);
                let v = self.opk(B::Shr, todo, n);
                let v = self.opk(B::And, v, bits);
                let x = if f3 & 4 != 0 { self.k(rs1 as u64, 32) } else { self.lee(rs1, 32) };
                let nuevo = match f3 & 3 {
                    1 => x,
                    2 => self.op(B::Or, v, x),
                    _ => { let x = self.g.no(x); self.op(B::And, v, x) }
                };
                // Poner o quitar ningún bit solo lee.
                if f3 & 3 == 1 || rs1 != 0 {
                    let (x, resto) = (self.opk(B::And, nuevo, bits), self.opk(B::And, todo, 0xff & !(bits << n)));
                    let x = self.opk(B::Shl, x, n);
                    let x = self.op(B::Or, x, resto);
                    self.pon_estado(w, x);
                }
                self.escribe_ext(rd, v, U::Zext, w);
            }
            0x2f => self.atomica(f3, f7 >> 2, rs1, rs2, rd)?,
            0x43 | 0x47 | 0x4b | 0x4f => {
                let e = self.ancho_real(f7 & 3)?;
                self.redondeo_normal(f3)?;
                let (mut a, b, mut c) = (self.lee_f(rs1, e), self.lee_f(rs2, e), self.lee_f(f7 >> 2, e));
                if op & 8 != 0 {
                    a = self.fneg(a);
                }
                // FMSUB y FNMADD restan el sumando.
                if matches!(op, 0x47 | 0x4f) {
                    c = self.fneg(c);
                }
                let r = self.fma(a, b, c);
                self.escribe_f(rd, r);
            }
            0x53 => self.real_op(f3, f7, rs1, rs2, rd)?,
            0x57 => return self.no("vectores"),
            _ => return self.no("sin asignar"),
        }
        Ok(sigue)
    }
    /// Operaciones de registro con registro o inmediato.
    fn entera(&mut self, f3: u32, alt: bool, a: Id, b: Id) -> Id {
        let e = self.g.w(a);
        match f3 {
            0 => self.op(if alt { B::Sub } else { B::Add }, a, b),
            1 | 5 => {
                let n = self.opk(B::And, b, e as u64 - 1);
                self.op(if f3 == 1 { B::Shl } else if alt { B::Sar } else { B::Shr }, a, n)
            }
            2 | 3 => { let c = self.op(if f3 == 2 { B::Slt } else { B::Ult }, a, b); self.g.un(U::Zext, c, e) }
            4 => self.op(B::Xor, a, b),
            6 => self.op(B::Or, a, b),
            _ => self.op(B::And, a, b),
        }
    }
    fn multiplica(&mut self, f3: u32, a: Id, b: Id) -> Id {
        let e = self.g.w(a);
        match f3 {
            0 => self.op(B::Mul, a, b),
            1 => self.op(B::MulHS, a, b),
            3 => self.op(B::MulHU, a, b),
            2 => {
                // a con signo y b sin él: se corrige el producto alto sin signo.
                let h = self.op(B::MulHU, a, b);
                let s = self.opk(B::Sar, a, e as u64 - 1);
                let x = self.op(B::And, s, b);
                self.op(B::Sub, h, x)
            }
            _ => self.divide_rv(a, b, f3 & 1 == 0, f3 & 2 != 0),
        }
    }
    /// Dividir por 0 da todo unos y resto `a`; el mínimo entre -1, el mínimo y resto 0.
    fn divide_rv(&mut self, a: Id, b: Id, signo: bool, resto: bool) -> Id {
        let w = self.g.w(a);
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
        // Con divisor 1 el desbordamiento ya da el mínimo y resto 0.
        let uno = self.k(1, w);
        let d = self.g.si(evita, uno, b);
        let ((q, vq), (r, vr)) = (self.g.tmp(w), self.g.tmp(w));
        self.ef.push(Efecto::Dividir { q, r, w, signo, hi, lo: a, d });
        if resto {
            self.g.si(z, a, vr)
        } else {
            let unos = self.k(masc(w), w);
            self.g.si(z, unos, vq)
        }
    }
    fn atomica(&mut self, f3: u32, f5: u32, rs1: u32, rs2: u32, rd: u32) -> R<()> {
        self.exige(f3 == 2 || f3 == 3 && self.w == 64, "sin asignar")?;
        let e = 8u8 << f3;
        let d = self.dir_mem(rs1, 0);
        let tam = self.k(e as u64 / 8, 64);
        match f5 {
            2 => {
                self.exige(rs2 == 0, "sin asignar")?;
                let v = self.lee_mem(d, e);
                self.escribe(rd, v);
                self.pon(Reg::MON_DIR, d);
                self.pon(Reg::MON_TAM, tam);
            }
            3 => {
                let (md, mt) = (self.g.reg(Reg::MON_DIR), self.g.reg(Reg::MON_TAM));
                let (x, y) = (self.op(B::Eq, md, d), self.op(B::Eq, mt, tam));
                let c = self.op(B::And, x, y);
                let ant = self.lee_mem(d, e);
                let n = self.lee(rs2, e);
                let v = self.g.si(c, n, ant);
                self.guarda(d, v);
                let f = self.g.no(c);
                let w = self.w;
                self.escribe_ext(rd, f, U::Zext, w);
                let z = self.k(0, 64);
                self.pon(Reg::MON_TAM, z);
            }
            _ => {
                let ant = self.lee_mem(d, e);
                let s = self.lee(rs2, e);
                let n = match f5 {
                    0 => self.op(B::Add, ant, s),
                    1 => s,
                    4 => self.op(B::Xor, ant, s),
                    8 => self.op(B::Or, ant, s),
                    12 => self.op(B::And, ant, s),
                    16 | 20 | 24 | 28 => self.extremo(ant, s, f5 >= 24, f5 & 4 != 0),
                    _ => return self.no("sin asignar"),
                };
                self.guarda(d, n);
                self.escribe(rd, ant);
            }
        }
        Ok(())
    }
    fn ancho_real(&self, f: u32) -> R<u8> {
        match f { 0 => Ok(32), 1 => Ok(64), _ => self.no("media o cuádruple precisión") }
    }
    /// Solo al más cercano, explícito o dinámico.
    fn redondeo_normal(&self, rm: u32) -> R<()> {
        self.exige(rm == 0 || rm == 7, if matches!(rm, 5 | 6) { "sin asignar" } else { "redondeo distinto del más cercano" })
    }
    fn real_op(&mut self, f3: u32, f7: u32, rs1: u32, rs2: u32, rd: u32) -> R<()> {
        let (f5, e, w) = (f7 >> 2, self.ancho_real(f7 & 3)?, self.w);
        let (a, b) = (self.lee_f(rs1, e), self.lee_f(rs2, e));
        let r = match f5 {
            0..=3 => {
                self.redondeo_normal(f3)?;
                self.op([B::FAdd, B::FSub, B::FMul, B::FDiv][f5 as usize], a, b)
            }
            0xb => {
                self.exige(rs2 == 0, "sin asignar")?;
                self.redondeo_normal(f3)?;
                self.g.un(U::FSqrt, a, e)
            }
            4 => {
                let s = 1 << (e - 1);
                let (x, y) = (self.opk(B::And, a, s - 1), self.opk(B::And, b, s));
                let y = match f3 { 0 => y, 1 => self.opk(B::Xor, y, s), 2 => { let z = self.opk(B::And, a, s); self.op(B::Xor, y, z) } _ => return self.no("sin asignar") };
                self.op(B::Or, x, y)
            }
            5 => {
                self.exige(f3 < 2, "sin asignar")?;
                // Un NaN, callado o no, cede ante un número; dos dan el canónico.
                let r = self.fextremo(a, b, f3 == 1, false);
                let (na, nb, c) = (self.nan(a), self.nan(b), self.k(Self::nan_canonico(e), e));
                let y = self.g.si(nb, c, b);
                let r = self.g.si(nb, a, r);
                self.g.si(na, y, r)
            }
            8 => {
                let de = self.ancho_real(rs2)?;
                self.exige(rs2 < 2 && de != e, "sin asignar")?;
                if e == 32 {
                    self.redondeo_normal(f3)?;
                } else {
                    self.exige(f3 < 5 || f3 == 7, "sin asignar")?;
                }
                let a = self.lee_f(rs1, de);
                self.g.un(U::FConv, a, e)
            }
            0x14 => {
                let c = match f3 {
                    0 | 1 => {
                        let c = self.op(B::FLt, a, b);
                        if f3 == 0 { let q = self.op(B::FEq, a, b); self.op(B::Or, c, q) } else { c }
                    }
                    2 => self.op(B::FEq, a, b),
                    _ => return self.no("sin asignar"),
                };
                self.escribe_ext(rd, c, U::Zext, w);
                return Ok(());
            }
            0x18 => {
                self.exige(rs2 < 2 || rs2 < 4 && w == 64, "sin asignar")?;
                let m = match f3 {
                    0 | 7 => Redondeo::Par,
                    1 => Redondeo::Cero,
                    2 => Redondeo::Abajo,
                    3 => Redondeo::Arriba,
                    4 => Redondeo::Lejos,
                    _ => return self.no("sin asignar"),
                };
                let (n, signo) = (if rs2 < 2 { 32 } else { 64 }, rs2 & 1 == 0);
                let v = self.a_entero(a, n, signo, m);
                // Un NaN da el máximo.
                let (c, max) = (self.nan(a), self.k(if signo { masc(n - 1) } else { masc(n) }, n));
                let v = self.g.si(c, max, v);
                self.escribe(rd, v);
                return Ok(());
            }
            0x1a => {
                self.exige(rs2 < 2 || rs2 < 4 && w == 64, "sin asignar")?;
                let n = if rs2 < 2 { 32 } else { 64 };
                // De 32 bits a f64 siempre es exacto.
                if n == 32 && e == 64 { self.exige(f3 < 5 || f3 == 7, "sin asignar")? } else { self.redondeo_normal(f3)? }
                let v = self.lee(rs1, n);
                self.de_entero(v, e, rs2 & 1 == 0)
            }
            0x1c => {
                self.exige(rs2 == 0 && f3 < 2 && (f3 == 1 || e <= w), "sin asignar")?;
                if f3 == 0 {
                    let v = self.g.reg(Reg::v(rs1 as u8, false));
                    let v = self.g.un(U::Trunc, v, e);
                    self.escribe(rd, v);
                } else {
                    let v = self.clase(a);
                    self.escribe_ext(rd, v, U::Zext, w);
                }
                return Ok(());
            }
            0x1e => {
                self.exige(rs2 == 0 && f3 == 0 && e <= w, "sin asignar")?;
                self.lee(rs1, e)
            }
            _ => return self.no("sin asignar"),
        };
        self.escribe_f(rd, r);
        Ok(())
    }
    /// FCLASS: un bit por clase, en 32 bits.
    fn clase(&mut self, a: Id) -> Id {
        let e = self.g.w(a);
        let m = if e == 32 { 23 } else { 52 };
        let inf = masc(e - 1 - m) << m;
        let (x, neg) = (self.opk(B::And, a, masc(e - 1)), self.neg1(a));
        let elige = |s: &mut Self, bits_neg: u32, bits_pos: u32| { let (n, p) = (s.k(1 << bits_neg, 32), s.k(1 << bits_pos, 32)); s.g.si(neg, n, p) };
        let (cinf, cnor, csub, ccero) = (elige(self, 0, 7), elige(self, 1, 6), elige(self, 2, 5), elige(self, 3, 4));
        let (sn, qn) = (self.k(1 << 8, 32), self.k(1 << 9, 32));
        let (z, sub, nor, i, callado) = (self.cero(x), self.opk(B::Ult, x, 1 << m), self.opk(B::Ult, x, inf), self.opk(B::Eq, x, inf), self.opk(B::Ult, x, inf | 1 << (m - 1)));
        let r = self.g.si(callado, sn, qn);
        let r = self.g.si(i, cinf, r);
        let r = self.g.si(nor, cnor, r);
        let r = self.g.si(sub, csub, r);
        self.g.si(z, ccero, r)
    }
}

/// Traduce la instrucción que está en `dir`; de `palabra` solo se usan los `largo(palabra)` bytes bajos.
pub fn traducir(g: &mut Grafo, dir: u64, palabra: u32, xlen: Xlen) -> R<Vec<Paso>> {
    let (w, n) = (if xlen == Xlen::X32 { 32 } else { 64 }, largo(palabra));
    let sigue = dir.wrapping_add(n as u64) & masc(w);
    let p = if n == 4 {
        palabra
    } else {
        let c = palabra & 0xffff;
        // La palabra nula es ilegal por definición: marca código que no debe alcanzarse.
        if c == 0 {
            return Ok(vec![Paso { efectos: vec![], regs: vec![], fin: Fin::Trampa }]);
        }
        expande(c, w == 64).ok_or(NoSoportada(c, "sin asignar"))?
    };
    if p & 0x1f == 0x1f {
        return Err(NoSoportada(p, "instrucción de más de 32 bits"));
    }
    let mut v = V { t: T::nueva(g, dir, p), w, sigue };
    let fin = v.traduce()?;
    v.t.termina(fin)
}
