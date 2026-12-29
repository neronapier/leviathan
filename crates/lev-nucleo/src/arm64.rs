//! Semántica de ARM64 (AArch64), con decodificador propio. Lo que no se conoce con exactitud se rechaza.
//!
//! Supuestos, los mismos que en x86: redondeo al más cercano (FPCR = 0), sin observar las banderas
//! acumuladas de FPSR (leer o cambiar los dos: `ir::estado_fp`) y sin fijar la carga útil de los NaN. Las exclusivas y
//! atómicas se modelan para un solo hilo. Las firmas de puntero del espacio HINT no hacen nada, como
//! en un procesador sin PAC; firmar y autenticar en pareja da el mismo resultado.
use crate::ir::*;

/// Instrucción sin semántica: palabra y motivo.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NoSoportada(pub u32, pub &'static str);
type R<T> = Result<T, NoSoportada>;
/// Bits de control de la palabra de estado de coma flotante, y banderas acumuladas.
const DE_FPCR: u64 = 0x07ff_9f00;
const DE_FPSR: u64 = 0xf800_009f;

/// Lo comparten `arm32` y `riscv`, que se apoyan en sus operaciones sobre registros y reales.
pub(crate) struct T<'a> {
    pub(crate) g: &'a mut Grafo,
    pub(crate) dir: u64,
    pub(crate) p: u32,
    pub(crate) ef: Vec<Efecto>,
    pub(crate) regs: Vec<(Reg, Id)>,
    pub(crate) fundida: bool,
    /// Mitades baja y alta de v0, v1 y v2 cuando `arm32` toma prestada una operación vectorial.
    pub(crate) mapa: Option<[[Reg; 2]; 3]>,
}

/// Valor de los operandos lógicos inmediatos.
fn inmediato_logico(n: u32, immr: u32, imms: u32, w: u8) -> Option<u64> {
    let x = n << 6 | (!imms & 0x3f);
    if x < 2 {
        return None;
    }
    let len = 31 - x.leading_zeros();
    let (e, niv) = (1u32 << len, (1u32 << len) - 1);
    let (s, r) = (imms & niv, immr & niv);
    if s == niv || e > w as u32 {
        return None;
    }
    let m = masc(e as u8);
    let v = masc(s as u8 + 1);
    let v = if r == 0 { v } else { (v >> r | v << (e - r)) & m };
    Some((0..64 / e).fold(0, |a, k| a | v << (k * e)) & masc(w))
}

/// Constante de coma flotante de 8 bits.
fn inmediato_real(i: u32, w: u8) -> u64 {
    let (i, s) = (i as u64, (i as u64 >> 7) & 1);
    let b = i >> 6 & 1;
    if w == 32 {
        s << 31 | (b ^ 1) << 30 | (if b == 1 { 0x1f } else { 0 }) << 25 | (i & 0x3f) << 19
    } else {
        s << 63 | (b ^ 1) << 62 | (if b == 1 { 0xff } else { 0 }) << 54 | (i & 0x3f) << 48
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Redondeo { Par, Arriba, Abajo, Cero, Lejos }

impl<'a> T<'a> {
    pub(crate) fn nueva(g: &'a mut Grafo, dir: u64, p: u32) -> Self {
        T { g, dir, p, ef: vec![], regs: vec![], fundida: false, mapa: None }
    }
    pub(crate) fn termina(self, fin: Fin) -> R<Vec<Paso>> {
        if self.fundida && !cfg!(feature = "ampliado") {
            return self.no("producto y suma fundidos: exige la característica «ampliado»");
        }
        Ok(vec![Paso { efectos: self.ef, regs: self.regs, fin }])
    }
    pub(crate) fn no<X>(&self, m: &'static str) -> R<X> {
        Err(NoSoportada(self.p, m))
    }
    pub(crate) fn exige(&self, c: bool, m: &'static str) -> R<()> {
        if c { Ok(()) } else { self.no(m) }
    }
    /// Campo de bits `hi..=lo` de la palabra.
    pub(crate) fn c(&self, hi: u32, lo: u32) -> u32 {
        self.p >> lo & ((1u64 << (hi - lo + 1)) - 1) as u32
    }
    pub(crate) fn b(&self, n: u32) -> bool {
        self.p >> n & 1 == 1
    }
    pub(crate) fn cs(&self, hi: u32, lo: u32) -> i64 {
        signo(self.c(hi, lo) as u64, (hi - lo + 1) as u8)
    }
    pub(crate) fn rd(&self) -> u32 { self.c(4, 0) }
    pub(crate) fn rn(&self) -> u32 { self.c(9, 5) }
    pub(crate) fn rm(&self) -> u32 { self.c(20, 16) }

    pub(crate) fn k(&mut self, v: u64, w: u8) -> Id { self.g.k(v, w) }
    pub(crate) fn op(&mut self, o: B, a: Id, b: Id) -> Id { self.g.bin(o, a, b) }
    pub(crate) fn opk(&mut self, o: B, a: Id, k: u64) -> Id {
        let k = self.g.k(k, self.g.w(a));
        self.g.bin(o, a, k)
    }
    pub(crate) fn fma(&mut self, a: Id, b: Id, c: Id) -> Id {
        self.fundida = true;
        self.g.fma(a, b, c)
    }
    pub(crate) fn cero(&mut self, a: Id) -> Id { self.opk(B::Eq, a, 0) }
    pub(crate) fn neg1(&mut self, a: Id) -> Id { self.opk(B::Slt, a, 0) }

    pub(crate) fn pon(&mut self, r: Reg, v: Id) {
        match self.regs.iter_mut().find(|x| x.0 == r) {
            Some(x) => x.1 = v,
            None => self.regs.push((r, v)),
        }
    }
    /// Registro general; el 31 es cero.
    pub(crate) fn x(&mut self, n: u32, w: u8) -> Id {
        if n == 31 {
            return self.k(0, w);
        }
        let v = self.g.reg(Reg::x(n as u8));
        self.g.un(U::Trunc, v, w)
    }
    /// Registro general; el 31 es SP.
    pub(crate) fn xsp(&mut self, n: u32, w: u8) -> Id {
        let v = self.g.reg(Reg::x(n as u8));
        self.g.un(U::Trunc, v, w)
    }
    pub(crate) fn pon_x(&mut self, n: u32, v: Id) {
        if n != 31 {
            self.pon_xsp(n, v);
        }
    }
    pub(crate) fn pon_xsp(&mut self, n: u32, v: Id) {
        let v = self.g.un(U::Zext, v, 64);
        self.pon(Reg::x(n as u8), v);
    }
    pub(crate) fn banderas(&mut self, n: Id, z: Id, c: Id, v: Id) {
        for (r, x) in [(Reg::SF, n), (Reg::ZF, z), (Reg::CF, c), (Reg::OF, v)] {
            self.pon(r, x);
        }
    }
    /// a + b + c; con `s`, fija las banderas.
    pub(crate) fn suma(&mut self, a: Id, b: Id, c: Option<Id>, s: bool) -> Id {
        let w = self.g.w(a);
        let mut r = self.op(B::Add, a, b);
        if let Some(c) = c {
            let c = self.g.un(U::Zext, c, w);
            r = self.op(B::Add, r, c);
        }
        if s {
            let mut cf = self.op(B::Ult, r, a);
            if let Some(c) = c {
                let ig = self.op(B::Eq, r, a);
                let x = self.op(B::And, c, ig);
                cf = self.op(B::Or, cf, x);
            }
            let (x, y) = (self.op(B::Xor, a, r), self.op(B::Xor, b, r));
            let o = self.op(B::And, x, y);
            let (n, z, v) = (self.neg1(r), self.cero(r), self.neg1(o));
            self.banderas(n, z, cf, v);
        }
        r
    }
    pub(crate) fn resta(&mut self, a: Id, b: Id, s: bool) -> Id {
        let r = self.op(B::Sub, a, b);
        if s {
            let men = self.op(B::Ult, a, b);
            let (x, y) = (self.op(B::Xor, a, b), self.op(B::Xor, a, r));
            let o = self.op(B::And, x, y);
            let (n, z, c, v) = (self.neg1(r), self.cero(r), self.g.no(men), self.neg1(o));
            self.banderas(n, z, c, v);
        }
        r
    }
    pub(crate) fn condicion(&mut self, c: u32) -> Id {
        let (n, z, cf, v) = (self.g.reg(Reg::SF), self.g.reg(Reg::ZF), self.g.reg(Reg::CF), self.g.reg(Reg::OF));
        let base = match c >> 1 {
            0 => z,
            1 => cf,
            2 => n,
            3 => v,
            4 => { let nz = self.g.no(z); self.op(B::And, cf, nz) }
            5 => { let d = self.op(B::Xor, n, v); self.g.no(d) }
            6 => { let d = self.op(B::Xor, n, v); let x = self.op(B::Or, z, d); self.g.no(x) }
            _ => return self.k(1, 1),
        };
        if c & 1 == 1 { self.g.no(base) } else { base }
    }
    pub(crate) fn desplaza(&mut self, t: u32, a: Id, n: Id) -> Id {
        let w = self.g.w(a);
        match t {
            0 => self.op(B::Shl, a, n),
            1 => self.op(B::Shr, a, n),
            2 => self.op(B::Sar, a, n),
            _ => {
                // n ya está reducido módulo w.
                let kw = self.k(w as u64, w);
                let c = self.op(B::Sub, kw, n);
                let (x, y) = (self.op(B::Shr, a, n), self.op(B::Shl, a, c));
                self.op(B::Or, x, y)
            }
        }
    }
    pub(crate) fn extiende(&mut self, opcion: u32, v: Id, w: u8) -> Id {
        let t = self.g.un(U::Trunc, v, (8 << (opcion & 3)).min(self.g.w(v)));
        self.g.un(if opcion & 4 != 0 { U::Sext } else { U::Zext }, t, w)
    }

    // ---- Enteros con inmediato ----
    pub(crate) fn inmediatos(&mut self) -> R<()> {
        let w = if self.b(31) { 64 } else { 32 };
        let (rd, rn) = (self.rd(), self.rn());
        match self.c(25, 23) {
            0 | 1 => {
                let i = (self.cs(23, 5) << 2) | self.c(30, 29) as i64;
                let v = if self.b(31) { (self.dir & !0xfff).wrapping_add((i << 12) as u64) } else { self.dir.wrapping_add(i as u64) };
                let v = self.k(v, 64);
                self.pon_x(rd, v);
            }
            2 => {
                let a = self.xsp(rn, w);
                let i = (self.c(21, 10) as u64) << if self.b(22) { 12 } else { 0 };
                let (i, s) = (self.k(i, w), self.b(29));
                let r = if self.b(30) { self.resta(a, i, s) } else { self.suma(a, i, None, s) };
                if s { self.pon_x(rd, r) } else { self.pon_xsp(rd, r) }
            }
            4 => {
                let n = self.c(22, 22);
                self.exige(w == 64 || n == 0, "sin asignar")?;
                let Some(m) = inmediato_logico(n, self.c(21, 16), self.c(15, 10), w) else { return self.no("sin asignar") };
                let (a, m) = (self.x(rn, w), self.k(m, w));
                self.logica(self.c(30, 29), a, m, true);
            }
            5 => {
                let (o, d) = (self.c(30, 29), self.c(22, 21) * 16);
                self.exige(o != 1 && d < w as u32, "sin asignar")?;
                let i = (self.c(20, 5) as u64) << d;
                let v = match o {
                    0 => self.k(!i, w),
                    2 => self.k(i, w),
                    _ => {
                        let a = self.x(rd, w);
                        let a = self.opk(B::And, a, !(0xffff << d) & masc(w));
                        self.opk(B::Or, a, i)
                    }
                };
                self.pon_x(rd, v);
            }
            6 => {
                let (o, r, s) = (self.c(30, 29), self.c(21, 16), self.c(15, 10));
                self.exige(o != 3 && self.b(22) == (w == 64) && r < w as u32 && s < w as u32, "sin asignar")?;
                let a = self.x(rn, w);
                // Campo extraído o insertado: `n` bits que acaban en la posición `en`.
                let (n, de, en) = if s >= r { (s - r + 1, r, 0) } else { (s + 1, 0, w as u32 - r) };
                let v = self.opk(B::Shr, a, de as u64);
                let v = if o == 0 {
                    let v = self.opk(B::Shl, v, (w as u32 - n) as u64);
                    let v = self.opk(B::Sar, v, (w as u32 - n) as u64);
                    self.opk(B::Shl, v, en as u64)
                } else {
                    let v = self.opk(B::And, v, masc(n as u8));
                    self.opk(B::Shl, v, en as u64)
                };
                let v = if o == 1 {
                    let ant = self.x(rd, w);
                    let ant = self.opk(B::And, ant, !(masc(n as u8) << en) & masc(w));
                    self.op(B::Or, ant, v)
                } else {
                    v
                };
                self.pon_x(rd, v);
            }
            7 => {
                let s = self.c(15, 10);
                self.exige(self.c(30, 29) == 0 && !self.b(21) && self.b(22) == (w == 64) && s < w as u32, "sin asignar")?;
                let (a, b) = (self.x(rn, w), self.x(self.rm(), w));
                let (x, y) = (self.opk(B::Shr, b, s as u64), self.opk(B::Shl, a, (w as u32 - s) as u64));
                let r = self.op(B::Or, x, y);
                self.pon_x(rd, r);
            }
            _ => return self.no("etiquetas de memoria (MTE)"),
        }
        Ok(())
    }
    /// AND, ORR, EOR, ANDS. Con inmediato, el destino 31 es SP salvo en ANDS.
    pub(crate) fn logica(&mut self, o: u32, a: Id, b: Id, imm: bool) {
        let r = self.op([B::And, B::Or, B::Xor, B::And][o as usize], a, b);
        if o == 3 {
            let (n, z, f) = (self.neg1(r), self.cero(r), self.k(0, 1));
            self.banderas(n, z, f, f);
        }
        if imm && o != 3 { self.pon_xsp(self.rd(), r) } else { self.pon_x(self.rd(), r) }
    }

    // ---- Saltos y sistema ----
    pub(crate) fn saltos(&mut self) -> R<Option<Fin>> {
        let sigue = Destino(self.dir.wrapping_add(4), 0);
        let a = |s: &Self, i: i64| Destino(s.dir.wrapping_add((i << 2) as u64), 0);
        match self.c(31, 29) {
            0 | 4 => {
                let d = a(self, self.cs(25, 0));
                if !self.b(31) {
                    return Ok(Some(Fin::Sigue(d)));
                }
                let (v, d) = (self.k(sigue.0, 64), self.k(d.0, 64));
                self.pon_x(30, v);
                Ok(Some(Fin::Llama { a: d, vuelve: sigue.0 }))
            }
            1 | 5 => {
                let (c, d) = if self.b(25) {
                    let n = self.c(31, 31) << 5 | self.c(23, 19);
                    let v = self.x(self.rd(), 64);
                    let v = self.opk(B::Shr, v, n as u64);
                    let v = self.g.un(U::Trunc, v, 1);
                    (self.g.no(v), a(self, self.cs(18, 5)))
                } else {
                    let v = self.x(self.rd(), if self.b(31) { 64 } else { 32 });
                    (self.cero(v), a(self, self.cs(23, 5)))
                };
                let c = if self.b(24) { self.g.no(c) } else { c };
                Ok(Some(Fin::Rama { c, si: d, no: sigue }))
            }
            2 => {
                self.exige(self.c(25, 24) == 0 && !self.b(4), "sin asignar")?;
                let c = self.condicion(self.c(3, 0));
                Ok(Some(Fin::Rama { c, si: a(self, self.cs(23, 5)), no: sigue }))
            }
            6 if self.b(25) => {
                self.exige(self.c(20, 16) == 31 && self.c(15, 10) == 0 && self.c(4, 0) == 0, "salto con autenticación")?;
                let d = self.x(self.rn(), 64);
                match self.c(24, 21) {
                    0 => Ok(Some(Fin::Indirecto(d))),
                    1 => {
                        let v = self.k(sigue.0, 64);
                        self.pon_x(30, v);
                        Ok(Some(Fin::Llama { a: d, vuelve: sigue.0 }))
                    }
                    2 => Ok(Some(Fin::RetornaA(d))),
                    _ => self.no("retorno de excepción"),
                }
            }
            6 if self.b(24) => self.sistema().map(|_| None),
            6 => {
                // BRK
                if self.c(23, 21) == 1 && self.c(4, 0) == 0 { Ok(Some(Fin::Trampa)) } else { self.no("llamada al sistema") }
            }
            _ => self.no("sin asignar"),
        }
    }
    pub(crate) fn sistema(&mut self) -> R<()> {
        let p = self.p;
        // HINT: NOP, YIELD, BTI y firmas de puntero.
        if p & 0xffff_f01f == 0xd503_201f {
            return match self.c(11, 5) {
                16 | 17 | 18 | 20 => self.no("traza"),
                _ => Ok(()),
            };
        }
        // Barreras; CLREX cierra el monitor.
        if p & 0xffff_f01f == 0xd503_301f {
            return match self.c(7, 5) {
                2 => { let z = self.k(0, 64); self.pon(Reg::MON_TAM, z); Ok(()) }
                4..=6 => Ok(()),
                _ => self.no("barrera"),
            };
        }
        // TPIDR_EL0
        if p & 0xffff_ffe0 == 0xd53b_d040 {
            let v = self.g.reg(Reg::TPIDR);
            self.pon_x(self.rd(), v);
            return Ok(());
        }
        if p & 0xffff_ffe0 == 0xd51b_d040 {
            let v = self.x(self.rd(), 64);
            self.pon(Reg::TPIDR, v);
            return Ok(());
        }
        // FPCR y FPSR: sus campos no coinciden, así que hacen los dos de una palabra, como en FPSCR.
        if p & 0xffdf_ffc0 == 0xd51b_4400 {
            let campos = if self.b(5) { DE_FPSR } else { DE_FPCR };
            let todo = self.lee_estado(64);
            if self.b(21) {
                let v = self.opk(B::And, todo, campos);
                let v = self.g.un(U::Zext, v, 64);
                self.pon_x(self.rd(), v);
            } else {
                let v = self.x(self.rd(), 32);
                let (v, resto) = (self.opk(B::And, v, campos), self.opk(B::And, todo, masc(32) & !campos));
                let v = self.op(B::Or, v, resto);
                self.pon_estado(64, v);
            }
            return Ok(());
        }
        self.no("registro o instrucción de sistema")
    }

    // ---- Enteros entre registros ----
    pub(crate) fn entre_registros(&mut self) -> R<()> {
        let w = if self.b(31) { 64 } else { 32 };
        let (rd, rn, rm) = (self.rd(), self.rn(), self.rm());
        if !self.b(28) {
            let (n, t) = (self.c(15, 10), self.c(23, 22));
            if self.b(24) && self.b(21) {
                let d = self.c(12, 10);
                self.exige(t == 0 && d <= 4, "sin asignar")?;
                let a = self.xsp(rn, w);
                let b = self.x(rm, w);
                let b = self.extiende(self.c(15, 13), b, w);
                let (b, s) = (self.opk(B::Shl, b, d as u64), self.b(29));
                let r = if self.b(30) { self.resta(a, b, s) } else { self.suma(a, b, None, s) };
                if s { self.pon_x(rd, r) } else { self.pon_xsp(rd, r) }
                return Ok(());
            }
            self.exige(n < w as u32, "sin asignar")?;
            let (a, b, n) = (self.x(rn, w), self.x(rm, w), self.k(n as u64, w));
            let b = if self.g.constante(n) == Some(0) { b } else { self.desplaza(t, b, n) };
            if self.b(24) {
                self.exige(t != 3, "sin asignar")?;
                let s = self.b(29);
                let r = if self.b(30) { self.resta(a, b, s) } else { self.suma(a, b, None, s) };
                self.pon_x(rd, r);
            } else {
                let b = if self.b(21) { self.g.no(b) } else { b };
                self.logica(self.c(30, 29), a, b, false);
            }
            return Ok(());
        }
        if self.b(24) {
            return self.tres_fuentes(w);
        }
        match self.c(23, 21) {
            0 => {
                self.exige(self.c(15, 10) == 0, "banderas (FlagM)")?;
                let (a, b, c) = (self.x(rn, w), self.x(rm, w), self.g.reg(Reg::CF));
                let b = if self.b(30) { self.g.no(b) } else { b };
                let r = self.suma(a, b, Some(c), self.b(29));
                self.pon_x(rd, r);
            }
            2 => {
                self.exige(self.b(29) && !self.b(10) && !self.b(4), "sin asignar")?;
                let c = self.condicion(self.c(15, 12));
                let a = self.x(rn, w);
                let b = if self.b(11) { self.k(rm as u64, w) } else { self.x(rm, w) };
                if self.b(30) { self.resta(a, b, true) } else { self.suma(a, b, None, true) };
                self.si_banderas(c);
            }
            4 => {
                self.exige(!self.b(29) && !self.b(11), "sin asignar")?;
                let c = self.condicion(self.c(15, 12));
                let (a, mut b) = (self.x(rn, w), self.x(rm, w));
                if self.b(30) {
                    b = self.g.no(b);
                }
                if self.b(10) {
                    b = self.opk(B::Add, b, 1);
                }
                // CSNEG calcula ~b + 1 = -b.
                let r = self.g.si(c, a, b);
                self.pon_x(rd, r);
            }
            6 if self.b(29) => return self.no("sin asignar"),
            6 if self.b(30) => {
                self.exige(rm == 0, "autenticación de punteros")?;
                let a = self.x(rn, w);
                let r = match self.c(15, 10) {
                    0 => self.invierte_bits(a),
                    1 => self.invierte_bytes(a, 16),
                    2 if w == 32 => self.g.un(U::Bswap, a, 32),
                    2 => self.invierte_bytes(a, 32),
                    3 if w == 64 => self.g.un(U::Bswap, a, 64),
                    4 => self.g.un(U::Clz, a, w),
                    5 => self.cls(a),
                    _ => return self.no("sin asignar"),
                };
                self.pon_x(rd, r);
            }
            6 => {
                let (a, b) = (self.x(rn, w), self.x(rm, w));
                let r = match self.c(15, 10) {
                    o @ (2 | 3) => self.divide(a, b, o == 3),
                    o @ 8..=11 => {
                        let n = self.opk(B::And, b, w as u64 - 1);
                        self.desplaza(o - 8, a, n)
                    }
                    16..=23 => return self.no("CRC32"),
                    _ => return self.no("sin asignar"),
                };
                self.pon_x(rd, r);
            }
            _ => return self.no("sin asignar"),
        }
        Ok(())
    }
    /// Si la condición falla, las banderas toman el valor inmediato.
    pub(crate) fn si_banderas(&mut self, c: Id) {
        for (r, n) in [(Reg::SF, 3), (Reg::ZF, 2), (Reg::CF, 1), (Reg::OF, 0)] {
            let i = self.regs.iter().position(|x| x.0 == r).unwrap();
            let f = self.k(self.p as u64 >> n & 1, 1);
            self.regs[i].1 = self.g.si(c, self.regs[i].1, f);
        }
    }
    pub(crate) fn tres_fuentes(&mut self, w: u8) -> R<()> {
        self.exige(self.c(30, 29) == 0, "sin asignar")?;
        let (o, resta) = (self.c(23, 21), self.b(15));
        let (n, m, ra) = (self.rn(), self.rm(), self.c(14, 10));
        let r = match o {
            0 => {
                let (a, b) = (self.x(n, w), self.x(m, w));
                self.op(B::Mul, a, b)
            }
            1 | 5 if w == 64 => {
                let e = if o == 1 { U::Sext } else { U::Zext };
                let (a, b) = (self.x(n, 32), self.x(m, 32));
                let (a, b) = (self.g.un(e, a, 64), self.g.un(e, b, 64));
                self.op(B::Mul, a, b)
            }
            2 | 6 if w == 64 && !resta => {
                let (a, b) = (self.x(n, 64), self.x(m, 64));
                let r = self.op(if o == 2 { B::MulHS } else { B::MulHU }, a, b);
                self.pon_x(self.rd(), r);
                return Ok(());
            }
            _ => return self.no("sin asignar"),
        };
        let a = self.x(ra, w);
        let r = self.op(if resta { B::Sub } else { B::Add }, a, r);
        self.pon_x(self.rd(), r);
        Ok(())
    }
    /// Dividir por 0 da 0 y el mínimo entre -1 da el mínimo: nunca falla.
    pub(crate) fn divide(&mut self, a: Id, b: Id, con_signo: bool) -> Id {
        let w = self.g.w(a);
        let z = self.cero(b);
        let mut evita = z;
        let hi = if con_signo {
            let (x, y) = (self.opk(B::Eq, a, 1 << (w - 1)), self.opk(B::Eq, b, u64::MAX));
            let d = self.op(B::And, x, y);
            evita = self.op(B::Or, z, d);
            self.opk(B::Sar, a, w as u64 - 1)
        } else {
            self.k(0, w)
        };
        let uno = self.k(1, w);
        let d = self.g.si(evita, uno, b);
        let ((q, vq), (r, _)) = (self.g.tmp(w), self.g.tmp(w));
        self.ef.push(Efecto::Dividir { q, r, w, signo: con_signo, hi, lo: a, d });
        let cero = self.k(0, w);
        self.g.si(z, cero, vq)
    }
    /// Intercambia grupos contiguos de 1, 2, 4... bits, de `desde` a `hasta` (exclusive).
    pub(crate) fn intercambia(&mut self, mut v: Id, desde: u8, hasta: u8) -> Id {
        let w = self.g.w(v);
        let mut n = desde;
        while n < hasta {
            let m = (0..64).filter(|i| i / n as u32 % 2 == 0).fold(0u64, |a, i| a | 1 << i) & masc(w);
            let x = self.opk(B::Shr, v, n as u64);
            let x = self.opk(B::And, x, m);
            let y = self.opk(B::And, v, m);
            let y = self.opk(B::Shl, y, n as u64);
            v = self.op(B::Or, x, y);
            n *= 2;
        }
        v
    }
    pub(crate) fn invierte_bits(&mut self, v: Id) -> Id {
        let w = self.g.w(v);
        let v = self.intercambia(v, 1, 8);
        if w == 8 { v } else { self.g.un(U::Bswap, v, w) }
    }
    /// Invierte los bytes dentro de cada grupo de `n` bits.
    pub(crate) fn invierte_bytes(&mut self, v: Id, n: u8) -> Id {
        self.intercambia(v, 8, n)
    }
    /// Bits de signo repetidos tras el primero.
    pub(crate) fn cls(&mut self, a: Id) -> Id {
        let w = self.g.w(a);
        let s = self.opk(B::Sar, a, w as u64 - 1);
        let x = self.op(B::Xor, a, s);
        let n = self.g.un(U::Clz, x, w);
        self.opk(B::Sub, n, 1)
    }

    // ---- Memoria ----
    pub(crate) fn lee_mem(&mut self, dir: Id, w: u8) -> Id {
        let (t, v) = self.g.tmp(w);
        self.ef.push(Efecto::Leer { t, w, dir });
        v
    }
    pub(crate) fn guarda(&mut self, dir: Id, val: Id) {
        self.ef.push(Efecto::Escribir { w: self.g.w(val), dir, val });
    }
    /// Estado y control de coma flotante (véase `estado_fp`).
    pub(crate) fn lee_estado(&mut self, ptr: u8) -> Id {
        let d = self.k(estado_fp(ptr), 64);
        self.lee_mem(d, 32)
    }
    pub(crate) fn pon_estado(&mut self, ptr: u8, v: Id) {
        let d = self.k(estado_fp(ptr), 64);
        self.guarda(d, v);
    }
    /// Carga o guarda un registro vectorial de 2^t bytes.
    pub(crate) fn mueve_v(&mut self, dir: Id, r: u32, t: u32, carga: bool) {
        let w = (8u32 << t).min(64) as u8;
        let alta = (t == 4).then(|| self.opk(B::Add, dir, 8));
        if carga {
            let lo = self.lee_mem(dir, w);
            let hi = alta.map(|d| self.lee_mem(d, 64));
            self.pon_v(r, lo, hi);
        } else {
            let v = self.v(r, false, w);
            self.guarda(dir, v);
            if let Some(d) = alta {
                let v = self.v(r, true, 64);
                self.guarda(d, v);
            }
        }
    }
    /// Carga o guarda un registro general. `opc`: 0 guarda, 1 carga, 2 con signo a 64, 3 con signo a 32.
    pub(crate) fn mueve_x(&mut self, dir: Id, r: u32, t: u32, opc: u32) {
        let w = 8u8 << t;
        if opc == 0 {
            let v = self.x(r, w);
            return self.guarda(dir, v);
        }
        let v = self.lee_mem(dir, w);
        let v = match opc {
            1 => v,
            2 => self.g.un(U::Sext, v, 64),
            _ => self.g.un(U::Sext, v, 32),
        };
        self.pon_x(r, v);
    }
    pub(crate) fn memoria(&mut self) -> R<()> {
        let v = self.b(26);
        match (self.c(29, 27), self.b(24)) {
            (1, false) if !v => self.exclusivas(),
            (1, _) if v => self.estructuras(),
            (3, false) => {
                let d = self.k(self.dir.wrapping_add((self.cs(23, 5) << 2) as u64), 64);
                let o = self.c(31, 30);
                match (v, o) {
                    (_, 3) if !v => {}
                    (true, 3) => return self.no("sin asignar"),
                    (true, _) => self.mueve_v(d, self.rd(), o + 2, true),
                    (_, 2) => self.mueve_x(d, self.rd(), 2, 2),
                    _ => self.mueve_x(d, self.rd(), o + 2, 1),
                }
                Ok(())
            }
            // LDAPUR y STLUR: desplazamiento sin escalar.
            (3, true) if !v => {
                self.exige(!self.b(21) && self.c(11, 10) == 0, "etiquetas de memoria (MTE)")?;
                self.un_registro(self.cs(20, 12), 0, false)
            }
            (5, _) => self.parejas(),
            (7, true) => {
                let t = self.tam_acceso()?;
                self.un_registro((self.c(21, 10) as i64) << t, 0, true)
            }
            (7, false) if !self.b(21) => {
                let t = self.c(11, 10);
                self.exige(t != 2 || !v, "sin asignar")?;
                self.un_registro(self.cs(20, 12), if t == 2 { 0 } else { t }, t == 0)
            }
            (7, false) if self.c(11, 10) == 2 => {
                let t = self.tam_acceso()?;
                let o = self.c(15, 13);
                self.exige(o & 2 != 0, "sin asignar")?;
                let i = self.x(self.rm(), 64);
                let i = self.extiende(o, i, 64);
                let i = self.opk(B::Shl, i, if self.b(12) { t as u64 } else { 0 });
                let b = self.xsp(self.rn(), 64);
                let d = self.op(B::Add, b, i);
                self.accede(d, true)
            }
            (7, false) if self.c(11, 10) == 0 && !v => self.atomicas(),
            _ => self.no("acceso a memoria sin asignar"),
        }
    }
    /// log2 de los bytes de un acceso simple.
    pub(crate) fn tam_acceso(&self) -> R<u32> {
        let s = self.c(31, 30);
        if self.b(26) && self.b(23) {
            self.exige(s == 0, "sin asignar")?;
            return Ok(4);
        }
        Ok(s)
    }
    pub(crate) fn accede(&mut self, d: Id, precarga: bool) -> R<()> {
        let (t, opc) = (self.tam_acceso()?, self.c(23, 22));
        if self.b(26) {
            self.mueve_v(d, self.rd(), t, opc & 1 == 1);
        } else if opc == 2 && t == 3 {
            self.exige(precarga, "sin asignar")?;
        } else {
            self.exige(opc != 3 || t < 2, "sin asignar")?;
            self.mueve_x(d, self.rd(), t, opc);
        }
        Ok(())
    }
    /// `modo`: 0 desplazado, 1 posindexado, 3 preindexado.
    pub(crate) fn un_registro(&mut self, i: i64, modo: u32, precarga: bool) -> R<()> {
        let (rn, rt) = (self.rn(), self.rd());
        self.exige(modo == 0 || self.b(26) || rn != rt || rn == 31, "reescritura impredecible")?;
        let b = self.xsp(rn, 64);
        let f = self.opk(B::Add, b, i as u64);
        self.accede(if modo == 1 { b } else { f }, precarga && modo == 0)?;
        if modo != 0 {
            self.pon_xsp(rn, f);
        }
        Ok(())
    }
    pub(crate) fn parejas(&mut self) -> R<()> {
        let (o, v, l, modo) = (self.c(31, 30), self.b(26), self.b(22), self.c(24, 23));
        let (t, t2, n) = (self.rd(), self.c(14, 10), self.rn());
        self.exige(o != 3 && (v || o != 1 || l && modo != 0), "sin asignar")?;
        self.exige(!l || t != t2, "destinos repetidos")?;
        let escribe = modo & 1 == 1;
        self.exige(!escribe || v || n == 31 || n != t && n != t2, "reescritura impredecible")?;
        let e = if v { o + 2 } else { 2 + (o >> 1) };
        let b = self.xsp(n, 64);
        let f = self.opk(B::Add, b, (self.cs(21, 15) << e) as u64);
        let d = if modo == 1 { b } else { f };
        let d2 = self.opk(B::Add, d, 1 << e);
        for (d, r) in [(d, t), (d2, t2)] {
            if v {
                self.mueve_v(d, r, e, l);
            } else {
                self.mueve_x(d, r, e, if !l { 0 } else if o == 1 { 2 } else { 1 });
            }
        }
        if escribe {
            self.pon_xsp(n, f);
        }
        Ok(())
    }
    pub(crate) fn exclusivas(&mut self) -> R<()> {
        let (t, o2, l, o1, o0) = (self.c(31, 30), self.b(23), self.b(22), self.b(21), self.b(15));
        let (rs, rt2, rn, rt) = (self.rm(), self.c(14, 10), self.rn(), self.rd());
        let d = self.xsp(rn, 64);
        let w = 8u8 << t;
        if o2 && !o1 {
            // LDAR y STLR.
            self.exige(o0, "regiones LOR")?;
            self.mueve_x(d, rt, t, l as u32);
            return Ok(());
        }
        if o2 {
            // CAS
            self.exige(rt2 == 31, "sin asignar")?;
            let ant = self.lee_mem(d, w);
            let (c, n) = (self.x(rs, w), self.x(rt, w));
            let ig = self.op(B::Eq, ant, c);
            let v = self.g.si(ig, n, ant);
            self.guarda(d, v);
            self.pon_x(rs, ant);
            return Ok(());
        }
        if o1 && t < 2 {
            // CASP
            self.exige(rt2 == 31 && rs & 1 == 0 && rt & 1 == 0, "sin asignar")?;
            let w = 32u8 << t;
            let d2 = self.opk(B::Add, d, w as u64 / 8);
            let (a, b) = (self.lee_mem(d, w), self.lee_mem(d2, w));
            let (ca, cb) = (self.x(rs, w), self.x(rs + 1, w));
            let (x, y) = (self.op(B::Eq, a, ca), self.op(B::Eq, b, cb));
            let ig = self.op(B::And, x, y);
            for (d, ant, r) in [(d, a, rt), (d2, b, rt + 1)] {
                let n = self.x(r, w);
                let v = self.g.si(ig, n, ant);
                self.guarda(d, v);
            }
            self.pon_x(rs, a);
            self.pon_x(rs + 1, b);
            return Ok(());
        }
        let bytes = if o1 { 2 << t } else { 1 << t };
        let dirs = if o1 { vec![(d, rt), (self.opk(B::Add, d, w as u64 / 8), rt2)] } else { vec![(d, rt)] };
        let tam = self.k(bytes, 64);
        if l {
            self.exige(!o1 || rt != rt2, "destinos repetidos")?;
            for (d, r) in dirs {
                self.mueve_x(d, r, t, 1);
            }
            self.pon(Reg::MON_DIR, d);
            self.pon(Reg::MON_TAM, tam);
            return Ok(());
        }
        self.exige(rs != rt && (rs != rn || rn == 31) && (!o1 || rs != rt2), "exclusiva impredecible")?;
        let (md, mt) = (self.g.reg(Reg::MON_DIR), self.g.reg(Reg::MON_TAM));
        let (x, y) = (self.op(B::Eq, md, d), self.op(B::Eq, mt, tam));
        let c = self.op(B::And, x, y);
        for (d, r) in dirs {
            let ant = self.lee_mem(d, w);
            let n = self.x(r, w);
            let v = self.g.si(c, n, ant);
            self.guarda(d, v);
        }
        let f = self.g.no(c);
        self.pon_x(rs, f);
        let z = self.k(0, 64);
        self.pon(Reg::MON_TAM, z);
        Ok(())
    }
    /// Atómicas LSE con un solo hilo: leer, operar y escribir.
    pub(crate) fn atomicas(&mut self) -> R<()> {
        let (t, rs, rt) = (self.c(31, 30), self.rm(), self.rd());
        let w = 8u8 << t;
        let (d, o) = (self.xsp(self.rn(), 64), self.c(14, 12));
        if self.b(15) {
            if o == 4 && rs == 31 && self.c(23, 22) == 2 {
                // LDAPR
                self.mueve_x(d, rt, t, 1);
                return Ok(());
            }
            self.exige(o == 0, "sin asignar")?;
        }
        let ant = self.lee_mem(d, w);
        let s = self.x(rs, w);
        let n = if self.b(15) {
            s
        } else {
            match o {
                0 => self.op(B::Add, ant, s),
                1 => { let s = self.g.no(s); self.op(B::And, ant, s) }
                2 => self.op(B::Xor, ant, s),
                3 => self.op(B::Or, ant, s),
                _ => {
                    let c = self.op(if o < 6 { B::Slt } else { B::Ult }, ant, s);
                    if o & 1 == 0 { self.g.si(c, s, ant) } else { self.g.si(c, ant, s) }
                }
            }
        };
        self.guarda(d, n);
        self.pon_x(rt, ant);
        Ok(())
    }
    /// LD1-LD4, ST1-ST4 y variantes de un elemento.
    pub(crate) fn estructuras(&mut self) -> R<()> {
        let (q, l, post, una) = (self.b(30), self.b(22), self.b(23), self.b(24));
        self.exige(!self.b(31) && (post || self.rm() == 0) && (una || !self.b(21)), "sin asignar")?;
        let (rn, rt, s) = (self.rn(), self.rd(), self.c(11, 10));
        let base = self.xsp(rn, 64);
        let bytes;
        // Los registros se leen antes de cambiarlos: se acumulan los elementos nuevos.
        if una {
            let (o, r) = (self.c(15, 13), self.b(21) as u32);
            let n = ((o & 1) << 1 | r) + 1;
            let (e, idx, repite) = match o >> 1 {
                0 => (8, (q as u32) << 3 | self.c(12, 10), false),
                1 if s & 1 == 0 => (16, (q as u32) << 2 | self.c(12, 11), false),
                2 if s == 0 => (32, (q as u32) << 1 | self.c(12, 12), false),
                2 if s == 1 && !self.b(12) => (64, q as u32, false),
                3 if l && !self.b(12) => (8u8 << s, 0, true),
                _ => return self.no("sin asignar"),
            };
            for k in 0..n {
                let d = self.opk(B::Add, base, k as u64 * e as u64 / 8);
                let r = (rt + k) % 32;
                if repite {
                    let x = self.lee_mem(d, e);
                    self.pon_elems(r, &vec![x; self.cuantos(e, q)]);
                } else if l {
                    let x = self.lee_mem(d, e);
                    self.pon_elem(r, e, idx, x);
                } else {
                    let x = self.elem(r, e, idx);
                    self.guarda(d, x);
                }
            }
            bytes = n * e as u32 / 8;
        } else {
            let (rep, n) = match self.c(15, 12) {
                0 => (1, 4),
                2 => (4, 1),
                4 => (1, 3),
                6 => (3, 1),
                7 => (1, 1),
                8 => (1, 2),
                10 => (2, 1),
                _ => return self.no("sin asignar"),
            };
            self.exige(n == 1 || s != 3 || q, "sin asignar")?;
            // LD1 no entrelaza: basta con mover palabras de 64 bits.
            let e = if n == 1 { 64 } else { 8u8 << s };
            let m = self.cuantos(e, q);
            let mut des = 0;
            for j in 0..rep {
                let mut col = vec![vec![]; n];
                for i in 0..m {
                    for (k, c) in col.iter_mut().enumerate() {
                        let r = (rt + j + k as u32) % 32;
                        let d = self.opk(B::Add, base, des);
                        if l {
                            c.push(self.lee_mem(d, e));
                        } else {
                            let x = self.elem(r, e, i as u32);
                            self.guarda(d, x);
                        }
                        des += e as u64 / 8;
                    }
                }
                if l {
                    for (k, c) in col.iter().enumerate() {
                        self.pon_elems((rt + j + k as u32) % 32, c);
                    }
                }
            }
            bytes = des as u32;
        }
        if post {
            let i = if self.rm() == 31 { self.k(bytes as u64, 64) } else { self.x(self.rm(), 64) };
            let f = self.op(B::Add, base, i);
            self.pon_xsp(rn, f);
        }
        Ok(())
    }

    // ---- Registros vectoriales ----
    pub(crate) fn cuantos(&self, e: u8, q: bool) -> usize {
        (if q { 128 } else { 64 }) / e as usize
    }
    pub(crate) fn rv(&self, n: u32, alta: bool) -> Reg {
        match &self.mapa {
            Some(m) => m[n as usize % 3][alta as usize],
            None => Reg::v(n as u8, alta),
        }
    }
    pub(crate) fn v(&mut self, n: u32, alta: bool, w: u8) -> Id {
        let r = self.rv(n, alta);
        let v = self.g.reg(r);
        self.g.un(U::Trunc, v, w)
    }
    /// Escribe el registro completo: lo que no se da queda a cero.
    pub(crate) fn pon_v(&mut self, n: u32, lo: Id, hi: Option<Id>) {
        let lo = self.g.un(U::Zext, lo, 64);
        // En ARM32 la otra mitad es otro registro, que no cambia.
        if self.mapa.is_some() && hi.is_none() {
            let r = self.rv(n, false);
            return self.pon(r, lo);
        }
        let hi = hi.unwrap_or_else(|| self.g.k(0, 64));
        let (r, s) = (self.rv(n, false), self.rv(n, true));
        self.pon(r, lo);
        self.pon(s, hi);
    }
    pub(crate) fn elem(&mut self, n: u32, e: u8, i: u32) -> Id {
        let d = i * e as u32;
        let r = self.rv(n, d >= 64);
        let v = self.g.reg(r);
        let v = self.opk(B::Shr, v, d as u64 % 64);
        self.g.un(U::Trunc, v, e)
    }
    pub(crate) fn elems(&mut self, n: u32, e: u8, m: usize) -> Vec<Id> {
        (0..m as u32).map(|i| self.elem(n, e, i)).collect()
    }
    pub(crate) fn junta(&mut self, v: &[Id]) -> Id {
        let e = self.g.w(v[0]) as u64;
        let mut r = self.k(0, 64);
        for (i, x) in v.iter().enumerate() {
            let x = self.g.un(U::Zext, *x, 64);
            let x = self.opk(B::Shl, x, i as u64 * e);
            r = self.op(B::Or, r, x);
        }
        r
    }
    pub(crate) fn pon_elems(&mut self, n: u32, v: &[Id]) {
        let m = 64 / self.g.w(v[0]) as usize;
        let lo = self.junta(&v[..m.min(v.len())]);
        let hi = (v.len() > m).then(|| self.junta(&v[m..]));
        self.pon_v(n, lo, hi);
    }
    /// Cambia un solo elemento y conserva los demás.
    pub(crate) fn pon_elem(&mut self, n: u32, e: u8, i: u32, x: Id) {
        let d = i * e as u32;
        let r = self.rv(n, d >= 64);
        let a = self.g.reg(r);
        let a = self.opk(B::And, a, !(masc(e) << (d % 64)));
        let x = self.g.un(U::Zext, x, 64);
        let x = self.opk(B::Shl, x, d as u64 % 64);
        let v = self.op(B::Or, a, x);
        self.pon(r, v);
    }

    // ---- Coma flotante ----
    pub(crate) fn nan(&mut self, a: Id) -> Id { self.op(B::FDesord, a, a) }
    pub(crate) fn fneg(&mut self, a: Id) -> Id {
        let w = self.g.w(a);
        self.opk(B::Xor, a, 1 << (w - 1))
    }
    pub(crate) fn fabs(&mut self, a: Id) -> Id {
        let w = self.g.w(a);
        self.opk(B::And, a, masc(w - 1))
    }
    /// Mínimo o máximo de IEEE 754: NaN si hay alguno, y -0 < +0. Con `num`, un NaN callado cede ante un número.
    pub(crate) fn fextremo(&mut self, a: Id, b: Id, max: bool, num: bool) -> Id {
        let w = self.g.w(a);
        let (x, y) = (self.op(B::FLt, a, b), self.op(B::FLt, b, a));
        let (x, y) = if max { (y, x) } else { (x, y) };
        // Iguales: los mismos bits, o ceros de distinto signo.
        let ig = self.op(if max { B::And } else { B::Or }, a, b);
        let r = self.g.si(y, b, ig);
        let r = self.g.si(x, a, r);
        let (u, s) = (self.op(B::FDesord, a, b), self.op(B::FAdd, a, b));
        let r = self.g.si(u, s, r);
        if !num {
            return r;
        }
        let callado = if w == 32 { 1 << 22 } else { 1 << 51 };
        let (na, nb) = (self.nan(a), self.nan(b));
        let cede = |s: &mut Self, n: Id, otro_nan: Id, v: Id| {
            let q = s.opk(B::And, v, callado);
            let q = s.cero(q);
            let q = s.g.no(q);
            let o = s.g.no(otro_nan);
            let q = s.op(B::And, q, o);
            s.op(B::And, n, q)
        };
        let (ca, cb) = (cede(self, na, nb, a), cede(self, nb, na, b));
        let r = self.g.si(cb, a, r);
        self.g.si(ca, b, r)
    }
    pub(crate) fn redondea(&mut self, a: Id, m: Redondeo) -> Id {
        let op = match m {
            Redondeo::Par => U::FPar,
            Redondeo::Arriba => U::FTecho,
            Redondeo::Abajo => U::FSuelo,
            Redondeo::Cero => U::FTrunca,
            Redondeo::Lejos => U::FLejos,
        };
        self.g.un(op, a, self.g.w(a))
    }
    pub(crate) fn real(&mut self, v: f64, w: u8) -> Id {
        self.k(if w == 32 { (v as f32).to_bits() as u64 } else { v.to_bits() }, w)
    }
    /// Convierte a entero con saturación; un NaN da 0.
    pub(crate) fn a_entero(&mut self, a: Id, w: u8, con_signo: bool, m: Redondeo) -> Id {
        let f = self.g.w(a);
        let r = self.redondea(a, m);
        let medio = self.real(2f64.powi(w as i32 - 1), f);
        let bajo = self.op(B::FLt, r, medio);
        let i = self.g.un(U::AInt, r, w);
        let cero = self.k(0, w);
        if con_signo {
            // Por debajo del mínimo, AInt ya entrega el mínimo.
            let max = self.k(masc(w - 1), w);
            let v = self.g.si(bajo, i, max);
            let n = self.nan(a);
            return self.g.si(n, cero, v);
        }
        let tope = self.real(2f64.powi(w as i32), f);
        let cabe = self.op(B::FLt, r, tope);
        // Entre 2^(w-1) y 2^w la resta es exacta.
        let alto = self.op(B::FSub, r, medio);
        let alto = self.g.un(U::AInt, alto, w);
        let alto = self.opk(B::Xor, alto, 1 << (w - 1));
        let max = self.k(masc(w), w);
        let v = self.g.si(cabe, alto, max);
        let v = self.g.si(bajo, i, v);
        let z = self.real(0.0, f);
        let pos = self.op(B::FLt, z, r);
        self.g.si(pos, v, cero)
    }
    pub(crate) fn de_entero(&mut self, a: Id, f: u8, con_signo: bool) -> Id {
        self.g.un(if con_signo { U::DeInt } else { U::DeNat }, a, f)
    }
    /// Multiplica por 2^n, exacto salvo desbordamiento.
    pub(crate) fn escala(&mut self, a: Id, n: i32) -> Id {
        let k = self.real(2f64.powi(n), self.g.w(a));
        self.op(B::FMul, a, k)
    }
    pub(crate) fn ancho_f(&self) -> R<u8> {
        match self.c(23, 22) {
            0 => Ok(32),
            1 => Ok(64),
            3 => self.no("media precisión"),
            _ => self.no("sin asignar"),
        }
    }
    pub(crate) fn compara_f(&mut self, a: Id, b: Id) {
        let (e, l, u) = (self.op(B::FEq, a, b), self.op(B::FLt, a, b), self.op(B::FDesord, a, b));
        let c = self.g.no(l);
        self.banderas(l, e, c, u);
    }
    pub(crate) fn escalares(&mut self) -> R<()> {
        let (rd, rn, rm) = (self.rd(), self.rn(), self.rm());
        self.exige(!self.b(29), "sin asignar")?;
        if self.b(24) {
            self.exige(!self.b(31), "sin asignar")?;
            let w = self.ancho_f()?;
            let (mut a, b, mut c) = (self.v(rn, false, w), self.v(rm, false, w), self.v(self.c(14, 10), false, w));
            let (o1, o0) = (self.b(21), self.b(15));
            if o1 != o0 {
                a = self.fneg(a);
            }
            if o1 {
                c = self.fneg(c);
            }
            let r = self.fma(a, b, c);
            self.pon_v(rd, r, None);
            return Ok(());
        }
        let wx = if self.b(31) { 64 } else { 32 };
        if !self.b(21) {
            // Coma fija.
            let w = self.ancho_f()?;
            let n = 64 - self.c(15, 10) as i32;
            self.exige(n <= wx as i32, "sin asignar")?;
            match (self.c(20, 19), self.c(18, 16)) {
                (0, o @ (2 | 3)) => {
                    let a = self.x(rn, wx);
                    let r = self.de_entero(a, w, o == 2);
                    let r = self.escala(r, -n);
                    self.pon_v(rd, r, None);
                }
                (3, o @ (0 | 1)) => {
                    let a = self.v(rn, false, w);
                    let a = self.escala(a, n);
                    let r = self.a_entero(a, wx, o == 0, Redondeo::Cero);
                    self.pon_x(rd, r);
                }
                _ => return self.no("sin asignar"),
            }
            return Ok(());
        }
        if self.c(15, 10) == 0 {
            return self.conversiones(wx);
        }
        self.exige(!self.b(31), "sin asignar")?;
        let w = self.ancho_f()?;
        let (a, b) = (self.v(rn, false, w), self.v(rm, false, w));
        let r = match self.c(11, 10) {
            1 => {
                let c = self.condicion(self.c(15, 12));
                self.compara_f(a, b);
                self.si_banderas(c);
                return Ok(());
            }
            2 => match self.c(15, 12) {
                0 => self.op(B::FMul, a, b),
                1 => self.op(B::FDiv, a, b),
                2 => self.op(B::FAdd, a, b),
                3 => self.op(B::FSub, a, b),
                o @ 4..=7 => self.fextremo(a, b, o & 1 == 0, o > 5),
                8 => { let r = self.op(B::FMul, a, b); self.fneg(r) }
                _ => return self.no("sin asignar"),
            },
            3 => { let c = self.condicion(self.c(15, 12)); self.g.si(c, a, b) }
            _ if self.b(12) => {
                self.exige(rn == 0, "sin asignar")?;
                self.k(inmediato_real(self.c(20, 13), w), w)
            }
            _ if self.b(13) => {
                self.exige(self.c(15, 14) == 0 && self.c(2, 0) == 0, "sin asignar")?;
                let b = if self.b(3) { self.k(0, w) } else { b };
                self.compara_f(a, b);
                return Ok(());
            }
            _ if self.b(14) => match self.c(20, 15) {
                0 => a,
                1 => self.fabs(a),
                2 => self.fneg(a),
                3 => self.g.un(U::FSqrt, a, w),
                4 if w == 64 => self.g.un(U::FConv, a, 32),
                5 if w == 32 => self.g.un(U::FConv, a, 64),
                8 | 14 | 15 => self.redondea(a, Redondeo::Par),
                9 => self.redondea(a, Redondeo::Arriba),
                10 => self.redondea(a, Redondeo::Abajo),
                11 => self.redondea(a, Redondeo::Cero),
                12 => self.redondea(a, Redondeo::Lejos),
                7 => return self.no("media precisión"),
                _ => return self.no("sin asignar"),
            },
            _ => return self.no("sin asignar"),
        };
        self.pon_v(rd, r, None);
        Ok(())
    }
    pub(crate) fn conversiones(&mut self, wx: u8) -> R<()> {
        let (rd, rn, t, m, o) = (self.rd(), self.rn(), self.c(23, 22), self.c(20, 19), self.c(18, 16));
        if o >= 6 {
            // FMOV entre bancos.
            match (wx, t, m) {
                (32, 0, 0) | (64, 1, 0) => {
                    if o == 6 {
                        let v = self.v(rn, false, wx);
                        self.pon_x(rd, v);
                    } else {
                        let v = self.x(rn, wx);
                        self.pon_v(rd, v, None);
                    }
                }
                (64, 2, 1) if o == 6 => { let v = self.v(rn, true, 64); self.pon_x(rd, v) }
                (64, 2, 1) => { let v = self.x(rn, 64); self.pon(Reg::v(rd as u8, true), v) }
                (_, 3, _) => return self.no("media precisión"),
                _ => return self.no("FJCVTZS o sin asignar"),
            }
            return Ok(());
        }
        let w = self.ancho_f()?;
        let modo = match (o, m) {
            (2 | 3, 0) => {
                let a = self.x(rn, wx);
                let r = self.de_entero(a, w, o == 2);
                self.pon_v(rd, r, None);
                return Ok(());
            }
            (0 | 1, 0) => Redondeo::Par,
            (0 | 1, 1) => Redondeo::Arriba,
            (0 | 1, 2) => Redondeo::Abajo,
            (0 | 1, _) => Redondeo::Cero,
            (4 | 5, 0) => Redondeo::Lejos,
            _ => return self.no("sin asignar"),
        };
        let a = self.v(rn, false, w);
        let r = self.a_entero(a, wx, o & 1 == 0, modo);
        self.pon_x(rd, r);
        Ok(())
    }

    // ---- SIMD ----
    pub(crate) fn simd_o_real(&mut self) -> R<()> {
        let esc = self.b(28);
        // Con el bit 28, el 30 distingue SIMD escalar de coma flotante.
        if esc && !self.b(30) {
            return self.escalares();
        }
        if self.b(31) {
            return self.logica_triple();
        }
        if self.b(24) {
            if !self.b(10) {
                return self.por_elemento(esc);
            }
            self.exige(!self.b(23), "sin asignar")?;
            return if self.c(22, 19) != 0 { self.por_inmediato(esc) } else if esc { self.no("sin asignar") } else { self.inmediato_v() };
        }
        if self.b(21) {
            return match self.c(11, 10) {
                1 | 3 => self.tres_iguales(esc),
                0 => self.tres_distintos(esc),
                _ => match self.c(20, 17) {
                    0 => self.dos_registros(esc),
                    8 if esc => self.pareja_escalar(),
                    8 => self.a_traves(),
                    12 => self.no("media precisión"),
                    _ => self.no("criptografía"),
                },
            };
        }
        if self.b(15) {
            // SDOT y UDOT.
            if !esc && self.c(15, 10) == 0b100101 && self.c(23, 22) == 2 {
                return self.producto_punto(None);
            }
            return self.no("extensiones SIMD o criptografía");
        }
        if self.b(10) {
            return if self.c(23, 22) == 0 { self.copias(esc) } else { self.no("media precisión") };
        }
        if esc {
            return self.no("criptografía");
        }
        match (self.b(29), self.b(11)) {
            (true, _) if self.c(23, 22) == 0 => self.extrae(),
            (false, false) if self.c(23, 22) == 0 => self.tabla(),
            (false, true) => self.permuta(),
            _ => self.no("sin asignar"),
        }
    }
    /// EOR3, BCAX, RAX1 y XAR (SHA3): solo combinan bits.
    pub(crate) fn logica_triple(&mut self) -> R<()> {
        let (o, bajo) = (self.c(30, 21), self.c(15, 10));
        let mut r = vec![];
        for h in [false, true] {
            let (a, b, c) = (self.v(self.rn(), h, 64), self.v(self.rm(), h, 64), self.v(self.c(14, 10), h, 64));
            r.push(match o {
                0x270 | 0x271 if !self.b(15) => {
                    let c = if o == 0x271 { let c = self.g.no(c); self.op(B::And, b, c) } else { self.op(B::Xor, b, c) };
                    self.op(B::Xor, a, c)
                }
                0x273 if bajo == 0x23 => {
                    let n = self.k(63, 64);
                    let b = self.desplaza(3, b, n);
                    self.op(B::Xor, a, b)
                }
                0x274 => {
                    let (x, n) = (self.op(B::Xor, a, b), self.k(bajo as u64, 64));
                    self.desplaza(3, x, n)
                }
                _ => return self.no("criptografía"),
            });
        }
        self.pon_elems(self.rd(), &r);
        Ok(())
    }
    pub(crate) fn q(&self) -> bool { self.b(30) }
    /// Ancho de elemento y número, según el campo de tamaño.
    pub(crate) fn forma(&self, esc: bool) -> R<(u8, usize)> {
        let e = 8u8 << self.c(23, 22);
        if esc {
            return Ok((e, 1));
        }
        self.exige(e < 64 || self.q(), "sin asignar")?;
        Ok((e, self.cuantos(e, self.q())))
    }
    pub(crate) fn forma_f(&self, esc: bool) -> R<(u8, usize)> {
        let e = if self.b(22) { 64 } else { 32 };
        if esc {
            return Ok((e, 1));
        }
        self.exige(e < 64 || self.q(), "sin asignar")?;
        Ok((e, self.cuantos(e, self.q())))
    }
    pub(crate) fn mascara(&mut self, c: Id, e: u8) -> Id { self.g.un(U::Sext, c, e) }
    pub(crate) fn satura_suma(&mut self, a: Id, b: Id, sin: bool) -> Id {
        let e = self.g.w(a);
        let r = self.op(B::Add, a, b);
        if sin {
            let (o, m) = (self.op(B::Ult, r, a), self.k(masc(e), e));
            return self.g.si(o, m, r);
        }
        let (x, y) = (self.op(B::Xor, a, r), self.op(B::Xor, b, r));
        let o = self.op(B::And, x, y);
        self.satura_signo(a, o, r)
    }
    pub(crate) fn satura_resta(&mut self, a: Id, b: Id, sin: bool) -> Id {
        let e = self.g.w(a);
        let r = self.op(B::Sub, a, b);
        if sin {
            let (o, m) = (self.op(B::Ult, a, b), self.k(0, e));
            return self.g.si(o, m, r);
        }
        let (x, y) = (self.op(B::Xor, a, b), self.op(B::Xor, a, r));
        let o = self.op(B::And, x, y);
        self.satura_signo(a, o, r)
    }
    /// Si el bit alto de `o` indica desbordamiento, el extremo del signo de `a`.
    pub(crate) fn satura_signo(&mut self, a: Id, o: Id, r: Id) -> Id {
        let e = self.g.w(a);
        let s = self.opk(B::Sar, a, e as u64 - 1);
        let lim = self.opk(B::Xor, s, masc(e - 1));
        let o = self.neg1(o);
        self.g.si(o, lim, r)
    }
    /// Reduce a la mitad saturando. `de` y `a`: con signo el origen y el destino.
    pub(crate) fn estrecha(&mut self, v: Id, de: bool, a: bool) -> Id {
        let w = self.g.w(v);
        let e = w / 2;
        let (max, min) = if a { (masc(e - 1), (!masc(e - 1)) & masc(w)) } else { (masc(e), 0) };
        let (kmax, kmin) = (self.k(max, w), self.k(min, w));
        let menor = if de { B::Slt } else { B::Ult };
        let c = self.op(menor, kmax, v);
        let mut r = self.g.si(c, kmax, v);
        if de {
            let c = self.op(B::Slt, v, kmin);
            r = self.g.si(c, kmin, r);
        }
        self.g.un(U::Trunc, r, e)
    }
    /// Desplaza a la derecha una cantidad constante (1..=e), con redondeo opcional.
    pub(crate) fn derecha(&mut self, a: Id, n: u64, sin: bool, redondea: bool) -> Id {
        let op = if sin { B::Shr } else { B::Sar };
        let r = self.opk(op, a, n);
        if !redondea {
            return r;
        }
        let u = self.opk(op, a, n - 1);
        let u = self.opk(B::And, u, 1);
        self.op(B::Add, r, u)
    }
    /// Desplazamiento con cantidad con signo en el byte bajo de `b`.
    pub(crate) fn desplaza_reg(&mut self, a: Id, b: Id, sin: bool, redondea: bool, satura: bool) -> Id {
        let e = self.g.w(a);
        let n = self.g.un(U::Trunc, b, 8);
        let neg = self.neg1(n);
        let m = self.g.un(U::Neg, n, 8);
        // A 16 bits para que 128 y las cantidades mayores que el ancho no se confundan.
        let anc = e.max(16);
        let (iz, de) = (self.g.un(U::Zext, n, anc), self.g.un(U::Zext, m, anc));
        let op = if sin { B::Shr } else { B::Sar };
        let ax = self.g.un(if sin { U::Zext } else { U::Sext }, a, anc);
        let mut l = self.op(B::Shl, ax, iz);
        if satura {
            // Cabe si al deshacer el desplazamiento se recupera el valor.
            let t = self.g.un(U::Trunc, l, e);
            let t = self.g.un(if sin { U::Zext } else { U::Sext }, t, anc);
            let t = self.op(op, t, iz);
            let ok = self.op(B::Eq, t, ax);
            let lim = if sin {
                self.k(masc(e), anc)
            } else {
                let s = self.opk(B::Sar, ax, anc as u64 - 1);
                self.opk(B::Xor, s, masc(e - 1))
            };
            l = self.g.si(ok, l, lim);
        }
        let mut r = self.op(op, ax, de);
        if redondea {
            let d1 = self.opk(B::Sub, de, 1);
            let u = self.op(op, ax, d1);
            let u = self.opk(B::And, u, 1);
            r = self.op(B::Add, r, u);
        }
        let r = self.g.si(neg, r, l);
        self.g.un(U::Trunc, r, e)
    }
    pub(crate) fn diferencia(&mut self, a: Id, b: Id, sin: bool) -> Id {
        let c = self.op(if sin { B::Ult } else { B::Slt }, a, b);
        let (x, y) = (self.op(B::Sub, b, a), self.op(B::Sub, a, b));
        self.g.si(c, x, y)
    }
    pub(crate) fn extremo(&mut self, a: Id, b: Id, sin: bool, max: bool) -> Id {
        let c = self.op(if sin { B::Ult } else { B::Slt }, a, b);
        if max { self.g.si(c, b, a) } else { self.g.si(c, a, b) }
    }
    /// Mitad alta de 2ab con saturación (16 y 32 bits).
    pub(crate) fn mul_alta_doble(&mut self, a: Id, b: Id, redondea: bool) -> Id {
        let e = self.g.w(a);
        let (x, y) = (self.g.un(U::Sext, a, 64), self.g.un(U::Sext, b, 64));
        let p = self.op(B::Mul, x, y);
        let r = self.derecha(p, e as u64 - 1, false, redondea);
        // Solo desborda el mínimo por sí mismo.
        let (o, max) = (self.opk(B::Eq, r, 1 << (e - 1)), self.k(masc(e - 1), 64));
        let r = self.g.si(o, max, r);
        self.g.un(U::Trunc, r, e)
    }
    /// 2ab en el doble de ancho, con saturación.
    pub(crate) fn mul_doble(&mut self, a: Id, b: Id) -> Id {
        let e = self.g.w(a) * 2;
        let (x, y) = (self.g.un(U::Sext, a, e), self.g.un(U::Sext, b, e));
        let p = self.op(B::Mul, x, y);
        self.satura_suma(p, p, false)
    }
    pub(crate) fn tres_iguales(&mut self, esc: bool) -> R<()> {
        let (rd, rn, rm, u, o) = (self.rd(), self.rn(), self.rm(), self.b(29), self.c(15, 11));
        if o >= 0x18 {
            return self.tres_iguales_f(esc);
        }
        if o == 3 {
            self.exige(!esc, "sin asignar")?;
            let n = if self.q() { 2 } else { 1 };
            let r: Vec<_> = (0..n).map(|i| {
                let (d, a, b) = (self.v(rd, i == 1, 64), self.v(rn, i == 1, 64), self.v(rm, i == 1, 64));
                let mezcla = |s: &mut Self, m: Id, si: Id, no: Id| {
                    // (si & m) | (no & ~m)
                    let nm = s.g.no(m);
                    let (x, y) = (s.op(B::And, si, m), s.op(B::And, no, nm));
                    s.op(B::Or, x, y)
                };
                match (u, self.c(23, 22)) {
                    (false, 0) => self.op(B::And, a, b),
                    (false, 1) => { let b = self.g.no(b); self.op(B::And, a, b) }
                    (false, 2) => self.op(B::Or, a, b),
                    (false, _) => { let b = self.g.no(b); self.op(B::Or, a, b) }
                    (true, 0) => self.op(B::Xor, a, b),
                    (true, 1) => mezcla(self, d, a, b),
                    (true, 2) => mezcla(self, b, a, d),
                    (true, _) => mezcla(self, b, d, a),
                }
            }).collect();
            self.pon_elems(rd, &r);
            return Ok(());
        }
        let (e, m) = self.forma(esc)?;
        if esc {
            let todos = matches!(o, 1 | 5 | 9 | 0xb);
            let s64 = matches!(o, 6 | 7 | 8 | 0xa | 0x10 | 0x11);
            let doble = o == 0x16;
            self.exige(todos || s64 && e == 64 || doble, "forma escalar no admitida")?;
        }
        let (a, b) = (self.elems(rn, e, m), self.elems(rm, e, m));
        if matches!(o, 0x14 | 0x15 | 0x17) {
            self.exige(if o == 0x17 { !u } else { e < 64 }, "sin asignar")?;
            let t = [a, b].concat();
            let r: Vec<_> = t.chunks(2).map(|p| if o == 0x17 { self.op(B::Add, p[0], p[1]) } else { self.extremo(p[0], p[1], u, o == 0x14) }).collect();
            self.pon_elems(rd, &r);
            return Ok(());
        }
        let corto = matches!(o, 0 | 2 | 4 | 0xc..=0xf | 0x12 | 0x13);
        self.exige(!corto || e < 64, "sin asignar")?;
        self.exige(o != 0x13 || !u || e == 8, "sin asignar")?;
        self.exige(o != 0x16 || e == 16 || e == 32, "sin asignar")?;
        let d = self.elems(rd, e, m);
        let mut r = vec![];
        for ((a, b), d) in a.into_iter().zip(b).zip(d) {
            r.push(match o {
                0 | 2 | 4 => {
                    let x = if u { U::Zext } else { U::Sext };
                    let (a, b) = (self.g.un(x, a, 64), self.g.un(x, b, 64));
                    let s = self.op(if o == 4 { B::Sub } else { B::Add }, a, b);
                    let s = if o == 2 { self.opk(B::Add, s, 1) } else { s };
                    let s = self.opk(B::Shr, s, 1);
                    self.g.un(U::Trunc, s, e)
                }
                1 => self.satura_suma(a, b, u),
                5 => self.satura_resta(a, b, u),
                6 => { let c = self.op(if u { B::Ult } else { B::Slt }, b, a); self.mascara(c, e) }
                7 => { let c = self.op(if u { B::Ult } else { B::Slt }, a, b); let c = self.g.no(c); self.mascara(c, e) }
                8..=0xb => self.desplaza_reg(a, b, u, o & 2 != 0, o & 1 != 0),
                0xc | 0xd => self.extremo(a, b, u, o == 0xc),
                0xe => self.diferencia(a, b, u),
                0xf => { let x = self.diferencia(a, b, u); self.op(B::Add, d, x) }
                0x10 => self.op(if u { B::Sub } else { B::Add }, a, b),
                0x11 if u => { let c = self.op(B::Eq, a, b); self.mascara(c, e) }
                0x11 => { let x = self.op(B::And, a, b); let c = self.cero(x); let c = self.g.no(c); self.mascara(c, e) }
                0x12 => { let x = self.op(B::Mul, a, b); self.op(if u { B::Sub } else { B::Add }, d, x) }
                0x13 if u => { let x = self.polinomio(a, b); self.g.un(U::Trunc, x, 8) }
                0x13 => self.op(B::Mul, a, b),
                0x16 => self.mul_alta_doble(a, b, u),
                _ => return self.no("sin asignar"),
            });
        }
        self.pon_elems(rd, &r);
        Ok(())
    }
    /// Producto de polinomios de 8 bits, en 16.
    pub(crate) fn polinomio(&mut self, a: Id, b: Id) -> Id {
        let a = self.g.un(U::Zext, a, 16);
        let mut r = self.k(0, 16);
        for i in 0..8 {
            let x = self.opk(B::Shr, b, i);
            let x = self.g.un(U::Trunc, x, 1);
            let x = self.g.un(U::Sext, x, 16);
            let y = self.opk(B::Shl, a, i);
            let y = self.op(B::And, y, x);
            r = self.op(B::Xor, r, y);
        }
        r
    }
    pub(crate) fn tres_iguales_f(&mut self, esc: bool) -> R<()> {
        let (e, m) = self.forma_f(esc)?;
        let (rd, rn, rm) = (self.rd(), self.rn(), self.rm());
        let (u, alt, o) = (self.b(29), self.b(23), self.c(15, 11));
        if esc {
            self.exige(matches!((u, alt, o), (_, false, 0x1c) | (false, false, 0x1b) | (true, _, 0x1c | 0x1d) | (true, true, 0x1a)), "forma escalar no admitida")?;
        }
        let (a, b, d) = (self.elems(rn, e, m), self.elems(rm, e, m), self.elems(rd, e, m));
        if u && matches!((alt, o), (_, 0x18 | 0x1e) | (false, 0x1a)) {
            let t = [a, b].concat();
            let r: Vec<_> = t.chunks(2).map(|p| if o == 0x1a { self.op(B::FAdd, p[0], p[1]) } else { self.fextremo(p[0], p[1], !alt, o == 0x18) }).collect();
            self.pon_elems(rd, &r);
            return Ok(());
        }
        let mut r = vec![];
        for ((a, b), d) in a.into_iter().zip(b).zip(d) {
            r.push(match (u, alt, o) {
                (false, _, 0x18 | 0x1e) => self.fextremo(a, b, !alt, o == 0x18),
                (false, _, 0x19) => { let a = if alt { self.fneg(a) } else { a }; self.fma(a, b, d) }
                (false, false, 0x1a) => self.op(B::FAdd, a, b),
                (false, true, 0x1a) => self.op(B::FSub, a, b),
                (true, true, 0x1a) => { let x = self.op(B::FSub, a, b); self.fabs(x) }
                (true, false, 0x1b) => self.op(B::FMul, a, b),
                (true, false, 0x1f) => self.op(B::FDiv, a, b),
                (false, false, 0x1c) => { let c = self.op(B::FEq, a, b); self.mascara(c, e) }
                (true, _, 0x1c | 0x1d) => {
                    let (a, b) = if o == 0x1d { (self.fabs(a), self.fabs(b)) } else { (a, b) };
                    self.fmayor(a, b, !alt, e)
                }
                (false, false, 0x1b) => self.mulx(a, b),
                (false, _, 0x1f) => return self.no("estimaciones recíprocas"),
                _ => return self.no("sin asignar"),
            });
        }
        self.pon_elems(rd, &r);
        Ok(())
    }
    /// Máscara de a > b, o a >= b.
    pub(crate) fn fmayor(&mut self, a: Id, b: Id, igual: bool, e: u8) -> Id {
        let mut c = self.op(B::FLt, b, a);
        if igual {
            let q = self.op(B::FEq, a, b);
            c = self.op(B::Or, c, q);
        }
        self.mascara(c, e)
    }
    /// Elementos de la mitad baja o alta, según Q.
    pub(crate) fn mitad(&mut self, n: u32, e: u8) -> Vec<Id> {
        let m = 64 / e as u32;
        let o = if self.q() { m } else { 0 };
        (0..m).map(|i| self.elem(n, e, o + i)).collect()
    }
    /// Escribe una mitad: con Q conserva la baja.
    pub(crate) fn pon_mitad(&mut self, n: u32, v: &[Id]) {
        let x = self.junta(v);
        if self.q() { let r = self.rv(n, true); self.pon(r, x) } else { self.pon_v(n, x, None) }
    }
    pub(crate) fn tres_distintos(&mut self, esc: bool) -> R<()> {
        let (rd, rn, rm, u, o) = (self.rd(), self.rn(), self.rm(), self.b(29), self.c(15, 12));
        let e = 8u8 << self.c(23, 22);
        self.exige(e < 64, if o == 14 { "criptografía" } else { "sin asignar" })?;
        let g = 2 * e;
        if esc {
            self.exige(matches!(o, 9 | 11 | 13) && !u && e > 8, "sin asignar")?;
            let (a, b, d) = (self.elem(rn, e, 0), self.elem(rm, e, 0), self.elem(rd, g, 0));
            let r = self.larga(o, u, a, b, d)?;
            self.pon_v(rd, r, None);
            return Ok(());
        }
        let m = 128 / g as usize;
        if matches!(o, 4 | 6) {
            let (a, b) = (self.elems(rn, g, m), self.elems(rm, g, m));
            let r: Vec<_> = a.into_iter().zip(b).map(|(a, b)| {
                let mut x = self.op(if o == 4 { B::Add } else { B::Sub }, a, b);
                if u {
                    x = self.opk(B::Add, x, 1 << (e - 1));
                }
                let x = self.opk(B::Shr, x, e as u64);
                self.g.un(U::Trunc, x, e)
            }).collect();
            self.pon_mitad(rd, &r);
            return Ok(());
        }
        let x = if u { U::Zext } else { U::Sext };
        let b = self.mitad(rm, e);
        let ancha = matches!(o, 1 | 3);
        let a = if ancha { self.elems(rn, g, m) } else { self.mitad(rn, e) };
        let d = self.elems(rd, g, m);
        let mut r = vec![];
        for ((a, b), d) in a.into_iter().zip(b).zip(d) {
            r.push(if o < 4 {
                let (a, b) = (self.g.un(x, a, g), self.g.un(x, b, g));
                self.op(if o < 2 { B::Add } else { B::Sub }, a, b)
            } else {
                self.larga(o, u, a, b, d)?
            });
        }
        self.pon_elems(rd, &r);
        Ok(())
    }
    /// Operaciones que ensanchan: ABAL, ABDL, MLAL, MLSL, MULL y sus variantes dobles y polinómicas.
    pub(crate) fn larga(&mut self, o: u32, u: bool, a: Id, b: Id, d: Id) -> R<Id> {
        let e = self.g.w(a);
        let x = if u { U::Zext } else { U::Sext };
        Ok(match o {
            5 | 7 => {
                let y = self.diferencia(a, b, u);
                let y = self.g.un(U::Zext, y, 2 * e);
                if o == 5 { self.op(B::Add, d, y) } else { y }
            }
            8 | 10 | 12 => {
                let (a, b) = (self.g.un(x, a, 2 * e), self.g.un(x, b, 2 * e));
                let p = self.op(B::Mul, a, b);
                match o { 8 => self.op(B::Add, d, p), 10 => self.op(B::Sub, d, p), _ => p }
            }
            9 | 11 | 13 if !u && e > 8 => {
                let p = self.mul_doble(a, b);
                match o { 9 => self.satura_suma(d, p, false), 11 => self.satura_resta(d, p, false), _ => p }
            }
            14 if !u && e == 8 => self.polinomio(a, b),
            _ => return self.no("sin asignar"),
        })
    }
    /// SUQADD (d con signo, a sin él) y USQADD (al revés).
    pub(crate) fn acumula_mixta(&mut self, d: Id, a: Id, sin: bool) -> Id {
        let e = self.g.w(a);
        if !sin {
            // Con el bit de signo invertido, d queda en orden sin signo.
            let d = self.opk(B::Xor, d, 1 << (e - 1));
            let r = self.satura_suma(d, a, true);
            return self.opk(B::Xor, r, 1 << (e - 1));
        }
        let (n, c) = (self.g.un(U::Neg, a, e), self.neg1(a));
        let (x, y) = (self.satura_resta(d, n, true), self.satura_suma(d, a, true));
        self.g.si(c, x, y)
    }
    /// Producto en el que 0 por infinito da 2 con su signo.
    pub(crate) fn mulx(&mut self, a: Id, b: Id) -> Id {
        let e = self.g.w(a);
        let p = self.op(B::FMul, a, b);
        let (n, u) = (self.nan(p), self.op(B::FDesord, a, b));
        let u = self.g.no(u);
        let c = self.op(B::And, n, u);
        let s = self.op(B::Xor, a, b);
        let s = self.opk(B::And, s, 1 << (e - 1));
        let dos = self.real(2.0, e);
        let s = self.op(B::Or, s, dos);
        self.g.si(c, s, p)
    }
    pub(crate) fn dos_registros(&mut self, esc: bool) -> R<()> {
        let (rd, rn, u, o, s) = (self.rd(), self.rn(), self.b(29), self.c(16, 12), self.c(23, 22));
        let q = self.q();
        let real = o >= 0x18 || (0xc..=0xf).contains(&o) || matches!(o, 0x16 | 0x17);
        if real {
            return self.dos_registros_f(esc);
        }
        let e = 8u8 << s;
        if esc {
            self.exige(match o { 3 | 7 | 0x14 => true, 0x12 => u, 8..=0xb => e == 64, _ => false } && !(o == 0xa && u), "forma escalar no admitida")?;
        }
        match o {
            0 | 1 => {
                // REV64, REV32 y REV16: invierte los elementos de cada contenedor.
                let g = match (o, u) { (0, false) => 64, (0, true) => 32, (_, false) => 16, _ => return self.no("sin asignar") };
                self.exige(e < g, "sin asignar")?;
                let v = self.elems(rn, e, self.cuantos(e, q));
                let r: Vec<_> = v.chunks((g / e) as usize).flat_map(|c| c.iter().rev().copied()).collect();
                self.pon_elems(rd, &r);
            }
            3 => {
                let (e, m) = self.forma(esc)?;
                let (v, d) = (self.elems(rn, e, m), self.elems(rd, e, m));
                let r: Vec<_> = v.into_iter().zip(d).map(|(a, d)| self.acumula_mixta(d, a, u)).collect();
                self.pon_elems(rd, &r);
            }
            2 | 6 => {
                self.exige(e < 64, "sin asignar")?;
                let m = self.cuantos(e, q);
                let v = self.elems(rn, e, m);
                let d = self.elems(rd, 2 * e, m / 2);
                let x = if u { U::Zext } else { U::Sext };
                let r: Vec<_> = v.chunks(2).zip(d).map(|(p, d)| {
                    let (a, b) = (self.g.un(x, p[0], 2 * e), self.g.un(x, p[1], 2 * e));
                    let s = self.op(B::Add, a, b);
                    if o == 6 { self.op(B::Add, d, s) } else { s }
                }).collect();
                self.pon_elems(rd, &r);
            }
            0x12..=0x14 => {
                self.exige(e < 64, "sin asignar")?;
                if o == 0x13 {
                    self.exige(u && !esc, "sin asignar")?;
                    let v = self.mitad(rn, e);
                    let r: Vec<_> = v.into_iter().map(|x| { let x = self.g.un(U::Zext, x, 2 * e); self.opk(B::Shl, x, e as u64) }).collect();
                    self.pon_elems(rd, &r);
                    return Ok(());
                }
                let m = if esc { 1 } else { 64 / e as usize };
                let v = self.elems(rn, 2 * e, m);
                let r: Vec<_> = v.into_iter().map(|x| match (o, u) {
                    (0x12, false) => self.g.un(U::Trunc, x, e),
                    (0x12, true) => self.estrecha(x, true, false),
                    _ => self.estrecha(x, !u, !u),
                }).collect();
                if esc { self.pon_v(rd, r[0], None) } else { self.pon_mitad(rd, &r) }
            }
            _ => {
                let (eb, m) = if o == 5 { (8, self.cuantos(8, q)) } else { self.forma(esc)? };
                self.exige(match o { 4 => e < 64, 5 => s == 0 || u && s == 1, 7..=9 | 0xb => true, 0xa => !u, _ => false }, "sin asignar")?;
                let v = self.elems(rn, eb, m);
                let z = self.k(0, eb);
                let r: Vec<_> = v.into_iter().map(|a| match (o, u) {
                    (4, false) => self.cls(a),
                    (4, true) => self.g.un(U::Clz, a, eb),
                    (5, false) => self.g.un(U::Popcnt, a, 8),
                    (5, true) if s == 0 => self.g.no(a),
                    (5, true) => self.invierte_bits(a),
                    (7, false) => {
                        let n = self.satura_resta(z, a, false);
                        let c = self.neg1(a);
                        self.g.si(c, n, a)
                    }
                    (7, true) => self.satura_resta(z, a, false),
                    (0xb, _) => {
                        let n = self.g.un(U::Neg, a, eb);
                        let c = self.neg1(a);
                        if u { n } else { self.g.si(c, n, a) }
                    }
                    _ => {
                        let c = match (o, u) {
                            (8, false) => self.op(B::Slt, z, a),
                            (8, true) => { let c = self.neg1(a); self.g.no(c) }
                            (9, false) => self.cero(a),
                            (9, true) => { let c = self.op(B::Slt, z, a); self.g.no(c) }
                            _ => self.neg1(a),
                        };
                        self.mascara(c, eb)
                    }
                }).collect();
                self.pon_elems(rd, &r);
            }
        }
        Ok(())
    }
    pub(crate) fn dos_registros_f(&mut self, esc: bool) -> R<()> {
        let (rd, rn, u, o, alt) = (self.rd(), self.rn(), self.b(29), self.c(16, 12), self.b(23));
        if matches!(o, 0x16 | 0x17) {
            // FCVTN y FCVTL entre 32 y 64 bits.
            self.exige(!esc && !u && !alt, "FCVTXN o sin asignar")?;
            self.exige(self.b(22), "media precisión")?;
            if o == 0x16 {
                let v = self.elems(rn, 64, 2);
                let r: Vec<_> = v.into_iter().map(|x| self.g.un(U::FConv, x, 32)).collect();
                self.pon_mitad(rd, &r);
            } else {
                let v = self.mitad(rn, 32);
                let r: Vec<_> = v.into_iter().map(|x| self.g.un(U::FConv, x, 64)).collect();
                self.pon_elems(rd, &r);
            }
            return Ok(());
        }
        let (e, m) = self.forma_f(esc)?;
        if esc {
            self.exige(matches!((alt, o), (true, 0xc..=0xe | 0x1a | 0x1b) | (false, 0x1a..=0x1d)), "forma escalar no admitida")?;
        }
        let v = self.elems(rn, e, m);
        let z = self.k(0, e);
        let mut r = vec![];
        for a in v {
            use Redondeo::*;
            r.push(match (alt, o, u) {
                (true, 0xc, _) => self.fmayor(a, z, u, e),
                (true, 0xd, false) => { let c = self.op(B::FEq, a, z); self.mascara(c, e) }
                (true, 0xd, true) => self.fmayor(z, a, true, e),
                (true, 0xe, false) => self.fmayor(z, a, false, e),
                (true, 0xf, false) => self.fabs(a),
                (true, 0xf, true) => self.fneg(a),
                (false, 0x18, false) | (false, 0x19, true) | (true, 0x19, true) => self.redondea(a, Par),
                (false, 0x18, true) => self.redondea(a, Lejos),
                (false, 0x19, false) => self.redondea(a, Abajo),
                (true, 0x18, false) => self.redondea(a, Arriba),
                (true, 0x19, false) => self.redondea(a, Cero),
                (false, 0x1a, _) => self.a_entero(a, e, !u, Par),
                (false, 0x1b, _) => self.a_entero(a, e, !u, Abajo),
                (false, 0x1c, _) => self.a_entero(a, e, !u, Lejos),
                (true, 0x1a, _) => self.a_entero(a, e, !u, Arriba),
                (true, 0x1b, _) => self.a_entero(a, e, !u, Cero),
                (false, 0x1d, _) => self.de_entero(a, e, !u),
                (true, 0x1f, true) => self.g.un(U::FSqrt, a, e),
                (true, 0x1c | 0x1d, _) | (true, 0x1f, false) => return self.no("estimaciones recíprocas"),
                _ => return self.no("sin asignar"),
            });
        }
        self.pon_elems(rd, &r);
        Ok(())
    }
    pub(crate) fn pareja_escalar(&mut self) -> R<()> {
        let (rd, rn, o) = (self.rd(), self.rn(), self.c(16, 12));
        if !self.b(29) {
            self.exige(o == 0x1b && self.c(23, 22) == 3, "media precisión")?;
            let v = self.elems(rn, 64, 2);
            let r = self.op(B::Add, v[0], v[1]);
            self.pon_v(rd, r, None);
            return Ok(());
        }
        let e = if self.b(22) { 64 } else { 32 };
        let v = self.elems(rn, e, 2);
        let alt = self.b(23);
        let r = match o {
            0xc | 0xf => self.fextremo(v[0], v[1], !alt, o == 0xc),
            0xd if !alt => self.op(B::FAdd, v[0], v[1]),
            _ => return self.no("sin asignar"),
        };
        self.pon_v(rd, r, None);
        Ok(())
    }
    pub(crate) fn a_traves(&mut self) -> R<()> {
        let (rd, rn, u, o, s) = (self.rd(), self.rn(), self.b(29), self.c(16, 12), self.c(23, 22));
        if matches!(o, 0xc | 0xf) {
            self.exige(u && self.q() && s & 1 == 0, "media precisión")?;
            let v = self.elems(rn, 32, 4);
            let (x, y) = (self.fextremo(v[0], v[1], s == 0, o == 0xc), self.fextremo(v[2], v[3], s == 0, o == 0xc));
            let r = self.fextremo(x, y, s == 0, o == 0xc);
            self.pon_v(rd, r, None);
            return Ok(());
        }
        self.exige(s < 2 || s == 2 && self.q(), "sin asignar")?;
        let e = 8u8 << s;
        let mut v = self.elems(rn, e, self.cuantos(e, self.q()));
        if o == 3 {
            let x = if u { U::Zext } else { U::Sext };
            v = v.into_iter().map(|a| self.g.un(x, a, 2 * e)).collect();
        }
        let mut r = v[0];
        for &x in &v[1..] {
            r = match (o, u) {
                (3, _) | (0x1b, false) => self.op(B::Add, r, x),
                (0xa, _) | (0x1a, _) => self.extremo(r, x, u, o == 0xa),
                _ => return self.no("sin asignar"),
            };
        }
        self.pon_v(rd, r, None);
        Ok(())
    }
    pub(crate) fn copias(&mut self, esc: bool) -> R<()> {
        let (rd, rn, i5, i4, q) = (self.rd(), self.rn(), self.c(20, 16), self.c(14, 11), self.q());
        self.exige(i5 & 15 != 0, "sin asignar")?;
        let t = i5.trailing_zeros();
        let (e, idx) = (8u8 << t, i5 >> (t + 1));
        if esc {
            self.exige(!self.b(29) && i4 == 0, "sin asignar")?;
            let v = self.elem(rn, e, idx);
            self.pon_v(rd, v, None);
            return Ok(());
        }
        if self.b(29) {
            self.exige(q, "sin asignar")?;
            let v = self.elem(rn, e, i4 >> t);
            self.pon_elem(rd, e, idx, v);
            return Ok(());
        }
        match i4 {
            0 | 1 => {
                self.exige(e < 64 || q, "sin asignar")?;
                let v = if i4 == 0 { self.elem(rn, e, idx) } else { self.x(rn, e) };
                self.pon_elems(rd, &vec![v; self.cuantos(e, q)]);
            }
            3 => {
                self.exige(q, "sin asignar")?;
                let v = self.x(rn, e);
                self.pon_elem(rd, e, idx, v);
            }
            5 | 7 => {
                self.exige(if i4 == 5 { t < 2 || t == 2 && q } else { (t == 3) == q }, "sin asignar")?;
                let v = self.elem(rn, e, idx);
                let v = self.g.un(if i4 == 5 { U::Sext } else { U::Zext }, v, if q { 64 } else { 32 });
                self.pon_x(rd, v);
            }
            _ => return self.no("sin asignar"),
        }
        Ok(())
    }
    pub(crate) fn extrae(&mut self) -> R<()> {
        let (q, i) = (self.q(), self.c(14, 11) as usize);
        self.exige(q || i < 8, "sin asignar")?;
        let m = self.cuantos(8, q);
        let t = [self.elems(self.rn(), 8, m), self.elems(self.rm(), 8, m)].concat();
        self.pon_elems(self.rd(), &t[i..i + m]);
        Ok(())
    }
    pub(crate) fn tabla(&mut self) -> R<()> {
        let (rd, rn, n) = (self.rd(), self.rn(), self.c(14, 13) + 1);
        let m = self.cuantos(8, self.q());
        let (idx, ant) = (self.elems(self.rm(), 8, m), self.elems(rd, 8, m));
        let x = self.b(12);
        let mut r = vec![];
        for (i, ant) in idx.into_iter().zip(ant) {
            let i64_ = self.g.un(U::Zext, i, 64);
            let b = self.opk(B::And, i64_, 7);
            let b = self.opk(B::Shl, b, 3);
            let mut v = if x { ant } else { self.k(0, 8) };
            for k in (0..2 * n).rev() {
                let t = self.v((rn + k / 2) % 32, k & 1 == 1, 64);
                let t = self.op(B::Shr, t, b);
                let t = self.g.un(U::Trunc, t, 8);
                let c = self.opk(B::Ult, i, 8 * (k as u64 + 1));
                v = self.g.si(c, t, v);
            }
            r.push(v);
        }
        self.pon_elems(rd, &r);
        Ok(())
    }
    pub(crate) fn permuta(&mut self) -> R<()> {
        let (e, m) = self.forma(false)?;
        let (a, b) = (self.elems(self.rn(), e, m), self.elems(self.rm(), e, m));
        let o = self.c(14, 12);
        let s = (o >> 2) as usize;
        let r: Vec<_> = match o & 3 {
            1 => [a, b].concat().into_iter().skip(s).step_by(2).collect(),
            2 => (0..m / 2).flat_map(|i| [a[2 * i + s], b[2 * i + s]]).collect(),
            3 => (0..m / 2).flat_map(|i| [a[s * m / 2 + i], b[s * m / 2 + i]]).collect(),
            _ => return self.no("sin asignar"),
        };
        self.pon_elems(self.rd(), &r);
        Ok(())
    }
    pub(crate) fn inmediato_v(&mut self) -> R<()> {
        let (q, op, cm, rd) = (self.q(), self.b(29), self.c(15, 12), self.rd());
        self.exige(!self.b(11), "media precisión")?;
        let i = (self.c(18, 16) << 5 | self.c(9, 5)) as u64;
        let rep = |v: u64, e: u32| (0..64 / e).fold(0, |a, k| a | v << (k * e));
        let v = match cm {
            0..=7 => rep(i << (8 * (cm >> 1)), 32),
            8..=11 => rep(i << (8 * (cm >> 1 & 1)), 16),
            12 => rep(i << 8 | 0xff, 32),
            13 => rep(i << 16 | 0xffff, 32),
            14 if op => (0..8).filter(|k| i >> k & 1 == 1).fold(0, |a, k| a | 0xff << (8 * k)),
            14 => rep(i, 8),
            _ if op => { self.exige(q, "sin asignar")?; inmediato_real(i as u32, 64) }
            _ => rep(inmediato_real(i as u32, 32), 32),
        };
        let conserva = cm < 12 && cm & 1 == 1;
        let r: Vec<_> = (0..if q { 2 } else { 1 }).map(|h| {
            if conserva {
                let a = self.v(rd, h == 1, 64);
                if op { self.opk(B::And, a, !v) } else { self.opk(B::Or, a, v) }
            } else {
                self.k(if op && cm < 14 { !v } else { v }, 64)
            }
        }).collect();
        self.pon_elems(rd, &r);
        Ok(())
    }
    pub(crate) fn por_inmediato(&mut self, esc: bool) -> R<()> {
        let (rd, rn, u, o, q) = (self.rd(), self.rn(), self.b(29), self.c(15, 11), self.q());
        let (hb, h) = (self.c(22, 16), self.c(22, 19));
        let t = 31 - h.leading_zeros();
        let e = 8u8 << t;
        let (der, izq) = ((2 * e as u32 - hb) as u64, (hb - e as u32) as u64);
        if (0x10..=0x14).contains(&o) {
            self.exige(e < 64 && (!esc || o < 0x14 && (u || o > 0x11)), "sin asignar")?;
            if o == 0x14 {
                let v = self.mitad(rn, e);
                let r: Vec<_> = v.into_iter().map(|x| { let x = self.g.un(if u { U::Zext } else { U::Sext }, x, 2 * e); self.opk(B::Shl, x, izq) }).collect();
                self.pon_elems(rd, &r);
                return Ok(());
            }
            let v = self.elems(rn, 2 * e, if esc { 1 } else { 64 / e as usize });
            let r: Vec<_> = v.into_iter().map(|x| {
                let normal = o < 0x12 && !u;
                let sin = o >= 0x12 && u;
                // SHRN no satura; el redondeo no desborda porque el desplazamiento es al menos 1.
                let x = self.derecha(x, der, sin || normal, o & 1 == 1);
                if normal { self.g.un(U::Trunc, x, e) } else { self.estrecha(x, !sin, o >= 0x12 && !u) }
            }).collect();
            if esc { self.pon_v(rd, r[0], None) } else { self.pon_mitad(rd, &r) }
            return Ok(());
        }
        let satura = matches!(o, 0xc | 0xe);
        self.exige(if esc { e == 64 || satura || o >= 0x1c && e == 32 } else { e < 64 || q }, "sin asignar")?;
        let m = if esc { 1 } else { self.cuantos(e, q) };
        let (v, d) = (self.elems(rn, e, m), self.elems(rd, e, m));
        let mut r = vec![];
        for (a, d) in v.into_iter().zip(d) {
            r.push(match o {
                0 | 2 | 4 | 6 => {
                    let x = self.derecha(a, der, u, o >= 4);
                    if o & 2 != 0 { self.op(B::Add, d, x) } else { x }
                }
                8 if u => {
                    let x = self.opk(B::Shr, a, der);
                    let m = if der >= e as u64 { 0 } else { masc(e) >> der };
                    let d = self.opk(B::And, d, !m & masc(e));
                    self.op(B::Or, d, x)
                }
                0xa => {
                    let x = self.opk(B::Shl, a, izq);
                    if u { let d = self.opk(B::And, d, masc(izq as u8)); self.op(B::Or, d, x) } else { x }
                }
                0xc if !u => return self.no("sin asignar"),
                0xc | 0xe => {
                    // Satura si al deshacer el desplazamiento no se recupera el valor.
                    let x = self.opk(B::Shl, a, izq);
                    let con = o == 0xe && !u;
                    let y = self.opk(if con { B::Sar } else { B::Shr }, x, izq);
                    let ok = self.op(B::Eq, y, a);
                    let lim = if con {
                        let s = self.opk(B::Sar, a, e as u64 - 1);
                        self.opk(B::Xor, s, masc(e - 1))
                    } else {
                        self.k(masc(e), e)
                    };
                    let r = self.g.si(ok, x, lim);
                    if o == 0xc {
                        let (n, z) = (self.neg1(a), self.k(0, e));
                        self.g.si(n, z, r)
                    } else {
                        r
                    }
                }
                0x1c | 0x1f if e < 32 => return self.no("media precisión"),
                0x1c => { let x = self.de_entero(a, e, !u); self.escala(x, -(der as i32)) }
                0x1f => { let x = self.escala(a, der as i32); self.a_entero(x, e, !u, Redondeo::Cero) }
                _ => return self.no("sin asignar"),
            });
        }
        self.pon_elems(rd, &r);
        Ok(())
    }
    pub(crate) fn por_elemento(&mut self, esc: bool) -> R<()> {
        let (rd, rn, u, o, s, q) = (self.rd(), self.rn(), self.b(29), self.c(15, 12), self.c(23, 22), self.q());
        let (h, l, mm) = (self.c(11, 11), self.c(21, 21), self.c(20, 20));
        if matches!(o, 1 | 5 | 9) {
            self.exige(s >= 2, "media precisión")?;
            self.exige(!u || o == 9, "sin asignar")?;
            let e = if s == 3 { 64 } else { 32 };
            self.exige(s == 2 || l == 0 && (q || esc), "sin asignar")?;
            let m = if esc { 1 } else { self.cuantos(e, q) };
            let b = self.elem(self.rm(), e, if s == 3 { h } else { h << 1 | l });
            let (a, d) = (self.elems(rn, e, m), self.elems(rd, e, m));
            let r: Vec<_> = a.into_iter().zip(d).map(|(a, d)| match o {
                9 if u => self.mulx(a, b),
                9 => self.op(B::FMul, a, b),
                1 => self.fma(a, b, d),
                _ => { let a = self.fneg(a); self.fma(a, b, d) }
            }).collect();
            self.pon_elems(rd, &r);
            return Ok(());
        }
        if o == 14 {
            self.exige(!esc && s == 2, "sin asignar")?;
            return self.producto_punto(Some(h << 1 | l));
        }
        self.exige(s == 1 || s == 2, "sin asignar")?;
        let e = 8u8 << s;
        let b = if s == 1 { self.elem(self.c(19, 16), 16, h << 2 | l << 1 | mm) } else { self.elem(self.rm(), 32, h << 1 | l) };
        let larga = matches!(o, 2 | 3 | 6 | 7 | 10 | 11);
        if esc {
            self.exige(!u && matches!(o, 3 | 7 | 11 | 12 | 13), "forma escalar no admitida")?;
        }
        if larga {
            let g = 2 * e;
            // Código equivalente en «tres distintos».
            let op = match o { 2 => 8, 3 => 9, 6 => 10, 7 => 11, 10 => 12, _ => 13 };
            let (a, d) = if esc { (self.elems(rn, e, 1), self.elems(rd, g, 1)) } else { (self.mitad(rn, e), self.elems(rd, g, 128 / g as usize)) };
            let mut r = vec![];
            for (a, d) in a.into_iter().zip(d) {
                r.push(self.larga(op, u, a, b, d)?);
            }
            self.pon_elems(rd, &r);
            return Ok(());
        }
        let m = if esc { 1 } else { self.cuantos(e, q) };
        let (a, d) = (self.elems(rn, e, m), self.elems(rd, e, m));
        let mut r = vec![];
        for (a, d) in a.into_iter().zip(d) {
            r.push(match (o, u) {
                (8, false) => self.op(B::Mul, a, b),
                (0 | 4, true) => { let p = self.op(B::Mul, a, b); self.op(if o == 0 { B::Add } else { B::Sub }, d, p) }
                (12 | 13, false) => self.mul_alta_doble(a, b, o == 13),
                (13 | 15, true) => return self.no("SQRDMLAH"),
                _ => return self.no("sin asignar"),
            });
        }
        self.pon_elems(rd, &r);
        Ok(())
    }
    /// SDOT y UDOT; con índice, el grupo de 4 bytes es siempre el mismo.
    pub(crate) fn producto_punto(&mut self, idx: Option<u32>) -> R<()> {
        let (rd, rn, rm, x) = (self.rd(), self.rn(), self.rm(), if self.b(29) { U::Zext } else { U::Sext });
        let m = self.cuantos(32, self.q());
        let d = self.elems(rd, 32, m);
        let r: Vec<_> = d.into_iter().enumerate().map(|(i, mut s)| {
            for k in 0..4 {
                let a = self.elem(rn, 8, 4 * i as u32 + k);
                let b = self.elem(rm, 8, 4 * idx.unwrap_or(i as u32) + k);
                let (a, b) = (self.g.un(x, a, 32), self.g.un(x, b, 32));
                let p = self.op(B::Mul, a, b);
                s = self.op(B::Add, s, p);
            }
            s
        }).collect();
        self.pon_elems(rd, &r);
        Ok(())
    }
}

/// Traduce la instrucción `palabra` situada en `dir`.
pub fn traducir(g: &mut Grafo, dir: u64, palabra: u32) -> R<Vec<Paso>> {
    let mut t = T::nueva(g, dir, palabra);
    let mut fin = Fin::Sigue(Destino(dir.wrapping_add(4), 0));
    match palabra >> 25 & 15 {
        8 | 9 => t.inmediatos()?,
        10 | 11 => {
            if let Some(f) = t.saltos()? {
                fin = f;
            }
        }
        4 | 6 | 12 | 14 => t.memoria()?,
        5 | 13 => t.entre_registros()?,
        7 | 15 => t.simd_o_real()?,
        0 if palabra >> 16 == 0 => fin = Fin::Trampa,
        0 if palabra >> 31 == 1 => return t.no("SME"),
        2 => return t.no("SVE"),
        _ => return t.no("sin asignar"),
    }
    t.termina(fin)
}
