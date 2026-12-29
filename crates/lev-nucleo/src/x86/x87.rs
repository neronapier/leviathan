//! x87. La pila se representa contada desde la cima, con un bit de «vacío» por registro, así que el
//! desbordamiento de la pila también es exacto. Con todas las excepciones enmascaradas.
//!
//! La aritmética solo se conoce con la palabra de control habitual (64 bits de precisión, al más cercano);
//! con otra, el resultado es indefinido. Las conversiones a entero respetan los cuatro redondeos. Los bits
//! de excepción de la palabra de estado y C1 quedan indefinidos. Cuánto reduce FPREM de una vez cuando los
//! exponentes distan 64 o más depende del procesador (de 32 a 63 bits): aquí, 32 + D mod 32, lo medido en un AMD
//! Zen 5. Se rechazan las trascendentes, FPREM1
//! y FBLD/FBSTP, que dependen del procesador o no caben en la IR, y guardar o cargar el entorno.
use super::*;

type V = (Id, Id);

impl T<'_> {
    fn nan80(&mut self) -> V {
        (self.g.k(crate::f80::NAN.m, 64), self.g.k(crate::f80::NAN.se as u64, 16))
    }
    fn si80(&mut self, c: Id, a: V, b: V) -> V {
        (self.g.si(c, a.0, b.0), self.g.si(c, a.1, b.1))
    }
    fn vacio(&mut self, n: u8) -> Id {
        self.actual(Reg::vacio(n))
    }
    fn st(&mut self, n: u8) -> V {
        let v = (self.actual(Reg::st(n, false)), self.actual(Reg::st(n, true)));
        let (c, nan) = (self.vacio(n), self.nan80());
        self.si80(c, nan, v)
    }
    fn pon_st(&mut self, n: u8, v: V) {
        self.pon(Reg::st(n, false), v.0);
        self.pon(Reg::st(n, true), v.1);
        let z = self.g.k(0, 1);
        self.pon(Reg::vacio(n), z);
    }
    /// Mueve la cima: con `d` = 1 sube un lugar (como al sacar); con 7, baja (como al meter).
    fn gira(&mut self, d: u8) {
        let ant: Vec<_> = (0..8).map(|n| [Reg::st(n, false), Reg::st(n, true), Reg::vacio(n)].map(|r| self.actual(r))).collect();
        for n in 0..8 {
            let v = ant[(n + d) as usize % 8];
            for (r, x) in [Reg::st(n, false), Reg::st(n, true), Reg::vacio(n)].into_iter().zip(v) {
                self.pon(r, x);
            }
        }
        let (t, k) = (self.actual(Reg::TOPE), self.g.k(d as u64, 3));
        let t = self.g.bin(B::Add, t, k);
        self.pon(Reg::TOPE, t);
    }
    fn mete(&mut self, v: V) {
        // Si el lugar está ocupado, el valor se pierde y queda un NaN.
        let (libre, nan) = (self.vacio(7), self.nan80());
        let v = self.si80(libre, v, nan);
        self.gira(7);
        self.pon_st(0, v);
    }
    fn saca(&mut self) {
        let u = self.g.k(1, 1);
        self.pon(Reg::vacio(0), u);
        self.gira(1);
    }
    fn cw(&mut self, mascara: u64) -> Id {
        let c = self.g.reg(Reg::CW);
        let k = self.g.k(mascara, 16);
        self.g.bin(B::And, c, k)
    }
    /// `v` si la palabra de control cumple; si no, indefinido.
    fn si_cw(&mut self, mascara: u64, valor: u64, v: Id) -> Id {
        let c = self.cw(mascara);
        let k = self.g.k(valor, 16);
        let c = self.g.bin(B::Eq, c, k);
        let ind = self.g.indef(self.g.w(v));
        self.g.si(c, v, ind)
    }
    fn op80(&mut self, op: X, a: V, b: V) -> V {
        let v = [a.0, a.1, b.0, b.1];
        let (m, e) = (self.g.real80(op, 0, v, 64), self.g.real80(op, 1, v, 16));
        (self.si_cw(0xf00, 0x300, m), self.si_cw(0xf00, 0x300, e))
    }
    fn uno(&mut self, op: X, parte: u8, a: V, w: u8) -> Id {
        let (z, e) = (self.g.k(0, 64), self.g.k(0, 16));
        self.g.real80(op, parte, [a.0, a.1, z, e], w)
    }
    /// ¿Se queda FPREM a medias? Y el múltiplo de `b`, por una potencia de dos, del que entonces da el resto.
    fn prem_parcial(&mut self, a: V, b: V) -> (Id, V) {
        // Exponente con el significando normalizado, y si es un número que no sea cero.
        let mut mide = |x: V| {
            let (m, z) = (self.g.k(0x7fff, 16), self.g.k(0, 16));
            let e = self.g.bin(B::And, x.1, m);
            let (dm, de) = (self.g.k(1 << 63, 64), self.g.k(0x3fff + 64, 16));
            let v = [x.0, x.1, dm, de];
            let (n, ne) = (self.g.real80(X::Mul, 0, v, 64), self.g.real80(X::Mul, 1, v, 16));
            let ne = self.g.bin(B::And, ne, m);
            let k = self.g.k(64, 16);
            let ne = self.g.bin(B::Sub, ne, k);
            let (chico, topado) = (self.g.bin(B::Eq, e, z), self.g.bin(B::Eq, e, m));
            let (n, e) = (self.g.si(chico, n, x.0), self.g.si(chico, ne, e));
            let k = self.g.k(63, 64);
            let alto = self.g.bin(B::Shr, n, k);
            let (alto, uno) = (self.g.un(U::Trunc, alto, 1), self.g.k(1, 1));
            let finito = self.g.bin(B::Xor, topado, uno);
            (self.g.un(U::Sext, e, 64), self.g.bin(B::And, alto, finito))
        };
        let ((ea, va), (eb, vb)) = (mide(a), mide(b));
        let d = self.g.bin(B::Sub, ea, eb);
        let k = self.g.k(63, 64);
        let lejos = self.g.bin(B::Slt, k, d);
        let c = self.g.bin(B::And, va, vb);
        let c = self.g.bin(B::And, c, lejos);
        let (k, treinta) = (self.g.k(!31, 64), self.g.k(32, 64));
        let s = self.g.bin(B::And, d, k);
        let s = self.g.bin(B::Sub, s, treinta);
        let z = self.g.k(0, 16);
        let s = (self.uno(X::DeEntero, 0, (s, z), 64), self.uno(X::DeEntero, 1, (s, z), 16));
        let v = [b.0, b.1, s.0, s.1];
        (c, (self.g.real80(X::Escala, 0, v, 64), self.g.real80(X::Escala, 1, v, 16)))
    }
    /// Los cuatro modos de redondeo de la palabra de control.
    fn segun_rc(&mut self, op: fn(u8) -> X, parte: u8, a: V, w: u8) -> Id {
        let c = self.cw(0xc00);
        let mut r = self.uno(op(3), parte, a, w);
        for k in [2, 1, 0] {
            let x = self.uno(op(k), parte, a, w);
            let kc = self.g.k((k as u64) << 10, 16);
            let c = self.g.bin(B::Eq, c, kc);
            r = self.g.si(c, x, r);
        }
        r
    }
    fn convierte(&mut self, op: X, v: Id) -> V {
        let v = self.g.un(if op == X::DeEntero { U::Sext } else { U::Zext }, v, 64);
        let z = self.g.k(0, 16);
        (self.uno(op, 0, (v, z), 64), self.uno(op, 1, (v, z), 16))
    }
    /// Operando de memoria, real o entero.
    fn mem80(&mut self) -> R<V> {
        use iced_x86::MemorySize as S;
        let d = self.dir()?;
        Ok(match self.i.memory_size() {
            S::Float32 => { let v = self.mem(d, 32); self.convierte(X::DeF32, v) }
            S::Float64 => { let v = self.mem(d, 64); self.convierte(X::DeF64, v) }
            S::Int16 => { let v = self.mem(d, 16); self.convierte(X::DeEntero, v) }
            S::Int32 => { let v = self.mem(d, 32); self.convierte(X::DeEntero, v) }
            S::Int64 => { let v = self.mem(d, 64); self.convierte(X::DeEntero, v) }
            S::Float80 => {
                let m = self.mem(d, 64);
                let d = self.mas(d, 8);
                (m, self.mem(d, 16))
            }
            _ => return self.no(),
        })
    }
    fn numero(&self, n: u32) -> R<u8> {
        let r = self.i.op_register(n);
        if self.i.op_kind(n) == OpKind::Register && r.is_st() { Ok(r.number() as u8) } else { self.no() }
    }
    fn origen(&mut self, n: u32) -> R<V> {
        if self.es_mem(n) { self.mem80() } else { let k = self.numero(n)?; Ok(self.st(k)) }
    }
    fn compara80(&mut self, a: V, b: V) -> (Id, Id, Id) {
        let v = [a.0, a.1, b.0, b.1];
        let [e, l, u] = [X::Igual, X::Menor, X::Desord].map(|op| self.g.real80(op, 0, v, 1));
        (self.g.bin(B::Or, e, u), u, self.g.bin(B::Or, l, u))
    }
    fn estado(&mut self) -> Id {
        let mut r = self.g.indef(8);
        r = self.g.un(U::Zext, r, 16);
        for (n, b) in [(0, 8), (1, 9), (2, 10), (3, 14)] {
            let c = self.g.reg(Reg::cc(n));
            r = self.pega(r, c, b);
        }
        let t = self.g.reg(Reg::TOPE);
        r = self.pega(r, t, 11);
        let i = self.g.indef(1);
        self.pega(r, i, 15)
    }
    fn pega(&mut self, r: Id, v: Id, bit: u64) -> Id {
        let v = self.g.un(U::Zext, v, 16);
        let k = self.g.k(bit, 16);
        let v = self.g.bin(B::Shl, v, k);
        self.g.bin(B::Or, r, v)
    }
    pub(super) fn x87(&mut self) -> R<()> {
        self.ampliada = true;
        let (i, m) = (self.i, self.m);
        // Códigos de condición que cada instrucción fija; los demás quedan indefinidos.
        let mut cc: [Option<Id>; 4] = [None; 4];
        match m {
            M::Fadd | M::Faddp | M::Fiadd | M::Fsub | M::Fsubp | M::Fisub | M::Fsubr | M::Fsubrp | M::Fisubr | M::Fmul | M::Fmulp | M::Fimul | M::Fdiv | M::Fdivp | M::Fidiv | M::Fdivr | M::Fdivrp | M::Fidivr => {
                let d = if self.es_mem(0) { 0 } else { self.numero(0)? };
                let (a, b) = (self.st(d), self.origen(if self.es_mem(0) { 0 } else { 1 })?);
                let (a, b) = if matches!(m, M::Fsubr | M::Fsubrp | M::Fisubr | M::Fdivr | M::Fdivrp | M::Fidivr) { (b, a) } else { (a, b) };
                let op = match m {
                    M::Fadd | M::Faddp | M::Fiadd => X::Suma,
                    M::Fmul | M::Fmulp | M::Fimul => X::Mul,
                    M::Fdiv | M::Fdivp | M::Fidiv | M::Fdivr | M::Fdivrp | M::Fidivr => X::Div,
                    _ => X::Resta,
                };
                let r = self.op80(op, a, b);
                self.pon_st(d, r);
                if matches!(m, M::Faddp | M::Fsubp | M::Fsubrp | M::Fmulp | M::Fdivp | M::Fdivrp) {
                    self.saca();
                }
            }
            M::Fsqrt | M::Fscale => {
                let (a, b) = (self.st(0), if m == M::Fscale { self.st(1) } else { self.nan80() });
                let r = self.op80(if m == M::Fscale { X::Escala } else { X::Raiz }, a, b);
                self.pon_st(0, r);
            }
            M::Fprem => {
                let (a, mut b) = (self.st(0), self.st(1));
                cc[2] = Some(self.g.k(0, 1));
                // Quien repite mientras C2 sea 1 llega al resto, que es exacto y no depende de los pasos.
                if !self.repite {
                    let (c2, m) = self.prem_parcial(a, b);
                    (b, cc[2]) = (self.si80(c2, m, b), Some(c2));
                }
                let v = [a.0, a.1, b.0, b.1];
                let r = (self.g.real80(X::Resto, 0, v, 64), self.g.real80(X::Resto, 1, v, 16));
                self.pon_st(0, r);
            }
            M::Frndint => {
                let a = self.st(0);
                let r = (self.segun_rc(X::Redondeo, 0, a, 64), self.segun_rc(X::Redondeo, 1, a, 16));
                self.pon_st(0, r);
            }
            M::Fchs | M::Fabs => {
                let a = self.st(0);
                let k = self.g.k(if m == M::Fchs { 0x8000 } else { 0x7fff }, 16);
                let e = self.g.bin(if m == M::Fchs { B::Xor } else { B::And }, a.1, k);
                self.pon_st(0, (a.0, e));
            }
            M::Fld | M::Fild => {
                let v = self.origen(0)?;
                self.mete(v);
            }
            M::Fld1 | M::Fldz | M::Fldpi | M::Fldl2t | M::Fldl2e | M::Fldlg2 | M::Fldln2 => {
                let (k, e) = match m {
                    M::Fldz => (0, 0),
                    M::Fld1 => (1 << 63, 0x3fff),
                    M::Fldpi => (0xc90f_daa2_2168_c235, 0x4000),
                    M::Fldl2t => (0xd49a_784b_cd1b_8afe, 0x4000),
                    M::Fldl2e => (0xb8aa_3b29_5c17_f0bc, 0x3fff),
                    M::Fldlg2 => (0x9a20_9a84_fbcf_f799, 0x3ffd),
                    _ => (0xb172_17f7_d1cf_79ac, 0x3ffe),
                };
                let mut v = self.g.k(k, 64);
                if !matches!(m, M::Fldz | M::Fld1) {
                    v = self.si_cw(0xc00, 0, v);
                }
                let e = self.g.k(e, 16);
                self.mete((v, e));
            }
            M::Fst | M::Fstp | M::Fist | M::Fistp | M::Fisttp => {
                use iced_x86::MemorySize as S;
                let a = self.st(0);
                if self.es_mem(0) {
                    let d = self.dir()?;
                    let v = match i.memory_size() {
                        S::Float32 => { let v = self.uno(X::AF32, 0, a, 32); self.si_cw(0xc00, 0, v) }
                        S::Float64 => { let v = self.uno(X::AF64, 0, a, 64); self.si_cw(0xc00, 0, v) }
                        S::Float80 => {
                            let d = self.mas(d, 8);
                            self.guarda(d, a.1);
                            a.0
                        }
                        S::Int16 | S::Int32 | S::Int64 => {
                            let w = i.memory_size().size() as u8 * 8;
                            if m == M::Fisttp { self.uno(X::AEntero(3), 0, a, w) } else { self.segun_rc(X::AEntero, 0, a, w) }
                        }
                        _ => return self.no(),
                    };
                    self.guarda(d, v);
                } else {
                    let n = self.numero(0)?;
                    self.pon_st(n, a);
                }
                if !matches!(m, M::Fst | M::Fist) {
                    self.saca();
                }
            }
            M::Fxch => {
                let n = self.numero(1)?;
                let (a, b) = (self.st(0), self.st(n));
                self.pon_st(n, a);
                self.pon_st(0, b);
            }
            M::Fcom | M::Fcomp | M::Fcompp | M::Fucom | M::Fucomp | M::Fucompp | M::Ficom | M::Ficomp | M::Ftst => {
                let a = self.st(0);
                let b = match m {
                    M::Ftst => (self.g.k(0, 64), self.g.k(0, 16)),
                    M::Fcompp | M::Fucompp => self.st(1),
                    _ if self.es_mem(0) => self.mem80()?,
                    _ => self.origen(1)?,
                };
                let (c3, c2, c0) = self.compara80(a, b);
                cc = [Some(c0), None, Some(c2), Some(c3)];
                if matches!(m, M::Fcomp | M::Fcompp | M::Fucomp | M::Fucompp | M::Ficomp) {
                    self.saca();
                }
                if matches!(m, M::Fcompp | M::Fucompp) {
                    self.saca();
                }
            }
            M::Fcomi | M::Fcomip | M::Fucomi | M::Fucomip => {
                let (a, b) = (self.st(0), self.origen(1)?);
                let (z, p, c) = self.compara80(a, b);
                for (r, v) in [(Reg::ZF, z), (Reg::PF, p), (Reg::CF, c)] {
                    self.pon(r, v);
                }
                // Hay procesadores que los ponen a 0 y emuladores que los conservan; el manual no lo fija.
                self.indefinir(&[Reg::OF, Reg::SF]);
                if matches!(m, M::Fcomip | M::Fucomip) {
                    self.saca();
                }
            }
            M::Fcmovb | M::Fcmove | M::Fcmovbe | M::Fcmovu | M::Fcmovnb | M::Fcmovne | M::Fcmovnbe | M::Fcmovnu => {
                let (cf, zf, pf) = (self.g.reg(Reg::CF), self.g.reg(Reg::ZF), self.g.reg(Reg::PF));
                let c = match m {
                    M::Fcmovb | M::Fcmovnb => cf,
                    M::Fcmove | M::Fcmovne => zf,
                    M::Fcmovu | M::Fcmovnu => pf,
                    _ => self.g.bin(B::Or, cf, zf),
                };
                let c = if matches!(m, M::Fcmovnb | M::Fcmovne | M::Fcmovnbe | M::Fcmovnu) { self.g.no(c) } else { c };
                let n = self.numero(1)?;
                let (a, b) = (self.st(0), self.st(n));
                let v = self.si80(c, b, a);
                // Con un registro vacío el resultado es NaN aunque la condición no se cumpla.
                let (x, y) = (self.vacio(0), self.vacio(n));
                let (x, nan) = (self.g.bin(B::Or, x, y), self.nan80());
                let v = self.si80(x, nan, v);
                self.pon_st(0, v);
            }
            M::Fxam => {
                let (a, e) = (self.g.reg(Reg::st(0, false)), self.g.reg(Reg::st(0, true)));
                let v = self.vacio(0);
                let k = self.g.k(0x7fff, 16);
                let x = self.g.bin(B::And, e, k);
                let (e0, e1) = (self.cero(x), self.g.bin(B::Eq, x, k));
                let (m0, j) = (self.cero(a), self.neg1(a));
                let km = self.g.k(1 << 63, 64);
                let inf = self.g.bin(B::Eq, a, km);
                let (k0, k1) = (self.g.k(0, 1), self.g.k(1, 1));
                // (C3, C2, C0) según el exponente: cero o subnormal, infinito o NaN, normal; sin bit entero, no admitido.
                let arr = |s: &mut Self, cero: Id, sub: Id, inf_: Id, nan: Id, normal: Id, vac: Id| {
                    let p = s.g.si(m0, cero, sub);
                    let q = s.g.si(inf, inf_, nan);
                    let r = s.g.si(e1, q, normal);
                    let r = s.g.si(j, r, k0);
                    let r = s.g.si(e0, p, r);
                    s.g.si(v, vac, r)
                };
                let c3 = arr(self, k1, k1, k0, k0, k0, k1);
                let c2 = arr(self, k0, k1, k1, k0, k1, k0);
                let c0 = arr(self, k0, k0, k1, k1, k0, k1);
                let (s, ind) = (self.neg1(e), self.g.indef(1));
                let c1 = self.g.si(v, ind, s);
                cc = [Some(c0), Some(c1), Some(c2), Some(c3)];
            }
            M::Fincstp => self.gira(1),
            M::Fdecstp => self.gira(7),
            M::Ffree | M::Ffreep => {
                let (n, u) = (self.numero(0)?, self.g.k(1, 1));
                self.pon(Reg::vacio(n), u);
                if m == M::Ffreep {
                    self.saca();
                }
            }
            M::Fnop | M::Wait => return Ok(()),
            M::Fnclex | M::Fclex => {}
            M::Fnstsw | M::Fstsw => {
                let v = self.estado();
                return self.pon_op(0, v);
            }
            M::Fnstcw | M::Fstcw => {
                let v = self.g.reg(Reg::CW);
                self.pon_op(0, v)?;
            }
            M::Fldcw => {
                // Bits reservados: el 6 siempre vale 1; los demás, 0.
                let d = self.dir()?;
                let v = self.mem(d, 16);
                let k = self.g.k(0x1f3f, 16);
                let v = self.g.bin(B::And, v, k);
                let k = self.g.k(0x40, 16);
                let v = self.g.bin(B::Or, v, k);
                self.pon(Reg::CW, v);
            }
            M::Fninit | M::Finit => {
                let (c, t, u, z) = (self.g.k(0x37f, 16), self.g.k(0, 3), self.g.k(1, 1), self.g.k(0, 1));
                self.pon(Reg::CW, c);
                self.pon(Reg::TOPE, t);
                for n in 0..8 {
                    self.pon(Reg::vacio(n), u);
                }
                cc = [Some(z); 4];
            }
            _ => return self.no(),
        }
        for (n, v) in cc.into_iter().enumerate() {
            let v = v.unwrap_or_else(|| self.g.indef(1));
            self.pon(Reg::cc(n as u8), v);
        }
        Ok(())
    }
}
