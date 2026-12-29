//! SSSE3, SSE4.1, AVX, AVX2 y FMA3. Las VEX reutilizan la semántica SSE carril a carril.
//!
//! Se rechaza lo que carga o guarda de forma condicional (VMASKMOV, VGATHER: la IR no expresa un acceso
//! que quizá no ocurra), las aproximaciones que dependen del procesador (RCP, RSQRT) y la criptografía.
use super::*;

/// Modos de redondeo de ROUNDPS y similares.
fn redondeo(imm: u8) -> U {
    if imm & 4 != 0 { U::FPar } else { [U::FPar, U::FSuelo, U::FTecho, U::FTrunca][imm as usize & 3] }
}

impl T<'_> {
    fn kk(&mut self, op: B, a: Id, k: u64) -> Id {
        let k = self.g.k(k, self.g.w(a));
        self.g.bin(op, a, k)
    }
    /// Todos los carriles de un origen.
    pub(super) fn lee_todo(&mut self, n: u32) -> R<Vec<(Id, Id)>> {
        let Some(c) = self.vex.as_ref().map(|v| v.carriles) else { return Ok(vec![self.lee_x(n)?]) };
        let v = (0..c).map(|k| { self.vex.as_mut().unwrap().carril = k; self.lee_x(n) }).collect();
        self.vex.as_mut().unwrap().carril = 0;
        v
    }
    /// Elementos de `w` bits que, ensanchados `f` veces, llenan el carril actual.
    pub(super) fn lee_corto(&mut self, w: u8, f: u8) -> R<Vec<Id>> {
        let (n, k, bits) = (self.f(1), self.carril(), 128 / f);
        let desde = (k * bits) as u64;
        let x = if self.es_mem(n) {
            let c = self.vex.as_ref().map_or(1, |v| v.carriles);
            if self.i.memory_size().size() != (c * bits / 8) as usize {
                return self.no();
            }
            let d = self.dir()?;
            let d = self.mas(d, desde / 8);
            self.mem(d, bits)
        } else {
            let (lo, hi) = self.xmm(self.i.op_register(n), 0)?;
            let x = self.kk(B::Shr, if desde >= 64 { hi } else { lo }, desde % 64);
            self.g.un(U::Trunc, x, bits)
        };
        Ok((0..bits / w).map(|i| { let y = self.kk(B::Shr, x, (i * w) as u64); self.g.un(U::Trunc, y, w) }).collect())
    }
    fn pon_partes(&mut self, v: &[Id]) -> R<()> {
        let (lo, hi) = self.junta(v);
        self.pon_xmm(lo, Some(hi))
    }
    fn unaria(&mut self, w: u8, f: impl Fn(&mut Self, Id) -> Id) -> R<()> {
        let b = self.lee_x(1)?;
        let v: Vec<_> = self.partes(b, w).into_iter().map(|x| f(self, x)).collect();
        self.pon_partes(&v)
    }
    /// Reduce a la mitad un entero con signo, saturando.
    fn satura(&mut self, v: Id, con_signo: bool) -> Id {
        let w = self.g.w(v);
        let e = w / 2;
        let (max, min) = if con_signo { (masc(e - 1), !masc(e - 1) & masc(w)) } else { (masc(e), 0) };
        let (max, min) = (self.g.k(max, w), self.g.k(min, w));
        let (a, b) = (self.g.bin(B::Slt, max, v), self.g.bin(B::Slt, v, min));
        let r = self.g.si(a, max, v);
        let r = self.g.si(b, min, r);
        self.g.un(U::Trunc, r, e)
    }
    /// Elemento de `w` bits cuyo índice (64 bits, ya reducido) se conoce al ejecutar.
    fn elige(&mut self, v: &[Id], idx: Id, w: u8) -> Id {
        let pos = self.kk(B::Shl, idx, w.trailing_zeros() as u64);
        let h = self.kk(B::Shr, pos, 6);
        let mut x = v[0];
        for (k, y) in v.iter().enumerate().skip(1) {
            let c = self.kk(B::Eq, h, k as u64);
            x = self.g.si(c, *y, x);
        }
        let d = self.kk(B::And, pos, 63);
        let x = self.g.bin(B::Shr, x, d);
        self.g.un(U::Trunc, x, w)
    }
    /// Pares contiguos de los dos orígenes.
    fn horizontal(&mut self, w: u8, f: impl Fn(&mut Self, Id, Id) -> Id) -> R<()> {
        let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
        let v = [self.partes(a, w), self.partes(b, w)].concat();
        let v: Vec<_> = v.chunks(2).map(|p| f(self, p[0], p[1])).collect();
        self.pon_partes(&v)
    }
    /// Suma o resta en el doble de ancho, saturada.
    fn exacta(&mut self, op: B, a: Id, b: Id, x: U, con_signo: bool) -> Id {
        let w = self.g.w(a) * 2;
        let (a, b) = (self.g.un(x, a, w), self.g.un(x, b, w));
        let r = self.g.bin(op, a, b);
        self.satura(r, con_signo)
    }
    /// ZF y CF de PTEST, solo con los bits de `mascara`.
    fn prueba(&mut self, mascara: u64) -> R<()> {
        let (a, b) = (self.lee_todo(0)?, self.lee_todo(1)?);
        let (mut z, mut c) = (self.g.k(0, 64), self.g.k(0, 64));
        for (a, b) in a.into_iter().zip(b).flat_map(|(a, b)| [(a.0, b.0), (a.1, b.1)]) {
            let (x, n) = (self.g.bin(B::And, a, b), self.g.no(a));
            let y = self.g.bin(B::And, n, b);
            (z, c) = (self.g.bin(B::Or, z, x), self.g.bin(B::Or, c, y));
        }
        let (z, c, f) = (self.kk(B::And, z, mascara), self.kk(B::And, c, mascara), self.g.k(0, 1));
        let (z, c) = (self.kk(B::Eq, z, 0), self.kk(B::Eq, c, 0));
        for (r, v) in [(Reg::ZF, z), (Reg::CF, c), (Reg::PF, f), (Reg::SF, f), (Reg::OF, f)] {
            self.pon(r, v);
        }
        Ok(())
    }
    pub(super) fn sse_mas(&mut self) -> R<()> {
        let (i, m) = (self.i, self.m);
        let imm = |s: &Self| if s.i.op_count() > 0 { s.i.immediate8() } else { 0 };
        match m {
            M::Pshufb => {
                let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                let z = self.g.k(0, 8);
                let v: Vec<_> = self.partes(b, 8).into_iter().map(|s| {
                    let n = self.neg1(s);
                    let x = self.g.un(U::Zext, s, 64);
                    let x = self.kk(B::And, x, 15);
                    let x = self.elige(&[a.0, a.1], x, 8);
                    self.g.si(n, z, x)
                }).collect();
                self.pon_partes(&v)
            }
            M::Palignr => {
                let (a, b, n) = (self.lee_x(0)?, self.lee_x(1)?, imm(self) as usize);
                let t = [self.partes(b, 8), self.partes(a, 8)].concat();
                let z = self.g.k(0, 8);
                let v: Vec<_> = (n..n + 16).map(|k| t.get(k).copied().unwrap_or(z)).collect();
                self.pon_partes(&v)
            }
            M::Packsswb | M::Packssdw | M::Packuswb | M::Packusdw => {
                let w = if matches!(m, M::Packsswb | M::Packuswb) { 16 } else { 32 };
                let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                let v = [self.partes(a, w), self.partes(b, w)].concat();
                let v: Vec<_> = v.into_iter().map(|x| self.satura(x, matches!(m, M::Packsswb | M::Packssdw))).collect();
                self.pon_partes(&v)
            }
            M::Pabsb | M::Pabsw | M::Pabsd => self.unaria(entero(m), |s, a| {
                let (n, c) = (s.g.un(U::Neg, a, s.g.w(a)), s.neg1(a));
                s.g.si(c, n, a)
            }),
            M::Psignb | M::Psignw | M::Psignd => self.vector(entero(m), |s, a, b| {
                let (n, c, z) = (s.g.un(U::Neg, a, s.g.w(a)), s.neg1(b), s.cero(b));
                let r = s.g.si(c, n, a);
                let k = s.g.k(0, s.g.w(a));
                s.g.si(z, k, r)
            }),
            M::Pavgb | M::Pavgw => self.vector(entero(m), |s, a, b| {
                let w = s.g.w(a);
                let (a, b) = (s.g.un(U::Zext, a, 32), s.g.un(U::Zext, b, 32));
                let r = s.g.bin(B::Add, a, b);
                let r = s.kk(B::Add, r, 1);
                let r = s.kk(B::Shr, r, 1);
                s.g.un(U::Trunc, r, w)
            }),
            M::Paddsb | M::Paddsw => self.vector(entero(m), |s, a, b| s.exacta(B::Add, a, b, U::Sext, true)),
            M::Psubsb | M::Psubsw => self.vector(entero(m), |s, a, b| s.exacta(B::Sub, a, b, U::Sext, true)),
            M::Paddusb | M::Paddusw => self.vector(entero(m), |s, a, b| s.exacta(B::Add, a, b, U::Zext, false)),
            M::Psubusb | M::Psubusw => self.vector(entero(m), |s, a, b| s.exacta(B::Sub, a, b, U::Zext, false)),
            M::Pmaddwd | M::Pmaddubsw => {
                let w = if m == M::Pmaddwd { 16 } else { 8 };
                let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                let (a, b) = (self.partes(a, w), self.partes(b, w));
                let p: Vec<_> = a.into_iter().zip(b).map(|(a, b)| {
                    let (a, b) = (self.g.un(if w == 8 { U::Zext } else { U::Sext }, a, 32), self.g.un(U::Sext, b, 32));
                    self.g.bin(B::Mul, a, b)
                }).collect();
                let v: Vec<_> = p.chunks(2).map(|p| { let r = self.g.bin(B::Add, p[0], p[1]); if w == 8 { self.satura(r, true) } else { r } }).collect();
                self.pon_partes(&v)
            }
            M::Pmulhrsw => self.vector(16, |s, a, b| {
                let (a, b) = (s.g.un(U::Sext, a, 32), s.g.un(U::Sext, b, 32));
                let r = s.g.bin(B::Mul, a, b);
                let r = s.kk(B::Sar, r, 14);
                let r = s.kk(B::Add, r, 1);
                let r = s.kk(B::Shr, r, 1);
                s.g.un(U::Trunc, r, 16)
            }),
            M::Pmuldq => self.vector(64, |s, a, b| {
                let [a, b] = [a, b].map(|x| { let x = s.g.un(U::Trunc, x, 32); s.g.un(U::Sext, x, 64) });
                s.g.bin(B::Mul, a, b)
            }),
            M::Psadbw => self.vector(64, |s, a, b| {
                let mut r = s.g.k(0, 64);
                for k in 0..8 {
                    let [a, b] = [a, b].map(|x| { let x = s.kk(B::Shr, x, 8 * k); s.kk(B::And, x, 255) });
                    let (c, x, y) = (s.g.bin(B::Ult, a, b), s.g.bin(B::Sub, b, a), s.g.bin(B::Sub, a, b));
                    let d = s.g.si(c, x, y);
                    r = s.g.bin(B::Add, r, d);
                }
                r
            }),
            M::Phaddw | M::Phaddd => self.horizontal(entero(m), |s, a, b| s.g.bin(B::Add, a, b)),
            M::Phsubw | M::Phsubd => self.horizontal(entero(m), |s, a, b| s.g.bin(B::Sub, a, b)),
            M::Phaddsw => self.horizontal(16, |s, a, b| s.exacta(B::Add, a, b, U::Sext, true)),
            M::Phsubsw => self.horizontal(16, |s, a, b| s.exacta(B::Sub, a, b, U::Sext, true)),
            M::Haddps | M::Haddpd => self.horizontal(if m == M::Haddps { 32 } else { 64 }, |s, a, b| s.g.bin(B::FAdd, a, b)),
            M::Hsubps | M::Hsubpd => self.horizontal(if m == M::Hsubps { 32 } else { 64 }, |s, a, b| s.g.bin(B::FSub, a, b)),
            M::Addsubps | M::Addsubpd => {
                let w = if m == M::Addsubps { 32 } else { 64 };
                let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                let (a, b) = (self.partes(a, w), self.partes(b, w));
                let v: Vec<_> = a.into_iter().zip(b).enumerate().map(|(k, (a, b))| self.g.bin(if k % 2 == 0 { B::FSub } else { B::FAdd }, a, b)).collect();
                self.pon_partes(&v)
            }
            M::Sqrtps | M::Sqrtpd => { let w = if m == M::Sqrtps { 32 } else { 64 }; self.unaria(w, |s, a| s.g.un(U::FSqrt, a, w)) }
            M::Roundps | M::Roundpd => { self.ampliada = true; let w = if m == M::Roundps { 32 } else { 64 }; let r = redondeo(imm(self)); self.unaria(w, |s, a| s.g.un(r, a, w)) }
            M::Roundss | M::Roundsd => { self.ampliada = true; let w = if m == M::Roundss { 32 } else { 64 }; let r = redondeo(imm(self)); self.escalar(w, |s, _, b| s.g.un(r, b, w)) }
            M::Cvttps2dq => self.unaria(32, |s, a| s.g.un(U::AInt, a, 32)),
            M::Cvtps2dq => self.unaria(32, |s, a| s.g.un(U::AIntRedondeo, a, 32)),
            M::Cvtpd2ps | M::Cvttpd2dq | M::Cvtpd2dq => {
                let op = match m { M::Cvtpd2ps => U::FConv, M::Cvttpd2dq => U::AInt, _ => U::AIntRedondeo };
                let mut v: Vec<_> = self.lee_todo(1)?.into_iter().flat_map(|x| [x.0, x.1]).map(|x| self.g.un(op, x, 32)).collect();
                v.resize(4, self.g.k(0, 32));
                self.pon_partes(&v)
            }
            M::Blendps | M::Blendpd | M::Pblendw => {
                let (w, n) = match m { M::Blendps => (32, 4), M::Blendpd => (64, 2), _ => (16, 0) };
                let p = imm(self) >> (n * self.carril());
                let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                let (a, b) = (self.partes(a, w), self.partes(b, w));
                let v: Vec<_> = (0..a.len()).map(|k| if p >> k & 1 == 1 { b[k] } else { a[k] }).collect();
                self.pon_partes(&v)
            }
            M::Blendvps | M::Blendvpd | M::Pblendvb => {
                let w = match m { M::Blendvps => 32, M::Blendvpd => 64, _ => 8 };
                let (a, b, c) = (self.lee_x(0)?, self.lee_x(1)?,
                    // Sin VEX, la máscara es siempre XMM0.
                    if self.vex.is_some() { self.lee_x(2)? } else { self.xmm(Register::XMM0, 0)? });
                let (a, b, c) = (self.partes(a, w), self.partes(b, w), self.partes(c, w));
                let v: Vec<_> = (0..a.len()).map(|k| { let c = self.neg1(c[k]); self.g.si(c, b[k], a[k]) }).collect();
                self.pon_partes(&v)
            }
            M::Dpps | M::Dppd => {
                let (w, p) = (if m == M::Dpps { 32 } else { 64 }, imm(self));
                let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                let (a, b) = (self.partes(a, w), self.partes(b, w));
                let z = self.g.k(0, w);
                let mut t: Vec<_> = (0..a.len()).map(|k| if p >> (4 + k) & 1 == 1 { self.g.bin(B::FMul, a[k], b[k]) } else { z }).collect();
                while t.len() > 1 {
                    t = t.chunks(2).map(|p| self.g.bin(B::FAdd, p[0], p[1])).collect();
                }
                let v: Vec<_> = (0..a.len()).map(|k| if p >> k & 1 == 1 { t[0] } else { z }).collect();
                self.pon_partes(&v)
            }
            M::Insertps => {
                let p = imm(self);
                let b = if self.es_mem(self.f(1)) { self.lee_bajo(1, 32)? } else { let b = self.lee_x(1)?; self.partes(b, 32)[(p >> 6) as usize] };
                let a = self.lee_x(0)?;
                let mut v = self.partes(a, 32);
                v[(p >> 4 & 3) as usize] = b;
                let z = self.g.k(0, 32);
                for (k, x) in v.iter_mut().enumerate() {
                    if p >> k & 1 == 1 {
                        *x = z;
                    }
                }
                self.pon_partes(&v)
            }
            M::Pinsrb | M::Pinsrw | M::Pinsrd | M::Pinsrq => {
                let w = entero(m);
                let b = if self.es_mem(self.f(1)) { self.lee_bajo(1, w)? } else { let b = self.lee_reg(i.op_register(self.f(1)))?; self.g.un(U::Trunc, b, w) };
                let a = self.lee_x(0)?;
                let mut v = self.partes(a, w);
                let n = imm(self) as usize % v.len();
                v[n] = b;
                self.pon_partes(&v)
            }
            M::Pextrb | M::Pextrw | M::Pextrd | M::Pextrq | M::Extractps => {
                let w = if m == M::Extractps { 32 } else { entero(m) };
                let b = self.lee_x(1)?;
                let v = self.partes(b, w);
                let x = v[imm(self) as usize % v.len()];
                let x = if self.es_mem(0) { x } else { self.g.un(U::Zext, x, self.ancho(0)?) };
                self.pon_op(0, x)
            }
            M::Pmovzxbw | M::Pmovzxbd | M::Pmovzxbq | M::Pmovzxwd | M::Pmovzxwq | M::Pmovzxdq | M::Pmovsxbw | M::Pmovsxbd | M::Pmovsxbq | M::Pmovsxwd | M::Pmovsxwq | M::Pmovsxdq => {
                let w = match m {
                    M::Pmovzxbw | M::Pmovzxbd | M::Pmovzxbq | M::Pmovsxbw | M::Pmovsxbd | M::Pmovsxbq => 8,
                    M::Pmovzxdq | M::Pmovsxdq => 32,
                    _ => 16,
                };
                let d = entero(m);
                let x = if matches!(m, M::Pmovzxbw | M::Pmovzxbd | M::Pmovzxbq | M::Pmovzxwd | M::Pmovzxwq | M::Pmovzxdq) { U::Zext } else { U::Sext };
                let v: Vec<_> = self.lee_corto(w, d / w)?.into_iter().map(|a| self.g.un(x, a, d)).collect();
                self.pon_partes(&v)
            }
            M::Movddup => {
                let lo = if self.vex.as_ref().is_some_and(|v| v.carriles == 2) { self.lee_x(1)?.0 } else { self.lee_bajo(1, 64)? };
                self.pon_xmm(lo, Some(lo))
            }
            M::Movshdup | M::Movsldup => {
                let b = self.lee_x(1)?;
                let v = self.partes(b, 32);
                let o = (m == M::Movshdup) as usize;
                self.pon_partes(&[v[o], v[o], v[2 + o], v[2 + o]])
            }
            M::Ptest => self.prueba(u64::MAX),
            _ if self.vex.is_none() => self.x87(),
            _ => self.no(),
        }
    }
    // FIN SSE

    /// Escribe un registro completo; lo que no se da queda a cero.
    fn pon_v(&mut self, v: &[(Id, Id)]) -> R<()> {
        let r = self.i.op_register(0);
        if !(r.is_xmm() || r.is_ymm()) || r.number() > 15 {
            return self.no();
        }
        let (n, z) = (r.number() as u8, self.g.k(0, 64));
        let alto = v.get(1).copied().unwrap_or((z, z));
        for (r, x) in [(Reg::xmm(n, false), v[0].0), (Reg::xmm(n, true), v[0].1), (Reg::ymm(n, false), alto.0), (Reg::ymm(n, true), alto.1)] {
            self.pon(r, x);
        }
        Ok(())
    }
    fn mitades(&mut self, v: &[Id]) -> Vec<(Id, Id)> {
        let n = 128 / self.g.w(v[0]) as usize;
        v.chunks(n).map(|c| self.junta(c)).collect()
    }
    pub(super) fn avx(&mut self) -> R<()> {
        self.ampliada = true;
        let (i, m) = (self.i, self.i.mnemonic());
        let regs = || (0..i.op_count()).filter(|k| i.op_kind(*k) == OpKind::Register).map(|k| i.op_register(k));
        let carriles = if regs().any(|r| r.is_ymm()) || i.memory_size().size() == 32 { 2 } else { 1 };
        let reales = (0..i.op_count()).filter(|k| i.op_kind(*k) != OpKind::Immediate8).count();
        let cuenta = matches!(m, M::Vpsllw | M::Vpslld | M::Vpsllq | M::Vpsrlw | M::Vpsrld | M::Vpsrlq | M::Vpsraw | M::Vpsrad | M::Vpslldq | M::Vpsrldq);
        self.vex = Some(Vex { carril: 0, carriles, tres: reales >= 3 || cuenta, salida: vec![] });
        let imm = if i.op_count() > 0 { i.immediate8() } else { 0 };
        match m {
            M::Vzeroupper | M::Vzeroall => {
                let z = self.g.k(0, 64);
                for n in 0..16 {
                    for h in [false, true] {
                        self.pon(Reg::ymm(n, h), z);
                        if m == M::Vzeroall {
                            self.pon(Reg::xmm(n, h), z);
                        }
                    }
                }
                return Ok(());
            }
            M::Vtestps => return self.prueba(0x8000_0000_8000_0000),
            M::Vtestpd => return self.prueba(1 << 63),
            M::Vbroadcastss | M::Vbroadcastsd | M::Vpbroadcastb | M::Vpbroadcastw | M::Vpbroadcastd | M::Vpbroadcastq => {
                let w = match m { M::Vbroadcastss => 32, M::Vbroadcastsd => 64, _ => entero(m) };
                let x = self.lee_bajo(1, w)?;
                let v = self.mitades(&vec![x; carriles as usize * 128 / w as usize]);
                return self.pon_v(&v);
            }
            M::Vbroadcastf128 | M::Vbroadcasti128 => {
                let d = self.dir()?;
                let x = self.mem_x(d);
                return self.pon_v(&[x, x]);
            }
            M::Vinsertf128 | M::Vinserti128 => {
                let mut a = self.lee_todo(0)?;
                a[imm as usize & 1] = if self.es_mem(2) { let d = self.dir()?; self.mem_x(d) } else { self.xmm(i.op_register(2), 0)? };
                return self.pon_v(&a);
            }
            M::Vextractf128 | M::Vextracti128 => {
                let x = self.xmm(i.op_register(1), imm & 1)?;
                if !self.es_mem(0) {
                    return self.pon_v(&[x]);
                }
                let d = self.dir()?;
                self.guarda(d, x.0);
                let d = self.mas(d, 8);
                self.guarda(d, x.1);
                return Ok(());
            }
            M::Vperm2f128 | M::Vperm2i128 => {
                let t = [self.lee_todo(0)?, self.lee_todo(1)?].concat();
                let z = self.g.k(0, 64);
                let v = [imm, imm >> 4].map(|p| if p & 8 != 0 { (z, z) } else { t[p as usize & 3] });
                return self.pon_v(&v);
            }
            M::Vpermq | M::Vpermpd => {
                let t: Vec<_> = self.lee_todo(1)?.into_iter().flat_map(|x| [x.0, x.1]).collect();
                let e = |k: u8| t[(imm >> (2 * k) & 3) as usize];
                return self.pon_v(&[(e(0), e(1)), (e(2), e(3))]);
            }
            M::Vpermd | M::Vpermps => {
                let t: Vec<_> = self.lee_todo(1)?.into_iter().flat_map(|x| [x.0, x.1]).collect();
                let idx: Vec<_> = self.lee_todo(0)?.into_iter().flat_map(|x| self.partes(x, 32)).collect();
                let v: Vec<_> = idx.into_iter().map(|x| { let x = self.g.un(U::Zext, x, 64); let x = self.kk(B::And, x, 7); self.elige(&t, x, 32) }).collect();
                let v = self.mitades(&v);
                return self.pon_v(&v);
            }
            M::Vpermilps | M::Vpermilpd => {
                let w = if m == M::Vpermilps { 32 } else { 64 };
                let fijo = reales == 2;
                let a = self.lee_todo(if fijo { 1 } else { 0 })?;
                let c = if fijo { vec![] } else { self.lee_todo(1)? };
                let mut v = vec![];
                for (k, a) in a.into_iter().enumerate() {
                    if fijo {
                        let t = self.partes(a, w);
                        v.extend((0..t.len()).map(|j| t[(if w == 32 { imm >> (2 * j) & 3 } else { imm >> (2 * k + j) & 1 }) as usize]));
                    } else {
                        for x in self.partes(c[k], w) {
                            let x = self.g.un(U::Zext, x, 64);
                            let x = if w == 64 { self.kk(B::Shr, x, 1) } else { x };
                            let x = self.kk(B::And, x, if w == 32 { 3 } else { 1 });
                            v.push(self.elige(&[a.0, a.1], x, w));
                        }
                    }
                }
                let v = self.mitades(&v);
                return self.pon_v(&v);
            }
            _ => {}
        }
        self.m = sin_v(m);
        // Un solo destino para todos los carriles.
        let una = matches!(self.m, M::Pmovmskb | M::Movmskps | M::Movmskpd | M::Ptest | M::Cvtpd2ps | M::Cvttpd2dq | M::Cvtpd2dq);
        for k in 0..if una { 1 } else { carriles } {
            self.vex.as_mut().unwrap().carril = k;
            match m {
                M::Vpsllvd | M::Vpsllvq => self.vector(entero(m), |s, a, b| s.desplaza_todo(B::Shl, a, b))?,
                M::Vpsrlvd | M::Vpsrlvq => self.vector(entero(m), |s, a, b| s.desplaza_todo(B::Shr, a, b))?,
                M::Vpsravd => self.vector(32, |s, a, b| s.desplaza_todo(B::Sar, a, b))?,
                M::Vpblendd => {
                    let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
                    let (a, b) = (self.partes(a, 32), self.partes(b, 32));
                    let v: Vec<_> = (0..4).map(|j| if imm >> (4 * k as usize + j) & 1 == 1 { b[j] } else { a[j] }).collect();
                    self.pon_partes(&v)?;
                }
                _ if self.m != M::INVALID => self.sse()?,
                _ => self.fma3()?,
            }
        }
        let v = std::mem::take(&mut self.vex.as_mut().unwrap().salida);
        if v.is_empty() { Ok(()) } else { self.pon_v(&v) }
    }
    /// VFMADD, VFMSUB, VFNMADD, VFNMSUB, VFMADDSUB y VFMSUBADD, en sus tres órdenes.
    fn fma3(&mut self) -> R<()> {
        let nombre = format!("{:?}", self.i.mnemonic());
        let Some((op, resto)) = nombre.strip_prefix("Vf").and_then(|n| n.find(|c: char| c.is_ascii_digit()).map(|k| n.split_at(k))) else { return self.no() };
        // Signo del producto y del sumando en las posiciones pares e impares.
        let (np, ns) = match op {
            "madd" => (false, [false, false]),
            "msub" => (false, [true, true]),
            "nmadd" => (true, [false, false]),
            "nmsub" => (true, [true, true]),
            "maddsub" => (false, [true, false]),
            "msubadd" => (false, [false, true]),
            _ => return self.no(),
        };
        let (escalar, w) = match &resto[3..] {
            "ss" => (true, 32),
            "sd" => (true, 64),
            "ps" => (false, 32),
            "pd" => (false, 64),
            _ => return self.no(),
        };
        let d = self.xmm(self.i.op_register(0), self.carril())?;
        let (x, y, z) = if escalar {
            let r = |s: &mut Self, v: Id| vec![s.g.un(U::Trunc, v, w)];
            (r(self, d.0), { let a = self.lee_bajo(0, w)?; vec![a] }, { let b = self.lee_bajo(1, w)?; vec![b] })
        } else {
            let (a, b) = (self.lee_x(0)?, self.lee_x(1)?);
            (self.partes(d, w), self.partes(a, w), self.partes(b, w))
        };
        let signo = 1 << (w - 1);
        let v: Vec<_> = (0..x.len()).map(|k| {
            let (mut a, b, mut c) = match &resto[..3] {
                "132" => (x[k], z[k], y[k]),
                "213" => (y[k], x[k], z[k]),
                _ => (y[k], z[k], x[k]),
            };
            if np {
                a = self.kk(B::Xor, a, signo);
            }
            if ns[k % 2] {
                c = self.kk(B::Xor, c, signo);
            }
            self.g.fma(a, b, c)
        }).collect();
        if escalar {
            let lo = self.mezcla(d.0, v[0]);
            self.pon_xmm(lo, Some(d.1))
        } else {
            self.pon_partes(&v)
        }
    }
}

/// Mnemónico SSE de la misma operación, o INVALID.
fn sin_v(m: M) -> M {
    match m {
        // TABLA
        M::Vaddpd => M::Addpd, M::Vaddps => M::Addps, M::Vaddsd => M::Addsd, M::Vaddss => M::Addss, M::Vaddsubpd => M::Addsubpd, M::Vaddsubps => M::Addsubps,
        M::Vandnpd => M::Andnpd, M::Vandnps => M::Andnps, M::Vandpd => M::Andpd, M::Vandps => M::Andps, M::Vblendpd => M::Blendpd, M::Vblendps => M::Blendps,
        M::Vblendvpd => M::Blendvpd, M::Vblendvps => M::Blendvps, M::Vcmppd => M::Cmppd, M::Vcmpps => M::Cmpps, M::Vcmpsd => M::Cmpsd, M::Vcmpss => M::Cmpss,
        M::Vcomisd => M::Comisd, M::Vcomiss => M::Comiss, M::Vcvtdq2pd => M::Cvtdq2pd, M::Vcvtdq2ps => M::Cvtdq2ps, M::Vcvtpd2dq => M::Cvtpd2dq,
        M::Vcvtpd2ps => M::Cvtpd2ps, M::Vcvtps2dq => M::Cvtps2dq, M::Vcvtps2pd => M::Cvtps2pd, M::Vcvtsd2si => M::Cvtsd2si, M::Vcvtsd2ss => M::Cvtsd2ss,
        M::Vcvtsi2sd => M::Cvtsi2sd, M::Vcvtsi2ss => M::Cvtsi2ss, M::Vcvtss2sd => M::Cvtss2sd, M::Vcvtss2si => M::Cvtss2si, M::Vcvttpd2dq => M::Cvttpd2dq,
        M::Vcvttps2dq => M::Cvttps2dq, M::Vcvttsd2si => M::Cvttsd2si, M::Vcvttss2si => M::Cvttss2si, M::Vdivpd => M::Divpd, M::Vdivps => M::Divps,
        M::Vdivsd => M::Divsd, M::Vdivss => M::Divss, M::Vdppd => M::Dppd, M::Vdpps => M::Dpps, M::Vextractps => M::Extractps, M::Vhaddpd => M::Haddpd,
        M::Vhaddps => M::Haddps, M::Vhsubpd => M::Hsubpd, M::Vhsubps => M::Hsubps, M::Vinsertps => M::Insertps, M::Vlddqu => M::Lddqu, M::Vmaxpd => M::Maxpd,
        M::Vmaxps => M::Maxps, M::Vmaxsd => M::Maxsd, M::Vmaxss => M::Maxss, M::Vminpd => M::Minpd, M::Vminps => M::Minps, M::Vminsd => M::Minsd,
        M::Vminss => M::Minss, M::Vmovapd => M::Movapd, M::Vmovaps => M::Movaps, M::Vmovd => M::Movd, M::Vmovddup => M::Movddup, M::Vmovdqa => M::Movdqa,
        M::Vmovdqu => M::Movdqu, M::Vmovhlps => M::Movhlps, M::Vmovhpd => M::Movhpd, M::Vmovhps => M::Movhps, M::Vmovlhps => M::Movlhps,
        M::Vmovlpd => M::Movlpd, M::Vmovlps => M::Movlps, M::Vmovmskpd => M::Movmskpd, M::Vmovmskps => M::Movmskps, M::Vmovntdq => M::Movntdq,
        M::Vmovntdqa => M::Movntdqa, M::Vmovntpd => M::Movntpd, M::Vmovntps => M::Movntps, M::Vmovq => M::Movq, M::Vmovsd => M::Movsd,
        M::Vmovshdup => M::Movshdup, M::Vmovsldup => M::Movsldup, M::Vmovss => M::Movss, M::Vmovupd => M::Movupd, M::Vmovups => M::Movups,
        M::Vmulpd => M::Mulpd, M::Vmulps => M::Mulps, M::Vmulsd => M::Mulsd, M::Vmulss => M::Mulss, M::Vorpd => M::Orpd, M::Vorps => M::Orps,
        M::Vpabsb => M::Pabsb, M::Vpabsd => M::Pabsd, M::Vpabsw => M::Pabsw, M::Vpackssdw => M::Packssdw, M::Vpacksswb => M::Packsswb,
        M::Vpackusdw => M::Packusdw, M::Vpackuswb => M::Packuswb, M::Vpaddb => M::Paddb, M::Vpaddd => M::Paddd, M::Vpaddq => M::Paddq,
        M::Vpaddsb => M::Paddsb, M::Vpaddsw => M::Paddsw, M::Vpaddusb => M::Paddusb, M::Vpaddusw => M::Paddusw, M::Vpaddw => M::Paddw,
        M::Vpalignr => M::Palignr, M::Vpand => M::Pand, M::Vpandn => M::Pandn, M::Vpavgb => M::Pavgb, M::Vpavgw => M::Pavgw, M::Vpblendvb => M::Pblendvb,
        M::Vpblendw => M::Pblendw, M::Vpcmpeqb => M::Pcmpeqb, M::Vpcmpeqd => M::Pcmpeqd, M::Vpcmpeqq => M::Pcmpeqq, M::Vpcmpeqw => M::Pcmpeqw,
        M::Vpcmpgtb => M::Pcmpgtb, M::Vpcmpgtd => M::Pcmpgtd, M::Vpcmpgtq => M::Pcmpgtq, M::Vpcmpgtw => M::Pcmpgtw, M::Vpextrb => M::Pextrb,
        M::Vpextrd => M::Pextrd, M::Vpextrq => M::Pextrq, M::Vpextrw => M::Pextrw, M::Vphaddd => M::Phaddd, M::Vphaddsw => M::Phaddsw,
        M::Vphaddw => M::Phaddw, M::Vphsubd => M::Phsubd, M::Vphsubsw => M::Phsubsw, M::Vphsubw => M::Phsubw, M::Vpinsrb => M::Pinsrb,
        M::Vpinsrd => M::Pinsrd, M::Vpinsrq => M::Pinsrq, M::Vpinsrw => M::Pinsrw, M::Vpmaddubsw => M::Pmaddubsw, M::Vpmaddwd => M::Pmaddwd,
        M::Vpmaxsb => M::Pmaxsb, M::Vpmaxsd => M::Pmaxsd, M::Vpmaxsw => M::Pmaxsw, M::Vpmaxub => M::Pmaxub, M::Vpmaxud => M::Pmaxud, M::Vpmaxuw => M::Pmaxuw,
        M::Vpminsb => M::Pminsb, M::Vpminsd => M::Pminsd, M::Vpminsw => M::Pminsw, M::Vpminub => M::Pminub, M::Vpminud => M::Pminud, M::Vpminuw => M::Pminuw,
        M::Vpmovmskb => M::Pmovmskb, M::Vpmovsxbd => M::Pmovsxbd, M::Vpmovsxbq => M::Pmovsxbq, M::Vpmovsxbw => M::Pmovsxbw, M::Vpmovsxdq => M::Pmovsxdq,
        M::Vpmovsxwd => M::Pmovsxwd, M::Vpmovsxwq => M::Pmovsxwq, M::Vpmovzxbd => M::Pmovzxbd, M::Vpmovzxbq => M::Pmovzxbq, M::Vpmovzxbw => M::Pmovzxbw,
        M::Vpmovzxdq => M::Pmovzxdq, M::Vpmovzxwd => M::Pmovzxwd, M::Vpmovzxwq => M::Pmovzxwq, M::Vpmuldq => M::Pmuldq, M::Vpmulhrsw => M::Pmulhrsw,
        M::Vpmulhuw => M::Pmulhuw, M::Vpmulhw => M::Pmulhw, M::Vpmulld => M::Pmulld, M::Vpmullw => M::Pmullw, M::Vpmuludq => M::Pmuludq, M::Vpor => M::Por,
        M::Vpsadbw => M::Psadbw, M::Vpshufb => M::Pshufb, M::Vpshufd => M::Pshufd, M::Vpshufhw => M::Pshufhw, M::Vpshuflw => M::Pshuflw,
        M::Vpsignb => M::Psignb, M::Vpsignd => M::Psignd, M::Vpsignw => M::Psignw, M::Vpslld => M::Pslld, M::Vpslldq => M::Pslldq, M::Vpsllq => M::Psllq,
        M::Vpsllw => M::Psllw, M::Vpsrad => M::Psrad, M::Vpsraw => M::Psraw, M::Vpsrld => M::Psrld, M::Vpsrldq => M::Psrldq, M::Vpsrlq => M::Psrlq,
        M::Vpsrlw => M::Psrlw, M::Vpsubb => M::Psubb, M::Vpsubd => M::Psubd, M::Vpsubq => M::Psubq, M::Vpsubsb => M::Psubsb, M::Vpsubsw => M::Psubsw,
        M::Vpsubusb => M::Psubusb, M::Vpsubusw => M::Psubusw, M::Vpsubw => M::Psubw, M::Vptest => M::Ptest, M::Vpunpckhbw => M::Punpckhbw,
        M::Vpunpckhdq => M::Punpckhdq, M::Vpunpckhqdq => M::Punpckhqdq, M::Vpunpckhwd => M::Punpckhwd, M::Vpunpcklbw => M::Punpcklbw,
        M::Vpunpckldq => M::Punpckldq, M::Vpunpcklqdq => M::Punpcklqdq, M::Vpunpcklwd => M::Punpcklwd, M::Vpxor => M::Pxor, M::Vroundpd => M::Roundpd,
        M::Vroundps => M::Roundps, M::Vroundsd => M::Roundsd, M::Vroundss => M::Roundss, M::Vshufpd => M::Shufpd, M::Vshufps => M::Shufps,
        M::Vsqrtpd => M::Sqrtpd, M::Vsqrtps => M::Sqrtps, M::Vsqrtsd => M::Sqrtsd, M::Vsqrtss => M::Sqrtss, M::Vsubpd => M::Subpd, M::Vsubps => M::Subps,
        M::Vsubsd => M::Subsd, M::Vsubss => M::Subss, M::Vucomisd => M::Ucomisd, M::Vucomiss => M::Ucomiss, M::Vunpckhpd => M::Unpckhpd,
        M::Vunpckhps => M::Unpckhps, M::Vunpcklpd => M::Unpcklpd, M::Vunpcklps => M::Unpcklps, M::Vxorpd => M::Xorpd, M::Vxorps => M::Xorps,
        // FIN TABLA
        _ => M::INVALID,
    }
}
