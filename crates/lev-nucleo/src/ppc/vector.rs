//! AltiVec (v0-v31) y VSX. Los elementos se numeran desde el más significativo.
use super::*;

/// Accesos vectoriales a memoria.
#[derive(Clone, Copy)]
enum Mv {
    /// 16 bytes como un solo número; con `true`, la dirección se alinea antes.
    Entero(bool),
    /// Elementos de tantos bits, cada uno en el orden de bytes del modo (o el mayor primero, con 8).
    Elem(u8),
    /// Un elemento de 64 bits repetido.
    Repite,
    /// Escalar en la primera mitad: ancho y qué se hace con él.
    Real(u8),
    Nat(u8),
    Ent(u8),
    /// Solo el elemento que contiene la dirección.
    Uno(u8),
}

impl V<'_> {
    pub(super) fn es_vectorial(&self, xo: u32) -> bool { Self::acceso_v(xo).is_some() || matches!(xo, 6 | 38 | 51 | 115 | 307 | 179 | 211 | 243 | 435 | 403) }
    /// (acceso, escribe, solo v0-v31)
    fn acceso_v(xo: u32) -> Option<(Mv, bool, bool)> {
        use Mv::*;
        Some(match xo {
            103 | 359 => (Entero(true), false, true),
            231 | 487 => (Entero(true), true, true),
            7 | 39 | 71 => (Uno(8 << (xo >> 5)), false, true),
            135 | 167 | 199 => (Uno(8 << ((xo >> 5) - 4)), true, true),
            844 => (Elem(64), false, false),
            972 => (Elem(64), true, false),
            780 => (Elem(32), false, false),
            908 => (Elem(32), true, false),
            812 => (Elem(16), false, false),
            940 => (Elem(16), true, false),
            876 => (Elem(8), false, false),
            1004 => (Elem(8), true, false),
            268 => (Entero(false), false, false),
            396 => (Entero(false), true, false),
            332 => (Repite, false, false),
            588 => (Real(64), false, false),
            716 => (Real(64), true, false),
            524 => (Real(32), false, false),
            652 => (Real(32), true, false),
            76 => (Ent(32), false, false),
            12 => (Nat(32), false, false),
            140 => (Nat(32), true, false),
            781 => (Nat(8), false, false),
            909 => (Nat(8), true, false),
            813 => (Nat(16), false, false),
            941 => (Nat(16), true, false),
            _ => return None,
        })
    }

    fn mitad(&mut self, n: u32, m: u32) -> Id { self.t.g.reg(vsr(n, m)) }
    fn pon_v(&mut self, n: u32, a: Id, b: Id) {
        self.pon(vsr(n, 0), a);
        self.pon(vsr(n, 1), b);
    }
    fn elems(&mut self, n: u32, e: u8) -> Vec<Id> {
        let v = [self.mitad(n, 0), self.mitad(n, 1)];
        self.parte(v, e)
    }
    fn parte(&mut self, v: [Id; 2], e: u8) -> Vec<Id> {
        let c = 64 / e as usize;
        (0..2 * c).map(|i| { let x = self.opk(B::Shr, v[i / c], (c - 1 - i % c) as u64 * e as u64); self.un(U::Trunc, x, e) }).collect()
    }
    fn une(&mut self, v: &[Id]) -> [Id; 2] {
        let c = v.len() / 2;
        [0, 1].map(|m| { let x: Vec<Id> = v[m * c..(m + 1) * c].iter().rev().copied().collect(); self.junta(&x) })
    }
    fn pon_e(&mut self, n: u32, v: &[Id]) {
        let [a, b] = self.une(v);
        self.pon_v(n, a, b);
    }
    fn zip(&mut self, a: &[Id], b: &[Id], mut f: impl FnMut(&mut Self, Id, Id) -> Id) -> Vec<Id> {
        a.iter().zip(b).map(|(x, y)| f(self, *x, *y)).collect()
    }
    /// Todo unos si se cumple.
    fn masca(&mut self, c: Id, e: u8) -> Id { self.un(U::Sext, c, e) }

    fn mueve(&mut self, m: Mv, d: Id, r: u32, escribe: bool) -> R<()> {
        let mayor = self.m.mayor;
        match m {
            Mv::Entero(alinea) => {
                let d = if alinea { self.opk(B::And, d, !15) } else { d };
                // El orden menor invierte los 16 bytes: la primera mitad está en la segunda dirección.
                for (i, j) in [(0, !mayor as u32), (1, mayor as u32)] {
                    let d = self.mas(d, 8 * i);
                    if escribe { let v = self.mitad(r, j); self.descarga(d, v) } else { let v = self.carga(d, 64); self.pon(vsr(r, j), v) }
                }
            }
            Mv::Elem(e) => {
                for j in 0..2 {
                    let d = self.mas(d, 8 * j as u64);
                    // Con el orden mayor, 8 bytes seguidos son los elementos en orden.
                    if escribe {
                        let v = self.mitad(r, j);
                        let v = if mayor { v } else { self.intercambia(v, e, 64) };
                        self.descarga(d, v);
                    } else {
                        let v = self.carga(d, 64);
                        let v = if mayor { v } else { self.intercambia(v, e, 64) };
                        self.pon(vsr(r, j), v);
                    }
                }
            }
            Mv::Repite => { let v = self.carga(d, 64); self.pon_v(r, v, v) }
            Mv::Uno(e) => {
                let n = e as u64 / 8;
                let d = self.opk(B::And, d, !(n - 1));
                let p = self.opk(B::And, d, 15);
                let v = if escribe { None } else { Some(self.carga(d, e)) };
                let v0 = if escribe { self.elems(r, e) } else { vec![] };
                let c = 128 / e as usize;
                let mut s = self.indef(e);
                let mut nuevos = vec![];
                for i in 0..c {
                    let pos = if mayor { i } else { c - 1 - i } as u64 * n;
                    let aqui = self.opk(B::Eq, p, pos);
                    if let Some(v) = v {
                        let x = self.indef(e);
                        let x = self.si(aqui, v, x);
                        nuevos.push(x);
                    } else {
                        s = if i == 0 { v0[0] } else { self.si(aqui, v0[i], s) };
                    }
                }
                if escribe { self.descarga(d, s) } else { self.pon_e(r, &nuevos) }
            }
            Mv::Real(e) | Mv::Nat(e) | Mv::Ent(e) => {
                if escribe {
                    let v = self.mitad(r, 0);
                    let v = if matches!(m, Mv::Real(32)) { self.a_simple(v) } else { self.un(U::Trunc, v, e) };
                    self.descarga(d, v);
                } else {
                    let v = self.carga(d, e);
                    let v = match m { Mv::Real(_) => self.a_doble(v), Mv::Ent(_) => self.un(U::Sext, v, 64), _ => self.un(U::Zext, v, 64) };
                    self.pon_f(r, v);
                }
            }
        }
        Ok(())
    }
    pub(super) fn memoria_v(&mut self, xo: u32) -> R<()> {
        let (t, x) = (self.rt(), self.b(0) as u32);
        if let Some((m, escribe, vmx)) = Self::acceso_v(xo) {
            if !vmx { self.solo64()?; }
            self.exige(!vmx || x == 0, "campo reservado")?;
            let d = self.dir_x();
            return self.mueve(m, d, if vmx { t + 32 } else { t + 32 * x }, escribe);
        }
        if matches!(xo, 6 | 38) {
            self.exige(x == 0, "campo reservado")?;
            // Bytes consecutivos desde los 4 bits bajos de la dirección, o desde 16 menos ellos.
            let d = self.dir_x();
            let s = self.un(U::Trunc, d, 8);
            let s = self.opk(B::And, s, 15);
            let s = if xo == 38 { let c = self.k(16, 8); self.op(B::Sub, c, s) } else { s };
            let v: Vec<Id> = (0..16).map(|i| self.opk(B::Add, s, i)).collect();
            self.pon_e(t + 32, &v);
            return Ok(());
        }
        self.solo64()?;
        let (ra, rb, n) = (self.ra(), self.rb(), t + 32 * x);
        self.exige(rb == 0 || xo == 435, "campo reservado")?;
        match xo {
            51 => { let v = self.mitad(n, 0); self.pon_r(ra, v) }
            307 => { let v = self.mitad(n, 1); self.pon_r(ra, v) }
            115 => { let v = self.mitad(n, 0); let v = self.un(U::Trunc, v, 32); self.pon_r(ra, v) }
            179 => { let v = self.lee(ra, 64); self.pon_f(n, v) }
            211 | 243 => { let v = self.lee(ra, 32); let v = self.un(if xo == 211 { U::Sext } else { U::Zext }, v, 64); self.pon_f(n, v) }
            403 => { let v = self.lee(ra, 32); let v = self.junta(&[v, v]); self.pon_v(n, v, v) }
            _ => { let (a, b) = (self.lee0(ra), self.lee(rb, 64)); self.pon_v(n, a, b) }
        }
        Ok(())
    }
    /// Desplazamiento inmediato múltiplo de 16 (`lxv`, `stxv`) o de 4 (escalares de v0-v31).
    pub(super) fn memoria_dq(&mut self, op61: bool) -> R<()> {
        let (t, i) = (self.rt(), self.cs(15, 0));
        let (m, escribe, n, i) = match (op61, self.c(1, 0)) {
            (true, 1) => (Mv::Entero(false), self.b(2), t + 32 * self.b(3) as u32, i & !15),
            (_, x @ 2..=3) => (Mv::Real(if x == 2 { 64 } else { 32 }), op61, t + 32, i & !3),
            _ => return self.no("pareja de reales"),
        };
        let d = self.dir_d(i);
        self.mueve(m, d, n, escribe)
    }

    // ---- AltiVec ----
    pub(super) fn vmx(&mut self) -> R<()> {
        let (t, a, b, c) = (self.rt() + 32, self.ra() + 32, self.rb() + 32, self.c(10, 6) + 32);
        let xo = self.c(10, 0);
        match self.c(5, 0) {
            48 | 49 | 51 => {
                self.solo64()?;
                let (x, y, z) = (self.lee(self.ra(), 64), self.lee(self.rb(), 64), self.lee(self.c(10, 6), 64));
                let lo = self.op(B::Mul, x, y);
                let (s, ac) = self.suma_c(lo, z, None);
                let v = match self.c(5, 0) {
                    51 => s,
                    o => {
                        let h = self.op(if o == 48 { B::MulHS } else { B::MulHU }, x, y);
                        let e = if o == 48 { self.opk(B::Sar, z, 63) } else { self.k(0, 64) };
                        let ac = self.un(U::Zext, ac, 64);
                        let h = self.op(B::Add, h, e);
                        self.op(B::Add, h, ac)
                    }
                };
                self.pon_r(self.rt(), v);
                return Ok(());
            }
            34 => {
                let (x, y, z) = (self.elems(a, 16), self.elems(b, 16), self.elems(c, 16));
                let p = self.zip(&x, &y, |s, x, y| s.op(B::Mul, x, y));
                let v = self.zip(&p, &z, |s, x, y| s.op(B::Add, x, y));
                self.pon_e(t, &v);
                return Ok(());
            }
            42 => { self.elige(t, a, b, c); return Ok(()) }
            43 | 59 => {
                self.exige(xo & 63 == 43 || self.w == 64, "sin asignar")?;
                let i = self.elems(c, 8);
                let f = [self.mitad(a, 0), self.mitad(a, 1), self.mitad(b, 0), self.mitad(b, 1)];
                self.tabla(t, f, &i, xo & 63 == 59);
                return Ok(());
            }
            44 => {
                self.exige(!self.b(10), "campo reservado")?;
                let v = [self.elems(a, 8), self.elems(b, 8)].concat();
                let n = self.c(9, 6) as usize;
                self.pon_e(t, &v[n..n + 16]);
                return Ok(());
            }
            32.. => return self.no("operación de AltiVec no implementada"),
            _ => {}
        }
        // En la mayoría de las operaciones enteras.
        let e: u8 = 8 << (xo >> 6 & 3);
        // Comparaciones: Rc en el bit 10.
        let cmp = match xo & 0x3ff {
            6 | 70 | 134 => Some((B::Eq, e)),
            199 => Some((B::Eq, 64)),
            518 | 582 | 646 => Some((B::Ult, e)),
            711 => Some((B::Ult, 64)),
            774 | 838 | 902 => Some((B::Slt, e)),
            967 => Some((B::Slt, 64)),
            7 | 71 | 135 | 263 | 327 | 391 if self.w == 64 => Some((B::Xor, e)),
            _ => None,
        };
        if let Some((o, e)) = cmp {
            let (x, y) = (self.elems(a, e), self.elems(b, e));
            let ceros = xo & 0x3ff > 256 && o == B::Xor;
            let v = self.zip(&x, &y, |s, x, y| {
                let c = match o {
                    B::Eq => s.op(B::Eq, x, y),
                    B::Xor => {
                        let c = s.op(B::Eq, x, y);
                        let c = s.not(c);
                        if ceros {
                            let (i, j) = (s.cero(x), s.cero(y));
                            let c = s.op(B::Or, c, i);
                            s.op(B::Or, c, j)
                        } else { c }
                    }
                    _ => s.op(o, y, x),
                };
                s.masca(c, e)
            });
            let r = self.une(&v);
            self.pon_v(t, r[0], r[1]);
            if self.b(10) { self.registra_v(r); }
            return Ok(());
        }
        let binaria = match xo {
            0 | 64 | 128 | 192 => Some(B::Add),
            1024 | 1088 | 1152 | 1216 => Some(B::Sub),
            137 => Some(B::Mul),
            _ => None,
        };
        if let Some(o) = binaria {
            let (x, y) = (self.elems(a, e), self.elems(b, e));
            let v = self.zip(&x, &y, |s, x, y| s.op(o, x, y));
            self.pon_e(t, &v);
            return Ok(());
        }
        match xo {
            // Suma y resta de 128 bits, y sus acarreos.
            256 | 320 | 1280 | 1344 => {
                let resta = xo >= 1280;
                let [x0, x1, y0, y1] = [self.mitad(a, 0), self.mitad(a, 1), self.mitad(b, 0), self.mitad(b, 1)];
                let (y0, y1) = if resta { (self.not(y0), self.not(y1)) } else { (y0, y1) };
                let uno = self.k(resta as u64, 1);
                let (lo, c) = self.suma_c(x1, y1, Some(uno));
                let (hi, c) = self.suma_c(x0, y0, Some(c));
                if xo & 64 == 0 { self.pon_v(t, hi, lo) } else { let (c, z) = (self.un(U::Zext, c, 64), self.k(0, 64)); self.pon_v(t, z, c) }
            }
            384 | 1408 => {
                let (x, y) = (self.elems(a, 32), self.elems(b, 32));
                let v = self.zip(&x, &y, |s, x, y| {
                    let c = if xo == 384 { let r = s.op(B::Add, x, y); s.op(B::Ult, r, x) } else { let c = s.op(B::Ult, x, y); s.not(c) };
                    s.un(U::Zext, c, 32)
                });
                self.pon_e(t, &v);
            }
            512 | 576 | 640 | 768 | 832 | 896 | 1536 | 1600 | 1664 | 1792 | 1856 | 1920 => {
                // El indicador de saturación de VSCR no se ve: leerlo se rechaza.
                let (x, y) = (self.elems(a, e), self.elems(b, e));
                let sin = xo & 256 == 0;
                let v = self.zip(&x, &y, |s, x, y| if xo < 1024 { s.satura_suma(x, y, sin) } else { s.satura_resta(x, y, sin) });
                self.pon_e(t, &v);
            }
            1026 | 1090 | 1154 | 1282 | 1346 | 1410 => {
                let (x, y) = (self.elems(a, e), self.elems(b, e));
                let o = if xo < 1280 { U::Zext } else { U::Sext };
                let v = self.zip(&x, &y, |s, x, y| {
                    let (x, y) = (s.un(o, x, 2 * e), s.un(o, y, 2 * e));
                    let r = s.op(B::Add, x, y);
                    let r = s.opk(B::Add, r, 1);
                    let r = s.opk(B::Shr, r, 1);
                    s.un(U::Trunc, r, e)
                });
                self.pon_e(t, &v);
            }
            _ if xo & 63 == 2 && xo < 1024 => {
                self.exige(e < 64 || self.w == 64, "sin asignar")?;
                let (x, y) = (self.elems(a, e), self.elems(b, e));
                let v = self.zip(&x, &y, |s, x, y| s.extremo(x, y, xo & 256 == 0, xo < 512));
                self.pon_e(t, &v);
            }
            1028 | 1092 | 1156 | 1220 | 1284 | 1348 | 1412 | 1668 => {
                self.exige(!matches!(xo, 1348 | 1412 | 1668) || self.w == 64, "sin asignar")?;
                self.logica_v([0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 7][(xo as usize - 1028) / 64], t, a, b);
            }
            4 | 68 | 132 | 196 | 260 | 324 | 388 | 1476 | 516 | 580 | 644 | 1732 | 772 | 836 | 900 | 964 => {
                self.exige(e < 64 || self.w == 64, "sin asignar")?;
                let (x, y) = (self.elems(a, e), self.elems(b, e));
                let v = self.zip(&x, &y, |s, x, y| {
                    let n = s.opk(B::And, y, e as u64 - 1);
                    match xo {
                        0..=196 => s.rota(x, n),
                        260..=388 | 1476 => s.op(B::Shl, x, n),
                        772..=964 => s.op(B::Sar, x, n),
                        _ => s.op(B::Shr, x, n),
                    }
                });
                self.pon_e(t, &v);
            }
            1036 | 1100 => {
                // Desplaza bytes enteros, tantos como indican los bits 3-6 del último byte.
                let n = self.mitad(b, 1);
                let n = self.opk(B::And, n, 0x78);
                let (x, y) = (self.mitad(a, 0), self.mitad(a, 1));
                let (ida, vuelta) = if xo == 1036 { (B::Shl, B::Shr) } else { (B::Shr, B::Shl) };
                // `cerca` recibe bits de `lejos`.
                let (cerca, lejos) = if xo == 1036 { (x, y) } else { (y, x) };
                let c = self.k(64, 64);
                let (m, l) = (self.op(B::Sub, c, n), self.op(B::Sub, n, c));
                let grande = self.op(B::Ult, n, c);
                let grande = self.not(grande);
                let (p, q) = (self.op(ida, cerca, n), self.op(vuelta, lejos, m));
                let p = self.op(B::Or, p, q);
                let q = self.op(ida, lejos, l);
                let p = self.si(grande, q, p);
                let z = self.k(0, 64);
                let q = self.op(ida, lejos, n);
                let q = self.si(grande, z, q);
                if xo == 1036 { self.pon_v(t, p, q) } else { self.pon_v(t, q, p) }
            }
            1796 | 1860 => {
                self.solo64()?;
                // Cada byte entra acompañado de su vecino.
                let (x, y) = (self.elems(a, 8), self.elems(b, 8));
                let z = self.k(0, 8);
                let v: Vec<Id> = (0..16).map(|i| {
                    let n = self.opk(B::And, y[i], 7);
                    let n = self.un(U::Zext, n, 16);
                    if xo == 1860 {
                        let p = self.junta(&[*x.get(i + 1).unwrap_or(&z), x[i]]);
                        let p = self.un(U::Trunc, p, 16);
                        let p = self.op(B::Shl, p, n);
                        let p = self.opk(B::Shr, p, 8);
                        self.un(U::Trunc, p, 8)
                    } else {
                        let p = self.junta(&[x[i], if i == 0 { z } else { x[i - 1] }]);
                        let p = self.un(U::Trunc, p, 16);
                        let p = self.op(B::Shr, p, n);
                        self.un(U::Trunc, p, 8)
                    }
                }).collect();
                self.pon_e(t, &v);
            }
            12 | 76 | 140 | 268 | 332 | 396 => {
                let (x, y) = (self.elems(a, e), self.elems(b, e));
                let c = x.len() / 2;
                let i = if xo < 256 { 0 } else { c };
                let v: Vec<Id> = (i..i + c).flat_map(|j| [x[j], y[j]]).collect();
                self.pon_e(t, &v);
            }
            1676 | 1932 => {
                self.solo64()?;
                let (x, y) = (self.elems(a, 32), self.elems(b, 32));
                let i = (xo == 1676) as usize;
                self.pon_e(t, &[x[i], y[i], x[i + 2], y[i + 2]]);
            }
            524 | 588 | 652 => {
                let x = self.elems(b, e);
                self.exige((self.ra() as usize) < x.len(), "campo reservado")?;
                let v = vec![x[self.ra() as usize]; x.len()];
                self.pon_e(t, &v);
            }
            780 | 844 | 908 => {
                self.exige(self.rb() == 0, "campo reservado")?;
                let i = self.cs(20, 16) as u64;
                let x = self.k(i, e);
                self.pon_e(t, &vec![x; 128 / e as usize]);
            }
            14 | 78 | 1102 | 142 | 206 | 1230 | 270 | 334 | 1358 | 398 | 462 | 1486 => {
                let g = match xo { 14 | 142 | 270 | 398 => 16, 78 | 206 | 334 | 462 => 32, _ => 64 };
                self.exige(g < 64 || self.w == 64, "sin asignar")?;
                // Con módulo, de sin signo a sin signo, de con signo a sin signo y de con signo a con signo.
                let modo = match xo { 14 | 78 | 1102 => None, 142 | 206 | 1230 => Some((false, false)), 270 | 334 | 1358 => Some((true, false)), _ => Some((true, true)) };
                let x = [self.elems(a, g), self.elems(b, g)].concat();
                let v: Vec<Id> = x.into_iter().map(|x| match modo { None => self.un(U::Trunc, x, g / 2), Some((de, a)) => self.estrecha(x, de, a) }).collect();
                self.pon_e(t, &v);
            }
            526 | 590 | 1614 | 654 | 718 | 1742 => {
                self.exige(self.ra() == 0, "campo reservado")?;
                let g = match xo { 526 | 654 => 8, 590 | 718 => 16, _ => 32 };
                self.exige(g < 32 || self.w == 64, "sin asignar")?;
                let x = self.elems(b, g);
                let i = if matches!(xo, 526 | 590 | 1614) { 0 } else { x.len() / 2 };
                let v: Vec<Id> = x[i..i + x.len() / 2].iter().map(|x| self.un(U::Sext, *x, 2 * g)).collect();
                self.pon_e(t, &v);
            }
            8 | 72 | 136 | 264 | 328 | 392 | 520 | 584 | 648 | 776 | 840 | 904 => {
                self.exige(e < 32 || self.w == 64, "sin asignar")?;
                let (x, y) = (self.elems(a, e), self.elems(b, e));
                let o = if xo & 256 == 0 { U::Zext } else { U::Sext };
                let impar = (xo < 512) as usize;
                let v: Vec<Id> = (0..x.len() / 2).map(|i| {
                    let (x, y) = (self.un(o, x[2 * i + impar], 2 * e), self.un(o, y[2 * i + impar], 2 * e));
                    self.op(B::Mul, x, y)
                }).collect();
                self.pon_e(t, &v);
            }
            1794 | 1858 | 1922 | 1986 | 1795 | 1859 | 1923 | 1987 => {
                self.solo64()?;
                self.exige(self.ra() == 0, "campo reservado")?;
                let x = self.elems(b, e);
                let v: Vec<Id> = x.into_iter().map(|x| self.un(if xo & 1 == 0 { U::Clz } else { U::Popcnt }, x, e)).collect();
                self.pon_e(t, &v);
            }
            1538 if self.w == 64 && self.ra() < 2 => {
                // Bytes seguidos, desde un extremo, con el último bit a 0.
                let mut x = self.elems(b, 8);
                if self.ra() == 0 { x.reverse(); }
                let mut v = self.k(16, 32);
                // El último en decidir es el extremo.
                for (i, b) in x.into_iter().enumerate() {
                    let c = self.un(U::Trunc, b, 1);
                    let n = self.k(15 - i as u64, 32);
                    v = self.si(c, n, v);
                }
                self.pon_r(self.rt(), v);
            }
            1292 => {
                self.solo64()?;
                self.exige(self.ra() == 0, "campo reservado")?;
                for m in 0..2 {
                    // Traspone cada matriz de 8 por 8 bits.
                    let mut x = self.mitad(b, m);
                    for (n, k) in [(7, 0x00aa_00aa_00aa_00aa), (14, 0x0000_cccc_0000_cccc), (28, 0xf0f0_f0f0)] {
                        let y = self.opk(B::Shr, x, n);
                        let y = self.op(B::Xor, x, y);
                        let y = self.opk(B::And, y, k);
                        let z = self.opk(B::Shl, y, n);
                        x = self.op(B::Xor, x, y);
                        x = self.op(B::Xor, x, z);
                    }
                    self.pon(vsr(t, m), x);
                }
            }
            1356 => {
                self.solo64()?;
                let (x, y, i) = (self.mitad(a, 0), self.mitad(a, 1), self.elems(b, 8));
                let v: Vec<Id> = i.into_iter().rev().map(|i| {
                    let (n, s, f) = (self.opk(B::And, i, 63), self.opk(B::Shr, i, 6), self.opk(B::Shr, i, 7));
                    let (s, f) = (self.un(U::Trunc, s, 1), self.un(U::Trunc, f, 1));
                    let n = self.opk(B::Xor, n, 63);
                    let n = self.un(U::Zext, n, 64);
                    let p = self.si(s, y, x);
                    let p = self.op(B::Shr, p, n);
                    let p = self.un(U::Trunc, p, 1);
                    let z = self.k(0, 1);
                    self.si(f, z, p)
                }).collect();
                let (v, z) = (self.junta(&v), self.k(0, 64));
                self.pon_v(t, v, z);
            }
            452 | 708 => return self.no("desplazamiento de bits de un vector: indefinido si sus bytes difieren"),
            1288 | 1289 | 1352 | 1353 | 1480 | 1666 | 1730 | 1032 | 1096 | 1160 | 1224 => return self.no("criptografía"),
            1540 | 1604 => return self.no("estado de AltiVec"),
            _ => return self.no("operación de AltiVec no implementada"),
        }
        Ok(())
    }
    /// CR6: todos ciertos, 0, ninguno, 0.
    fn registra_v(&mut self, r: [Id; 2]) {
        let (y, o) = (self.op(B::And, r[0], r[1]), self.op(B::Or, r[0], r[1]));
        let (y, o, z) = (self.opk(B::Eq, y, u64::MAX), self.cero(o), self.k(0, 1));
        self.campo(6, [y, z, o, z]);
    }
    /// 0 and, 1 andc, 2 or, 3 xor, 4 nor, 5 orc, 6 nand, 7 eqv.
    fn logica_v(&mut self, o: usize, t: u32, a: u32, b: u32) {
        let r = [0, 1].map(|m| {
            let (x, y) = (self.mitad(a, m), self.mitad(b, m));
            let y = if o == 1 || o == 5 { self.not(y) } else { y };
            let v = self.op(match o { 0 | 1 | 6 => B::And, 2 | 4 | 5 => B::Or, _ => B::Xor }, x, y);
            if matches!(o, 4 | 6 | 7) { self.not(v) } else { v }
        });
        self.pon_v(t, r[0], r[1]);
    }
    fn elige(&mut self, t: u32, a: u32, b: u32, c: u32) {
        let r = [0, 1].map(|m| {
            let (x, y, z) = (self.mitad(a, m), self.mitad(b, m), self.mitad(c, m));
            let y = self.op(B::And, y, z);
            let z = self.not(z);
            let x = self.op(B::And, x, z);
            self.op(B::Or, x, y)
        });
        self.pon_v(t, r[0], r[1]);
    }
    /// Cada byte de `i` elige uno de los 32 de `f`; `al_reves` cuenta desde el final.
    fn tabla(&mut self, t: u32, f: [Id; 4], i: &[Id], al_reves: bool) {
        let v: Vec<Id> = i.iter().map(|i| {
            let i = self.opk(B::And, *i, 31);
            let i = if al_reves { self.opk(B::Xor, i, 31) } else { i };
            let bit = [3, 4].map(|n| { let x = self.opk(B::Shr, i, n); self.un(U::Trunc, x, 1) });
            let (p, q) = (self.si(bit[0], f[1], f[0]), self.si(bit[0], f[3], f[2]));
            let p = self.si(bit[1], q, p);
            let n = self.opk(B::And, i, 7);
            let n = self.opk(B::Xor, n, 7);
            let n = self.opk(B::Shl, n, 3);
            let n = self.un(U::Zext, n, 64);
            let p = self.op(B::Shr, p, n);
            self.un(U::Trunc, p, 8)
        }).collect();
        self.pon_e(t, &v);
    }

    // ---- VSX ----
    pub(super) fn vsx(&mut self) -> R<()> {
        use Redondeo::*;
        let t = self.rt() | (self.b(0) as u32) << 5;
        let a = self.ra() | (self.b(2) as u32) << 5;
        let b = self.rb() | (self.b(1) as u32) << 5;
        if self.c(5, 4) == 3 {
            let c = self.c(10, 6) | (self.b(3) as u32) << 5;
            self.elige(t, a, b, c);
            return Ok(());
        }
        let xo = self.c(10, 3);
        // Permutaciones con un campo de 2 bits.
        if !self.b(10) && xo & 31 == 10 {
            let (x, y) = (self.mitad(a, self.c(9, 9)), self.mitad(b, self.c(8, 8)));
            self.pon_v(t, x, y);
            return Ok(());
        }
        if !self.b(10) && xo & 31 == 2 {
            let v = [self.elems(a, 32), self.elems(b, 32)].concat();
            let n = self.c(9, 8) as usize;
            self.pon_e(t, &v[n..n + 4]);
            return Ok(());
        }
        // Aritmética: bits 5 (doble) y 6 (vectorial).
        if let Some((o, m)) = match xo & !0x60 {
            0 => Some((0, false)), 8 => Some((1, false)), 16 => Some((2, false)), 24 => Some((3, false)),
            1 => Some((4, false)), 9 => Some((4, true)), 17 => Some((5, false)), 25 => Some((5, true)),
            129 => Some((6, false)), 137 => Some((6, true)), 145 => Some((7, false)), 153 => Some((7, true)),
            _ => None,
        } {
            let (d, vec) = (xo & 32 != 0, xo & 64 != 0);
            // A: a * b + t; M: a * t + b.
            let ops = |x: Id, y: Id, z: Id| if o < 4 { (x, y, y) } else if m { (x, y, z) } else { (x, z, y) };
            if !vec {
                let (x, y, z) = (self.mitad(a, 0), self.mitad(b, 0), self.mitad(t, 0));
                let (p, q, r) = ops(x, y, z);
                let v = self.opera_en(d, o, p, q, r);
                self.pon_f(t, v);
            } else {
                let e = if d { 64 } else { 32 };
                let (x, y, z) = (self.elems(a, e), self.elems(b, e), self.elems(t, e));
                let v: Vec<Id> = (0..x.len()).map(|i| { let (p, q, r) = ops(x[i], y[i], z[i]); self.opera(o, p, q, r) }).collect();
                self.pon_e(t, &v);
            }
            return Ok(());
        }
        // Comparaciones de vectores, con Rc en el bit 10.
        if let 67 | 75 | 83 | 99 | 107 | 115 = xo & 127 {
            let e = if xo & 32 != 0 { 64 } else { 32 };
            let (x, y) = (self.elems(a, e), self.elems(b, e));
            let v = self.zip(&x, &y, |s, x, y| {
                let c = match xo & 24 {
                    0 => s.op(B::FEq, x, y),
                    8 => s.op(B::FLt, y, x),
                    _ => { let (p, q) = (s.op(B::FLt, y, x), s.op(B::FEq, x, y)); s.op(B::Or, p, q) }
                };
                s.masca(c, e)
            });
            let r = self.une(&v);
            self.pon_v(t, r[0], r[1]);
            if self.b(10) { self.registra_v(r); }
            return Ok(());
        }
        match xo {
            35 | 43 => {
                self.exige(self.rt() & 3 == 0 && !self.b(0), "campo reservado")?;
                let (x, y) = (self.mitad(a, 0), self.mitad(b, 0));
                self.compara_f(self.rt() >> 2, x, y);
                return Ok(());
            }
            160 | 168 => {
                let (x, y) = (self.mitad(a, 0), self.mitad(b, 0));
                let v = self.fextremo(x, y, xo == 160, true);
                self.pon_f(t, v);
                return Ok(());
            }
            176 => { let (x, y) = (self.mitad(a, 0), self.mitad(b, 0)); let v = self.copia_signo(x, y); self.pon_f(t, v); return Ok(()) }
            192 | 200 | 224 | 232 | 208 | 240 => {
                let e = if xo & 32 != 0 { 64 } else { 32 };
                let (x, y) = (self.elems(a, e), self.elems(b, e));
                let v = self.zip(&x, &y, |s, x, y| if xo & 16 != 0 { s.copia_signo(x, y) } else { s.fextremo(x, y, xo & 8 == 0, true) });
                self.pon_e(t, &v);
                return Ok(());
            }
            130 | 138 | 146 | 154 | 162 | 170 | 178 | 186 => { self.logica_v([0, 1, 2, 3, 4, 5, 6, 7][(xo as usize - 130) / 8], t, a, b); return Ok(()) }
            18 | 50 => {
                let (x, y) = (self.elems(a, 32), self.elems(b, 32));
                let i = if xo == 18 { 0 } else { 2 };
                self.pon_e(t, &[x[i], y[i], x[i + 1], y[i + 1]]);
                return Ok(());
            }
            26 | 58 => {
                let f = [self.mitad(a, 0), self.mitad(a, 1), self.mitad(t, 0), self.mitad(t, 1)];
                let i = self.elems(b, 8);
                self.tabla(t, f, &i, xo == 58);
                return Ok(());
            }
            _ => {}
        }
        let (xo, ra) = (self.c(10, 2), self.ra());
        if xo == 180 {
            self.exige(ra >> 3 == 0 && !self.b(1), "sin asignar")?;
            let x = self.k(self.c(18, 11) as u64, 8);
            self.pon_e(t, &[x; 16]);
            return Ok(());
        }
        if xo == 164 {
            self.exige(ra < 4, "campo reservado")?;
            let x = self.elems(b, 32)[ra as usize];
            self.pon_e(t, &[x; 4]);
            return Ok(());
        }
        if xo == 475 {
            let e = match ra { 7 => 16, 15 => 32, 23 | 31 => 64, _ => return self.no("operación de VSX no implementada") };
            let (x, y) = (self.mitad(b, 0), self.mitad(b, 1));
            let (x, y) = (self.intercambia(x, 8, e), self.intercambia(y, 8, e));
            if ra == 31 { self.pon_v(t, y, x) } else { self.pon_v(t, x, y) }
            return Ok(());
        }
        self.exige(ra == 0, "operación de VSX no implementada")?;
        // Escalares.
        let x = self.mitad(b, 0);
        let modos = [(73, Lejos), (89, Cero), (105, Arriba), (121, Abajo), (107, Par)];
        let v = match xo {
            265 | 281 => { let v = self.un(U::FConv, x, 32); if xo == 281 { Some(self.un(U::FConv, v, 64)) } else { return self.simple_en(t, v) } }
            267 => { let v = self.a_simple(x); return self.simple_en(t, v) }
            329 => { let v = self.opk(B::Shr, x, 32); let v = self.un(U::Trunc, v, 32); Some(self.un(U::FConv, v, 64)) }
            331 => { let v = self.opk(B::Shr, x, 32); let v = self.un(U::Trunc, v, 32); Some(self.a_doble(v)) }
            344 | 328 => Some(self.a_int(x, 64, xo == 344, Cero)),
            88 | 72 => {
                let v = self.a_int(x, 32, xo == 88, Cero);
                let i = self.indef(32);
                Some(self.junta(&[v, i]))
            }
            376 | 360 => Some(self.de_entero(x, 64, xo == 376)),
            312 | 296 => { let v = self.de_entero(x, 32, xo == 312); Some(self.un(U::FConv, v, 64)) }
            345 => Some(self.fabs(x)),
            361 => { let v = self.fabs(x); Some(self.fneg(v)) }
            377 => Some(self.fneg(x)),
            75 => Some(self.un(U::FSqrt, x, 64)),
            11 => { let v = self.un(U::FConv, x, 32); let v = self.un(U::FSqrt, v, 32); Some(self.un(U::FConv, v, 64)) }
            _ => modos.iter().find(|m| m.0 == xo).map(|m| m.1).map(|m| self.redondea(x, m)),
        };
        if let Some(v) = v {
            self.pon_f(t, v);
            return Ok(());
        }
        // Elemento a elemento: ancho de origen y operación.
        let e = match xo { 473 | 489 | 505 | 203 | 201 | 217 | 233 | 249 | 235 | 504 | 488 | 472 | 456 | 216 | 200 | 393 => 64, _ => 32 };
        let x = self.elems(b, e);
        let mut v = vec![];
        for (i, x) in x.into_iter().enumerate() {
            let y = match xo {
                473 | 409 => self.fabs(x),
                489 | 425 => { let v = self.fabs(x); self.fneg(v) }
                505 | 441 => self.fneg(x),
                203 | 139 => self.un(U::FSqrt, x, e),
                201 | 137 => self.redondea(x, Lejos),
                217 | 153 => self.redondea(x, Cero),
                233 | 169 => self.redondea(x, Arriba),
                249 | 185 => self.redondea(x, Abajo),
                235 | 171 => self.redondea(x, Par),
                504 | 488 => self.de_entero(x, 64, xo == 504),
                184 | 168 => self.de_entero(x, 32, xo == 184),
                472 | 456 => self.a_int(x, 64, xo == 472, Cero),
                152 | 136 => self.a_int(x, 32, xo == 152, Cero),
                // Entre anchos distintos, el elemento de 32 bits es el primero de cada mitad.
                248 | 232 if i & 1 == 0 => self.de_entero(x, 64, xo == 248),
                457 if i & 1 == 0 => self.un(U::FConv, x, 64),
                248 | 232 | 457 => continue,
                216 | 200 | 393 => {
                    let v = if xo == 393 { self.un(U::FConv, x, 32) } else { self.a_int(x, 32, xo == 216, Cero) };
                    let i = self.indef(32);
                    self.junta(&[i, v])
                }
                _ => return self.no("operación de VSX no implementada"),
            };
            v.push(y);
        }
        self.pon_e(t, &v);
        Ok(())
    }
    /// Un simple en el primer elemento; el resto queda sin definir.
    fn simple_en(&mut self, t: u32, v: Id) -> R<()> {
        let i = self.indef(32);
        let v = self.junta(&[i, v]);
        self.pon_f(t, v);
        Ok(())
    }
}
