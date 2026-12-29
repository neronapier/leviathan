//! Vectores (NEON). Las operaciones enteras coinciden con las de ARM64: se escribe la instrucción
//! equivalente sobre v0-v2 y estos se hacen corresponder con los registros D. Las reales son propias,
//! porque aquí aplastan los subnormales al entrar y al salir.
use super::*;

const MIN: u64 = 0x0080_0000;

impl A<'_> {
    fn nd(&self) -> u32 { self.c(22, 22) << 4 | self.c(15, 12) }
    fn nn(&self) -> u32 { self.c(7, 7) << 4 | self.c(19, 16) }
    fn nm(&self) -> u32 { self.c(5, 5) << 4 | self.c(3, 0) }
    /// Traduce la instrucción de ARM64 `q`, con los registros dados (número de D y si es Q) como v0, v1 y v2.
    fn como64(&mut self, q: u32, r: [(u32, bool); 3]) -> R<()> {
        for (n, q) in r {
            self.exige(!q || n & 1 == 0, "registro Q impar")?;
        }
        let p = self.p;
        self.t.mapa = Some(r.map(|(n, q)| [d(n), d(n + q as u32)]));
        self.t.p = q | 2 << 16 | 1 << 5;
        let v = self.t.simd_o_real();
        self.t.p = p;
        self.t.mapa = None;
        v.map_err(|e| NoSoportada(p, e.1))
    }

    pub(super) fn neon_datos(&mut self) -> R<()> {
        if !self.b(23) {
            return self.tres_iguales32();
        }
        if self.b(4) {
            return if self.b(7) || self.c(21, 19) != 0 { self.por_inmediato32() } else { self.inmediato32() };
        }
        if self.c(21, 20) != 3 {
            return if self.b(6) { self.por_escalar() } else { self.tres_distintos32() };
        }
        if !self.b(24) {
            return self.vext();
        }
        match self.c(11, 8) {
            0..=7 => self.dos_registros32(),
            8..=11 => self.vtbl(),
            12 if !self.b(7) => self.vdup(),
            _ => self.no("sin asignar"),
        }
    }
    fn tres_iguales32(&mut self) -> R<()> {
        let (u, sz, o, b, q) = (self.b(24), self.c(21, 20), self.c(11, 8), self.b(4), self.b(6));
        let (vd, vn, vm) = (self.nd(), self.nn(), self.nm());
        if o >= 12 {
            return self.tres_iguales_f32();
        }
        let op = o << 1 | b as u32;
        let ok = match (op, u) {
            // Con elementos de 64 bits solo hay sumas, restas y desplazamientos.
            (1 | 3 | 5 | 8..=11 | 16, _) => true,
            (19, true) => sz == 0,
            (22, _) => sz == 1 || sz == 2,
            (20 | 21, _) | (23, false) => sz != 3 && !q,
            (23, true) => false,
            _ => sz != 3,
        };
        self.exige(ok, "sin asignar")?;
        // Los desplazamientos por registro llevan los operandos al revés.
        let (n, m) = if matches!(op, 8..=11) { (vm, vn) } else { (vn, vm) };
        // Un solo elemento de 64 bits es la forma escalar.
        let esc = (sz == 3 && !q && op != 3) as u32;
        let w = 0x0e20_0400 | esc << 30 | esc << 28 | ((q as u32) << 30) | (u as u32) << 29 | sz << 22 | op << 11;
        self.como64(w, [(vd, q), (n, q), (m, q)])
    }
    fn por_inmediato32(&mut self) -> R<()> {
        let (u, o, l, q, imm) = (self.b(24), self.c(11, 8), self.b(7), self.b(6), self.c(21, 16));
        let (vd, vm) = (self.nd(), self.nm());
        let im = (l as u32) << 22 | imm << 16;
        if o < 8 {
            self.exige(u || !matches!(o, 4 | 6), "sin asignar")?;
            let esc = (l && !q) as u32;
            // El campo de v2 forma parte del inmediato: no se puede usar.
            let w = 0x0f00_0400 | esc << 30 | esc << 28 | (q as u32) << 30 | (u as u32) << 29 | im | (o << 1) << 11;
            return self.como64_imm(w, [(vd, q), (vm, q)]);
        }
        self.exige(!l, "sin asignar")?;
        match o {
            8 | 9 => {
                let w = 0x0f00_0400 | (u as u32) << 29 | im | (o << 1 | q as u32) << 11;
                self.como64_imm(w, [(vd, false), (vm, true)])
            }
            10 => {
                self.exige(!q, "sin asignar")?;
                self.como64_imm(0x0f00_0400 | (u as u32) << 29 | im | 20 << 11, [(vd, true), (vm, false)])
            }
            14 | 15 => {
                self.exige(imm >= 32, "media precisión")?;
                let op = if o == 14 { 28 } else { 31 };
                self.como64_imm(0x0f00_0400 | (q as u32) << 30 | (u as u32) << 29 | im | op << 11, [(vd, q), (vm, q)])
            }
            _ => self.no("sin asignar"),
        }
    }
    fn como64_imm(&mut self, q: u32, r: [(u32, bool); 2]) -> R<()> {
        for (n, q) in r {
            self.exige(!q || n & 1 == 0, "registro Q impar")?;
        }
        let p = self.p;
        let m = r.map(|(n, q)| [d(n), d(n + q as u32)]);
        self.t.mapa = Some([m[0], m[1], m[1]]);
        self.t.p = q | 1 << 5;
        let v = self.t.simd_o_real();
        self.t.p = p;
        self.t.mapa = None;
        v.map_err(|e| NoSoportada(p, e.1))
    }
    fn inmediato32(&mut self) -> R<()> {
        let (cm, op, q) = (self.c(11, 8), self.c(5, 5), self.b(6));
        self.exige(cm != 15 || op == 0, "sin asignar")?;
        let i = self.c(24, 24) << 7 | self.c(18, 16) << 4 | self.c(3, 0);
        let w = 0x0f00_0400 | (q as u32) << 30 | op << 29 | (i >> 5) << 16 | cm << 12 | (i & 31) << 5;
        let vd = self.nd();
        self.exige(!q || vd & 1 == 0, "registro Q impar")?;
        let p = self.p;
        self.t.mapa = Some([[d(vd), d(vd + q as u32)]; 3]);
        self.t.p = w;
        let v = self.t.simd_o_real();
        self.t.p = p;
        self.t.mapa = None;
        v.map_err(|e| NoSoportada(p, e.1))
    }
    fn tres_distintos32(&mut self) -> R<()> {
        let (u, sz, o) = (self.b(24), self.c(21, 20), self.c(11, 8));
        self.exige(o != 15 && !(u && matches!(o, 9 | 11 | 13 | 14)), "sin asignar")?;
        self.exige(!matches!(o, 9 | 11 | 13) || sz != 0, "sin asignar")?;
        self.exige(o != 14 || sz == 0, "criptografía o sin asignar")?;
        // 1 y 3 son anchas (Q, Q, D); 4 y 6, estrechas (D, Q, Q); las demás, largas (Q, D, D).
        let (qd, qn, qm) = match o { 1 | 3 => (true, true, false), 4 | 6 => (false, true, true), _ => (true, false, false) };
        self.como64(0x0e20_0000 | (u as u32) << 29 | sz << 22 | o << 12, [(self.nd(), qd), (self.nn(), qn), (self.nm(), qm)])
    }
    /// Operaciones con un elemento de un registro.
    fn por_escalar(&mut self) -> R<()> {
        let (sz, o, alto) = (self.c(21, 20), self.c(11, 8), self.b(24));
        self.exige(sz == 1 || sz == 2, "sin asignar")?;
        let (vm, i) = if sz == 1 { (self.c(2, 0), self.c(5, 5) << 1 | self.c(3, 3)) } else { (self.c(3, 0), self.c(5, 5)) };
        let (vd, vn) = (self.nd(), self.nn());
        if matches!(o, 1 | 5 | 9) {
            self.exige(sz == 2, "media precisión")?;
            self.exige(!alto || (vd | vn) & 1 == 0, "registro Q impar")?;
            let v = self.g.reg(d(vm));
            let b = self.parte(v, 32 * i as u64, 32);
            let m = if alto { 4 } else { 2 };
            let r = (0..m).map(|j| {
                let a = self.e(vn, j);
                let p = self.mulf(a, b);
                match o { 9 => p, _ => { let c = self.e(vd, j); self.sumf(c, p, o == 5) } }
            }).collect::<Vec<_>>();
            self.pon_es(vd, &r);
            return Ok(());
        }
        // Código de ARM64, U, y si es larga.
        let (op, u, larga) = match o {
            0 => (0, true, false),
            4 => (4, true, false),
            8 => (8, false, false),
            2 | 6 | 10 => (o, alto, true),
            3 | 7 | 11 => { self.exige(!alto, "sin asignar")?; (o, false, true) }
            12 | 13 => (o, false, false),
            _ => return self.no("extensiones SIMD"),
        };
        // H:L:M es el índice con 16 bits, y H:L con 32.
        let (h, l, m) = if sz == 1 { (0, i >> 1, i & 1) } else { (0, i, 0) };
        let q = !larga && alto;
        let w = 0x0f00_0000 | (q as u32) << 30 | (u as u32) << 29 | sz << 22 | l << 21 | m << 20 | op << 12 | h << 11;
        self.como64(w, [(vd, q || larga), (vn, q), (vm, false)])
    }
    fn vext(&mut self) -> R<()> {
        let (q, i) = (self.b(6), self.c(11, 8));
        self.exige(q || i < 8, "sin asignar")?;
        self.como64(0x2e00_0000 | (q as u32) << 30 | i << 11, [(self.nd(), q), (self.nn(), q), (self.nm(), q)])
    }
    fn vdup(&mut self) -> R<()> {
        let (i, q, vd) = (self.c(19, 16), self.b(6), self.nd());
        self.exige(i & 7 != 0, "sin asignar")?;
        self.exige(!q || vd & 1 == 0, "registro Q impar")?;
        let e = 8 << i.trailing_zeros();
        let vm = self.nm();
        let v = self.g.reg(d(vm));
        let v = self.parte(v, ((i >> (i.trailing_zeros() + 1)) * e) as u64, e as u8);
        let v = self.repite(v);
        for j in 0..=q as u32 {
            self.pon(d(vd + j), v);
        }
        Ok(())
    }
    fn vtbl(&mut self) -> R<()> {
        let (vd, vn, n, conserva) = (self.nd(), self.nn(), self.c(9, 8) + 1, self.b(6));
        self.exige(vn + n <= 32, "lista fuera de rango")?;
        let vm = self.nm();
        let (mm, ant) = (self.g.reg(d(vm)), self.g.reg(d(vd)));
        let mut r = vec![];
        for j in 0..8 {
            let i = self.parte(mm, 8 * j, 8);
            let z = self.g.un(U::Zext, i, 64);
            let k = self.opk(B::And, z, 7);
            let k = self.opk(B::Shl, k, 3);
            let mut v = if conserva { self.parte(ant, 8 * j, 8) } else { self.k(0, 8) };
            let cual = self.opk(B::Shr, z, 3);
            for t in 0..n {
                let x = self.g.reg(d(vn + t));
                let x = self.op(B::Shr, x, k);
                let x = self.g.un(U::Trunc, x, 8);
                let c = self.opk(B::Eq, cual, t as u64);
                v = self.g.si(c, x, v);
            }
            r.push(v);
        }
        let v = self.junta(&r);
        self.pon(d(vd), v);
        Ok(())
    }
    fn dos_registros32(&mut self) -> R<()> {
        let (sz, o1, o2, q) = (self.c(19, 18), self.c(17, 16), self.c(10, 7), self.b(6));
        let (vd, vm) = (self.nd(), self.nm());
        let igual = |s: &mut Self, u: u32, op: u32| {
            s.exige(sz != 3, "sin asignar")?;
            s.como64_dos(0x0e20_0800 | (q as u32) << 30 | u << 29 | sz << 22 | op << 12, vd, q, vm, q)
        };
        match (o1, o2) {
            (0, 0) => igual(self, 0, 0),
            (0, 1) => igual(self, 1, 0),
            (0, 2) => igual(self, 0, 1),
            (0, 4 | 5) => igual(self, o2 & 1, 2),
            (0, 8 | 9) => igual(self, o2 & 1, 4),
            (0, 10 | 11) => { self.exige(sz == 0, "sin asignar")?; igual(self, o2 & 1, 5) }
            (0, 12 | 13) => igual(self, o2 & 1, 6),
            (0, 14 | 15) => igual(self, o2 & 1, 7),
            (1, 0..=4) => igual(self, o2 & 1, 8 + o2 / 2),
            (1, 6 | 7) => igual(self, o2 & 1, 11),
            (1, 8..=15) => self.dos_reales(o2 & 7, q),
            (2, 0) => {
                self.exige(sz == 0, "sin asignar")?;
                self.exige(!q || (vd | vm) & 1 == 0, "registro Q impar")?;
                for j in 0..=q as u32 {
                    let (a, b) = (self.g.reg(d(vd + j)), self.g.reg(d(vm + j)));
                    self.pon(d(vd + j), b);
                    self.pon(d(vm + j), a);
                }
                Ok(())
            }
            (2, 1..=3) => self.entrelaza(o2, sz, q),
            // Estrechas: de Q a D.
            (2, 4 | 5) => {
                self.exige(sz != 3, "sin asignar")?;
                let (u, op) = match (o2, q) { (4, false) => (0, 18), (4, true) => (1, 18), (_, q) => (q as u32, 20) };
                self.como64_dos(0x0e20_0800 | u << 29 | sz << 22 | op << 12, vd, false, vm, true)
            }
            (2, 6) if !q => {
                self.exige(sz != 3, "sin asignar")?;
                self.como64_dos(0x2e20_0800 | sz << 22 | 19 << 12, vd, true, vm, false)
            }
            (3, 12..=15) if sz == 2 => {
                let u = o2 & 1;
                let (alto, op) = if o2 < 14 { (0, 29) } else { (1, 27) };
                self.como64_dos(0x0e20_0800 | (q as u32) << 30 | u << 29 | alto << 23 | op << 12, vd, q, vm, q)
            }
            (3, 8..=11) => self.no("estimaciones recíprocas"),
            _ => self.no("criptografía, media precisión o sin asignar"),
        }
    }
    fn como64_dos(&mut self, w: u32, vd: u32, qd: bool, vm: u32, qm: bool) -> R<()> {
        self.como64_imm(w, [(vd, qd), (vm, qm)])
    }
    /// VTRN, VUZP y VZIP: cambian los dos registros.
    fn entrelaza(&mut self, o: u32, sz: u32, q: bool) -> R<()> {
        let (vd, vm) = (self.nd(), self.nm());
        self.exige(sz != 3 && (o == 1 || q || sz != 2), "sin asignar")?;
        self.exige(vd != vm, "mismo destino dos veces")?;
        self.exige(!q || (vd | vm) & 1 == 0, "registro Q impar")?;
        let e = 8u8 << sz;
        let lee = |s: &mut Self, n: u32| (0..=q as u32).flat_map(|j| { let v = s.g.reg(d(n + j)); (0..64 / e as u64).map(|i| s.parte(v, i * e as u64, e)).collect::<Vec<_>>() }).collect::<Vec<_>>();
        let (a, b) = (lee(self, vd), lee(self, vm));
        let n = a.len();
        let (mut x, mut y) = (a.clone(), b.clone());
        match o {
            1 => for i in (0..n).step_by(2) { x[i + 1] = b[i]; y[i] = a[i + 1]; },
            2 => {
                let t: Vec<Id> = a.iter().chain(&b).copied().collect();
                for i in 0..n { x[i] = t[2 * i]; y[i] = t[2 * i + 1]; }
            }
            _ => {
                let t: Vec<Id> = (0..n).flat_map(|i| [a[i], b[i]]).collect();
                x.copy_from_slice(&t[..n]);
                y.copy_from_slice(&t[n..]);
            }
        }
        self.pon_es(vd, &x);
        self.pon_es(vm, &y);
        Ok(())
    }

    // ---- Reales de 32 bits ----
    /// Elemento `j` de 32 bits a partir de d(n).
    fn e(&mut self, n: u32, j: u32) -> Id {
        let v = self.g.reg(d(n + j / 2));
        self.parte(v, 32 * (j as u64 & 1), 32)
    }
    fn pon_es(&mut self, n: u32, v: &[Id]) {
        let m = 64 / self.g.w(v[0]) as usize;
        for (j, x) in v.chunks(m).enumerate() {
            let x = self.junta(x);
            self.pon(d(n + j as u32), x);
        }
    }
    /// Un subnormal pasa a ser cero de su signo.
    fn aplasta(&mut self, a: Id) -> Id {
        let (x, s) = (self.opk(B::And, a, 0x7f80_0000), self.opk(B::And, a, 0x8000_0000));
        let c = self.cero(x);
        self.g.si(c, s, a)
    }
    /// Un resultado subnormal de una suma siempre es exacto.
    fn sumf(&mut self, a: Id, b: Id, resta: bool) -> Id {
        let (a, b) = (self.aplasta(a), self.aplasta(b));
        let r = self.op(if resta { B::FSub } else { B::FAdd }, a, b);
        self.aplasta(r)
    }
    /// El producto exacto cabe en 64 bits: decide si era menor que el mínimo normal antes de redondear.
    fn mulf(&mut self, a: Id, b: Id) -> Id {
        let (a, b) = (self.aplasta(a), self.aplasta(b));
        let r = self.op(B::FMul, a, b);
        let (x, y) = (self.g.un(U::FConv, a, 64), self.g.un(U::FConv, b, 64));
        let p = self.op(B::FMul, x, y);
        self.aplasta_si_menor(r, p)
    }
    fn aplasta_si_menor(&mut self, r: Id, exacto: Id) -> Id {
        let (p, m) = (self.fabs(exacto), self.k(f64::from(f32::from_bits(MIN as u32)).to_bits(), 64));
        let (c, s) = (self.op(B::FLt, p, m), self.opk(B::And, r, 0x8000_0000));
        self.g.si(c, s, r)
    }
    /// a * b + c con un solo redondeo.
    fn fmaf(&mut self, a: Id, b: Id, c: Id) -> Id {
        let (a, b, c) = (self.aplasta(a), self.aplasta(b), self.aplasta(c));
        let r = self.fma(a, b, c);
        let (x, y, z) = (self.g.un(U::FConv, a, 64), self.g.un(U::FConv, b, 64), self.g.un(U::FConv, c, 64));
        // El producto es exacto; de la suma se calcula también el error.
        let p = self.op(B::FMul, x, y);
        let s = self.op(B::FAdd, p, z);
        let t = self.op(B::FSub, s, p);
        let u = self.op(B::FSub, s, t);
        let (e1, e2) = (self.op(B::FSub, p, u), self.op(B::FSub, z, t));
        let e = self.op(B::FAdd, e1, e2);
        let v = self.aplasta_si_menor(r, s);
        // Justo en el mínimo normal, decide el signo del error.
        let (q, m) = (self.fabs(s), self.k(f64::from(f32::from_bits(MIN as u32)).to_bits(), 64));
        let justo = self.op(B::Eq, q, m);
        let cero = self.k(0, 64);
        let (en, ep, sn) = (self.op(B::FLt, e, cero), self.op(B::FLt, cero, e), self.neg1(s));
        let menos = self.g.si(sn, ep, en);
        let c = self.op(B::And, justo, menos);
        let k = self.opk(B::And, r, 0x8000_0000);
        self.g.si(c, k, v)
    }
    fn tres_iguales_f32(&mut self) -> R<()> {
        let (u, alto, o, b, q) = (self.b(24), self.b(21), self.c(11, 8), self.b(4), self.b(6));
        let (vd, vn, vm) = (self.nd(), self.nn(), self.nm());
        self.exige(o != 12 || b && !u, "criptografía o extensiones SIMD")?;
        self.exige(!self.b(20), "media precisión o sin asignar")?;
        self.exige(!q || (vd | vn | vm) & 1 == 0, "registro Q impar")?;
        let m = if q { 4 } else { 2 };
        // Por parejas: VPADD, VPMAX y VPMIN.
        if u && (o == 13 && !b && !alto || o == 15 && !b) {
            self.exige(!q, "sin asignar")?;
            let t = [self.e(vn, 0), self.e(vn, 1), self.e(vm, 0), self.e(vm, 1)];
            let r = [(t[0], t[1]), (t[2], t[3])].map(|(x, y)| if o == 13 { self.sumf(x, y, false) } else { self.extremof(x, y, !alto) });
            self.pon_es(vd, &r);
            return Ok(());
        }
        let mut r = vec![];
        for j in 0..m {
            let (x, y) = (self.e(vn, j), self.e(vm, j));
            r.push(match (o, b, u, alto) {
                (12, ..) => { let x = if alto { self.fneg(x) } else { x }; let c = self.e(vd, j); self.fmaf(x, y, c) }
                (13, false, false, _) => self.sumf(x, y, alto),
                (13, false, true, true) => { let v = self.sumf(x, y, true); self.fabs(v) }
                (13, true, false, _) => { let p = self.mulf(x, y); let c = self.e(vd, j); self.sumf(c, p, alto) }
                (13, true, true, false) => self.mulf(x, y),
                (14, false, false, false) => { let (x, y) = (self.aplasta(x), self.aplasta(y)); let c = self.op(B::FEq, x, y); self.mascara(c, 32) }
                (14, false, true, _) => self.mayorf(x, y, !alto),
                (14, true, true, _) => { let (x, y) = (self.fabs(x), self.fabs(y)); self.mayorf(x, y, !alto) }
                (15, false, false, _) => self.extremof(x, y, !alto),
                // Solo pasa por números el que se queda con uno, así que basta aplastar antes.
                (15, true, true, _) => { let (x, y) = (self.aplasta(x), self.aplasta(y)); self.fextremo(x, y, !alto, true) }
                (15, true, false, _) => self.paso_f(x, y, alto),
                _ => return self.no("sin asignar"),
            });
        }
        self.pon_es(vd, &r);
        Ok(())
    }
    fn extremof(&mut self, x: Id, y: Id, max: bool) -> Id {
        let (x, y) = (self.aplasta(x), self.aplasta(y));
        self.fextremo(x, y, max, false)
    }
    fn mayorf(&mut self, x: Id, y: Id, igual: bool) -> Id {
        let (x, y) = (self.aplasta(x), self.aplasta(y));
        let c = self.fmayor(x, y, igual, 32);
        let c = self.g.un(U::Trunc, c, 1);
        self.mascara(c, 32)
    }
    /// VRECPS (2 - a·b) y VRSQRTS ((3 - a·b) / 2); infinito por cero cuenta como cero.
    fn paso_f(&mut self, x: Id, y: Id, raiz: bool) -> Id {
        let (x, y) = (self.aplasta(x), self.aplasta(y));
        let p = self.mulf(x, y);
        let (ax, ay) = (self.fabs(x), self.fabs(y));
        let (zx, zy, ix, iy) = (self.cero(ax), self.cero(ay), self.opk(B::Eq, ax, 0x7f80_0000), self.opk(B::Eq, ay, 0x7f80_0000));
        let (c1, c2) = (self.op(B::And, zx, iy), self.op(B::And, ix, zy));
        let c = self.op(B::Or, c1, c2);
        let z = self.k(0, 32);
        let p = self.g.si(c, z, p);
        let k = self.real(if raiz { 3.0 } else { 2.0 }, 32);
        let r = self.sumf(k, p, true);
        if !raiz {
            return r;
        }
        let m = self.real(0.5, 32);
        self.mulf(r, m)
    }
    /// Comparaciones con cero, VABS y VNEG.
    fn dos_reales(&mut self, o: u32, q: bool) -> R<()> {
        let (vd, vm) = (self.nd(), self.nm());
        self.exige(self.c(19, 18) == 2 && o != 5, "media precisión o sin asignar")?;
        self.exige(!q || (vd | vm) & 1 == 0, "registro Q impar")?;
        let mut r = vec![];
        for j in 0..if q { 4 } else { 2 } {
            let x = self.e(vm, j);
            if o >= 6 {
                r.push(if o == 6 { self.fabs(x) } else { self.fneg(x) });
                continue;
            }
            let (x, z) = (self.aplasta(x), self.k(0, 32));
            let (menor, igual, mayor) = (self.op(B::FLt, x, z), self.op(B::FEq, x, z), self.op(B::FLt, z, x));
            let c = match o { 0 => mayor, 1 => self.op(B::Or, mayor, igual), 2 => igual, 3 => self.op(B::Or, menor, igual), _ => menor };
            r.push(self.mascara(c, 32));
        }
        self.pon_es(vd, &r);
        Ok(())
    }

    // ---- Memoria ----
    pub(super) fn neon_memoria(&mut self) -> R<()> {
        let (rn, rm, carga, vd) = (self.c(19, 16), self.c(3, 0), self.b(21), self.nd());
        let base = self.r(rn)?;
        let total;
        if !self.b(23) {
            // Estructuras completas: elementos por estructura, repeticiones y separación.
            let (n, rep, inc) = match self.c(11, 8) {
                7 => (1, 1, 1), 10 => (1, 2, 1), 6 => (1, 3, 1), 2 => (1, 4, 1),
                8 => (2, 1, 1), 9 => (2, 1, 2), 3 => (2, 2, 2),
                4 => (3, 1, 1), 5 => (3, 1, 2),
                0 => (4, 1, 1), 1 => (4, 1, 2),
                _ => return self.no("sin asignar"),
            };
            let (sz, al, t) = (self.c(7, 6), self.c(5, 4), self.c(11, 8));
            self.exige(n == 1 || sz != 3, "sin asignar")?;
            self.exige(!(matches!(t, 7 | 6) && al >= 2 || matches!(t, 10 | 8 | 9) && al == 3 || matches!(t, 4 | 5) && al >= 2), "sin asignar")?;
            let e = 8u8 << sz;
            let ultimo = vd + (n - 1) * inc + if t == 3 { 1 } else { rep - 1 };
            self.exige(ultimo < 32, "lista fuera de rango")?;
            total = 8 * n * rep;
            let m = 64 / e as u32;
            for r in 0..rep {
                if n == 1 {
                    // Sin entrelazar, el orden de los elementos no importa.
                    let a = self.mas(base, 8 * r as i64);
                    if carga { let v = self.lee(a, 64); self.pon(d(vd + r), v) } else { let v = self.g.reg(d(vd + r)); self.escribe(a, v) }
                    continue;
                }
                let mut v = vec![vec![]; n as usize];
                for i in 0..m {
                    for (j, v) in v.iter_mut().enumerate() {
                        let a = self.mas(base, ((r * m * n + i * n + j as u32) * e as u32 / 8) as i64);
                        if carga {
                            v.push(self.lee(a, e));
                        } else {
                            let x = self.g.reg(d(vd + r + j as u32 * inc));
                            let x = self.parte(x, (i * e as u32) as u64, e);
                            self.escribe(a, x);
                        }
                    }
                }
                if carga {
                    for (j, v) in v.iter().enumerate() {
                        let x = self.junta(v);
                        self.pon(d(vd + r + j as u32 * inc), x);
                    }
                }
            }
        } else {
            let n = self.c(9, 8) + 1;
            let ia = self.c(7, 4);
            if self.c(11, 10) == 3 {
                // A todos los elementos.
                let (mut sz, t, a) = (self.c(7, 6), self.c(5, 5), self.b(4));
                self.exige(carga, "sin asignar")?;
                if n == 4 && sz == 3 && a {
                    sz = 2;
                }
                self.exige(sz != 3 && !(n == 1 && sz == 0 && a) && !(n == 3 && a), "sin asignar")?;
                let e = 8u8 << sz;
                let (inc, copias) = if n == 1 { (1, t + 1) } else { (t + 1, 1) };
                self.exige(vd + (n - 1) * inc + copias - 1 < 32, "lista fuera de rango")?;
                total = n * e as u32 / 8;
                for j in 0..n {
                    let a = self.mas(base, (j * e as u32 / 8) as i64);
                    let v = self.lee(a, e);
                    let v = self.repite(v);
                    for c in 0..copias {
                        self.pon(d(vd + j * inc + c), v);
                    }
                }
            } else {
                let sz = self.c(11, 10);
                let e = 8u8 << sz;
                let (i, inc) = match sz { 0 => (ia >> 1, 1), 1 => (ia >> 2, 1 + (ia >> 1 & 1)), _ => (ia >> 3, 1 + (ia >> 2 & 1)) };
                let mal = match (n, sz) {
                    (1, 0) => ia & 1 != 0,
                    (1, 1) => ia & 2 != 0,
                    (1, _) => ia & 4 != 0 || !matches!(ia & 3, 0 | 3),
                    (2, 2) => ia & 2 != 0,
                    (3, 0 | 1) => ia & 1 != 0,
                    (3, _) => ia & 3 != 0,
                    (4, 2) => ia & 3 == 3,
                    _ => false,
                };
                self.exige(!mal, "sin asignar")?;
                self.exige(vd + (n - 1) * inc < 32, "lista fuera de rango")?;
                total = n * e as u32 / 8;
                for j in 0..n {
                    let a = self.mas(base, (j * e as u32 / 8) as i64);
                    let r = d(vd + j * inc);
                    let x = self.g.reg(r);
                    let k = (i * e as u32) as u64;
                    if carga {
                        let v = self.lee(a, e);
                        let v = self.cambia(x, k, v);
                        self.pon(r, v);
                    } else {
                        let v = self.parte(x, k, e);
                        self.escribe(a, v);
                    }
                }
            }
        }
        match rm {
            15 => Ok(()),
            13 => { let v = self.mas(base, total as i64); self.pr(rn, v) }
            _ => { let m = self.r(rm)?; let v = self.op(B::Add, base, m); self.pr(rn, v) }
        }
    }
}
