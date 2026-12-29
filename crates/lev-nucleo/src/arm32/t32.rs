//! Decodificación de Thumb y Thumb-2.
use super::*;

impl A<'_> {
    /// Instrucciones de 16 bits. Devuelve la condición propia (solo B).
    pub(super) fn t16(&mut self) -> R<Option<u32>> {
        let p = self.p;
        let (r0, r3, r6) = (self.c(2, 0), self.c(5, 3), self.c(8, 6));
        // Dentro de IT, las cortas no tocan las banderas.
        let s = !self.en_it;
        let cf = self.g.reg(Reg::CF);
        match p >> 12 {
            0 | 1 if p >> 11 < 3 => {
                self.exige(p >> 6 != 0 || s, "MOVS corta dentro de IT")?;
                let m = self.x(r3, 32);
                let (v, c) = self.desp_imm(m, p >> 11, self.c(10, 6));
                self.dp(MOV, s, r0, 0, v, c)?;
            }
            1 => {
                let b = if self.b(10) { self.k(r6 as u64, 32) } else { self.x(r6, 32) };
                self.dp(if self.b(9) { SUB } else { ADD }, s, r0, r3, b, cf)?;
            }
            2 | 3 => {
                let (rd, b) = (self.c(10, 8), self.k(p as u64 & 0xff, 32));
                let op = [MOV, CMP, ADD, SUB][self.c(12, 11) as usize];
                self.dp(op, s || op == CMP, rd, rd, b, cf)?;
            }
            4 if p >> 10 == 0x10 => {
                let (op, m, dn) = (self.c(9, 6), self.x(r3, 32), self.x(r0, 32));
                match op {
                    2 | 3 | 4 | 7 => {
                        let (v, c) = self.desp_reg(dn, match op { 7 => 3, o => o - 2 }, m);
                        self.dp(MOV, s, r0, 0, v, c)?;
                    }
                    9 => { let z = self.k(0, 32); self.dp(RSB, s, r0, r3, z, cf)? }
                    13 => self.mul(s, r0, r3, r0, None, false)?,
                    _ => {
                        let o = [AND, EOR, 0, 0, 0, ADC, SBC, 0, TST, 0, CMP, CMN, ORR, 0, BIC, MVN][op as usize];
                        self.dp(o, s || matches!(o, TST | CMP | CMN), r0, r0, m, cf)?;
                    }
                }
            }
            4 if p >> 10 == 0x11 => {
                let (rd, rm) = (self.c(7, 7) << 3 | r0, self.c(6, 3));
                let m = self.r15(rm);
                match self.c(9, 8) {
                    0 => { self.exige(rd != 15 || rm != 15, "r15 donde no se admite")?; self.dp(ADD, false, rd, rd, m, cf)? }
                    1 => { self.exige((rd >= 8 || rm >= 8) && rd != 15 && rm != 15, "sin definir")?; self.dp(CMP, true, rd, rd, m, cf)? }
                    2 => self.dp(MOV, false, rd, 0, m, cf)?,
                    _ => {
                        self.exige(r0 == 0, "campo reservado")?;
                        if self.b(7) {
                            let v = self.r(rm)?;
                            let v = self.dir64(v);
                            self.llama(v);
                        } else {
                            self.salta(m, true, rm == 14);
                        }
                    }
                }
            }
            4 => { let off = self.k((p as u64 & 0xff) << 2, 32); self.simple(true, 32, false, self.c(10, 8), 15, off)? }
            5 => {
                let off = self.x(r6, 32);
                let (carga, w, signo) = [(false, 32, false), (false, 16, false), (false, 8, false), (true, 8, true), (true, 32, false), (true, 16, false), (true, 8, false), (true, 16, true)][self.c(11, 9) as usize];
                self.simple(carga, w, signo, r0, r3, off)?;
            }
            6..=8 => {
                let w = match p >> 12 { 6 => 32, 7 => 8, _ => 16 };
                let off = self.k((self.c(10, 6) * w / 8) as u64, 32);
                self.simple(self.b(11), w as u8, false, r0, r3, off)?;
            }
            9 => { let off = self.k((p as u64 & 0xff) << 2, 32); self.simple(self.b(11), 32, false, self.c(10, 8), 13, off)? }
            10 => {
                let k = (p as u64 & 0xff) << 2;
                let v = if self.b(11) { let b = self.x(13, 32); self.opk(B::Add, b, k) } else { self.k((self.pc() & !3) + k & 0xffff_ffff, 32) };
                self.pr(self.c(10, 8), v)?;
            }
            11 => self.varias16()?,
            12 => {
                let (rn, l) = (self.c(10, 8), p & 0xff);
                let carga = self.b(11);
                // Al cargar, la base se actualiza solo si no está en la lista.
                self.multiple(carga, true, false, !carga || l >> rn & 1 == 0, rn, l)?;
            }
            13 => {
                let c = self.c(11, 8);
                if c == 14 {
                    self.fin = Some(Fin::Trampa);
                    return Ok(None);
                }
                self.exige(c != 15, "llamada al sistema")?;
                self.exige(!self.en_it, "salto condicional dentro de IT")?;
                self.salto_directo(self.pc().wrapping_add((self.cs(7, 0) << 1) as u64), false, false);
                return Ok(Some(c));
            }
            _ => self.salto_directo(self.pc().wrapping_add((self.cs(10, 0) << 1) as u64), false, false),
        }
        Ok(None)
    }
    fn simple(&mut self, carga: bool, w: u8, signo: bool, rt: u32, rn: u32, off: Id) -> R<()> {
        self.accede(Acceso { carga, w, signo, suma: true, antes: true, act: false }, rt, rn, off)
    }
    fn varias16(&mut self) -> R<()> {
        let p = self.p;
        let (r0, r3) = (self.c(2, 0), self.c(5, 3));
        match self.c(11, 8) {
            0 => {
                let (b, k) = (self.x(13, 32), (p as u64 & 0x7f) << 2);
                let v = self.opk(if self.b(7) { B::Sub } else { B::Add }, b, k);
                self.pr(13, v)
            }
            1 | 3 | 9 | 11 => {
                self.exige(!self.en_it, "salto condicional dentro de IT")?;
                let d = self.pc() + ((self.c(9, 9) << 6 | self.c(7, 3) << 1) as u64);
                let a = self.x(r0, 32);
                let z = self.cero(a);
                let c = if self.b(11) { self.g.no(z) } else { z };
                self.fin = Some(Fin::Rama { c, si: self.destino(d, true), no: Destino(self.sigue(), 0) });
                Ok(())
            }
            2 => self.extension(if self.b(6) { 2 } else { 3 }, self.b(7), r0, 15, r3, 0),
            4 | 5 => self.multiple(false, false, true, true, 13, p & 0xff | self.c(8, 8) << 14),
            12 | 13 => self.multiple(true, true, false, true, 13, p & 0xff | self.c(8, 8) << 15),
            10 if self.c(7, 6) != 2 => self.invierte(self.c(7, 6), r0, r3),
            // BKPT no hace caso de la condición de IT.
            14 => { self.exige(!self.en_it, "BKPT dentro de IT")?; self.fin = Some(Fin::Trampa); Ok(()) }
            // Indicaciones; IT se trata antes.
            15 => self.exige(self.c(7, 4) <= 5, "indicación desconocida"),
            _ => self.no("instrucción de sistema o sin asignar"),
        }
    }

    /// Instrucciones de 32 bits, con la primera mitad arriba.
    pub(super) fn t32(&mut self) -> R<Option<u32>> {
        let p = self.p;
        match (self.c(28, 27), self.c(26, 20)) {
            (1 | 3, 0x40..) => {
                if self.c(25, 24) == 3 {
                    // Mismos campos que en A32, con U en otro sitio.
                    self.t.p = 0xf200_0000 | self.c(28, 28) << 24 | p & 0xff_ffff;
                    self.neon_datos()?;
                } else {
                    self.coprocesador()?;
                }
            }
            (1, 0x20..) => self.datos_reg()?,
            (1, o) if o & 4 == 0 => {
                let (b, a) = (self.b(23), self.b(24));
                self.exige(a != b, "instrucción de sistema")?;
                let (l, carga, rn) = (self.c(15, 0), self.b(20), self.c(19, 16));
                self.exige(!self.b(13) && l.count_ones() >= 2 && (!carga && !self.b(15) || carga && l >> 14 != 3), "lista sin definir")?;
                self.exige(!self.b(21) || l >> rn & 1 == 0, "base sin valor definido")?;
                self.multiple(carga, b, a, self.b(21), rn, l)?;
            }
            (1, _) => self.pares()?,
            (2, _) if self.b(15) => return self.saltos32(),
            (2, _) if self.b(25) => self.inmediato_plano()?,
            (2, _) => {
                let (v, c) = self.inmediato_mod()?;
                self.datos(self.c(24, 21), v, c)?;
            }
            (3, o) if o < 0x20 => {
                if o & 0x11 == 0x10 {
                    self.t.p = 0xf400_0000 | p & 0xff_ffff;
                    self.neon_memoria()?;
                } else {
                    self.un_dato32()?;
                }
            }
            (3, 0x20..=0x2f) => self.registros32()?,
            (3, 0x30..=0x37) => self.productos32()?,
            _ => self.productos_largos32()?,
        }
        Ok(None)
    }
    fn inmediato_mod(&mut self) -> R<(Id, Id)> {
        let (i, b) = (self.c(26, 26) << 11 | self.c(14, 12) << 8 | self.c(7, 0), self.c(7, 0));
        let cf = self.g.reg(Reg::CF);
        if i >> 10 == 0 {
            let v = match i >> 8 & 3 { 0 => b, 1 => b << 16 | b, 2 => b << 24 | b << 8, _ => b * 0x0101_0101 };
            self.exige(i >> 8 == 0 || b != 0, "inmediato sin definir")?;
            return Ok((self.k(v as u64, 32), cf));
        }
        let v = (0x80 | i & 0x7f).rotate_right(i >> 7);
        Ok((self.k(v as u64, 32), self.k(v as u64 >> 31, 1)))
    }
    /// Proceso de datos común a registro e inmediato, con el código de Thumb.
    fn datos(&mut self, o: u32, b: Id, c: Id) -> R<()> {
        let (s, rn, rd) = (self.b(20), self.c(19, 16), self.c(11, 8));
        let compara = s && rd == 15;
        let op = match o {
            0 if compara => TST,
            0 => AND,
            1 => BIC,
            2 if rn == 15 => MOV,
            2 => ORR,
            3 if rn == 15 => MVN,
            3 => ORN,
            4 if compara => TEQ,
            4 => EOR,
            8 if compara => CMN,
            8 => ADD,
            10 => ADC,
            11 => SBC,
            13 if compara => CMP,
            13 => SUB,
            14 => RSB,
            _ => return self.no("sin asignar"),
        };
        self.exige(rn != 15 || matches!(op, MOV | MVN), "r15 donde no se admite")?;
        self.exige(rd != 15 || matches!(op, TST..=CMN), "r15 donde no se admite")?;
        self.dp(op, s, rd, rn, b, c)
    }
    fn datos_reg(&mut self) -> R<()> {
        let (o, rm, n, tipo) = (self.c(24, 21), self.c(3, 0), self.c(14, 12) << 2 | self.c(7, 6), self.c(5, 4));
        self.exige(!self.b(15), "campo reservado")?;
        if o == 6 {
            self.exige(!self.b(20) && !self.b(4), "sin asignar")?;
            return self.pkh(self.c(11, 8), self.c(19, 16), rm, self.b(5), n);
        }
        let m = self.r(rm)?;
        let (b, c) = self.desp_imm(m, tipo, n);
        self.datos(o, b, c)
    }
    fn inmediato_plano(&mut self) -> R<()> {
        let (rn, rd) = (self.c(19, 16), self.c(11, 8));
        let i12 = self.c(26, 26) << 11 | self.c(14, 12) << 8 | self.c(7, 0);
        let (n, w) = (self.c(14, 12) << 2 | self.c(7, 6), self.c(4, 0));
        let o = self.c(24, 20);
        if o >= 0x10 {
            self.exige(!self.b(26) && !self.b(5), "campo reservado")?;
        }
        match o {
            0 | 10 => {
                let a = if rn == 15 { let p = self.pc() & !3; self.k(p, 32) } else { self.x(rn, 32) };
                let v = self.opk(if o == 0 { B::Add } else { B::Sub }, a, i12 as u64);
                self.pr(rd, v)
            }
            4 => { let v = self.k((rn << 12 | i12) as u64, 32); self.pr(rd, v) }
            12 => self.movt(rd, rn << 12 | i12),
            16 | 18 | 24 | 26 => {
                let v = self.r(rn)?;
                if o & 2 != 0 && n == 0 {
                    self.exige(w < 16, "campo reservado")?;
                    return self.sat(rd, v, w, o >= 24, true);
                }
                let (v, _) = self.desp_imm(v, o & 2, n);
                self.sat(rd, v, w, o >= 24, false)
            }
            20 | 28 => self.bfx(rd, rn, n, w + 1, o == 28),
            22 => self.bfi(rd, rn, n, w),
            _ => self.no("sin asignar"),
        }
    }
    fn saltos32(&mut self) -> R<Option<u32>> {
        let p = self.p;
        let (s, j1, j2) = (self.c(26, 26), self.c(13, 13), self.c(11, 11));
        if !self.b(14) && !self.b(12) {
            if self.c(25, 23) != 7 {
                let i = s << 20 | j2 << 19 | j1 << 18 | self.c(21, 16) << 12 | self.c(10, 0) << 1;
                self.exige(!self.en_it, "salto condicional dentro de IT")?;
                self.salto_directo(self.pc().wrapping_add(signo(i as u64, 21) as u64), false, false);
                return Ok(Some(self.c(25, 22)));
            }
            match p {
                _ if p >> 20 == 0xf7f && self.c(15, 12) == 10 => self.fin = Some(Fin::Trampa),
                _ if p & 0xffff_ff00 == 0xf3af_8000 => self.exige(self.c(7, 0) <= 5 || self.c(7, 4) == 15 || self.c(7, 0) == 20, "indicación desconocida")?,
                _ if p & 0xffff_ff00 == 0xf3bf_8f00 => match self.c(7, 4) {
                    2 if self.c(3, 0) == 15 => self.clrex(),
                    4..=6 => {}
                    _ => return self.no("sin asignar"),
                },
                _ => return self.no("instrucción o registro de sistema"),
            }
            return Ok(None);
        }
        let (i1, i2) = (1 ^ j1 ^ s, 1 ^ j2 ^ s);
        let i = signo((s << 24 | i1 << 23 | i2 << 22 | self.c(25, 16) << 12 | self.c(10, 0) << 1) as u64, 25) as u64;
        if !self.b(12) {
            self.exige(p & 1 == 0, "sin asignar")?;
            self.salto_directo((self.pc() & !3).wrapping_add(i), true, true);
        } else {
            self.salto_directo(self.pc().wrapping_add(i), self.b(14), false);
        }
        Ok(None)
    }
    /// Parejas, exclusivas y saltos por tabla.
    fn pares(&mut self) -> R<()> {
        let (rn, rt, rt2, rm, i, carga) = (self.c(19, 16), self.c(15, 12), self.c(11, 8), self.c(3, 0), self.c(7, 0), self.b(20));
        if self.b(24) || self.b(21) {
            let off = self.k(4 * i as u64, 32);
            self.exige(rn != 15 || carga, "r15 donde no se admite")?;
            return self.accede_par(Acceso { carga, w: 32, signo: false, suma: self.b(23), antes: self.b(24), act: self.b(21) }, rt, rt2, rn, off);
        }
        if !self.b(23) {
            return if carga {
                self.exige(rt2 == 15, "campo reservado")?;
                self.carga_excl(32, rt, 0, rn, 4 * i, true)
            } else {
                self.guarda_excl(32, Some(rt2), rt, 0, rn, 4 * i)
            };
        }
        let o = self.c(7, 4);
        if o < 2 {
            self.exige(carga && rt == 15 && rt2 == 0, "sin asignar")?;
            let (b, m) = (self.r15(rn), self.r(rm)?);
            let m = if o == 1 { self.opk(B::Shl, m, 1) } else { m };
            let d = self.op(B::Add, b, m);
            let v = self.lee(d, 8 << o);
            let v = self.g.un(U::Zext, v, 32);
            let v = self.opk(B::Shl, v, 1);
            let p = self.pc();
            let v = self.opk(B::Add, v, p);
            self.salta(v, false, false);
            return Ok(());
        }
        let w = [8, 16, 32, 64][o as usize & 3];
        // 4 exclusiva, 8 con orden, 12 las dos.
        self.exige(o >= 4 && o != 6 && o != 11, "sin asignar")?;
        let excl = o & 4 != 0;
        self.exige(w == 64 || rt2 == 15, "campo reservado")?;
        self.exige(excl && !carga || rm == 15, "campo reservado")?;
        if carga { self.carga_excl(w, rt, rt2, rn, 0, excl) } else { self.guarda_excl(w, excl.then_some(rm), rt, rt2, rn, 0) }
    }
    fn un_dato32(&mut self) -> R<()> {
        let (rn, rt, rm, sz) = (self.c(19, 16), self.c(15, 12), self.c(3, 0), self.c(22, 21));
        let (con_signo, carga) = (self.b(24), self.b(20));
        self.exige(sz < 3 && !(con_signo && (sz == 2 || !carga)), "sin asignar")?;
        self.exige(carga || rn != 15, "sin asignar")?;
        let mut a = Acceso { carga, w: 8 << sz, signo: con_signo, suma: true, antes: true, act: false };
        let mut previa = true;
        let off = if rn == 15 {
            a.suma = self.b(23);
            self.k(self.c(11, 0) as u64, 32)
        } else if self.b(23) {
            self.k(self.c(11, 0) as u64, 32)
        } else if self.b(11) {
            (a.antes, a.suma, a.act) = (self.b(10), self.b(9), self.b(8));
            self.exige(a.antes || a.act, "sin asignar")?;
            // Sin privilegio (P y U, sin W): igual aquí, pero no con r15.
            previa = a.antes && !a.act && !a.suma;
            self.exige(rt != 15 || previa || sz == 2 && a.act, "r15 donde no se admite")?;
            self.k(self.c(7, 0) as u64, 32)
        } else {
            self.exige(self.c(10, 6) == 0, "sin asignar")?;
            let m = self.r(rm)?;
            self.opk(B::Shl, m, self.c(5, 4) as u64)
        };
        if rt == 15 && carga && sz < 2 && previa {
            // PLD, PLDW y PLI, que no hacen nada.
            return self.exige(!(con_signo && sz == 1), "indicación desconocida");
        }
        self.accede(a, rt, rn, off)
    }
    fn registros32(&mut self) -> R<()> {
        let (rn, rd, rm, o1, o2) = (self.c(19, 16), self.c(11, 8), self.c(3, 0), self.c(22, 20), self.c(6, 4));
        self.exige(self.c(15, 12) == 15, "campo reservado")?;
        match (self.b(23), self.b(7)) {
            (false, false) => {
                self.exige(o2 == 0, "sin asignar")?;
                let (a, n) = (self.r(rn)?, self.r(rm)?);
                let (v, c) = self.desp_reg(a, o1 >> 1, n);
                self.exige(rd != 15, "r15 donde no se admite")?;
                self.dp(MOV, o1 & 1 != 0, rd, 0, v, c)
            }
            (false, true) => {
                self.exige(o1 < 6 && !self.b(6), "sin asignar")?;
                self.extension([3, 0, 2][o1 as usize >> 1], o1 & 1 != 0, rd, rn, rm, o2 & 3)
            }
            (true, false) => {
                let o = match o1 { 0 => 4, 1 => 0, 2 => 1, 4 => 7, 5 => 3, 6 => 2, _ => return self.no("sin asignar") };
                self.exige(o2 & 3 != 3, "sin asignar")?;
                self.paralela(o2 & 3, o2 & 4 != 0, o, rd, rn, rm)
            }
            (true, true) => {
                self.exige(!self.b(6), "sin asignar")?;
                match o1 {
                    // Aquí el bit 0 dobla y el 1 resta, al revés que en A32.
                    0 => self.qadd((o2 & 1) << 1 | o2 >> 1 & 1, rd, rm, rn),
                    1 => { self.exige(rn == rm, "campo reservado")?; self.invierte(o2 & 3, rd, rm) }
                    2 if o2 == 0 => self.sel(rd, rn, rm),
                    3 if o2 == 0 => { self.exige(rn == rm, "campo reservado")?; self.clz(rd, rm) }
                    4 | 5 => self.no("CRC32"),
                    _ => self.no("sin asignar"),
                }
            }
        }
    }
    fn productos32(&mut self) -> R<()> {
        let (rn, ra, rd, rm, o1, o2) = (self.c(19, 16), self.c(15, 12), self.c(11, 8), self.c(3, 0), self.c(22, 20), self.c(5, 4));
        self.exige(self.c(7, 6) == 0, "sin asignar")?;
        let suma = (ra != 15).then_some(ra);
        let (x, y) = (o2 & 2 != 0, o2 & 1 != 0);
        match (o1, o2) {
            (0, 0) => self.mul(false, rd, rn, rm, suma, false),
            (0, 1) => self.mul(false, rd, rn, rm, Some(ra), true),
            (1, _) => self.mul16(rd, rn, rm, x, y, suma),
            (2 | 4, 0 | 1) => self.smlad(rd, rn, rm, ra, y, o1 == 4),
            (3, 0 | 1) => self.mulw(rd, rn, rm, y, suma),
            (5, 0 | 1) => self.smmla(rd, rn, rm, ra, y, false),
            (6, 0 | 1) => self.smmla(rd, rn, rm, ra, y, true),
            (7, 0) => self.usada8(rd, rn, rm, ra),
            _ => self.no("sin asignar"),
        }
    }
    fn productos_largos32(&mut self) -> R<()> {
        let (rn, lo, hi, rm, o1, o2) = (self.c(19, 16), self.c(15, 12), self.c(11, 8), self.c(3, 0), self.c(22, 20), self.c(7, 4));
        match (o1, o2) {
            (0 | 2 | 4 | 6, 0) => self.mul_larga(o1 & 2 == 0, o1 >= 4, false, lo, hi, rn, rm),
            (1 | 3, 15) => { self.exige(lo == 15, "campo reservado")?; self.div(hi, rn, rm, o1 == 1) }
            (4, 8..=11) => self.mul16_larga(lo, hi, rn, rm, o2 & 2 != 0, o2 & 1 != 0),
            (4 | 5, 12 | 13) => { let v = self.doble16(rn, rm, o2 & 1 != 0, o1 == 5)?; self.pon_larga(v, true, false, lo, hi) }
            (6, 6) => self.umaal(lo, hi, rn, rm),
            _ => self.no("sin asignar"),
        }
    }
}
