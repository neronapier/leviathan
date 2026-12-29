//! Decodificación de A32.
use super::*;

impl A<'_> {
    /// Devuelve la condición propia de la instrucción.
    pub(super) fn a32(&mut self) -> R<Option<u32>> {
        let cond = self.c(31, 28);
        if cond == 15 {
            self.incondicional()?;
            return Ok(None);
        }
        match self.c(27, 25) {
            0 => self.registros()?,
            1 => self.inmediatos32()?,
            2 => self.un_dato()?,
            3 if self.b(4) => self.medios()?,
            3 => self.un_dato()?,
            4 => {
                self.exige(!self.b(22), "acceso con el banco de otro modo")?;
                self.multiple(self.b(20), self.b(23), self.b(24), self.b(21), self.c(19, 16), self.c(15, 0))?;
            }
            5 => {
                let d = self.pc().wrapping_add((self.cs(23, 0) << 2) as u64);
                self.salto_directo(d, self.b(24), false);
            }
            _ if self.c(27, 24) == 15 => return self.no("llamada al sistema"),
            _ => self.coprocesador()?,
        }
        Ok(Some(cond))
    }
    /// B, BL y BLX a una dirección conocida.
    pub(super) fn salto_directo(&mut self, d: u64, enlaza: bool, cambia: bool) {
        let d = self.destino(d, self.thumb != cambia);
        if enlaza {
            let a = self.k(d.0, 64);
            self.llama(a);
        } else {
            self.fin = Some(Fin::Sigue(d));
        }
    }
    fn incondicional(&mut self) -> R<()> {
        let p = self.p;
        match self.c(27, 25) {
            5 => {
                let d = self.pc().wrapping_add((self.cs(23, 0) << 2 | (self.c(24, 24) << 1) as i64) as u64);
                self.salto_directo(d, true, true);
                Ok(())
            }
            1 => self.neon_datos(),
            2 if !self.b(20) && !self.b(24) => self.neon_memoria(),
            2 | 3 if self.b(26) && self.c(21, 20) == 1 && self.c(15, 12) == 15 && (self.b(24) || self.c(24, 23) == 1 || self.c(24, 23) == 0) => {
                // PLD, PLDW y PLI, que no hacen nada.
                let registro = self.b(25);
                self.exige(!registro || !self.b(4) && self.c(3, 0) != 15, "sin asignar")?;
                self.exige(self.b(24) || self.b(22), "sin asignar")
            }
            2 if p & 0x0fff_ff00 == 0x057f_f000 => match self.c(7, 4) {
                1 if self.c(3, 0) == 15 => { self.clrex(); Ok(()) }
                4..=6 => Ok(()),
                _ => self.no("sin asignar"),
            },
            6 | 7 if self.c(27, 24) != 15 => self.coprocesador(),
            _ => self.no("instrucción de sistema o sin asignar"),
        }
    }
    fn registros(&mut self) -> R<()> {
        let (rn, rd, rs, rm) = (self.c(19, 16), self.c(15, 12), self.c(11, 8), self.c(3, 0));
        let (s, op, tipo) = (self.b(20), self.c(24, 21), self.c(6, 5));
        if self.b(7) && self.b(4) {
            if tipo != 0 {
                return self.media_o_par();
            }
            if self.b(24) {
                return self.exclusivas32();
            }
            // Producto: el destino está en 19-16.
            return match op {
                0 => { self.exige(rd == 0, "sin asignar")?; self.mul(s, rn, rm, rs, None, false) }
                1 => self.mul(s, rn, rm, rs, Some(rd), false),
                2 => { self.exige(!s, "sin asignar")?; self.umaal(rd, rn, rm, rs) }
                3 => { self.exige(!s, "sin asignar")?; self.mul(false, rn, rm, rs, Some(rd), true) }
                _ => self.mul_larga(op & 2 != 0, op & 1 != 0, s, rd, rn, rm, rs),
            };
        }
        if op >> 2 == 2 && !s {
            return self.varias();
        }
        self.campos_nulos(op, rn, rd)?;
        if self.b(4) {
            self.exige(rd != 15 && (rn != 15 || matches!(op, MOV | MVN)), "r15 donde no se admite")?;
            let (m, n) = (self.r(rm)?, self.r(rs)?);
            let (b, c) = self.desp_reg(m, tipo, n);
            return self.dp(op, s, rd, rn, b, c);
        }
        let m = self.r15(rm);
        let (b, c) = self.desp_imm(m, tipo, self.c(11, 7));
        self.dp(op, s, rd, rn, b, c)
    }
    /// Las comparaciones no tienen destino, ni MOV y MVN primer operando.
    fn campos_nulos(&self, op: u32, rn: u32, rd: u32) -> R<()> {
        self.exige(!matches!(op, TST..=CMN) || rd == 0, "campo reservado")?;
        self.exige(!matches!(op, MOV | MVN) || rn == 0, "campo reservado")
    }
    fn varias(&mut self) -> R<()> {
        let (rn, rd, rs, rm, op) = (self.c(19, 16), self.c(15, 12), self.c(11, 8), self.c(3, 0), self.c(22, 21));
        match (self.c(7, 4), op) {
            (1, 1) if self.c(19, 8) == 0xfff => {
                let v = self.r15(rm);
                self.salta(v, true, rm == 14);
                Ok(())
            }
            (3, 1) if self.c(19, 8) == 0xfff => {
                let v = self.r(rm)?;
                let v = self.dir64(v);
                self.llama(v);
                Ok(())
            }
            (1, 3) => { self.exige(rn == 15 && rs == 15, "campo reservado")?; self.clz(rd, rm) }
            (5, _) => { self.exige(rs == 0, "campo reservado")?; self.qadd(op, rd, rm, rn) }
            (7, 1) => { self.exige(self.c(31, 28) == 14, "BKPT con condición")?; self.fin = Some(Fin::Trampa); Ok(()) }
            (0, _) => self.no("registro de estado"),
            (4, _) => self.no("CRC32"),
            (k, _) if k & 9 == 8 => {
                let (x, y) = (self.b(5), self.b(6));
                match op {
                    0 => self.mul16(rn, rm, rs, x, y, Some(rd)),
                    1 if x => { self.exige(rd == 0, "campo reservado")?; self.mulw(rn, rm, rs, y, None) }
                    1 => self.mulw(rn, rm, rs, y, Some(rd)),
                    2 => self.mul16_larga(rd, rn, rm, rs, x, y),
                    _ => { self.exige(rd == 0, "campo reservado")?; self.mul16(rn, rm, rs, x, y, None) }
                }
            }
            _ => self.no("instrucción de sistema o sin asignar"),
        }
    }
    fn exclusivas32(&mut self) -> R<()> {
        self.exige(self.b(23), "SWP")?;
        let (rn, rd, rt) = (self.c(19, 16), self.c(15, 12), self.c(3, 0));
        let (w, modo) = ([32, 64, 8, 16][self.c(22, 21) as usize], self.c(11, 8));
        // 15 exclusiva, 14 exclusiva con orden, 12 solo con orden.
        self.exige(matches!(modo, 12 | 14 | 15) && (modo != 12 || w != 64), "sin asignar")?;
        if self.b(20) {
            self.exige(rt == 15 && (w != 64 || rd & 1 == 0 && rd != 14), "campo reservado")?;
            self.carga_excl(w, rd, rd + 1, rn, 0, modo != 12)
        } else {
            self.exige(modo != 12 || rd == 15, "campo reservado")?;
            self.exige(w != 64 || rt & 1 == 0 && rt != 14, "registros de la pareja")?;
            self.guarda_excl(w, (modo != 12).then_some(rd), rt, rt + 1, rn, 0)
        }
    }
    fn modo_acceso(&self) -> (bool, bool, bool) {
        let antes = self.b(24);
        (self.b(23), antes, !antes || self.b(21))
    }
    fn media_o_par(&mut self) -> R<()> {
        let (rn, rt, rm, h) = (self.c(19, 16), self.c(15, 12), self.c(3, 0), self.c(6, 5));
        let (suma, antes, act) = self.modo_acceso();
        let par = !self.b(20) && h >= 2;
        // Después y con W: las variantes sin privilegio, iguales aquí; las parejas no la tienen.
        self.exige(!par || antes || !self.b(21), "sin asignar")?;
        let off = if self.b(22) {
            self.k((self.c(11, 8) << 4 | rm) as u64, 32)
        } else {
            self.exige(self.c(11, 8) == 0, "campo reservado")?;
            self.r(rm)?
        };
        let mut a = Acceso { carga: self.b(20), w: 16, signo: false, suma, antes, act };
        if par {
            a.carga = h == 2;
            self.exige(rt & 1 == 0 && (self.b(22) || !a.carga || rm != rt && rm != rt + 1), "registros de la pareja")?;
            return self.accede_par(a, rt, rt + 1, rn, off);
        }
        if h >= 2 {
            a.signo = true;
            a.w = if h == 2 { 8 } else { 16 };
        }
        self.accede(a, rt, rn, off)
    }
    fn inmediatos32(&mut self) -> R<()> {
        let (rn, rd, op, s) = (self.c(19, 16), self.c(15, 12), self.c(24, 21), self.b(20));
        if op >> 2 == 2 && !s {
            let imm = rn << 12 | self.c(11, 0);
            return match op & 3 {
                0 => { let v = self.k(imm as u64, 32); self.pr(rd, v) }
                2 => self.movt(rd, imm),
                1 if rn == 0 && rd == 15 && self.c(11, 8) == 0 => self.exige(self.c(7, 0) <= 5 || self.c(7, 4) == 15 || self.c(7, 0) == 20, "indicación desconocida"),
                _ => self.no("registro de estado"),
            };
        }
        self.campos_nulos(op, rn, rd)?;
        let rot = 2 * self.c(11, 8);
        let v = self.c(7, 0).rotate_right(rot);
        let c = if rot == 0 { self.g.reg(Reg::CF) } else { self.k(v as u64 >> 31, 1) };
        let b = self.k(v as u64, 32);
        self.dp(op, s, rd, rn, b, c)
    }
    fn un_dato(&mut self) -> R<()> {
        let (rn, rt) = (self.c(19, 16), self.c(15, 12));
        let off = if self.b(25) {
            let m = self.r(self.c(3, 0))?;
            self.desp_imm(m, self.c(6, 5), self.c(11, 7)).0
        } else {
            self.k(self.c(11, 0) as u64, 32)
        };
        let (suma, antes, act) = self.modo_acceso();
        self.exige(rt != 15 || antes || !self.b(21), "r15 donde no se admite")?;
        self.accede(Acceso { carga: self.b(20), w: if self.b(22) { 8 } else { 32 }, signo: false, suma, antes, act }, rt, rn, off)
    }
    fn medios(&mut self) -> R<()> {
        let (o1, o2) = (self.c(24, 20), self.c(7, 5));
        let (rn, rd, rs, rm) = (self.c(19, 16), self.c(15, 12), self.c(11, 8), self.c(3, 0));
        match (o1, o2) {
            (0..=7, _) => {
                self.exige(o1 & 3 != 0 && !matches!(o2, 5 | 6) && rs == 15, "sin asignar")?;
                self.paralela((o1 & 3) - 1, o1 & 4 != 0, o2, rd, rn, rm)
            }
            (8, _) if o2 & 1 == 0 => self.pkh(rd, rn, rm, o2 & 2 != 0, self.c(11, 7)),
            (8, 5) => { self.exige(rs == 15, "campo reservado")?; self.sel(rd, rn, rm) }
            (8..=15, 3) => {
                self.exige(self.c(9, 8) == 0, "campo reservado")?;
                self.extension(o1 & 3, o1 & 4 != 0, rd, rn, rm, self.c(11, 10))
            }
            (10 | 11 | 14 | 15, _) if o2 & 1 == 0 => {
                let v = self.r(rm)?;
                let (v, _) = self.desp_imm(v, o2 & 2, self.c(11, 7));
                self.sat(rd, v, self.c(20, 16), o1 & 4 != 0, false)
            }
            (10 | 14, 1) => {
                self.exige(rs == 15, "campo reservado")?;
                let v = self.r(rm)?;
                self.sat(rd, v, rn, o1 & 4 != 0, true)
            }
            (11 | 15, 1 | 5) => {
                self.exige(rn == 15 && rs == 15, "campo reservado")?;
                self.invierte(match (o1, o2) { (11, 1) => 0, (11, _) => 1, (_, 1) => 2, _ => 3 }, rd, rm)
            }
            // Los productos llevan el destino en 19-16 y el acumulador en 15-12.
            (16, 0..=3) => self.smlad(rn, rm, rs, rd, o2 & 1 != 0, o2 & 2 != 0),
            (20, 0..=3) => { let v = self.doble16(rm, rs, o2 & 1 != 0, o2 & 2 != 0)?; self.pon_larga(v, true, false, rd, rn) }
            (21, 0 | 1 | 6 | 7) => self.smmla(rn, rm, rs, rd, o2 & 1 != 0, o2 & 4 != 0),
            (17 | 19, 0) => { self.exige(rd == 15, "campo reservado")?; self.div(rn, rm, rs, o1 == 17) }
            (24, 0) => self.usada8(rn, rm, rs, rd),
            (26 | 27 | 30 | 31, 2 | 6) => self.bfx(rd, rm, self.c(11, 7), self.c(20, 16) + 1, o1 & 4 != 0),
            (28 | 29, 0 | 4) => self.bfi(rd, rm, self.c(11, 7), self.c(20, 16)),
            (31, 7) => { self.exige(self.c(31, 28) == 14, "sin asignar")?; self.fin = Some(Fin::Trampa); Ok(()) }
            _ => self.no("sin asignar"),
        }
    }
}
