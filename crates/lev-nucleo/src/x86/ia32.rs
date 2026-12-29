//! Lo propio del modo de 32 bits: pila de 4 bytes, saltos, y direcciones y registros de 32 bits.
//!
//! Los registros son los mismos de 64 bits con la mitad alta a cero: toda escritura la conserva así.
//! CS, DS, ES y SS tienen base 0, como en Linux y Windows. `ret` termina en `Fin::RetornaA`, con la
//! dirección ya leída de la pila, porque `Fin::Retorna` lee 8 bytes.
use super::*;

impl T<'_> {
    pub(super) fn es32(&self) -> bool {
        self.i.code_size() == CodeSize::Code32
    }
    /// Registro de dirección o contador, del ancho del modo.
    pub(super) fn lee_ptr(&mut self, r: Reg) -> Id {
        let v = self.g.reg(r);
        if self.es32() { self.g.un(U::Trunc, v, 32) } else { v }
    }
    pub(super) fn pon_ptr(&mut self, r: Reg, v: Id) {
        let v = self.g.un(U::Zext, v, 64);
        self.pon(r, v);
    }
    /// Suma en el ancho del modo.
    pub(super) fn suma_ptr(&mut self, a: Id, k: u64) -> Id {
        let w = self.g.w(a);
        let k = self.g.k(k & masc(w), w);
        self.g.bin(B::Add, a, k)
    }
    /// Un valor de 32 bits como dirección.
    fn a_dir(&mut self, v: Id) -> Id {
        self.g.un(U::Zext, v, 64)
    }
    pub(super) fn efectiva32(&mut self) -> R<Id> {
        let i = self.i;
        let mut s = self.g.k(i.memory_displacement32() as u64, 32);
        for (r, esc) in [(i.memory_base(), 1), (i.memory_index(), i.memory_index_scale())] {
            if r == Register::None {
                continue;
            }
            // Las direcciones de 16 bits (BX, SI...) no se admiten.
            if !r.is_gpr32() {
                return self.no();
            }
            let v = self.lee_reg(r)?;
            let k = self.g.k(esc.trailing_zeros() as u64, 32);
            let v = self.g.bin(B::Shl, v, k);
            s = self.g.bin(B::Add, v, s);
        }
        Ok(self.a_dir(s))
    }
    /// Guarda `v` (32 bits) bajo la cima `sp` y devuelve la nueva.
    fn mete32(&mut self, sp: Id, v: Id) -> Id {
        let n = self.suma_ptr(sp, (-4i64) as u64);
        let d = self.a_dir(n);
        self.guarda(d, v);
        n
    }
    fn saca32(&mut self, sp: Id) -> (Id, Id) {
        let d = self.a_dir(sp);
        let v = self.mem(d, 32);
        (v, self.suma_ptr(sp, 4))
    }
    fn objetivo32(&mut self) -> R<Id> {
        match self.i.op_kind(0) {
            OpKind::NearBranch32 => Ok(self.g.k(self.i.near_branch32() as u64, 64)),
            OpKind::Register | OpKind::Memory if self.ancho(0)? == 32 => { let v = self.lee(0)?; Ok(self.a_dir(v)) }
            _ => self.no(),
        }
    }
    /// Instrucciones que cambian con el modo; `None` si es de las comunes.
    pub(super) fn propia32(&mut self) -> R<Option<Option<Fin>>> {
        let i = self.i;
        let m = i.mnemonic();
        let sigue = i.next_ip32() as u64;
        let sp = self.lee_ptr(Reg::RSP);
        let salto = |s: &Self| if i.op_kind(0) == OpKind::NearBranch32 { Ok(Destino(i.near_branch32() as u64, 0)) } else { s.no() };
        if i.is_jcc_short_or_near() {
            let c = self.condicion(i.condition_code())?;
            return Ok(Some(Some(Fin::Rama { c, si: salto(self)?, no: Destino(sigue, 0) })));
        }
        match m {
            M::Endbr32 => {}
            M::Push => {
                if i.stack_pointer_increment() != -4 {
                    return self.no();
                }
                let v = if i.op_kind(0) == OpKind::Register || self.es_mem(0) {
                    self.lee(0)?
                } else {
                    let v = i.try_immediate(0).map_err(|_| NoSoportada(m))?;
                    self.g.k(v & masc(32), 32)
                };
                if self.g.w(v) != 32 {
                    return self.no();
                }
                let n = self.mete32(sp, v);
                self.pon_ptr(Reg::RSP, n);
            }
            M::Pop => {
                if self.ancho(0)? != 32 {
                    return self.no();
                }
                let (v, n) = self.saca32(sp);
                self.pon_ptr(Reg::RSP, n);
                if self.es_mem(0) {
                    // La dirección se calcula con ESP ya incrementado.
                    let mut d = self.dir()?;
                    if i.memory_base() == Register::ESP {
                        let t = self.g.un(U::Trunc, d, 32);
                        let t = self.suma_ptr(t, 4);
                        d = self.a_dir(t);
                    }
                    self.guarda(d, v);
                } else {
                    self.pon_op(0, v)?;
                }
            }
            M::Pushad => {
                let mut n = sp;
                for r in [Register::EAX, Register::ECX, Register::EDX, Register::EBX, Register::ESP, Register::EBP, Register::ESI, Register::EDI] {
                    let v = self.lee_reg(r)?;
                    n = self.mete32(n, v);
                }
                self.pon_ptr(Reg::RSP, n);
            }
            M::Popad => {
                let mut n = sp;
                for r in [Register::EDI, Register::ESI, Register::EBP, Register::ESP, Register::EBX, Register::EDX, Register::ECX, Register::EAX] {
                    let (v, s) = self.saca32(n);
                    n = s;
                    if r != Register::ESP {
                        self.pon_reg(r, v)?;
                    }
                }
                self.pon_ptr(Reg::RSP, n);
            }
            M::Pushfd => {
                // Solo se conocen las banderas aritméticas y DF; los demás bits quedan indefinidos.
                let mut v = self.g.indef(32);
                let k = self.g.k(!0x8cef & masc(32), 32);
                v = self.g.bin(B::And, v, k);
                v = self.banderas_en(v, &[(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7), (Reg::DF, 10), (Reg::OF, 11)]);
                let dos = self.g.k(2, 32);
                let v = self.g.bin(B::Or, v, dos);
                let n = self.mete32(sp, v);
                self.pon_ptr(Reg::RSP, n);
            }
            M::Popfd => {
                let (v, n) = self.saca32(sp);
                self.pon_ptr(Reg::RSP, n);
                self.de_banderas(v, &[(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7), (Reg::DF, 10), (Reg::OF, 11)]);
            }
            M::Sahf => {
                let v = self.lee_reg(Register::AH)?;
                self.de_banderas(v, &[(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7)]);
            }
            M::Lahf => {
                let v = self.g.indef(8);
                let k = self.g.k(0x10, 8);
                let v = self.g.bin(B::And, v, k);
                let v = self.banderas_en(v, &[(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7)]);
                let dos = self.g.k(2, 8);
                let v = self.g.bin(B::Or, v, dos);
                self.pon_reg(Register::AH, v)?;
            }
            M::Leave => {
                if i.code() != Code::Leaved {
                    return self.no();
                }
                let bp = self.lee_ptr(Reg::RBP);
                let (v, n) = self.saca32(bp);
                self.pon_ptr(Reg::RSP, n);
                self.pon_ptr(Reg::RBP, v);
            }
            M::Enter => {
                if i.code() != Code::Enterd_imm16_imm8 || i.immediate8_2nd() != 0 {
                    return self.no();
                }
                let bp = self.lee_ptr(Reg::RBP);
                let n = self.mete32(sp, bp);
                self.pon_ptr(Reg::RBP, n);
                let n = self.suma_ptr(n, (i.immediate16() as u64).wrapping_neg());
                self.pon_ptr(Reg::RSP, n);
            }
            M::Cmpxchg8b => {
                let d = self.dir()?;
                let d2 = self.mas(d, 4);
                let (lo, hi) = (self.mem(d, 32), self.mem(d2, 32));
                let [a, x, b, c] = [Register::EAX, Register::EDX, Register::EBX, Register::ECX].map(|r| self.lee_reg(r));
                let (a, x, b, c) = (a?, x?, b?, c?);
                let (p, q) = (self.g.bin(B::Eq, a, lo), self.g.bin(B::Eq, x, hi));
                let z = self.g.bin(B::And, p, q);
                let (n, m) = (self.g.si(z, b, lo), self.g.si(z, c, hi));
                self.guarda(d, n);
                self.guarda(d2, m);
                self.pon_reg(Register::EAX, lo)?;
                self.pon_reg(Register::EDX, hi)?;
                self.pon(Reg::ZF, z);
            }
            M::Call => {
                if i.stack_pointer_increment() != -4 {
                    return self.no();
                }
                let a = self.objetivo32()?;
                let v = self.g.k(sigue, 32);
                let n = self.mete32(sp, v);
                self.pon_ptr(Reg::RSP, n);
                return Ok(Some(Some(Fin::Llama { a, vuelve: sigue })));
            }
            M::Jmp => {
                let a = self.objetivo32()?;
                return Ok(Some(Some(if i.op_kind(0) == OpKind::NearBranch32 { Fin::Sigue(salto(self)?) } else { Fin::Indirecto(a) })));
            }
            M::Ret => {
                let extra = if i.op_count() == 1 { i.immediate16() as u64 } else { 0 };
                if i.stack_pointer_increment() != 4 + extra as i32 {
                    return self.no();
                }
                let (v, n) = self.saca32(sp);
                let n = self.suma_ptr(n, extra);
                self.pon_ptr(Reg::RSP, n);
                let a = self.a_dir(v);
                return Ok(Some(Some(Fin::RetornaA(a))));
            }
            M::Jecxz | M::Loop | M::Loope | M::Loopne => {
                let si = salto(self)?;
                // El contador debe ser ECX, no CX.
                if !matches!(i.code(), Code::Jecxz_rel8_32 | Code::Loop_rel8_32_ECX | Code::Loope_rel8_32_ECX | Code::Loopne_rel8_32_ECX) {
                    return self.no();
                }
                let mut n = self.lee_ptr(Reg::RCX);
                if m != M::Jecxz {
                    n = self.suma_ptr(n, u64::MAX);
                    self.pon_ptr(Reg::RCX, n);
                }
                let z = self.cero(n);
                let zf = self.g.reg(Reg::ZF);
                let nz = self.g.no(z);
                let c = match m {
                    M::Jecxz => z,
                    M::Loop => nz,
                    M::Loope => self.g.bin(B::And, nz, zf),
                    _ => { let f = self.g.no(zf); self.g.bin(B::And, nz, f) }
                };
                return Ok(Some(Some(Fin::Rama { c, si, no: Destino(sigue, 0) })));
            }
            _ => return Ok(None),
        }
        Ok(Some(None))
    }
    fn banderas_en(&mut self, mut v: Id, fs: &[(Reg, u64)]) -> Id {
        let w = self.g.w(v);
        for &(r, b) in fs {
            let f = self.g.reg(r);
            let f = self.g.un(U::Zext, f, w);
            let k = self.g.k(b, w);
            let f = self.g.bin(B::Shl, f, k);
            v = self.g.bin(B::Or, v, f);
        }
        v
    }
    fn de_banderas(&mut self, v: Id, fs: &[(Reg, u64)]) {
        for &(r, b) in fs {
            let k = self.g.k(b, self.g.w(v));
            let f = self.bit(v, k);
            self.pon(r, f);
        }
    }
}
