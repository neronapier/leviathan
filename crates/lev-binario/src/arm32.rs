//! ARM de 32 bits (A32 y Thumb): recorrido del código y desensamblado.
//!
//! El bit 0 de una dirección de código indica Thumb, como en BX. Aquí `dir` va sin él y el modo, aparte; los destinos
//! de los flujos lo llevan.

use crate::analisis::{Contexto, Flujo, Paso, Pila, Tabla};
use crate::lectura::{u16, u32};
use crate::valores::{Registros, Texto, Valor};
use yaxpeax_arch::{Decoder as _, LengthedInstruction, U8Reader};
use yaxpeax_arm::armv7::InstDecoder;

/// Registros que una llamada puede cambiar: r0-r3, r12 y lr.
const VOLATILES: u32 = 0x500f;

/// Bytes de la instrucción Thumb que empieza por esta media palabra.
pub fn largo_t(h: u32) -> u32 {
    if h >> 11 >= 0x1d { 4 } else { 2 }
}

/// Una instrucción a medio interpretar.
struct P<'a, 'b, 'c> {
    cx: &'a Contexto<'b>,
    r: &'c mut Registros,
    tablas: &'c mut Vec<Tabla>,
    /// Lo que vale el PC al leerlo.
    pc: u64,
    thumb: bool,
    x: Paso,
}

fn extiende(v: u32, bits: u32) -> i64 {
    i64::from((v << (32 - bits)) as i32 >> (32 - bits))
}
fn lejos(pc: u64, k: i64) -> u64 {
    pc.wrapping_add_signed(k) & 0xffff_ffff
}

impl P<'_, '_, '_> {
    fn val(&self, n: u32) -> Option<Valor> {
        if n == 15 { Some(Valor::Const(self.pc)) } else { self.r.val(n as usize) }
    }
    fn olvida(&mut self, mascara: u32) {
        (0..15).filter(|n| mascara >> n & 1 != 0).for_each(|n| self.r.pon(n, None));
        if mascara >> 13 & 1 != 0 && self.x.pila == Pila::Igual {
            self.x.pila = Pila::Desconocida;
        }
    }
    /// Escribe un registro que no es SP; si es r15, salta.
    fn pon(&mut self, rd: u32, v: Option<Valor>, cita: bool) {
        if rd == 15 {
            return self.salta(v, !self.thumb);
        }
        // Si la instrucción es condicional no se sabe qué queda.
        let v = v.filter(|_| !self.x.quiza);
        if let (Some(Valor::Const(d)), true) = (v, cita) {
            self.x.cita = Some(d);
        }
        self.r.pon(rd as usize, v);
        if rd == 13 && self.x.pila == Pila::Igual {
            self.x.pila = Pila::Desconocida;
        }
    }
    fn mueve_pila(&mut self, n: i64) {
        self.x.pila = if self.x.quiza { Pila::Desconocida } else { Pila::Mueve(n) };
    }
    /// `cambia`: el bit 0 del valor elige el modo, como en BX y en las cargas; si no, sigue el actual.
    fn salta(&mut self, v: Option<Valor>, cambia: bool) {
        self.x.flujo = self.r.salta(self.cx, v, self.tablas);
        if let (Flujo::Salto(d), false) = (self.x.flujo, cambia) {
            self.x.flujo = Flujo::Salto(d | 1);
        }
    }
    fn llama(&mut self, v: Option<Valor>) {
        self.x.flujo = self.r.llama(self.cx, v);
        self.r.llamada(VOLATILES);
    }
    /// Suma con el índice desconocido: apunta dentro de una tabla, por baja que sea su dirección.
    fn suma(&self, a: Option<Valor>, b: Option<Valor>) -> Option<Valor> {
        match (a, b) {
            (Some(Valor::Const(t)), None) => Some(Valor::Punto(t)),
            _ => self.r.suma(a, b),
        }
    }
    /// Dato dentro del código, con su valor si es una palabra.
    fn literal(&mut self, d: u64, n: u64) -> Option<Valor> {
        self.x.dato = Some((d, n));
        if n == 4 { self.cx.bin.u32(d).map(|v| Valor::Const(v.into())) } else { None }
    }
    /// ¿Puede ser una dirección absoluta lo que hay en un literal? Con base cero son desplazamientos.
    fn absolutas(&self) -> bool {
        self.cx.bin.base != 0
    }
    /// Carga de `ancho` bytes en `rt`.
    fn carga(&mut self, rt: u32, a: Option<Valor>, ancho: u8, signo: bool) {
        let v = self.r.lee(self.cx, a, 0, ancho, signo);
        if rt == 15 { self.salta(v, true) } else { self.pon(rt, v, false) }
    }
    fn compara(&mut self, n: u32) {
        self.r.cmp = Some(n);
    }
    /// Una comprobación de límites con esta condición deja pasar tantas entradas.
    fn acota(&mut self, cond: u32) {
        match (cond, self.r.cmp) {
            (8 | 9, Some(n)) => self.r.cota = n.checked_add(1),
            (2 | 3, Some(n)) => self.r.cota = Some(n),
            _ => {}
        }
    }
    /// Cargas y descargas múltiples.
    fn varios(&mut self, w: u32, carga: bool, sube: bool, act: bool, rn: u32) {
        let lista = w & 0xffff;
        let n = 4 * i64::from(lista.count_ones());
        if rn == 13 && act {
            self.mueve_pila(if sube { -n } else { n });
        } else if act {
            self.r.pon(rn as usize, None);
        }
        if carga {
            if lista >> 13 & 1 != 0 {
                self.x.pila = Pila::Cierra;
            }
            self.olvida(lista);
            if lista >> 15 != 0 {
                self.x.flujo = Flujo::Retorno;
            }
        }
    }
    /// Coprocesadores: VFP, NEON y los registros del sistema. La codificación es la misma en los dos modos.
    fn copro(&mut self, w: u32) {
        let (cp, rn, rd) = (w >> 8 & 15, w >> 16 & 15, w >> 12 & 15);
        if w >> 25 & 7 == 6 {
            let (p, u, act, carga) = (w >> 24 & 1, w >> 23 & 1 == 1, w >> 21 & 1 == 1, w >> 20 & 1 == 1);
            if w >> 21 & 0x7f == 0x62 {
                // Entre dos registros enteros y uno de coma flotante.
                if carga { self.olvida(1 << rd | 1 << rn) }
                return;
            }
            let n = 4 * i64::from(w & 0xff);
            if rn == 15 && p == 1 && carga && matches!(cp, 10 | 11) {
                self.literal(lejos(self.pc & !3, if u { n } else { -n }), if cp == 11 { 8 } else { 4 });
            }
            if act && rn == 13 {
                self.mueve_pila(if u { -n } else { n });
            } else if act && rn != 15 {
                self.r.pon(rn as usize, None);
            }
        } else if w >> 24 & 15 == 14 && w >> 4 & 1 == 1 && w >> 20 & 1 == 1 && rd != 15 {
            self.olvida(1 << rd);
        }
        self.x.rara |= !matches!(cp, 9..=11 | 13..=15);
    }

    fn a32(&mut self, w: u32) {
        let cond = w >> 28;
        let (rn, rd, rs, rm) = (w >> 16 & 15, w >> 12 & 15, w >> 8 & 15, w & 15);
        if cond == 15 {
            match w >> 24 & 15 {
                2 | 3 | 5..=7 | 12..=14 => {}
                4 => {
                    if w >> 20 & 1 == 0 && rn == 13 && rm != 15 {
                        self.x.pila = Pila::Desconocida;
                    }
                }
                1 => self.x.rara = true,
                10 | 11 => {
                    self.x.flujo = Flujo::Llamada(lejos(self.pc, extiende(w & 0xff_ffff, 24) << 2 | i64::from(w >> 24 & 1) << 1) | 1);
                    self.r.llamada(VOLATILES);
                }
                _ => self.x.flujo = Flujo::Invalida,
            }
            return;
        }
        if w == 0 {
            self.x.flujo = Flujo::Invalida;
            return;
        }
        self.acota(cond);
        self.x.quiza = cond != 14;
        let (l20, s21, u23, p24) = (w >> 20 & 1 == 1, w >> 21 & 1 == 1, w >> 23 & 1 == 1, w >> 24 & 1 == 1);
        match w >> 25 & 7 {
            0 if w & 0xf0 == 0x90 => {
                // Productos; con el bit 24, cargas exclusivas.
                if p24 { self.olvida(1 << rd) } else { self.olvida(1 << rn | if u23 { 1 << rd } else { 0 }) }
            }
            0 if w & 0x90 == 0x90 => {
                let par = !l20 && w >> 5 & 3 >= 2;
                if l20 || par && w >> 5 & 3 == 2 {
                    self.olvida(1 << rd | if par { 1 << ((rd + 1) & 15) } else { 0 });
                }
                if w >> 22 & 1 == 1 && rn == 15 {
                    let n = i64::from(w >> 4 & 0xf0 | w & 15);
                    self.literal(lejos(self.pc, if u23 { n } else { -n }), if par { 8 } else { 2 });
                }
                if !p24 || s21 {
                    let n = i64::from(w >> 4 & 0xf0 | w & 15);
                    if rn == 13 && w >> 22 & 1 == 1 { self.mueve_pila(if u23 { -n } else { n }) } else { self.olvida(1 << rn) }
                }
            }
            0 if w >> 23 & 3 == 2 && !l20 => match w >> 4 & 0xffff {
                x if x & 0xfff == 0xff1 && s21 && w >> 22 & 1 == 0 => {
                    if rm == 14 { self.x.flujo = Flujo::Retorno } else { let v = self.val(rm); self.salta(v, true) }
                }
                x if x & 0xfff == 0xff3 && s21 && w >> 22 & 1 == 0 => {
                    let v = self.val(rm);
                    self.llama(v);
                }
                x if x & 15 == 7 => {
                    if s21 && w >> 22 & 1 == 0 { self.x.flujo = Flujo::Fin } else { self.x.rara = true }
                }
                x if x & 8 != 0 => self.olvida(1 << rn | 1 << rd),
                x if x & 15 == 0 && s21 => {}
                _ => self.olvida(1 << rd),
            },
            1 if w >> 23 & 3 == 2 && !l20 => {
                let imm = u64::from(rn << 12 | w & 0xfff);
                match w >> 21 & 3 {
                    0 => self.pon(rd, Some(Valor::Const(imm)), false),
                    2 => self.alta(rd, imm),
                    _ => {}
                }
            }
            c @ (0 | 1) => {
                let op = w >> 21 & 15;
                let imm = if c == 1 { Some((w & 0xff).rotate_right(2 * rs)) } else { None };
                if (8..12).contains(&op) {
                    if let (10, Some(n)) = (op, imm) {
                        self.compara(n);
                    }
                    return;
                }
                if c == 0 && op == 4 && rd == 15 && rn == 15 && w & 0xff0 == 0x100 {
                    // Salta por encima de tantas instrucciones: detrás hay un salto por caso.
                    self.tablas.push(Tabla::Codigo { dir: self.pc, limite: self.r.cota });
                    self.x.flujo = Flujo::SaltoIndirecto;
                    return;
                }
                if op == 13 && rd == 15 && c == 0 && w & 0xff0 == 0 && rm == 14 {
                    self.x.flujo = Flujo::Retorno;
                    return;
                }
                let b = match imm {
                    Some(n) => Some(Valor::Const(n.into())),
                    None if w & 0xff0 == 0 => self.val(rm),
                    None => None,
                };
                self.aritmetica(op, rd, rn, b, imm);
                if rd == 15 && l20 {
                    self.x.flujo = Flujo::Fin;
                }
            }
            3 if w >> 4 & 1 == 1 => {
                if w & 0x0ff0_00f0 == 0x07f0_00f0 { self.x.flujo = Flujo::Fin } else { self.olvida(1 << rd | if w >> 23 & 3 == 2 { 1 << rn } else { 0 }) }
            }
            c @ (2 | 3) => {
                let n = i64::from(w & 0xfff);
                let k = if c == 2 { Some(Valor::Const(if u23 { n } else { -n } as u64 & 0xffff_ffff)) } else if w & 0xff0 == 0 && u23 { self.val(rm) } else { None };
                let base = self.val(rn);
                if l20 {
                    if rd == 15 && rn == 13 && !p24 {
                        self.x.flujo = Flujo::Retorno;
                    } else if rn == 15 && c == 2 && p24 {
                        let v = self.literal(lejos(self.pc, if u23 { n } else { -n }), 4).filter(|_| w >> 22 & 1 == 0);
                        let absolutas = self.absolutas();
                        self.pon(rd, v, absolutas);
                    } else {
                        let a = if p24 { self.suma(base, k) } else { base };
                        self.carga(rd, a, if w >> 22 & 1 == 1 { 1 } else { 4 }, false);
                    }
                }
                if !p24 || s21 {
                    if rn == 13 && c == 2 { self.mueve_pila(if u23 { -n } else { n }) } else { self.olvida(1 << rn) }
                }
            }
            4 => {
                self.varios(w, l20, u23, s21, rn);
                self.x.rara |= w >> 22 & 1 == 1;
            }
            5 => {
                let d = lejos(self.pc, extiende(w & 0xff_ffff, 24) << 2);
                if p24 {
                    self.x.flujo = Flujo::Llamada(d);
                    self.r.llamada(VOLATILES);
                } else {
                    self.x.flujo = if cond == 14 { Flujo::Salto(d) } else { Flujo::Condicional(d) };
                    self.x.quiza = false;
                }
            }
            7 if p24 => {}
            _ => self.copro(w),
        }
    }
    /// MOVT: la mitad alta de una constante.
    fn alta(&mut self, rd: u32, imm: u64) {
        let v = if let Some(Valor::Const(b)) = self.r.val(rd as usize) { Some(Valor::Const(b & 0xffff | imm << 16)) } else { None };
        let absolutas = self.absolutas();
        self.pon(rd, v, absolutas);
    }
    /// Operación de A32 con su segundo operando ya calculado.
    fn aritmetica(&mut self, op: u32, rd: u32, rn: u32, b: Option<Valor>, imm: Option<u32>) {
        if rd == 13 {
            match (op, rn, imm) {
                (4, 13, Some(n)) => self.mueve_pila(-i64::from(n)),
                (2, 13, Some(n)) => self.mueve_pila(n.into()),
                _ => self.x.pila = Pila::Desconocida,
            }
            return self.r.pon(13, None);
        }
        let v = match (op, imm) {
            (4, _) => { let a = self.val(rn); self.suma(a, b).or_else(|| self.suma(b, a)) }
            (2, Some(n)) => self.r.suma_k(self.val(rn), -i64::from(n)),
            (13, _) => b,
            _ => None,
        };
        // Solo cita una dirección lo que se forma sumando al PC o a una constante grande.
        self.pon(rd, v, op == 4 || op == 2 && rn == 15);
    }

    fn t16(&mut self, h: u32, sigue: u32) {
        let (bajo, rm3) = (h & 7, h >> 3 & 7);
        let imm8 = h & 0xff;
        let r8 = h >> 8 & 7;
        match h >> 11 {
            0 if h == 0 && sigue == 0 => self.x.flujo = Flujo::Invalida,
            0 if h >> 6 == 0 => { let v = self.val(rm3); self.pon(bajo, v, false) }
            0..=2 => self.olvida(1 << bajo),
            3 => {
                let n = h >> 6 & 7;
                let (a, b) = (self.val(rm3), if h >> 10 & 1 == 1 { Some(Valor::Const(n.into())) } else { self.val(n) });
                let v = if h >> 9 & 1 == 0 { self.r.suma(a, b) } else { None };
                self.pon(bajo, v, true);
            }
            4 => self.pon(r8, Some(Valor::Const(imm8.into())), false),
            5 => self.compara(imm8),
            6 | 7 => {
                let k = i64::from(imm8);
                let v = self.r.suma_k(self.val(r8), if h >> 11 == 6 { k } else { -k });
                self.pon(r8, v, true);
            }
            8 if h >> 10 & 1 == 0 => {
                if !matches!(h >> 6 & 15, 8 | 10 | 11) {
                    self.olvida(1 << bajo);
                }
            }
            8 => {
                let (rm, rd) = (h >> 3 & 15, h >> 4 & 8 | bajo);
                match h >> 8 & 3 {
                    0 => {
                        let (a, b) = (self.val(rd), self.val(rm));
                        if rd == 13 { self.x.pila = Pila::Desconocida }
                        let v = if rd == 15 { None } else { self.r.suma(a, b) };
                        self.pon(rd, v, true);
                    }
                    1 => {}
                    2 if rd == 15 && rm == 14 => self.x.flujo = Flujo::Retorno,
                    2 => { let v = self.val(rm); self.pon(rd, v, false) }
                    _ if h >> 7 & 1 == 1 => { let v = self.val(rm); self.llama(v) }
                    _ if rm == 14 => self.x.flujo = Flujo::Retorno,
                    // `bx pc` pasa a A32 en la palabra siguiente.
                    _ if rm == 15 => self.x.flujo = Flujo::Salto(self.pc & !3),
                    _ => { let v = self.val(rm); self.salta(v, true) }
                }
            }
            9 => {
                let v = self.literal((self.pc & !3) + 4 * u64::from(imm8), 4);
                let absolutas = self.absolutas();
                self.pon(r8, v, absolutas);
            }
            10 | 11 => {
                let op = h >> 9 & 7;
                if op >= 3 {
                    let a = self.suma(self.val(rm3), self.val(h >> 6 & 7)).or_else(|| self.suma(self.val(h >> 6 & 7), self.val(rm3)));
                    self.carga(bajo, a, [0, 0, 0, 1, 4, 2, 1, 2][op as usize], matches!(op, 3 | 7));
                }
            }
            c @ 12..=17 => {
                if c & 1 == 1 {
                    let (ancho, k) = match c { 13 => (4u8, 4), 15 => (1, 1), _ => (2, 2) };
                    let a = self.r.suma_k(self.val(rm3), i64::from(h >> 6 & 31) * k);
                    self.carga(bajo, a, ancho, false);
                }
            }
            18 => {}
            19 => self.olvida(1 << r8),
            20 => self.pon(r8, Some(Valor::Const((self.pc & !3) + 4 * u64::from(imm8))), true),
            21 => self.olvida(1 << r8),
            22 | 23 => match h >> 8 & 15 {
                0 => {
                    let n = 4 * i64::from(h & 0x7f);
                    self.mueve_pila(if h >> 7 & 1 == 0 { -n } else { n });
                }
                1 | 3 | 9 | 11 => self.x.flujo = Flujo::Condicional(lejos(self.pc, i64::from((h >> 9 & 1) << 6 | (h >> 3 & 31) << 1)) | 1),
                2 => self.olvida(1 << bajo),
                4 | 5 => self.varios(h & 0xff | (h >> 8 & 1) << 14, false, false, true, 13),
                12 | 13 => self.varios(h & 0xff | (h >> 8 & 1) << 15, true, true, true, 13),
                10 if h >> 6 & 3 != 2 => self.olvida(1 << bajo),
                14 => self.x.flujo = Flujo::Fin,
                15 => {
                    if h & 15 != 0 {
                        self.r.it = 4 - (h & 15).trailing_zeros() as u8;
                    }
                }
                _ => self.x.rara = true,
            },
            24 => self.r.pon(r8 as usize, None),
            25 => self.olvida(imm8 | 1 << r8),
            26 | 27 => match h >> 8 & 15 {
                14 => self.x.flujo = Flujo::Fin,
                15 => {}
                c => {
                    self.acota(c);
                    self.x.flujo = Flujo::Condicional(lejos(self.pc, extiende(imm8, 8) << 1) | 1);
                }
            },
            _ => self.salto_t(lejos(self.pc, extiende(h & 0x7ff, 11) << 1) | 1),
        }
    }
    fn salto_t(&mut self, d: u64) {
        self.x.flujo = if self.x.quiza { Flujo::Condicional(d) } else { Flujo::Salto(d) };
        self.x.quiza = false;
    }
    fn t32(&mut self, w: u32) {
        let (rn, rt, rd, rm) = (w >> 16 & 15, w >> 12 & 15, w >> 8 & 15, w & 15);
        let (l20, act, u23, p24) = (w >> 20 & 1 == 1, w >> 21 & 1 == 1, w >> 23 & 1 == 1, w >> 24 & 1 == 1);
        match w >> 25 {
            0x74 if w >> 22 & 1 == 0 => {
                self.x.rara |= u23 == p24;
                self.varios(w, l20, u23, act, rn);
            }
            0x74 => {
                if w & 0xfff0_ffe0 == 0xe8d0_f000 {
                    let base = if rn == 15 { Some(self.pc) } else if let Some(Valor::Const(c)) = self.val(rn) { Some(c) } else { None };
                    if let Some(dir) = base {
                        self.tablas.push(Tabla::Relativa { dir, ancho: 1 + (w >> 4 & 1) as u8, signo: false, desp: 1, base: self.pc, limite: self.r.cota });
                    }
                    self.x.flujo = Flujo::SaltoIndirecto;
                    return;
                }
                let n = 4 * i64::from(w & 0xff);
                let doble = p24 || act;
                if l20 && rn == 15 && doble {
                    self.literal(lejos(self.pc & !3, if u23 { n } else { -n }), 8);
                }
                if act && rn == 13 {
                    self.mueve_pila(if u23 { -n } else { n });
                } else if act && doble && rn != 15 {
                    self.olvida(1 << rn);
                }
                // Las exclusivas dejan el estado en uno u otro campo: se olvidan los dos.
                self.olvida(if l20 { 1 << rt | 1 << rd } else if doble { 0 } else { (1 << rd | 1 << rm) & !(1 << 13) } & 0x7fff);
            }
            0x75 => {
                let op = w >> 21 & 15;
                if rd == 15 {
                    return;
                }
                let b = if w & 0x70f0 == 0 { self.val(rm) } else { None };
                match op {
                    8 => self.aritmetica(4, rd, rn, b, None),
                    2 if rn == 15 => self.pon(rd, b, false),
                    _ => self.olvida(1 << rd),
                }
            }
            _ if w >> 27 == 0x1e && w >> 15 & 1 == 0 => {
                let i = w >> 26 & 1;
                let doce = i << 11 | (w >> 12 & 7) << 8 | w & 0xff;
                if w >> 25 & 1 == 0 {
                    let op = w >> 21 & 15;
                    let imm = expande(doce);
                    match op {
                        13 if rd == 15 => self.compara(imm),
                        _ if rd == 15 => {}
                        8 => self.aritmetica(4, rd, rn, Some(Valor::Const(imm.into())), Some(imm)),
                        13 => self.aritmetica(2, rd, rn, None, Some(imm)),
                        2 if rn == 15 => self.pon(rd, Some(Valor::Const(imm.into())), false),
                        _ => self.olvida(1 << rd),
                    }
                } else {
                    let dieciseis = u64::from(rn << 12 | doce);
                    // ADR toma el PC alineado.
                    let antes = self.pc;
                    self.pc &= !3;
                    match w >> 20 & 31 {
                        0 => self.aritmetica(4, rd, rn, Some(Valor::Const(doce.into())), Some(doce)),
                        10 => self.aritmetica(2, rd, rn, None, Some(doce)),
                        4 => self.pon(rd, Some(Valor::Const(dieciseis)), false),
                        12 => self.alta(rd, dieciseis),
                        _ => self.olvida(1 << rd & 0x7fff),
                    }
                    self.pc = antes;
                }
            }
            _ if w >> 27 == 0x1e => {
                let (s, j1, j2) = (w >> 26 & 1, w >> 13 & 1, w >> 11 & 1);
                let (i1, i2) = (1 ^ j1 ^ s, 1 ^ j2 ^ s);
                let largo = extiende(s << 24 | i1 << 23 | i2 << 22 | (w >> 16 & 0x3ff) << 12 | (w & 0x7ff) << 1, 25);
                match (w >> 14 & 1, w >> 12 & 1) {
                    (1, t) => {
                        self.x.flujo = Flujo::Llamada(if t == 1 { lejos(self.pc, largo) | 1 } else { lejos(self.pc & !3, largo & !3) });
                        self.r.llamada(VOLATILES);
                    }
                    (0, 1) => self.salto_t(lejos(self.pc, largo) | 1),
                    _ => match w >> 22 & 15 {
                        14 | 15 => {
                            if w & 0xfff0_f000 == 0xf7f0_a000 || w & 0xffff_ff00 == 0xf3de_8f00 {
                                self.x.flujo = Flujo::Fin;
                            } else if matches!(w >> 20 & 0xfff, 0xf3e | 0xf3f) {
                                self.olvida(1 << rd & 0x7fff);
                            }
                        }
                        c => {
                            self.acota(c);
                            let k = extiende(s << 20 | j2 << 19 | j1 << 18 | (w >> 16 & 0x3f) << 12 | (w & 0x7ff) << 1, 21);
                            self.x.flujo = Flujo::Condicional(lejos(self.pc, k) | 1);
                        }
                    },
                }
            }
            0x7c => self.simple_t(w, rn, rt, rm, l20, u23),
            0x7d => self.olvida((1 << rd | if w >> 23 == 0x1f7 { 1 << rt } else { 0 }) & 0x7fff),
            _ if w >> 24 & 0xef == 0xef => {}
            _ => self.copro(w),
        }
    }
    /// Cargas y descargas de un registro en Thumb de 32 bits.
    fn simple_t(&mut self, w: u32, rn: u32, rt: u32, rm: u32, l20: bool, u23: bool) {
        if w >> 24 & 1 == 1 && !l20 {
            // Estructuras de NEON.
            if rn == 13 && rm != 15 {
                self.x.pila = Pila::Desconocida;
            }
            return;
        }
        let ancho = 1u8 << (w >> 21 & 3);
        if ancho == 8 {
            self.x.flujo = Flujo::Invalida;
            return;
        }
        let (n12, n8) = (i64::from(w & 0xfff), i64::from(w & 0xff));
        let con_indice = !u23 && w >> 11 & 1 == 0 && rn != 15;
        let act = !u23 && w >> 11 & 1 == 1 && w >> 8 & 1 == 1 && rn != 15;
        let (antes, suma) = (w >> 10 & 1 == 1, w >> 9 & 1 == 1);
        if l20 && !(rt == 15 && ancho < 4) {
            if rn == 15 {
                let v = self.literal(lejos(self.pc & !3, if u23 { n12 } else { -n12 }), ancho.into()).filter(|_| ancho == 4);
                let absolutas = self.absolutas();
                self.pon(rt, v, absolutas);
            } else if rt == 15 && rn == 13 {
                self.x.flujo = Flujo::Retorno;
            } else {
                let k = if con_indice { if w >> 4 & 3 == 0 { self.val(rm) } else { None } } else { Some(Valor::Const(if u23 { n12 } else if !antes { 0 } else if suma { n8 } else { -n8 } as u64 & 0xffff_ffff)) };
                let a = self.suma(self.val(rn), k);
                self.carga(rt, a, ancho, w >> 24 & 1 == 1);
            }
        }
        if act {
            if rn == 13 { self.mueve_pila(if suma { -n8 } else { n8 }) } else { self.olvida(1 << rn) }
        }
    }
}

/// Inmediato de doce bits de Thumb.
fn expande(i: u32) -> u32 {
    let b = i & 0xff;
    match i >> 8 {
        0 => b,
        1 => b << 16 | b,
        2 => b << 24 | b << 8,
        3 => b * 0x0101_0101,
        _ => (b | 0x80).rotate_right(i >> 7),
    }
}

pub(crate) fn paso(cx: &Contexto, b: &[u8], dir: u64, thumb: bool, r: &mut Registros, tablas: &mut Vec<Tabla>) -> Paso {
    let mut p = P { cx, r, tablas, pc: dir + if thumb { 4 } else { 8 }, thumb, x: Paso { largo: 4, flujo: Flujo::Sigue, ..Default::default() } };
    if !thumb {
        match u32(b, 0) {
            Some(w) if dir.is_multiple_of(4) => p.a32(w),
            _ => p.x.flujo = Flujo::Invalida,
        }
        // Con `mov lr, pc` justo delante, el salto es una llamada. Si es directa, LLVM solo la escribe así, en lugar de
        // con `bl`, cuando no vuelve.
        if matches!(p.x.flujo, Flujo::Salto(_) | Flujo::SaltoRanura(_) | Flujo::SaltoIndirecto) && cx.bin.u32(dir.wrapping_sub(4)) == Some(0xe1a0_e00f) {
            p.x.flujo = match p.x.flujo {
                Flujo::Salto(d) => Flujo::Llamada(d),
                Flujo::SaltoRanura(d) => Flujo::LlamadaRanura(d),
                _ => Flujo::Sigue,
            };
            p.x.muere = matches!(p.x.flujo, Flujo::Llamada(_));
            p.r.llamada(VOLATILES);
        }
        return p.x;
    }
    let Some(h) = u16(b, 0).map(u32::from) else { return Paso { largo: 2, flujo: Flujo::Invalida, ..Default::default() } };
    p.x.largo = largo_t(h);
    p.x.quiza = p.r.it > 0;
    p.r.it = p.r.it.saturating_sub(1);
    let bajo = u16(b, 2).map(u32::from);
    match (p.x.largo, bajo) {
        (2, _) => p.t16(h, bajo.unwrap_or(0)),
        (_, Some(l)) => p.t32(h << 16 | l),
        _ => p.x.flujo = Flujo::Invalida,
    }
    // Un salto condicional ya dice que puede no hacerse.
    if matches!(p.x.flujo, Flujo::Condicional(_)) {
        p.x.quiza = false;
    }
    p.x
}

/// Entrada de la PLT: `add ip, pc, #n; add ip, ip, #n; ldr pc, [ip, #n]!`, o con el desplazamiento en un literal.
pub(crate) fn es_plt(bin: &crate::modelo::Binario, dir: u64) -> bool {
    bin.u32(dir).is_some_and(|w| matches!(w & 0xffff_f000, 0xe28f_c000 | 0xe59f_c000)) && dir.is_multiple_of(4)
}

/// Bytes de relleno que empiezan en `b`: ceros, NOP de los dos modos y la trampa de los enlazadores.
pub(crate) fn relleno(b: &[u8], dir: u64) -> usize {
    match (u16(b, 0), u32(b, 0)) {
        (_, Some(0xe1a0_0000 | 0xe320_f000)) if dir.is_multiple_of(4) => 4,
        (_, Some(0x8000_f3af)) => 4,
        (Some(0 | 0xbf00 | 0x46c0 | 0xd4d4), _) => 2,
        _ => 0,
    }
}

/// Desensambla la instrucción de `dir` (con el bit 0 si es Thumb) y dice cuántos bytes ocupa; lo que no se reconoce
/// queda como `.word`.
pub fn texto(dir: u64, b: &[u8]) -> (Texto, usize) {
    let thumb = dir & 1 == 1;
    let n = if thumb { u16(b, 0).map_or(2, |h| largo_t(h.into()) as usize) } else { 4 };
    let palabra = b.iter().take(n).rev().fold(0u32, |a, x| a << 8 | u32::from(*x));
    let suelta = || Texto { nemonico: if n == 4 { ".WORD" } else { ".HALF" }.into(), operandos: format!("0x{palabra:0w$x}", w = 2 * n), ..Default::default() };
    if b.len() < n {
        return (suelta(), n);
    }
    let w = if thumb && n == 4 { palabra.rotate_left(16) } else { palabra };
    let t = vfp(w, thumb).or_else(|| {
        // Los saltos se escriben aquí: la biblioteca los da relativos.
        let pc = (dir & !1) + if thumb { 4 } else { 8 };
        let d = InstDecoder::armv7().with_thumb_mode(thumb);
        let i = d.decode(&mut U8Reader::new(&b[..n])).ok().filter(|i| i.len().to_const() as usize == n)?;
        let t = i.to_string();
        let (nem, ops) = t.split_once(' ').unwrap_or((&t, ""));
        let mut t = Texto { nemonico: nem.to_uppercase(), operandos: ops.trim().to_string(), ..Default::default() };
        if let Some((d, _)) = destino(w, thumb, n, pc) {
            let k = t.operandos.rfind('$').unwrap_or(t.operandos.len());
            t.operandos.truncate(k);
            t.operandos += &format!("0x{:x}", d & !1);
            t.destino = Some(d);
        }
        Some(t)
    });
    let mut t = t.unwrap_or_else(suelta);
    t.termina_bloque = termina(w, thumb, n);
    (t, n)
}
/// Destino de un salto directo y si es una llamada.
fn destino(w: u32, thumb: bool, n: usize, pc: u64) -> Option<(u64, bool)> {
    if !thumb {
        let k = extiende(w & 0xff_ffff, 24) << 2;
        return match (w >> 28, w >> 25 & 7) {
            (15, 5) => Some((lejos(pc, k | i64::from(w >> 24 & 1) << 1) | 1, true)),
            (0..15, 5) => Some((lejos(pc, k), w >> 24 & 1 == 1)),
            _ => None,
        };
    }
    if n == 2 {
        return match w >> 12 {
            13 if w >> 8 & 15 < 14 => Some((lejos(pc, extiende(w & 0xff, 8) << 1) | 1, false)),
            14 => Some((lejos(pc, extiende(w & 0x7ff, 11) << 1) | 1, false)),
            11 if w & 0x500 == 0x100 => Some((lejos(pc, i64::from((w >> 9 & 1) << 6 | (w >> 3 & 31) << 1)) | 1, false)),
            _ => None,
        };
    }
    if w >> 27 != 0x1e || w >> 15 & 1 == 0 {
        return None;
    }
    let (s, j1, j2) = (w >> 26 & 1, w >> 13 & 1, w >> 11 & 1);
    let largo = extiende(s << 24 | (1 ^ j1 ^ s) << 23 | (1 ^ j2 ^ s) << 22 | (w >> 16 & 0x3ff) << 12 | (w & 0x7ff) << 1, 25);
    match (w >> 14 & 1, w >> 12 & 1) {
        (1, 1) => Some((lejos(pc, largo) | 1, true)),
        (1, _) => Some((lejos(pc & !3, largo & !3), true)),
        (_, 1) => Some((lejos(pc, largo) | 1, false)),
        _ if w >> 22 & 15 < 14 => Some((lejos(pc, extiende(s << 20 | j2 << 19 | j1 << 18 | (w >> 16 & 0x3f) << 12 | (w & 0x7ff) << 1, 21)) | 1, false)),
        _ => None,
    }
}
fn termina(w: u32, thumb: bool, n: usize) -> bool {
    if destino(w, thumb, n, 0).is_some_and(|d| !d.1) {
        return true;
    }
    match (thumb, n) {
        (false, _) => w >> 28 != 15 && (w & 0x0fff_fff0 == 0x012f_ff10 || w & 0x0e10_8000 == 0x0810_8000 || w & 0x0c10_f000 == 0x0410_f000 || w & 0x0c00_f000 == 0xf000 && w >> 23 & 3 != 2 && w & 0x90 != 0x90),
        (true, 2) => w & 0xff80 == 0x4700 || w & 0xff00 == 0xbd00 || w & 0xff87 == 0x4687,
        _ => w & 0xfff0_ffe0 == 0xe8d0_f000 || w & 0xfe50_8000 == 0xe810_8000 || w & 0xff70_f000 == 0xf850_f000,
    }
}
/// Coma flotante escalar, que la biblioteca no conoce.
fn vfp(w: u32, thumb: bool) -> Option<Texto> {
    const C: [&str; 15] = ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", ""];
    let c = *C.get((w >> 28) as usize).filter(|_| !thumb || w >> 28 == 14)?;
    let doble = match w >> 8 & 15 { 10 => false, 11 => true, _ => return None };
    let (f, dp) = if doble { ("d", "f64") } else { ("s", "f32") };
    let num = |alto: u32, bajo: u32, d: bool| if d { bajo << 4 | alto } else { alto << 1 | bajo };
    let (vd, vn, vm) = (num(w >> 12 & 15, w >> 22 & 1, doble), num(w >> 16 & 15, w >> 7 & 1, doble), num(w & 15, w >> 5 & 1, doble));
    let r = |n: u32| match n { 13 => "sp".into(), 14 => "lr".into(), 15 => "pc".into(), n => format!("r{n}") };
    let (rn, rt) = (r(w >> 16 & 15), r(w >> 12 & 15));
    let t = |n: &str, o: String| Some(Texto { nemonico: n.to_uppercase(), operandos: o, ..Default::default() });
    let k = 4 * (w & 0xff);
    if w >> 25 & 7 == 6 {
        let (p, u, act, carga) = (w >> 24 & 1, w >> 23 & 1, w >> 21 & 1, w >> 20 & 1);
        if w >> 21 & 0x7f == 0x62 {
            if w & 0xd0 != 0x10 { return None }
            let s = if doble { format!("d{vm}") } else { format!("s{vm}, s{}", vm + 1) };
            return t(&format!("vmov{c}"), if carga == 1 { format!("{rt}, {rn}, {s}") } else { format!("{s}, {rt}, {rn}") });
        }
        if p == 1 && act == 0 {
            return t(&format!("{}{c}", if carga == 1 { "vldr" } else { "vstr" }), format!("{f}{vd}, [{rn}{}]", if k == 0 { String::new() } else { format!(", #{}{k}", if u == 1 { "" } else { "-" }) }));
        }
        let n = if doble { (w & 0xff) / 2 } else { w & 0xff };
        if n == 0 || p == u { return None }
        let lista = if n == 1 { format!("{{{f}{vd}}}") } else { format!("{{{f}{vd}-{f}{}}}", vd + n - 1) };
        return match (rn.as_str(), act, carga, u) {
            ("sp", 1, 1, 1) => t(&format!("vpop{c}"), lista),
            ("sp", 1, 0, 0) => t(&format!("vpush{c}"), lista),
            _ => t(&format!("{}{}{c}", if carga == 1 { "vldm" } else { "vstm" }, if u == 1 { "ia" } else { "db" }), format!("{rn}{}, {lista}", if act == 1 { "!" } else { "" })),
        };
    }
    if w >> 24 & 15 != 14 {
        return None;
    }
    if w >> 4 & 1 == 1 {
        return match (w >> 20 & 15, doble) {
            (0, false) => t(&format!("vmov{c}"), format!("s{vn}, {rt}")),
            (1, false) => t(&format!("vmov{c}"), format!("{rt}, s{vn}")),
            (15, false) => t(&format!("vmrs{c}"), format!("{}, fpscr", if w >> 12 & 15 == 15 { "apsr_nzcv".into() } else { rt })),
            (14, false) => t(&format!("vmsr{c}"), format!("fpscr, {rt}")),
            _ => None,
        };
    }
    let op = w >> 6 & 1;
    let tres = |n: &str| t(&format!("{n}{c}.{dp}"), format!("{f}{vd}, {f}{vn}, {f}{vm}"));
    let dos = |n: &str| t(&format!("{n}{c}.{dp}"), format!("{f}{vd}, {f}{vm}"));
    match (w >> 23 & 1, w >> 20 & 3, op) {
        (0, 0, _) => tres(["vmla", "vmls"][op as usize]),
        (0, 1, _) => tres(["vnmls", "vnmla"][op as usize]),
        (0, 2, _) => tres(["vmul", "vnmul"][op as usize]),
        (0, 3, _) => tres(["vadd", "vsub"][op as usize]),
        (1, 0, 0) => tres("vdiv"),
        (1, 1, _) => tres(["vfnms", "vfnma"][op as usize]),
        (1, 2, _) => tres(["vfma", "vfms"][op as usize]),
        (1, 3, 0) => {
            let i = w >> 12 & 0xf0 | w & 15;
            let e = (i >> 4 & 7) as i32;
            let v = f64::from(16 + (i & 15)) / 16.0 * 2f64.powi(if e & 4 == 0 { e + 1 } else { e - 7 });
            t(&format!("vmov{c}.{dp}"), format!("{f}{vd}, #{}", if i >> 7 == 1 { -v } else { v }))
        }
        _ => {
            let ent = num(w & 15, w >> 5 & 1, false);
            let sd = num(w >> 12 & 15, w >> 22 & 1, false);
            match (w >> 16 & 15, w >> 7 & 1) {
                (0, 0) => dos("vmov"),
                (0, _) => dos("vabs"),
                (1, 0) => dos("vneg"),
                (1, _) => dos("vsqrt"),
                (4, e) => dos(if e == 1 { "vcmpe" } else { "vcmp" }),
                (5, e) => t(&format!("vcmp{}{c}.{dp}", if e == 1 { "e" } else { "" }), format!("{f}{vd}, #0")),
                (7, 1) if doble => t(&format!("vcvt{c}.f32.f64"), format!("s{sd}, d{vm}")),
                (7, 1) => t(&format!("vcvt{c}.f64.f32"), format!("d{}, s{vm}", num(w >> 12 & 15, w >> 22 & 1, true))),
                (8, s) => t(&format!("vcvt{c}.{dp}.{}", if s == 1 { "s32" } else { "u32" }), format!("{f}{vd}, s{ent}")),
                (x @ (12 | 13), z) => t(&format!("vcvt{}{c}.{}.{dp}", if z == 1 { "" } else { "r" }, if x == 13 { "s32" } else { "u32" }), format!("s{sd}, {f}{vm}")),
                _ => None,
            }
        }
    }
}

#[cfg(test)]
mod pruebas {
    use super::texto;
    fn t(dir: u64, w: u32, n: usize) -> (String, Option<u64>, bool) {
        let w = if dir & 1 == 1 && n == 4 { w.rotate_left(16) } else { w };
        let (t, m) = texto(dir, &w.to_le_bytes()[..n]);
        assert_eq!(n, m);
        (format!("{} {}", t.nemonico, t.operandos), t.destino, t.termina_bloque)
    }
    #[test]
    fn textos() {
        assert_eq!(t(0x1000, 0xeb00_0002, 4), ("BL 0x1010".into(), Some(0x1010), false));
        assert_eq!(t(0x1000, 0x0aff_fffe, 4), ("BEQ 0x1000".into(), Some(0x1000), true));
        assert!(t(0x1000, 0xe12f_ff1e, 4).2 && t(0x1000, 0xe8bd_8010, 4).2 && !t(0x1000, 0xe8bd_4010, 4).2);
        assert_eq!(t(0x1001, 0xe7fe, 2).1, Some(0x1001));
        assert!(t(0x1001, 0x4770, 2).2 && t(0x1001, 0xbd10, 2).2 && !t(0x1001, 0xb510, 2).2);
        assert_eq!(t(0x1001, 0xf000_f802, 4).1, Some(0x1009));
        assert_eq!(t(0x1000, 0xee30_0b01, 4).0, "VADD.F64 d0, d0, d1");
        assert_eq!(t(0x1001, 0xeeb7_0a00, 4).0, "VMOV.F32 s0, #1");
        assert_eq!(t(0x1000, 0xed2d_8b02, 4).0, "VPUSH {d8}");
    }
    #[test]
    fn cualquier_palabra() {
        for h in 0..=u16::MAX {
            texto(0x1001, &[h.to_le_bytes(), [0, 0]].concat());
        }
        let mut x = 1u32;
        for k in 0..if cfg!(debug_assertions) { 1_000_000 } else { 20_000_000u64 } {
            x = x.wrapping_mul(0x9e37_79b1).wrapping_add(0x7f4a_7c15);
            texto(0x1000 | k & 1, &(x ^ x >> 15).to_le_bytes());
        }
    }
}
