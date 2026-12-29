//! Semántica de Motorola 68000: el juego de usuario del 68020 en adelante, con el coprocesador 68881, y el byte de más peso
//! primero. Decodificador propio.
//!
//! Registros: d0-d7 y a0-a7 son `Reg::x(0..16)`, con la pila en a7. Los reales fp0-fp7 van partidos en significando y signo
//! con exponente, como los de la x87 (`Reg::st`), y su condición en `Reg::cc`: negativo, cero, infinito y NaN.
//!
//! Supuestos: FPCR al más cercano y con precisión extendida (leerlo o cambiarlo: `ir::estado_fp`), un solo hilo, y sin fijar
//! la carga útil de los NaN ni el bit entero de los infinitos, que este procesador no mira. Los números de 80 bits sin
//! normalizar y los subnormales de 80 bits, que no da ninguna operación corriente, valen lo mismo que en la x87.
use crate::arm64::{NoSoportada, T};
use crate::f80::X;
use crate::ir::*;

type R<A> = Result<A, NoSoportada>;

/// Acarreo de la aritmética de varias palabras; las comparaciones y las copias no lo tocan.
pub const EXT: Reg = Reg(17);
/// No es un registro: entre los que cambia una función, dice que al volver a0 no siempre vale lo mismo que d0.
pub const PROPIO: Reg = Reg(80);
const SP: u32 = 15;
const PTR: u8 = 32;

/// Operando ya calculado.
#[derive(Clone, Copy)]
enum Ea { Reg(u32), Mem(Id), Inm(Id) }

struct V<'a> {
    t: T<'a>,
    b: &'a [u8],
    /// Bytes ya leídos.
    i: usize,
}
impl<'a> std::ops::Deref for V<'a> {
    type Target = T<'a>;
    fn deref(&self) -> &T<'a> { &self.t }
}
impl std::ops::DerefMut for V<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.t }
}

const FALTA: NoSoportada = NoSoportada(0, "instrucción incompleta");
pub fn palabra(b: &[u8], i: usize) -> Option<u32> {
    b.get(i..i + 2).map(|x| (x[0] as u32) << 8 | x[1] as u32)
}

impl V<'_> {
    fn k(&mut self, v: u64, w: u8) -> Id { self.t.k(v, w) }
    fn opk(&mut self, o: B, a: Id, k: u64) -> Id { self.t.opk(o, a, k) }
    fn un(&mut self, o: U, a: Id, w: u8) -> Id { self.t.g.un(o, a, w) }
    fn si(&mut self, c: Id, a: Id, b: Id) -> Id { self.t.g.si(c, a, b) }
    fn n_o(&mut self, a: Id) -> Id { self.t.g.no(a) }

    // ---- Palabras de extensión ----
    fn pal(&mut self) -> R<u32> {
        let v = palabra(self.b, self.i).ok_or(FALTA)?;
        self.i += 2;
        Ok(v)
    }
    fn larga(&mut self) -> R<u32> { Ok(self.pal()? << 16 | self.pal()?) }
    /// Desplazamiento con signo de una o dos palabras.
    fn desp(&mut self, larga: bool) -> R<u64> {
        Ok(if larga { self.larga()? as i32 as u64 } else { self.pal()? as i16 as u64 })
    }
    fn inmediato(&mut self, w: u8) -> R<Id> {
        let v = match w { 32 => self.larga()?, _ => self.pal()? };
        Ok(self.k(v as u64 & masc(w), w))
    }

    // ---- Registros ----
    /// Valor actual: ve lo que ya ha cambiado esta instrucción.
    fn actual(&mut self, r: Reg) -> Id {
        match self.regs.iter().find(|x| x.0 == r) { Some(x) => x.1, None => self.t.g.reg(r) }
    }
    /// 0-7 son los de datos y 8-15 los de direcciones.
    fn lee(&mut self, n: u32, w: u8) -> Id {
        let v = self.actual(Reg::x(n as u8));
        self.un(U::Trunc, v, w)
    }
    /// Escribe la parte baja; el resto del registro se conserva.
    fn escribe(&mut self, n: u32, v: Id) {
        let w = self.g.w(v);
        let v = self.un(U::Zext, v, 32);
        let v = if w < 32 {
            let a = self.lee(n, 32);
            let a = self.opk(B::And, a, masc(32) & !masc(w));
            self.op(B::Or, a, v)
        } else {
            v
        };
        let v = self.un(U::Zext, v, 64);
        self.pon(Reg::x(n as u8), v);
    }
    /// A un registro de direcciones se escribe entero, con el signo extendido.
    fn escribe_dir(&mut self, n: u32, v: Id) {
        let v = self.un(U::Sext, v, 32);
        self.escribe(n, v);
    }
    fn mas(&mut self, a: Id, k: u64) -> Id { self.opk(B::Add, a, k) }
    /// Dirección de memoria a partir de una de 32 bits.
    fn dir(&mut self, a: Id) -> Id { self.un(U::Zext, a, 64) }
    fn junto_a(&mut self, d: Id, k: u64) -> Id {
        let d = self.un(U::Trunc, d, PTR);
        let d = self.mas(d, k);
        self.dir(d)
    }
    fn apila(&mut self, v: Id) {
        let s = self.lee(SP, 32);
        let s = self.mas(s, (self.g.w(v) as u64 / 8).wrapping_neg());
        self.escribe(SP, s);
        let d = self.dir(s);
        self.guarda(d, v);
    }
    fn desapila(&mut self, w: u8) -> Id {
        let s = self.lee(SP, 32);
        let d = self.dir(s);
        let v = self.lee_mem(d, w);
        let s = self.mas(s, w as u64 / 8);
        self.escribe(SP, s);
        v
    }

    // ---- Direcciones ----
    /// Forma con índice: base (o nada) más registro escalado y desplazamientos, quizá a través de memoria.
    fn indexada(&mut self, base: Id) -> R<Id> {
        let e = self.pal()?;
        let indice = |s: &mut Self| {
            let v = s.lee(e >> 12, if e >> 11 & 1 == 1 { 32 } else { 16 });
            let v = s.un(U::Sext, v, 32);
            s.opk(B::Shl, v, (e >> 9 & 3) as u64)
        };
        if e >> 8 & 1 == 0 {
            let i = indice(self);
            let a = self.op(B::Add, base, i);
            return Ok(self.mas(a, e as i8 as u64));
        }
        let (sin_i, clase) = (e >> 6 & 1 == 1, e & 7);
        self.exige(e >> 3 & 1 == 0 && e >> 4 & 3 != 0 && clase != 4 && !(sin_i && clase > 4), "forma de dirección reservada")?;
        let a = if e >> 7 & 1 == 1 { self.k(0, 32) } else { base };
        let d = match e >> 4 & 3 { 1 => 0, n => self.desp(n == 3)? };
        let fuera = match clase & 3 { 0 | 1 => 0, n => self.desp(n == 3)? };
        let i = if sin_i { self.k(0, 32) } else { indice(self) };
        let antes = clase < 4;
        let mut a = self.mas(a, d);
        if antes { a = self.op(B::Add, a, i) }
        if clase != 0 {
            let x = self.dir(a);
            a = self.lee_mem(x, 32);
            if !antes { a = self.op(B::Add, a, i) }
        }
        Ok(self.mas(a, fuera))
    }
    /// Dirección de una forma de las que solo la calculan: ni registros, ni inmediatos, ni las que mueven el registro.
    fn control(&mut self, modo: u32, n: u32) -> R<Id> {
        let aqui = |s: &Self| s.dir.wrapping_add(s.i as u64);
        Ok(match (modo, n) {
            (2, _) => self.lee(8 + n, 32),
            (5, _) => { let (a, d) = (self.lee(8 + n, 32), self.desp(false)?); self.mas(a, d) }
            (6, _) => { let a = self.lee(8 + n, 32); self.indexada(a)? }
            (7, 0 | 1) => { let d = self.desp(n == 1)?; self.k(d, 32) }
            (7, 2) => { let p = aqui(self); let d = self.desp(false)?; self.k(p.wrapping_add(d), 32) }
            (7, 3) => { let p = aqui(self); let p = self.k(p, 32); self.indexada(p)? }
            _ => return self.no("forma de dirección que no admite"),
        })
    }
    /// Operando de `n` bytes. Con `cambia`, las formas que no se pueden escribir se rechazan.
    fn ea_de(&mut self, modo: u32, r: u32, bytes: u64, cambia: bool) -> R<Ea> {
        self.exige(!cambia || modo != 7 || r < 2, "destino que no se puede escribir")?;
        let salto = if bytes == 1 && r == 7 { 2 } else { bytes };
        Ok(match (modo, r) {
            (0, _) => Ea::Reg(r),
            (1, _) => { self.exige(bytes != 1, "byte de un registro de direcciones")?; Ea::Reg(8 + r) }
            (3, _) => {
                let a = self.lee(8 + r, 32);
                let b = self.mas(a, salto);
                self.escribe(8 + r, b);
                Ea::Mem(self.dir(a))
            }
            (4, _) => {
                let a = self.lee(8 + r, 32);
                let a = self.mas(a, salto.wrapping_neg());
                self.escribe(8 + r, a);
                Ea::Mem(self.dir(a))
            }
            (7, 4) => match bytes {
                1 | 2 | 4 => Ea::Inm(self.inmediato(8 * bytes as u8)?),
                _ => return self.no("inmediato de este tamaño"),
            },
            _ => { let a = self.control(modo, r)?; Ea::Mem(self.dir(a)) }
        })
    }
    /// El operando de los seis bits bajos de la primera palabra.
    fn ea(&mut self, w: u8, cambia: bool) -> R<Ea> {
        self.ea_de(self.c(5, 3), self.c(2, 0), w as u64 / 8, cambia)
    }
    /// Lo mismo, sin registros de direcciones.
    fn ea_datos(&mut self, w: u8, cambia: bool) -> R<Ea> {
        self.exige(self.c(5, 3) != 1, "registro de direcciones")?;
        self.ea(w, cambia)
    }
    fn valor(&mut self, e: Ea, w: u8) -> Id {
        match e { Ea::Reg(n) => self.lee(n, w), Ea::Mem(d) => self.lee_mem(d, w), Ea::Inm(v) => v }
    }
    fn deja(&mut self, e: Ea, v: Id) {
        match e { Ea::Reg(n) => self.escribe(n, v), Ea::Mem(d) => self.guarda(d, v), Ea::Inm(_) => {} }
    }

    // ---- Condiciones ----
    fn nz(&mut self, r: Id) {
        let (n, z) = (self.neg1(r), self.cero(r));
        self.pon(Reg::SF, n);
        self.pon(Reg::ZF, z);
    }
    fn vc(&mut self, v: Id, c: Id) {
        self.pon(Reg::OF, v);
        self.pon(Reg::CF, c);
    }
    /// Tras una copia o una operación lógica.
    fn logica(&mut self, r: Id) {
        self.nz(r);
        let z = self.k(0, 1);
        self.vc(z, z);
    }
    /// `a` más o menos `b`. Con `lleva`, también el acarreo, y el cero solo se borra.
    fn suma(&mut self, a: Id, b: Id, resta: bool, lleva: bool) -> Id {
        let o = if resta { B::Sub } else { B::Add };
        let mut r = self.op(o, a, b);
        let x = self.t.g.reg(EXT);
        if lleva {
            let x = self.un(U::Zext, x, self.g.w(a));
            r = self.op(o, r, x);
        }
        let mut c = if resta { self.op(B::Ult, a, b) } else { self.op(B::Ult, r, a) };
        if lleva {
            let ig = if resta { self.op(B::Eq, a, b) } else { self.op(B::Eq, r, a) };
            let y = self.op(B::And, x, ig);
            c = self.op(B::Or, c, y);
        }
        let p = self.op(B::Xor, a, if resta { b } else { r });
        let q = self.op(B::Xor, if resta { a } else { b }, r);
        let v = self.op(B::And, p, q);
        let v = self.neg1(v);
        self.nz(r);
        if lleva {
            let (z, antes) = (self.cero(r), self.t.g.reg(Reg::ZF));
            let z = self.op(B::And, antes, z);
            self.pon(Reg::ZF, z);
        }
        self.vc(v, c);
        r
    }
    /// Copia el acarreo al de varias palabras.
    fn extiende(&mut self) {
        let c = self.actual(Reg::CF);
        self.pon(EXT, c);
    }
    fn cond(&mut self, c: u32) -> Id {
        let [n, z, v, cf] = [Reg::SF, Reg::ZF, Reg::OF, Reg::CF].map(|r| self.t.g.reg(r));
        let x = match c >> 1 & 7 {
            0 => self.k(1, 1),
            1 => { let x = self.op(B::Or, cf, z); self.n_o(x) }
            2 => self.n_o(cf),
            3 => self.n_o(z),
            4 => self.n_o(v),
            5 => self.n_o(n),
            6 => { let x = self.op(B::Xor, n, v); self.n_o(x) }
            _ => { let x = self.op(B::Xor, n, v); let x = self.op(B::Or, z, x); self.n_o(x) }
        };
        if c & 1 == 1 { self.n_o(x) } else { x }
    }
    /// X, N, Z, V y C en una palabra.
    fn ccr(&mut self) -> Id {
        let mut v = self.k(0, 16);
        for r in [EXT, Reg::SF, Reg::ZF, Reg::OF, Reg::CF] {
            let b = self.t.g.reg(r);
            let b = self.un(U::Zext, b, 16);
            v = self.opk(B::Shl, v, 1);
            v = self.op(B::Or, v, b);
        }
        v
    }
    fn pon_ccr(&mut self, v: Id) {
        for (k, r) in [Reg::CF, Reg::OF, Reg::ZF, Reg::SF, EXT].into_iter().enumerate() {
            let b = self.opk(B::Shr, v, k as u64);
            let b = self.un(U::Trunc, b, 1);
            self.pon(r, b);
        }
    }

    // ---- Enteros ----
    /// Cociente y resto; una división entre cero detiene el programa. El segundo valor dice si el cociente no cabe.
    fn division(&mut self, n: Id, d: Id, signo: bool) -> (Id, Id, Id) {
        let w = self.g.w(n);
        let (mut d, mut raro) = (d, self.k(0, 1));
        let hi = if signo {
            let (x, y) = (self.opk(B::Eq, n, 1 << (w - 1)), self.opk(B::Eq, d, u64::MAX));
            raro = self.op(B::And, x, y);
            let uno = self.k(1, w);
            d = self.si(raro, uno, d);
            self.opk(B::Sar, n, w as u64 - 1)
        } else {
            self.k(0, w)
        };
        let ((q, vq), (r, vr)) = (self.t.g.tmp(w), self.t.g.tmp(w));
        self.ef.push(Efecto::Dividir { q, r, w, signo, hi, lo: n, d });
        (vq, vr, raro)
    }
    /// Condiciones de una división. Si el cociente no cabe, el procesador deja N y Z sin definir.
    fn tras_dividir(&mut self, q: Id, no_cabe: Id) {
        let (n, z, i, j, cero) = (self.neg1(q), self.cero(q), self.t.g.indef(1), self.t.g.indef(1), self.k(0, 1));
        let (n, z) = (self.si(no_cabe, i, n), self.si(no_cabe, j, z));
        self.pon(Reg::SF, n);
        self.pon(Reg::ZF, z);
        self.vc(no_cabe, cero);
    }
    /// ¿Queda fuera de `w` bits este valor?
    fn no_cabe(&mut self, v: Id, w: u8, signo: bool) -> Id {
        let x = self.un(U::Trunc, v, w);
        let x = self.un(if signo { U::Sext } else { U::Zext }, x, self.g.w(v));
        let c = self.op(B::Eq, x, v);
        self.n_o(c)
    }
    fn div_larga(&mut self) -> R<()> {
        let e = self.pal()?;
        self.exige(e & 0x83f8 == 0, "campo reservado")?;
        let (dq, dr, signo, doble) = (e >> 12, e & 7, e >> 11 & 1 == 1, e >> 10 & 1 == 1);
        let ea = self.ea_datos(32, false)?;
        let d = self.valor(ea, 32);
        let (a, r0) = (self.lee(dq, 32), self.lee(dr, 32));
        let (q, r, fuera);
        if doble {
            let n = self.junta(&[a, r0]);
            let d = self.un(if signo { U::Sext } else { U::Zext }, d, 64);
            let (q64, r64, raro) = self.division(n, d, signo);
            let f = self.no_cabe(q64, 32, signo);
            fuera = self.op(B::Or, raro, f);
            (q, r) = (self.un(U::Trunc, q64, 32), self.un(U::Trunc, r64, 32));
        } else {
            (q, r, fuera) = self.division(a, d, signo);
        }
        let (vq, vr) = (self.si(fuera, a, q), self.si(fuera, r0, r));
        if dr != dq { self.escribe(dr, vr) }
        self.escribe(dq, vq);
        self.tras_dividir(q, fuera);
        Ok(())
    }
    fn div_corta(&mut self, signo: bool) -> R<()> {
        let ea = self.ea_datos(16, false)?;
        let d = self.valor(ea, 16);
        let d = self.un(if signo { U::Sext } else { U::Zext }, d, 32);
        let n = self.c(11, 9);
        let a = self.lee(n, 32);
        let (q, r, raro) = self.division(a, d, signo);
        let f = self.no_cabe(q, 16, signo);
        let fuera = self.op(B::Or, raro, f);
        let (q, r) = (self.un(U::Trunc, q, 16), self.un(U::Trunc, r, 16));
        let v = self.junta(&[q, r]);
        let v = self.si(fuera, a, v);
        self.escribe(n, v);
        self.tras_dividir(q, fuera);
        Ok(())
    }
    fn mul_larga(&mut self) -> R<()> {
        let e = self.pal()?;
        self.exige(e & 0x83f8 == 0, "campo reservado")?;
        let (dl, dh, signo, doble) = (e >> 12, e & 7, e >> 11 & 1 == 1, e >> 10 & 1 == 1);
        self.exige(!doble || dl != dh, "mismo registro para las dos mitades")?;
        let ea = self.ea_datos(32, false)?;
        let (a, b) = (self.valor(ea, 32), self.lee(dl, 32));
        let o = if signo { U::Sext } else { U::Zext };
        let (x, y) = (self.un(o, a, 64), self.un(o, b, 64));
        let p = self.op(B::Mul, x, y);
        let z = self.k(0, 1);
        if doble {
            let alto = self.opk(B::Shr, p, 32);
            let (bajo, alto) = (self.un(U::Trunc, p, 32), self.un(U::Trunc, alto, 32));
            self.escribe(dl, bajo);
            self.escribe(dh, alto);
            self.nz(p);
            self.vc(z, z);
        } else {
            let r = self.op(B::Mul, a, b);
            let v = self.no_cabe(p, 32, signo);
            self.escribe(dl, r);
            self.nz(r);
            self.vc(v, z);
        }
        Ok(())
    }
    /// Desplaza o gira `n` lugares (de 0 a 63): 0 aritmético, 1 lógico, 2 giro con X, 3 giro.
    fn desplaza_68k(&mut self, clase: u32, izq: bool, a: Id, n: Id) -> Id {
        let w = self.g.w(a);
        let cero = self.k(0, 1);
        let nada = self.cero(n);
        let ancha = self.un(U::Zext, a, 64);
        let (r, c, mut v) = match (clase, izq) {
            (0 | 1, true) => {
                let x = self.op(B::Shl, ancha, n);
                let c = self.opk(B::Shr, x, w as u64);
                let (r, c) = (self.un(U::Trunc, x, w), self.un(U::Trunc, c, 1));
                let v = if clase == 0 {
                    // ¿Ha cambiado el signo en algún momento?
                    let x = self.opk(B::Shl, ancha, 64 - w as u64);
                    let y = self.op(B::Shl, x, n);
                    let y = self.op(B::Sar, y, n);
                    let c = self.op(B::Eq, x, y);
                    self.n_o(c)
                } else {
                    cero
                };
                (r, c, v)
            }
            (0 | 1, false) => {
                let (o, x) = if clase == 0 { (B::Sar, self.un(U::Sext, a, 64)) } else { (B::Shr, ancha) };
                let r = self.op(o, x, n);
                let y = self.opk(B::Shl, x, 1);
                let c = self.op(o, y, n);
                // Con 32 bits no se pierde ninguno al desplazar uno a la izquierda.
                (self.un(U::Trunc, r, w), self.un(U::Trunc, c, 1), cero)
            }
            (2, _) => {
                // Un giro de w + 1 bits, con X arriba.
                let t = w as u64 + 1;
                let veces = match w {
                    8 => { let q = self.opk(B::Mul, n, 57); self.opk(B::Shr, q, 9) }
                    16 => { let q = self.opk(B::Mul, n, 61); self.opk(B::Shr, q, 10) }
                    _ => { let q = self.opk(B::Ult, n, 33); let q = self.n_o(q); self.un(U::Zext, q, 64) }
                };
                let q = self.opk(B::Mul, veces, t);
                let m = self.op(B::Sub, n, q);
                let t = self.k(t, 64);
                let o = self.op(B::Sub, t, m);
                let (sube, baja) = if izq { (m, o) } else { (o, m) };
                let x = self.t.g.reg(EXT);
                let x = self.un(U::Zext, x, 64);
                let x = self.opk(B::Shl, x, w as u64);
                let y = self.op(B::Or, ancha, x);
                let (p, q) = (self.op(B::Shl, y, sube), self.op(B::Shr, y, baja));
                let r = self.op(B::Or, p, q);
                let c = self.opk(B::Shr, r, w as u64);
                (self.un(U::Trunc, r, w), self.un(U::Trunc, c, 1), cero)
            }
            _ => {
                let m = self.opk(B::And, n, w as u64 - 1);
                let t = self.k(w as u64, 64);
                let o = self.op(B::Sub, t, m);
                let (sube, baja) = if izq { (m, o) } else { (o, m) };
                let (p, q) = (self.op(B::Shl, ancha, sube), self.op(B::Shr, ancha, baja));
                let r = self.op(B::Or, p, q);
                let r = self.un(U::Trunc, r, w);
                let c = if izq { self.un(U::Trunc, r, 1) } else { self.neg1(r) };
                (r, self.si(nada, cero, c), cero)
            }
        };
        if self.g.constante(nada) == Some(1) { v = cero }
        self.nz(r);
        self.vc(v, c);
        if clase < 2 {
            let x = self.t.g.reg(EXT);
            let x = self.si(nada, x, c);
            self.pon(EXT, x);
        } else if clase == 2 {
            self.pon(EXT, c);
        }
        r
    }

    /// Campos de bits. En memoria se leen los bytes que el campo puede tocar, y se reescriben los mismos.
    fn campo(&mut self) -> R<()> {
        let e = self.pal()?;
        let o = self.c(10, 8);
        let (ini_reg, ancho_reg) = (e >> 11 & 1 == 1, e >> 5 & 1 == 1);
        self.exige(e >> 15 == 0 && !(ini_reg && e >> 9 & 3 != 0) && !(ancho_reg && e >> 3 & 3 != 0), "campo reservado")?;
        let (modo, r) = (self.c(5, 3), self.c(2, 0));
        let cambia = matches!(o, 2 | 4 | 6 | 7);
        self.exige(!matches!(modo, 1 | 3 | 4) && (modo != 7 || r < if cambia { 2 } else { 4 }), "forma de dirección que no admite")?;
        // Primer bit y ancho, de 1 a 32.
        let ini = if ini_reg { self.lee(e >> 6 & 7, 32) } else { self.k((e >> 6 & 31) as u64, 32) };
        let ancho = if ancho_reg {
            let n = self.lee(e & 7, 32);
            let n = self.mas(n, u64::MAX);
            let n = self.opk(B::And, n, 31);
            self.mas(n, 1)
        } else {
            self.k(if e & 31 == 0 { 32 } else { e & 31 } as u64, 32)
        };
        self.exige(!(o == 5 && modo == 0 && ini_reg), "primer uno a partir de una posición variable de un registro")?;
        // `todo`: lo leído, en lo alto de 64 bits; el campo empieza en `bit`.
        let bit = self.opk(B::And, ini, if modo == 0 { 31 } else { 7 });
        let (todo, base, trozos): (Id, Id, &[u8]) = if modo == 0 {
            let v = self.lee(r, 32);
            (self.junta(&[v, v]), v, &[])
        } else {
            let a = self.control(modo, r)?;
            let byte = self.opk(B::Sar, ini, 3);
            let a = self.op(B::Add, a, byte);
            let a = self.dir(a);
            let mas = self.g.constante(bit).unwrap_or(7) + self.g.constante(ancho).unwrap_or(32);
            let trozos: &[u8] = match mas.div_ceil(8) { 1 => &[8], 2 => &[16], 3 => &[16, 8], 4 => &[32], _ => &[32, 8] };
            let (mut t, mut queda) = (self.k(0, 64), 64);
            for w in trozos {
                let d = self.junto_a(a, (64 - queda) / 8);
                let v = self.lee_mem(d, *w);
                let v = self.un(U::Zext, v, 64);
                queda -= *w as u64;
                let v = self.opk(B::Shl, v, queda);
                t = self.op(B::Or, t, v);
            }
            (t, a, trozos)
        };
        let (bit, ancho64) = (self.un(U::Zext, bit, 64), self.un(U::Zext, ancho, 64));
        let t = self.k(64, 64);
        let sobra = self.op(B::Sub, t, ancho64);
        let arriba = self.op(B::Shl, todo, bit);
        let dn = e >> 12 & 7;
        // El campo, en lo bajo; para las condiciones, el que se pone si se pone uno.
        let v = if o == 7 { let v = self.lee(dn, 32); let v = self.un(U::Zext, v, 64); self.op(B::Shl, v, sobra) } else { arriba };
        let (bajo, signo) = (self.op(B::Shr, v, sobra), self.op(B::Sar, v, sobra));
        let (n, z, cero) = (self.neg1(v), self.cero(bajo), self.k(0, 1));
        self.pon(Reg::SF, n);
        self.pon(Reg::ZF, z);
        self.vc(cero, cero);
        match o {
            1 | 3 => { let v = self.un(U::Trunc, if o == 1 { bajo } else { signo }, 32); self.escribe(dn, v) }
            5 => {
                // Sin ningún uno, el ancho.
                let v = self.op(B::Shl, bajo, sobra);
                let c = self.un(U::Clz, v, 64);
                let c = self.si(z, ancho64, c);
                let c = self.un(U::Trunc, c, 32);
                let c = self.op(B::Add, ini, c);
                self.escribe(dn, c);
            }
            _ => {}
        }
        if !cambia { return Ok(()) }
        let unos = self.k(u64::MAX, 64);
        let m = self.op(B::Shl, unos, sobra);
        // En un registro el campo da la vuelta: se trabaja con él girado.
        let (donde, m) = if modo == 0 { (arriba, m) } else { (todo, self.op(B::Shr, m, bit)) };
        let fuera = self.un(U::Not, m, 64);
        let nuevo = match o {
            2 => self.op(B::Xor, donde, m),
            4 => self.op(B::And, donde, fuera),
            6 => self.op(B::Or, donde, m),
            _ => {
                let x = self.op(B::And, donde, fuera);
                let v = if modo == 0 { v } else { self.op(B::Shr, v, bit) };
                self.op(B::Or, x, v)
            }
        };
        if modo == 0 {
            let h = self.opk(B::Shr, nuevo, 32);
            let h = self.un(U::Trunc, h, 32);
            let h = self.junta(&[h, h]);
            let h = self.op(B::Shr, h, bit);
            let h = self.un(U::Trunc, h, 32);
            self.escribe(r, h);
            return Ok(());
        }
        let mut queda = 64;
        for w in trozos {
            let d = self.junto_a(base, (64 - queda) / 8);
            queda -= *w as u64;
            let v = self.opk(B::Shr, nuevo, queda);
            let v = self.un(U::Trunc, v, *w);
            self.guarda(d, v);
        }
        Ok(())
    }

    /// Desplazamientos y giros de un registro, o de una palabra de memoria.
    fn desplazamientos(&mut self) -> R<()> {
        if self.c(7, 6) == 3 {
            if self.b(11) { return self.campo() }
            self.exige(self.c(5, 3) > 1, "destino que no se puede escribir")?;
            let e = self.ea(16, true)?;
            let a = self.valor(e, 16);
            let uno = self.k(1, 64);
            let r = self.desplaza_68k(self.c(10, 9), self.b(8), a, uno);
            self.deja(e, r);
            return Ok(());
        }
        let w = 8 << self.c(7, 6);
        let n = self.c(11, 9);
        let n = if self.b(5) {
            let n = self.lee(n, 32);
            let n = self.un(U::Zext, n, 64);
            self.opk(B::And, n, 63)
        } else {
            self.k(if n == 0 { 8 } else { n } as u64, 64)
        };
        let r = self.c(2, 0);
        let a = self.lee(r, w);
        let v = self.desplaza_68k(self.c(4, 3), self.b(8), a, n);
        self.escribe(r, v);
        Ok(())
    }
    /// BTST, BCHG, BCLR y BSET.
    fn un_bit(&mut self, n: Id) -> R<()> {
        let o = self.c(7, 6);
        let w = if self.c(5, 3) == 0 { 32 } else { 8 };
        let e = self.ea_datos(w, o != 0)?;
        let a = self.valor(e, w);
        let n = self.un(U::Trunc, n, w);
        let n = self.opk(B::And, n, w as u64 - 1);
        let b = self.op(B::Shr, a, n);
        let b = self.un(U::Trunc, b, 1);
        let z = self.n_o(b);
        self.pon(Reg::ZF, z);
        let m = self.k(1, w);
        let m = self.op(B::Shl, m, n);
        let v = match o {
            0 => return Ok(()),
            1 => self.op(B::Xor, a, m),
            2 => { let m = self.un(U::Not, m, w); self.op(B::And, a, m) }
            _ => self.op(B::Or, a, m),
        };
        self.deja(e, v);
        Ok(())
    }
    fn compara_y_cambia(&mut self) -> R<()> {
        let w = 4 << self.c(10, 9);
        self.exige(self.c(5, 0) != 0x3c, "CAS2")?;
        self.exige(self.c(5, 3) > 1, "destino que no se puede escribir")?;
        let x = self.pal()?;
        self.exige(x & 0xfe38 == 0, "campo reservado")?;
        let e = self.ea(w, true)?;
        let (a, dc, du) = (self.valor(e, w), self.lee(x & 7, w), self.lee(x >> 6 & 7, w));
        self.suma(a, dc, true, false);
        let c = self.op(B::Eq, a, dc);
        let v = self.si(c, du, a);
        self.deja(e, v);
        // Con el mismo valor, el registro queda igual.
        self.escribe(x & 7, a);
        Ok(())
    }
    /// Grupo 0: operaciones con inmediato y de un bit.
    fn grupo0(&mut self) -> R<()> {
        if self.b(8) {
            self.exige(self.c(5, 3) != 1, "MOVEP")?;
            let n = self.lee(self.c(11, 9), 32);
            return self.un_bit(n);
        }
        let (o, t) = (self.c(11, 9), self.c(7, 6));
        if o == 4 {
            let n = self.pal()?;
            self.exige(n < 0x100, "campo reservado")?;
            let n = self.k(n as u64, 32);
            return self.un_bit(n);
        }
        if t == 3 {
            self.exige(o > 4, "CHK2, CMP2 o CALLM")?;
            return self.compara_y_cambia();
        }
        self.exige(o != 7, "instrucción privilegiada")?;
        let w = 8 << t;
        let i = self.inmediato(w)?;
        if self.c(5, 0) == 0x3c {
            self.exige(matches!(o, 0 | 1 | 5), "sin asignar")?;
            self.exige(w == 8, if w == 16 { "instrucción privilegiada" } else { "sin asignar" })?;
            let a = self.ccr();
            let i = self.un(U::Zext, i, 16);
            let v = self.op([B::Or, B::And, B::Xor][if o == 5 { 2 } else { o as usize }], a, i);
            self.pon_ccr(v);
            return Ok(());
        }
        let e = self.ea_datos(w, o != 6)?;
        self.exige(!matches!(e, Ea::Inm(_)), "destino que no se puede escribir")?;
        let a = self.valor(e, w);
        let v = match o {
            0 | 1 | 5 => { let v = self.op([B::Or, B::And, B::Xor][if o == 5 { 2 } else { o as usize }], a, i); self.logica(v); v }
            _ => { let v = self.suma(a, i, o != 3, false); if o != 6 { self.extiende() } v }
        };
        if o != 6 { self.deja(e, v) }
        Ok(())
    }
    fn copia(&mut self, w: u8) -> R<()> {
        let e = self.ea(w, false)?;
        let v = self.valor(e, w);
        let (n, modo) = (self.c(11, 9), self.c(8, 6));
        if modo == 1 {
            self.exige(w != 8, "byte de un registro de direcciones")?;
            self.escribe_dir(8 + n, v);
            return Ok(());
        }
        let d = self.ea_de(modo, n, w as u64 / 8, true)?;
        self.deja(d, v);
        self.logica(v);
        Ok(())
    }
    fn varios_registros(&mut self) -> R<()> {
        let lista = self.pal()?;
        let (carga, w, modo, r) = (self.b(10), if self.b(6) { 32u8 } else { 16 }, self.c(5, 3), self.c(2, 0));
        let n = w as u64 / 8;
        self.exige(if carga { modo != 4 } else { modo != 3 && !(modo == 7 && r > 1) }, "forma de dirección que no admite")?;
        let cuantos = lista.count_ones() as u64;
        // Los de guardar bajando van al revés, pero en memoria quedan igual.
        let regs: Vec<u32> = (0..16).filter(|k| lista >> if modo == 4 { 15 - k } else { *k } & 1 == 1).collect();
        self.exige(!(modo == 4 && regs.contains(&(8 + r))), "guarda el registro que está cambiando")?;
        let a = match modo {
            3 => self.lee(8 + r, 32),
            4 => { let a = self.lee(8 + r, 32); self.mas(a, (n * cuantos).wrapping_neg()) }
            _ => self.control(modo, r)?,
        };
        for (k, q) in regs.into_iter().enumerate() {
            let d = self.mas(a, n * k as u64);
            let d = self.dir(d);
            if carga {
                let v = self.lee_mem(d, w);
                let v = self.un(U::Sext, v, 32);
                self.escribe(q, v);
            } else {
                let v = self.t.g.reg(Reg::x(q as u8));
                let v = self.un(U::Trunc, v, w);
                self.guarda(d, v);
            }
        }
        match modo {
            3 => { let v = self.mas(a, n * cuantos); self.escribe(8 + r, v) }
            4 => self.escribe(8 + r, a),
            _ => {}
        }
        Ok(())
    }
    /// Grupo 4: de un operando, de pila y de control.
    fn grupo4(&mut self) -> R<Option<Fin>> {
        let (p, r, modo) = (self.p, self.c(2, 0), self.c(5, 3));
        let sigue = |s: &Self| s.dir.wrapping_add(s.i as u64) & masc(32);
        match p {
            0x4afc => return Ok(Some(Fin::Trampa)),
            0x4afa | 0x4afb => return self.no("sin asignar"),
            0x4e71 => return Ok(None),
            0x4e70 | 0x4e72 | 0x4e73 | 0x4e60..=0x4e6f | 0x4e7a | 0x4e7b => return self.no("instrucción privilegiada"),
            0x4e75 => {
                // La dirección de vuelta la lee quien interpreta el final, como en x86.
                let s = self.lee(SP, 32);
                let s = self.mas(s, 4);
                self.escribe(SP, s);
                return Ok(Some(Fin::Retorna));
            }
            0x4e74 => return self.no("vuelta que retira argumentos"),
            0x4e76 | 0x4e77 => return self.no("vuelta o trampa con condiciones"),
            0x4e40..=0x4e4f => return if matches!(p & 15, 7 | 15) { Ok(Some(Fin::Trampa)) } else { self.no("llamada al sistema") },
            0x4848..=0x484f => return self.no("punto de parada"),
            _ => {}
        }
        match self.c(11, 6) {
            0x39 if modo < 3 && modo == 1 => return self.no("instrucción privilegiada"),
            0x39 if modo == 2 || p & 0xfff8 == 0x4e50 => {}
            0x3a | 0x3b if modo > 1 => {
                let a = self.control(modo, r)?;
                let a = self.dir(a);
                if self.b(6) {
                    return Ok(Some(match self.g.constante(a) { Some(d) => Fin::Sigue(Destino(d, 0)), None => Fin::Indirecto(a) }));
                }
                let vuelve = sigue(self);
                let v = self.k(vuelve, 32);
                self.apila(v);
                return Ok(Some(Fin::Llama { a, vuelve }));
            }
            _ => {}
        }
        if matches!(p & 0xfff8, 0x4e50 | 0x4808) {
            // LINK
            let d = self.desp(p & 0xfff8 == 0x4808)?;
            self.exige(r != 7, "marco sobre la propia pila")?;
            let v = self.lee(8 + r, 32);
            self.apila(v);
            let s = self.lee(SP, 32);
            self.escribe(8 + r, s);
            let s = self.mas(s, d);
            self.escribe(SP, s);
            return Ok(None);
        }
        if p & 0xfff8 == 0x4e58 {
            self.exige(r != 7, "marco sobre la propia pila")?;
            let s = self.lee(8 + r, 32);
            self.escribe(SP, s);
            let v = self.desapila(32);
            self.escribe(8 + r, v);
            return Ok(None);
        }
        if self.c(8, 6) == 7 && !(modo == 0 && self.c(11, 9) == 4) {
            // LEA
            let a = self.control(modo, r)?;
            self.escribe(8 + self.c(11, 9), a);
            return Ok(None);
        }
        self.exige(!self.b(8) || modo == 0 && p & 0xfff8 == 0x49c0, "CHK")?;
        let (o, t) = (self.c(11, 9), self.c(7, 6));
        match (o, t) {
            (0, 3) | (3, 3) => return self.no("instrucción privilegiada"),
            (1, 3) => { let e = self.ea_datos(16, true)?; let v = self.ccr(); self.deja(e, v) }
            (2, 3) => { let e = self.ea_datos(16, false)?; let v = self.valor(e, 16); self.pon_ccr(v) }
            (0..=3, _) => {
                let w = 8 << t;
                let e = self.ea_datos(w, true)?;
                let cero = self.k(0, w);
                let v = match o {
                    1 => { self.logica(cero); cero }
                    3 => { let a = self.valor(e, w); let v = self.un(U::Not, a, w); self.logica(v); v }
                    _ => { let a = self.valor(e, w); let v = self.suma(cero, a, true, o == 0); self.extiende(); v }
                };
                self.deja(e, v);
            }
            (4, 0) => return self.no("aritmética decimal"),
            (4, 1) if modo == 0 => {
                let v = self.lee(r, 32);
                let (a, b) = (self.opk(B::Shr, v, 16), self.opk(B::Shl, v, 16));
                let v = self.op(B::Or, a, b);
                self.escribe(r, v);
                self.logica(v);
            }
            (4, 1) => { let a = self.control(modo, r)?; self.apila(a) }
            (4, 2 | 3) if modo == 0 => {
                // EXT y EXTB
                let (de, a) = if self.b(8) { (8, 32) } else if t == 2 { (8, 16) } else { (16, 32) };
                let v = self.lee(r, de);
                let v = self.un(U::Sext, v, a);
                self.escribe(r, v);
                self.logica(v);
            }
            (4, _) | (6, 2 | 3) => self.varios_registros()?,
            (5, 3) => {
                let e = self.ea_datos(8, true)?;
                let v = self.valor(e, 8);
                self.logica(v);
                let v = self.opk(B::Or, v, 0x80);
                self.deja(e, v);
            }
            (5, _) => { let w = 8 << t; let e = self.ea(w, false)?; let v = self.valor(e, w); self.logica(v) }
            (6, 0) => self.mul_larga()?,
            (6, _) => self.div_larga()?,
            _ => return self.no("sin asignar"),
        }
        Ok(None)
    }
    /// Grupo 5: sumas pequeñas, Scc y DBcc.
    fn grupo5(&mut self) -> R<Option<Fin>> {
        let (r, modo) = (self.c(2, 0), self.c(5, 3));
        if self.c(7, 6) == 3 {
            if modo == 1 {
                let c = self.cond(self.c(11, 8));
                return self.cuenta(c).map(Some);
            }
            self.exige(modo != 7 || r < 2, "trampa condicional")?;
            let c = self.cond(self.c(11, 8));
            return self.pon_cond(c).map(|_| None);
        }
        let (w, n) = (8 << self.c(7, 6), self.c(11, 9));
        let n = if n == 0 { 8 } else { n as u64 };
        let resta = self.b(8);
        if modo == 1 {
            // A un registro de direcciones, siempre entero y sin condiciones.
            self.exige(w != 8, "byte de un registro de direcciones")?;
            let a = self.lee(8 + r, 32);
            let a = self.mas(a, if resta { n.wrapping_neg() } else { n });
            self.escribe(8 + r, a);
            return Ok(None);
        }
        let e = self.ea(w, true)?;
        let (a, n) = (self.valor(e, w), self.k(n, w));
        let v = self.suma(a, n, resta, false);
        self.extiende();
        self.deja(e, v);
        Ok(None)
    }
    /// Un byte a unos o a cero.
    fn pon_cond(&mut self, c: Id) -> R<()> {
        let e = self.ea_datos(8, true)?;
        let v = self.un(U::Sext, c, 8);
        self.deja(e, v);
        Ok(())
    }
    /// DBcc: si no se cumple, descuenta y salta mientras no se pase de cero.
    fn cuenta(&mut self, c: Id) -> R<Fin> {
        let r = self.c(2, 0);
        let desde = self.dir.wrapping_add(self.i as u64);
        let d = desde.wrapping_add(self.desp(false)?) & masc(32);
        self.exige(d & 1 == 0, "destino impar")?;
        let a = self.lee(r, 16);
        let b = self.mas(a, u64::MAX);
        let v = self.si(c, a, b);
        self.escribe(r, v);
        let queda = self.cero(a);
        let (queda, no) = (self.n_o(queda), self.n_o(c));
        let c = self.op(B::And, no, queda);
        Ok(self.rama(c, d))
    }
    fn rama(&mut self, c: Id, d: u64) -> Fin {
        let no = Destino(self.dir.wrapping_add(self.i as u64) & masc(32), 0);
        match self.g.constante(c) { Some(0) => Fin::Sigue(no), Some(_) => Fin::Sigue(Destino(d, 0)), None => Fin::Rama { c, si: Destino(d, 0), no } }
    }
    fn grupo6(&mut self) -> R<Fin> {
        let desde = self.dir.wrapping_add(self.i as u64);
        let n = match self.c(7, 0) { 0 => self.desp(false)?, 0xff => self.desp(true)?, n => n as i8 as u64 };
        let d = desde.wrapping_add(n) & masc(32);
        self.exige(d & 1 == 0, "destino impar")?;
        if self.c(11, 8) == 1 {
            let vuelve = self.dir.wrapping_add(self.i as u64) & masc(32);
            let (v, a) = (self.k(vuelve, 32), self.k(d, 64));
            self.apila(v);
            return Ok(Fin::Llama { a, vuelve });
        }
        let c = self.cond(self.c(11, 8));
        Ok(self.rama(c, d))
    }
    /// Grupos 8, 9, B, C y D: dos operandos, con un registro.
    fn dos_operandos(&mut self) -> R<()> {
        let (g, n, modo, r) = (self.c(15, 12), self.c(11, 9), self.c(5, 3), self.c(2, 0));
        let (t, a_mem) = (self.c(7, 6), self.b(8));
        let w: u8 = if t == 3 { if a_mem { 32 } else { 16 } } else { 8 << t };
        match (g, t) {
            (8, 3) => return self.div_corta(a_mem),
            (0xc, 3) => {
                let e = self.ea_datos(16, false)?;
                let o = if a_mem { U::Sext } else { U::Zext };
                let (a, b) = (self.valor(e, 16), self.lee(n, 16));
                let (a, b) = (self.un(o, a, 32), self.un(o, b, 32));
                let v = self.op(B::Mul, a, b);
                self.escribe(n, v);
                self.logica(v);
                return Ok(());
            }
            (_, 3) => {
                // ADDA, SUBA y CMPA: el operando se extiende a 32 bits.
                let e = self.ea(w, false)?;
                let v = self.valor(e, w);
                let (a, v) = (self.lee(8 + n, 32), self.un(U::Sext, v, 32));
                if g == 0xb { self.suma(a, v, true, false); return Ok(()) }
                let v = self.op(if g == 9 { B::Sub } else { B::Add }, a, v);
                self.escribe(8 + n, v);
                return Ok(());
            }
            _ => {}
        }
        if a_mem && modo < 2 {
            match g {
                9 | 0xd => {
                    // ADDX y SUBX, entre registros o bajando por memoria.
                    let (b, a, e) = if modo == 0 {
                        (self.lee(r, w), self.lee(n, w), Ea::Reg(n))
                    } else {
                        let e = self.ea_de(4, r, w as u64 / 8, false)?;
                        let b = self.valor(e, w);
                        let e = self.ea_de(4, n, w as u64 / 8, true)?;
                        (b, self.valor(e, w), e)
                    };
                    let v = self.suma(a, b, g == 9, true);
                    self.extiende();
                    self.deja(e, v);
                    return Ok(());
                }
                0xb if modo == 1 => {
                    // CMPM
                    let e = self.ea_de(3, r, w as u64 / 8, false)?;
                    let b = self.valor(e, w);
                    let e = self.ea_de(3, n, w as u64 / 8, false)?;
                    let a = self.valor(e, w);
                    self.suma(a, b, true, false);
                    return Ok(());
                }
                0xc if t > 0 => {
                    let (x, y) = match self.c(7, 3) { 0b01000 => (n, r), 0b01001 => (8 + n, 8 + r), 0b10001 => (n, 8 + r), _ => return self.no("sin asignar") };
                    let (a, b) = (self.lee(x, 32), self.lee(y, 32));
                    self.escribe(x, b);
                    self.escribe(y, a);
                    return Ok(());
                }
                8 | 0xc => return self.no("aritmética decimal"),
                _ => {}
            }
        }
        // El otro operando, y dónde queda el resultado.
        let e = if a_mem || matches!(g, 8 | 0xc) { self.ea_datos(w, a_mem)? } else { self.ea(w, false)? };
        let (v, d) = (self.valor(e, w), self.lee(n, w));
        let (a, b, sitio) = if a_mem { (v, d, e) } else { (d, v, Ea::Reg(n)) };
        let x = match g {
            8 => self.op(B::Or, a, b),
            0xc => self.op(B::And, a, b),
            0xb if a_mem => self.op(B::Xor, a, b),
            0xb => { self.suma(a, b, true, false); return Ok(()) }
            _ => { let x = self.suma(a, b, g == 9, false); self.extiende(); self.deja(sitio, x); return Ok(()) }
        };
        self.logica(x);
        self.deja(sitio, x);
        Ok(())
    }

    // ---- Coma flotante ----
    fn lee_fp(&mut self, n: u32) -> [Id; 2] {
        [false, true].map(|e| self.actual(Reg::st(n as u8, e)))
    }
    fn escribe_fp(&mut self, n: u32, v: [Id; 2]) {
        self.pon(Reg::st(n as u8, false), v[0]);
        self.pon(Reg::st(n as u8, true), v[1]);
        // Para `func`: hay un resultado en fp0, como si lo hubiera en la pila de la x87.
        if n == 0 { let z = self.k(0, 1); self.pon(Reg::vacio(0), z) }
    }
    fn op80(&mut self, o: X, a: [Id; 2], b: [Id; 2]) -> [Id; 2] {
        [0, 1].map(|p| self.t.g.real80(o, p, [a[0], a[1], b[0], b[1]], if p == 0 { 64 } else { 16 }))
    }
    /// De un `float`, un `double` o un entero.
    fn de_corto(&mut self, o: X, v: Id) -> [Id; 2] {
        let (z, z16) = (self.k(0, 64), self.k(0, 16));
        self.op80(o, [v, z16], [z, z16])
    }
    fn a_corto(&mut self, a: [Id; 2], w: u8) -> Id {
        let (z, z16) = (self.k(0, 64), self.k(0, 16));
        self.t.g.real80(if w == 32 { X::AF32 } else { X::AF64 }, 0, [a[0], a[1], z, z16], w)
    }
    fn prueba80(&mut self, o: X, a: [Id; 2], b: [Id; 2]) -> Id { self.t.g.real80(o, 0, [a[0], a[1], b[0], b[1]], 1) }
    /// Al entero más cercano; lo que no cabe da el extremo de su signo.
    fn a_entero80(&mut self, a: [Id; 2], w: u8) -> Id {
        let (z, z16) = (self.k(0, 64), self.k(0, 16));
        let v = self.t.g.real80(X::AEntero(0), 0, [a[0], a[1], z, z16], 64);
        let (fuera, neg) = (self.no_cabe(v, w, true), self.neg1(a[1]));
        let (r, min, max) = (self.un(U::Trunc, v, w), self.k(1 << (w - 1), w), self.k(masc(w - 1), w));
        // Si no cabe ni en 64 bits, sale el mínimo de 64.
        let x = self.si(neg, min, max);
        self.si(fuera, x, r)
    }
    fn cond_fp(&mut self, v: [Id; 4]) {
        for (k, x) in v.into_iter().enumerate() { self.pon(Reg::cc(k as u8), x) }
    }
    /// Condición del valor que queda en un registro.
    fn segun(&mut self, a: [Id; 2]) {
        let n = self.neg1(a[1]);
        let e = self.opk(B::And, a[1], 0x7fff);
        let (m, ez, tope) = (self.cero(a[0]), self.cero(e), self.opk(B::Eq, e, 0x7fff));
        let z = self.op(B::And, m, ez);
        let resto = self.opk(B::Shl, a[0], 1);
        let resto = self.cero(resto);
        let i = self.op(B::And, tope, resto);
        let otro = self.n_o(resto);
        let nan = self.op(B::And, tope, otro);
        self.cond_fp([n, z, i, nan]);
    }
    fn condicion_fp(&mut self, c: u32) -> R<Id> {
        self.exige(c < 0x20, "sin asignar")?;
        let [n, z, _, nan] = [0, 1, 2, 3].map(|k| self.t.g.reg(Reg::cc(k)));
        let nz = self.op(B::Or, n, z);
        // Las ocho segundas son las contrarias de las primeras, en orden inverso.
        let contraria = c & 8 != 0;
        let x = match if contraria { !c & 7 } else { c & 7 } {
            0 => self.k(0, 1),
            1 => z,
            2 => { let x = self.op(B::Or, nan, nz); self.n_o(x) }
            3 => { let x = self.op(B::Or, nan, n); let x = self.n_o(x); self.op(B::Or, z, x) }
            4 => { let x = self.op(B::Or, nan, z); let x = self.n_o(x); self.op(B::And, n, x) }
            5 => { let x = self.n_o(nan); let x = self.op(B::And, n, x); self.op(B::Or, z, x) }
            6 => { let x = self.op(B::Or, nan, z); self.n_o(x) }
            _ => self.n_o(nan),
        };
        Ok(if contraria { self.n_o(x) } else { x })
    }
    /// Un valor de 96 bits en memoria: signo y exponente, 16 bits sin uso y significando.
    fn lee_96(&mut self, d: Id) -> [Id; 2] {
        let (e, m) = (self.lee_mem(d, 16), self.junto_a(d, 4));
        [self.lee_mem(m, 64), e]
    }
    fn guarda_96(&mut self, d: Id, v: [Id; 2]) {
        let e = self.un(U::Zext, v[1], 32);
        let e = self.opk(B::Shl, e, 16);
        self.guarda(d, e);
        let m = self.junto_a(d, 4);
        self.guarda(m, v[0]);
    }
    /// Operando de memoria, o de un registro de datos, en el formato `f`.
    fn operando_fp(&mut self, f: u32) -> R<[Id; 2]> {
        let bytes = match f { 0 | 1 => 4, 2 => 12, 4 => 2, 5 => 8, 6 => 1, _ => return self.no("formato decimal") };
        let (modo, r) = (self.c(5, 3), self.c(2, 0));
        self.exige(modo != 1 && (modo != 0 || bytes < 8), "registro de este tamaño")?;
        if (modo, r) == (7, 4) && bytes >= 8 {
            let e = if f == 2 { let e = self.larga()?; self.k((e >> 16) as u64, 16) } else { self.k(0, 16) };
            let v = (self.larga()? as u64) << 32 | self.larga()? as u64;
            let v = self.k(v, 64);
            return Ok(if f == 2 { [v, e] } else { self.de_corto(X::DeF64, v) });
        }
        let e = self.ea_de(modo, r, bytes, false)?;
        if f == 2 {
            let Ea::Mem(d) = e else { return self.no("sin asignar") };
            let v = self.lee_96(d);
            // El bit entero de un infinito no cuenta; aquí va siempre a uno.
            let (x, y) = (self.opk(B::And, v[1], 0x7fff), self.cero(v[0]));
            let x = self.opk(B::Eq, x, 0x7fff);
            let (c, uno) = (self.op(B::And, x, y), self.k(1 << 63, 64));
            return Ok([self.si(c, uno, v[0]), v[1]]);
        }
        let v = self.valor(e, 8 * bytes as u8);
        Ok(match f {
            1 => self.de_corto(X::DeF32, v),
            5 => self.de_corto(X::DeF64, v),
            _ => { let v = self.un(U::Sext, v, 64); self.de_corto(X::DeEntero, v) }
        })
    }
    /// Redondea el significando a 24 bits, al par, sin limitar el exponente.
    fn a_24(&mut self, a: [Id; 2]) -> [Id; 2] {
        const M: u64 = (1 << 40) - 1;
        let (alto, bajo) = (self.opk(B::Shr, a[0], 40), self.opk(B::And, a[0], M));
        // Al empate se suma uno si es impar: lo mismo que sumar la mitad menos uno más el último bit.
        let par = self.opk(B::And, alto, 1);
        let x = self.opk(B::Add, bajo, (1 << 39) - 1);
        let x = self.op(B::Add, x, par);
        let sube = self.opk(B::Shr, x, 40);
        let alto = self.op(B::Add, alto, sube);
        let rebosa = self.opk(B::Shr, alto, 24);
        let rebosa = self.cero(rebosa);
        let (m, uno) = (self.opk(B::Shl, alto, 40), self.k(1 << 63, 64));
        let (e, tope) = (self.opk(B::Add, a[1], 1), self.opk(B::And, a[1], 0x7fff));
        let tope = self.opk(B::Eq, tope, 0x7fff);
        let (m, e) = (self.si(rebosa, m, uno), self.si(rebosa, a[1], e));
        [self.si(tope, a[0], m), self.si(tope, a[1], e)]
    }
    fn recorta_24(&mut self, a: [Id; 2]) -> [Id; 2] {
        let e = self.opk(B::And, a[1], 0x7fff);
        let e = self.opk(B::Eq, e, 0x7fff);
        let m = self.opk(B::And, a[0], !0 << 40);
        [self.si(e, a[0], m), a[1]]
    }
    fn aritmetica_fp(&mut self, e: u32) -> R<()> {
        let (d, o) = (e >> 7 & 7, e & 0x7f);
        let b = if e >> 14 & 1 == 0 {
            // Sin operando de memoria, los seis bits de la dirección van a cero.
            self.exige(self.c(5, 0) == 0, "sin asignar")?;
            self.lee_fp(e >> 10 & 7)
        } else if e >> 10 & 7 == 7 {
            self.exige(self.c(5, 0) == 0, "sin asignar")?;
            let v = constante_rom(o).ok_or(NoSoportada(self.p, "constante de la memoria del coprocesador"))?;
            let v = [self.k(v.0, 64), self.k(v.1, 16)];
            self.escribe_fp(d, v);
            self.segun(v);
            return Ok(());
        } else {
            self.operando_fp(e >> 10 & 7)?
        };
        let nada = [self.k(0, 64), self.k(0, 16)];
        let a = self.lee_fp(d);
        let v = match o {
            0x00 => b,
            0x01 => self.op80(X::Redondeo(0), b, nada),
            0x03 => self.op80(X::Redondeo(3), b, nada),
            0x04 => self.op80(X::Raiz, b, nada),
            0x18 => [b[0], self.opk(B::And, b[1], 0x7fff)],
            0x1a => [b[0], self.opk(B::Xor, b[1], 0x8000)],
            0x20 => self.op80(X::Div, a, b),
            0x21 => self.op80(X::Resto, a, b),
            0x22 => self.op80(X::Suma, a, b),
            0x23 => self.op80(X::Mul, a, b),
            // Solo se garantiza con operandos de 24 bits, y entonces redondear dos veces da lo mismo.
            0x24 => { let q = self.op80(X::Div, a, b); self.a_24(q) }
            // Escalar por un infinito no vale: sumarle un cero que entonces es NaN lo dice, y a los demás no los cambia.
            0x26 => { let z = self.op80(X::Resta, b, b); let b = self.op80(X::Resta, b, z); self.op80(X::Escala, a, b) }
            0x27 => { let (a, b) = (self.recorta_24(a), self.recorta_24(b)); let p = self.op80(X::Mul, a, b); self.a_24(p) }
            0x28 => self.op80(X::Resta, a, b),
            0x38 => {
                let (n, z, nan, no) = (self.prueba80(X::Menor, a, b), self.prueba80(X::Igual, a, b), self.prueba80(X::Desord, a, b), self.k(0, 1));
                self.cond_fp([n, z, no, nan]);
                return Ok(());
            }
            0x3a => { self.segun(b); return Ok(()) }
            0x25 => return self.no("resto de la división más cercana"),
            0x40 | 0x41 | 0x44 | 0x45 | 0x58 | 0x5a | 0x5c | 0x5e | 0x60 | 0x62..=0x64 | 0x66..=0x68 | 0x6c => return self.no("redondeo a `float` o `double` dentro del registro"),
            0x1e | 0x1f => return self.no("exponente o significando de un real"),
            0x02 | 0x06 | 0x08..=0x0a | 0x0c..=0x12 | 0x14..=0x16 | 0x19 | 0x1c | 0x1d | 0x30..=0x37 => return self.no("función trascendente"),
            _ => return self.no("sin asignar"),
        };
        self.escribe_fp(d, v);
        self.segun(v);
        Ok(())
    }
    fn guarda_fp(&mut self, e: u32) -> R<()> {
        let (f, n) = (e >> 10 & 7, e >> 7 & 7);
        let bytes = match f { 0 | 1 => 4, 2 => 12, 4 => 2, 5 => 8, 6 => 1, _ => return self.no("formato decimal") };
        self.exige(e & 0x7f == 0, "sin asignar")?;
        let (modo, r) = (self.c(5, 3), self.c(2, 0));
        self.exige(modo != 1 && (modo != 0 || bytes < 8), "registro de este tamaño")?;
        let v = self.lee_fp(n);
        let d = self.ea_de(modo, r, bytes, true)?;
        let x = match f {
            1 => self.a_corto(v, 32),
            5 => self.a_corto(v, 64),
            2 => { if let Ea::Mem(d) = d { self.guarda_96(d, v) } return Ok(()) }
            _ => self.a_entero80(v, 8 * bytes as u8),
        };
        self.deja(d, x);
        Ok(())
    }
    /// FMOVEM: varios registros reales de 96 bits.
    fn varios_fp(&mut self, e: u32) -> R<()> {
        let (guarda, modo, r) = (e >> 13 & 1 == 1, self.c(5, 3), self.c(2, 0));
        let (clase, lista) = (e >> 11 & 3, e & 0xff);
        self.exige(clase & 1 == 0, "lista de registros en otro registro")?;
        self.exige(e & 0x700 == 0 && if guarda { (clase == 0) == (modo == 4) && modo != 3 && !(modo == 7 && r > 1) } else { clase == 2 && modo != 4 }, "sin asignar")?;
        let regs: Vec<u32> = (0..8).filter(|k| lista >> if modo == 4 { *k } else { 7 - k } & 1 == 1).collect();
        let n = 12 * regs.len() as u64;
        let a = match modo {
            3 => self.lee(8 + r, 32),
            4 => { let a = self.lee(8 + r, 32); self.mas(a, n.wrapping_neg()) }
            _ => self.control(modo, r)?,
        };
        for (k, q) in regs.into_iter().enumerate() {
            let d = self.mas(a, 12 * k as u64);
            let d = self.dir(d);
            if guarda { let v = self.lee_fp(q); self.guarda_96(d, v) } else { let v = self.lee_96(d); self.escribe_fp(q, v) }
        }
        match modo {
            3 => { let v = self.mas(a, n); self.escribe(8 + r, v) }
            4 => self.escribe(8 + r, a),
            _ => {}
        }
        Ok(())
    }
    /// Solo el registro de control: precisión y redondeo.
    fn control_fp(&mut self, e: u32) -> R<()> {
        self.exige(e & 0x3ff == 0, "sin asignar")?;
        self.exige(e >> 10 & 7 == 4, "estado o dirección de las excepciones de coma flotante")?;
        let guarda = e >> 13 & 1 == 1;
        self.exige(self.c(5, 3) != 1, "registro de direcciones")?;
        let x = self.ea(32, guarda)?;
        if guarda {
            let v = self.lee_estado(PTR);
            self.deja(x, v);
        } else {
            let v = self.valor(x, 32);
            let v = self.opk(B::And, v, 0xfff0);
            self.pon_estado(PTR, v);
        }
        Ok(())
    }
    fn coprocesador(&mut self) -> R<Option<Fin>> {
        self.exige(self.c(11, 9) == 1, if self.c(11, 9) == 0 { "gestión de memoria" } else { "caché o bloques de 16 bytes" })?;
        match self.c(8, 6) {
            0 => {
                let e = self.pal()?;
                match e >> 13 {
                    0 | 2 => self.aritmetica_fp(e)?,
                    3 => self.guarda_fp(e)?,
                    4 | 5 => self.control_fp(e)?,
                    6 | 7 => self.varios_fp(e)?,
                    _ => return self.no("sin asignar"),
                }
                Ok(None)
            }
            1 => {
                let e = self.pal()?;
                self.exige(e < 0x40, "sin asignar")?;
                let c = self.condicion_fp(e)?;
                match (self.c(5, 3), self.c(2, 0)) {
                    (1, _) => self.cuenta(c).map(Some),
                    (7, 2..) => self.no("trampa condicional"),
                    _ => self.pon_cond(c).map(|_| None),
                }
            }
            2 | 3 => {
                let c = self.condicion_fp(self.c(5, 0))?;
                let desde = self.dir.wrapping_add(self.i as u64);
                let d = desde.wrapping_add(self.desp(self.b(6))?) & masc(32);
                self.exige(d & 1 == 0, "destino impar")?;
                Ok(Some(self.rama(c, d)))
            }
            _ => self.no("instrucción privilegiada"),
        }
    }
}

/// Constantes de FMOVECR: significando, y signo con exponente.
fn constante_rom(n: u32) -> Option<(u64, u64)> {
    Some(match n {
        0x00 => (0xc90f_daa2_2168_c235, 0x4000),
        0x0b => (0x9a20_9a84_fbcf_f798, 0x3ffd),
        0x0c => (0xadf8_5458_a2bb_4a9a, 0x4000),
        0x0d => (0xb8aa_3b29_5c17_f0bc, 0x3fff),
        0x0e => (0xde5b_d8a9_3728_7195, 0x3ffd),
        0x0f => (0, 0),
        0x30 => (0xb172_17f7_d1cf_79ac, 0x3ffe),
        0x31 => (0x935d_8ddd_aaa8_ac17, 0x4000),
        0x32 => (0x8000_0000_0000_0000, 0x3fff),
        0x33 => (0xa000_0000_0000_0000, 0x4002),
        0x34 => (0xc800_0000_0000_0000, 0x4005),
        0x35 => (0x9c40_0000_0000_0000, 0x400c),
        0x36 => (0xbebc_2000_0000_0000, 0x4019),
        0x37 => (0x8e1b_c9bf_0400_0000, 0x4034),
        0x38 => (0x9dc5_ada8_2b70_b59e, 0x4069),
        0x39 => (0xc278_1f49_ffcf_a6d5, 0x40d3),
        0x3a => (0x93ba_47c9_80e9_8ce0, 0x41a8),
        0x3b => (0xaa7e_ebfb_9df9_de8e, 0x4351),
        0x3c => (0xe319_a0ae_a60e_91c7, 0x46a3),
        0x3d => (0xc976_7586_8175_0c17, 0x4d48),
        0x3e => (0x9e8b_3b5d_c53d_5de5, 0x5a92),
        0x3f => (0xc460_5202_8a20_979b, 0x7525),
        _ => return None,
    })
}

/// Traduce la instrucción de `b`, que está en `dir`. Devuelve también cuántos bytes ocupa.
pub fn traducir(g: &mut Grafo, dir: u64, b: &[u8]) -> R<(Vec<Paso>, u8)> {
    let dir = dir & masc(PTR);
    if dir & 1 != 0 {
        return Err(NoSoportada(0, "dirección impar"));
    }
    let p = palabra(b, 0).ok_or(FALTA)?;
    let mut v = V { t: T::nueva(g, dir, p), b, i: 2 };
    let mut fin = None;
    match p >> 12 {
        0 => v.grupo0()?,
        1 => v.copia(8)?,
        2 => v.copia(32)?,
        3 => v.copia(16)?,
        4 => fin = v.grupo4()?,
        5 => fin = v.grupo5()?,
        6 => fin = Some(v.grupo6()?),
        7 => {
            v.exige(!v.b(8), "sin asignar")?;
            let x = v.k(p as i8 as u64, 32);
            v.escribe(p >> 9 & 7, x);
            v.logica(x);
        }
        8 | 9 | 0xb..=0xd => v.dos_operandos()?,
        0xe => v.desplazamientos()?,
        0xf => fin = v.coprocesador()?,
        _ => return v.no("sin asignar"),
    }
    let n = v.i;
    let sigue = Destino(dir.wrapping_add(n as u64) & masc(PTR), 0);
    let ps = v.t.termina(fin.unwrap_or(Fin::Sigue(sigue)))?;
    Ok((ps, n as u8))
}
/// Bytes que ocupa la instrucción de `b`, si está completa y se conoce.
/// Constantes que puede llevar una instrucción de `n` bytes: la de las formas cortas y las de sus palabras de más.
pub fn constantes(b: &[u8], n: u8) -> Vec<u64> {
    let Some(w) = palabra(b, 0) else { return vec![] };
    let mut v = match w >> 12 {
        7 => vec![w as u8 as i8 as i64 as u64],
        5 if w >> 6 & 3 != 3 => vec![u64::from(if w >> 9 & 7 == 0 { 8 } else { w >> 9 & 7 })],
        _ => vec![],
    };
    let mas: Vec<u32> = (2..usize::from(n)).step_by(2).filter_map(|k| palabra(b, k)).collect();
    v.extend(mas.iter().map(|x| *x as u16 as i16 as i64 as u64));
    v.extend(mas.windows(2).map(|x| u64::from(x[0] << 16 | x[1])));
    v
}
pub fn largo(b: &[u8]) -> Option<u8> {
    traducir(&mut Grafo::default(), 0, b).ok().map(|x| x.1)
}
