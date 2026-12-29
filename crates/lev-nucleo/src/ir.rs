//! Representación intermedia: grafo de valores puros más una lista ordenada de efectos.
pub use crate::f80::X;
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Id(pub u32);

/// Registro de la máquina. 0-15 generales; luego banderas, segmentos y mitades de XMM.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub struct Reg(pub u8);
impl Reg {
    pub const RAX: Reg = Reg(0);
    pub const RCX: Reg = Reg(1);
    pub const RDX: Reg = Reg(2);
    pub const RBX: Reg = Reg(3);
    pub const RSP: Reg = Reg(4);
    pub const RBP: Reg = Reg(5);
    pub const RSI: Reg = Reg(6);
    pub const RDI: Reg = Reg(7);
    pub const CF: Reg = Reg(16);
    pub const PF: Reg = Reg(17);
    pub const ZF: Reg = Reg(18);
    pub const SF: Reg = Reg(19);
    pub const OF: Reg = Reg(20);
    pub const DF: Reg = Reg(21);
    pub const FS: Reg = Reg(22);
    pub const GS: Reg = Reg(23);
    /// Valor de protección de la pila que guarda el hilo; no cambia durante la función.
    pub const CANARIO: Reg = Reg(24);
    pub const N: usize = 64;
    /// Con YMM, x87 y ARM64; uno por cada valor de `u8`. Del 200 en adelante no se usa aquí.
    pub const TOTAL: usize = 256;
    /// Mitad baja (`alta` = false) o alta de un XMM.
    pub fn xmm(n: u8, alta: bool) -> Reg {
        Reg(32 + 2 * n + alta as u8)
    }
    /// Bits 128-191 (`alta` = false) o 192-255 de un YMM.
    pub fn ymm(n: u8, alta: bool) -> Reg {
        Reg(64 + 2 * n + alta as u8)
    }
    /// ARM64: x0-x30; el 31 es SP. Comparten números con YMM: nunca coinciden en un programa. Las banderas N, Z, C y V son SF, ZF, CF y OF.
    pub const fn x(n: u8) -> Reg {
        Reg(64 + n)
    }
    pub const SP: Reg = Reg(95);
    /// ARM64: mitad baja o alta de v0-v31.
    pub const fn v(n: u8, alta: bool) -> Reg {
        Reg(96 + 2 * n + alta as u8)
    }
    /// ARM64: base del bloque del hilo y monitor exclusivo (dirección y bytes; 0 = abierto).
    pub const TPIDR: Reg = Reg(192);
    pub const MON_DIR: Reg = Reg(193);
    pub const MON_TAM: Reg = Reg(194);
    /// Go: dirección de los argumentos (y resultados) que van en la pila, como si fuera un parámetro más. No es un registro.
    pub const MARCO: Reg = Reg(195);
    /// x87: significando (`exp` = false) o signo y exponente de ST(n), contado desde la cima.
    pub fn st(n: u8, exp: bool) -> Reg {
        Reg(160 + 8 * exp as u8 + n)
    }
    /// x87: 1 si ST(n) está vacío.
    pub fn vacio(n: u8) -> Reg {
        Reg(176 + n)
    }
    /// x87: cima de la pila, palabra de control y códigos de condición C0-C3.
    pub const TOPE: Reg = Reg(184);
    pub const CW: Reg = Reg(185);
    pub fn cc(n: u8) -> Reg {
        Reg(186 + n)
    }
    pub fn ancho(self) -> u8 {
        match self.0 {
            16..22 | 176..184 | 186..190 => 1,
            168..176 | 185 => 16,
            184 => 3,
            _ => 64,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub enum U {
    Not, Neg, Zext, Sext, Trunc, Popcnt, Clz, Ctz, Bswap,
    /// Conversiones y raíz sobre patrones de bits de coma flotante; el ancho destino es el del nodo.
    FSqrt, FConv, DeInt, AInt, AIntRedondeo,
    /// Desde un entero sin signo.
    DeNat,
    /// Redondeo a entero sin cambiar de tipo: al par, hacia abajo, hacia arriba, hacia 0, al más lejano de 0.
    FPar, FSuelo, FTecho, FTrunca, FLejos,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub enum B {
    Add, Sub, Mul, MulHU, MulHS, And, Or, Xor,
    /// Un desplazamiento mayor o igual que el ancho da 0 (o el signo en `Sar`).
    Shl, Shr, Sar,
    Eq, Ult, Slt,
    FAdd, FSub, FMul, FDiv, FMin, FMax, FEq, FLt, FDesord,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Nodo {
    Const(u64),
    /// Valor del registro al empezar la instrucción (o la función, tras pasar a SSA).
    Reg(Reg),
    /// Resultado de un efecto.
    Tmp(u32),
    Phi(u32),
    /// Valor que la arquitectura deja sin definir.
    Indef(u32),
    Un(U, Id),
    Bin(B, Id, Id),
    /// condición, si cierta, si falsa
    Si(Id, Id, Id),
    /// a * b + c con un solo redondeo.
    #[cfg(feature = "ampliado")]
    Fma(Id, Id, Id),
    /// Operación de 80 bits sobre (m, se) y (m, se); el segundo campo elige la parte del resultado.
    #[cfg(feature = "ampliado")]
    Real80(X, u8, [Id; 4]),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Efecto {
    Leer { t: u32, w: u8, dir: Id },
    Escribir { w: u8, dir: Id, val: Id },
    /// Dividendo hi:lo de 2w bits. Falla si el divisor es 0 o el cociente no cabe.
    Dividir { q: u32, r: u32, w: u8, signo: bool, hi: Id, lo: Id, d: Id },
}
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Fin {
    Sigue(Destino),
    Rama { c: Id, si: Destino, no: Destino },
    Indirecto(Id),
    Llama { a: Id, vuelve: u64 },
    Retorna,
    /// Vuelve a la dirección dada (ARM64: `ret`); no toca la pila.
    RetornaA(Id),
    Trampa,
}
/// Dirección y, para instrucciones repetidas, parte interna.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Destino(pub u64, pub u8);

/// Semántica de una instrucción (o de una de sus partes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Paso {
    pub efectos: Vec<Efecto>,
    /// Valores que toman los registros a la vez, al terminar.
    pub regs: Vec<(Reg, Id)>,
    pub fin: Fin,
}

/// Dirección que hace de registro de estado y control de coma flotante (FCSR, FPSCR), de 32 bits, según el ancho de un
/// puntero. Nada de un programa está ahí.
pub fn estado_fp(ptr: u8) -> u64 {
    masc(ptr) & !0xf
}
pub fn masc(w: u8) -> u64 {
    if w >= 64 { u64::MAX } else { (1 << w) - 1 }
}
pub fn signo(v: u64, w: u8) -> i64 {
    let s = 64 - w as u32;
    ((v << s) as i64) >> s
}

/// Grafo de valores sin duplicados. El ancho de cada nodo va aparte.
#[derive(Clone)]
pub struct Grafo {
    nodos: Vec<(Nodo, u8)>,
    indice: FxHashMap<(Nodo, u8), Id>,
    /// Lo que `simple` ya ha repartido entre los operandos de un nodo. Los nodos no cambian, así que siempre daría lo mismo; sin
    /// esto, bajaría una vez por cada camino hasta un nodo compartido.
    pub(crate) repartidos: FxHashMap<(Nodo, u8), Id>,
    pub tmps: u32,
    pub indefs: u32,
    /// Puntero de pila de la arquitectura.
    pub sp: Reg,
}
impl Default for Grafo {
    fn default() -> Self {
        Self { nodos: vec![], indice: FxHashMap::default(), repartidos: FxHashMap::default(), tmps: 0, indefs: 0, sp: Reg::RSP }
    }
}
impl Grafo {
    /// Grafo nuevo que sigue la numeración de temporales de este.
    pub fn vacio(&self) -> Self {
        Self { tmps: self.tmps, indefs: self.indefs, sp: self.sp, ..Default::default() }
    }
    pub fn n(&self, i: Id) -> Nodo {
        self.nodos[i.0 as usize].0
    }
    pub fn w(&self, i: Id) -> u8 {
        self.nodos[i.0 as usize].1
    }
    pub fn nodos(&self) -> impl Iterator<Item = Nodo> + '_ { self.nodos.iter().map(|x| x.0) }
    pub fn tam(&self) -> usize {
        self.nodos.len()
    }
    pub fn constante(&self, i: Id) -> Option<u64> {
        if let Nodo::Const(c) = self.n(i) { Some(c) } else { None }
    }
    /// ¿Es el resultado de una cuenta entre `float`, extendido o no?
    pub fn opera_float(&self, i: Id) -> bool {
        let mut i = i;
        while let Nodo::Un(U::Zext, x) = self.n(i) { i = x }
        self.w(i) == 32 && matches!(self.n(i), Nodo::Bin(B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax, ..) | Nodo::Un(U::FSqrt | U::FConv | U::DeInt, _))
    }
    pub fn crudo(&mut self, n: Nodo, w: u8) -> Id {
        if let Some(i) = self.indice.get(&(n, w)) {
            return *i;
        }
        let i = Id(self.nodos.len() as u32);
        self.nodos.push((n, w));
        self.indice.insert((n, w), i);
        i
    }
    pub fn k(&mut self, v: u64, w: u8) -> Id {
        self.crudo(Nodo::Const(v & masc(w)), w)
    }
    pub fn reg(&mut self, r: Reg) -> Id {
        self.crudo(Nodo::Reg(r), r.ancho())
    }
    pub fn tmp(&mut self, w: u8) -> (u32, Id) {
        let t = self.tmps;
        self.tmps += 1;
        (t, self.crudo(Nodo::Tmp(t), w))
    }
    pub fn indef(&mut self, w: u8) -> Id {
        self.indefs += 1;
        self.crudo(Nodo::Indef(self.indefs), w)
    }
    pub fn un(&mut self, op: U, a: Id, w: u8) -> Id {
        let wa = self.w(a);
        if let Some(c) = self.constante(a) {
            return self.k(crate::emular::un(op, c, wa, w), w);
        }
        match (op, self.n(a)) {
            (U::Zext | U::Sext | U::Trunc, _) if wa == w => return a,
            (U::Not, Nodo::Un(U::Not, x)) | (U::Neg, Nodo::Un(U::Neg, x)) => return x,
            (U::Zext, Nodo::Un(U::Zext, x)) | (U::Sext, Nodo::Un(U::Sext, x)) | (U::Trunc, Nodo::Un(U::Trunc, x)) => return self.un(op, x, w),
            (U::Sext, Nodo::Un(U::Zext, x)) => return self.un(U::Zext, x, w),
            (U::Trunc, Nodo::Un(e @ (U::Zext | U::Sext), x)) => {
                let wx = self.w(x);
                return if w <= wx { self.un(U::Trunc, x, w) } else { self.un(e, x, w) };
            }
            _ => {}
        }
        self.crudo(Nodo::Un(op, a), w)
    }
    /// Desplazamiento de una dirección sobre la pila de entrada.
    fn sobre_pila(&self, i: Id) -> Option<u64> {
        let Nodo::Bin(B::Add, x, k) = self.n(i) else { return None };
        let x = if let Nodo::Un(U::Trunc, y) = self.n(x) { y } else { x };
        self.constante(k).filter(|_| self.n(x) == Nodo::Reg(self.sp))
    }
    pub fn bin(&mut self, op: B, mut a: Id, mut b: Id) -> Id {
        use B::*;
        let wa = self.w(a);
        debug_assert_eq!(wa, self.w(b), "{op:?}");
        let w = if matches!(op, Eq | Ult | Slt | FEq | FLt | FDesord) { 1 } else { wa };
        if let (Some(x), Some(y)) = (self.constante(a), self.constante(b)) {
            return self.k(crate::emular::bin(op, x, y, wa), w);
        }
        let conmuta = matches!(op, Add | Mul | MulHU | MulHS | And | Or | Xor | Eq);
        if conmuta && (self.constante(a).is_some() || (self.constante(b).is_none() && b < a)) {
            (a, b) = (b, a);
        }
        let kb = self.constante(b);
        match (op, kb) {
            (Add | Sub | Or | Xor | Shl | Shr | Sar, Some(0)) => return a,
            (And | Mul | MulHU, Some(0)) => return b,
            (Ult, Some(0)) => return self.k(0, 1),
            (Mul, Some(1)) => return a,
            (And, Some(m)) if m == masc(wa) => return a,
            (Or, Some(m)) if m == masc(wa) => return b,
            (Xor, Some(m)) if m == masc(wa) => return self.un(U::Not, a, wa),
            (Shl | Shr, Some(n)) if n >= wa as u64 => return self.k(0, wa),
            // En SPARC la pila es múltiplo de 8, y los compiladores forman así la dirección de medio hueco.
            (Or, Some(n)) if n < 8 && self.sp == Reg::x(14) && self.sobre_pila(a).is_some_and(|k| k & 7 & n == 0) => return self.bin(Add, a, b),
            (Sub, Some(n)) => {
                let n = self.k(n.wrapping_neg(), wa);
                return self.bin(Add, a, n);
            }
            (Add, Some(n)) => {
                if let Nodo::Bin(Add, x, y) = self.n(a) {
                    if let Some(m) = self.constante(y) {
                        let s = self.k(m.wrapping_add(n), wa);
                        return self.bin(Add, x, s);
                    }
                }
            }
            _ => {}
        }
        if a == b {
            match op {
                Xor | Sub => return self.k(0, wa),
                And | Or => return a,
                Eq => return self.k(1, 1),
                Ult | Slt => return self.k(0, 1),
                _ => {}
            }
        }
        self.crudo(Nodo::Bin(op, a, b), w)
    }
    /// Lo que vale `i` sabiendo ya si se cumple `c`: en ARM, dos instrucciones con condiciones contrarias se anidan.
    fn sabiendo(&self, mut i: Id, c: Id, cumple: bool) -> Id {
        while let Nodo::Si(d, x, y) = self.n(i) {
            i = match (self.n(c), self.n(d)) {
                _ if c == d => if cumple { x } else { y },
                (Nodo::Un(U::Not, z), _) if z == d => if cumple { y } else { x },
                (_, Nodo::Un(U::Not, z)) if z == c => if cumple { y } else { x },
                _ => break,
            };
        }
        i
    }
    pub fn si(&mut self, c: Id, a: Id, b: Id) -> Id {
        debug_assert_eq!(self.w(a), self.w(b));
        let (a, b) = (self.sabiendo(a, c, true), self.sabiendo(b, c, false));
        match self.constante(c) {
            Some(0) => b,
            Some(_) => a,
            None if a == b => a,
            None => self.crudo(Nodo::Si(c, a, b), self.w(a)),
        }
    }
    pub fn real80(&mut self, op: X, parte: u8, v: [Id; 4], w: u8) -> Id {
        match v.map(|x| self.constante(x)) {
            [Some(a), Some(b), Some(c), Some(d)] => self.k(crate::f80::opera(op, parte, [a, b, c, d], w), w),
            #[cfg(feature = "ampliado")]
            _ => self.crudo(Nodo::Real80(op, parte, v), w),
            #[cfg(not(feature = "ampliado"))]
            _ => self.indef(w),
        }
    }
    pub fn fma(&mut self, a: Id, b: Id, c: Id) -> Id {
        let w = self.w(a);
        debug_assert!(w == self.w(b) && w == self.w(c));
        match (self.constante(a), self.constante(b), self.constante(c)) {
            (Some(x), Some(y), Some(z)) => self.k(crate::emular::fma(x, y, z, w), w),
            #[cfg(feature = "ampliado")]
            _ => self.crudo(Nodo::Fma(a, b, c), w),
            #[cfg(not(feature = "ampliado"))]
            _ => self.indef(w),
        }
    }
    pub fn no(&mut self, a: Id) -> Id {
        self.un(U::Not, a, self.w(a))
    }
}
