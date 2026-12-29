//! Ejecuta la representación intermedia. Es la definición de lo que significa cada operación.
use crate::ir::*;
use rustc_hash::FxHashMap;

fn f(v: u64, w: u8) -> f64 {
    if w == 32 { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) }
}
fn a_bits(v: f64, w: u8) -> u64 {
    if w == 32 { (v as f32).to_bits() as u64 } else { v.to_bits() }
}

pub fn un(op: U, a: u64, wa: u8, w: u8) -> u64 {
    let r = match op {
        U::Not => !a,
        U::Neg => a.wrapping_neg(),
        U::Zext | U::Trunc => a,
        U::Sext => signo(a, wa) as u64,
        U::Popcnt => a.count_ones() as u64,
        U::Clz => a.leading_zeros() as u64 - (64 - wa as u64),
        U::Ctz => if a == 0 { wa as u64 } else { a.trailing_zeros() as u64 },
        U::Bswap => a.swap_bytes() >> (64 - wa),
        U::FSqrt if w == 32 => f32::from_bits(a as u32).sqrt().to_bits() as u64,
        U::FSqrt => f64::from_bits(a).sqrt().to_bits(),
        U::FConv => a_bits(f(a, wa), w),
        // Directo a f32: pasar por f64 redondearía dos veces.
        U::DeInt if w == 32 => (signo(a, wa) as f32).to_bits() as u64,
        U::DeInt => (signo(a, wa) as f64).to_bits(),
        U::DeNat if w == 32 => (a as f32).to_bits() as u64,
        U::DeNat => (a as f64).to_bits(),
        // Un f32 redondeado a entero sigue siendo exacto en f32.
        U::FPar => a_bits(f(a, w).round_ties_even(), w),
        U::FSuelo => a_bits(f(a, w).floor(), w),
        U::FTecho => a_bits(f(a, w).ceil(), w),
        U::FTrunca => a_bits(f(a, w).trunc(), w),
        U::FLejos => a_bits(f(a, w).round(), w),
        U::AInt | U::AIntRedondeo => {
            let x = f(a, wa);
            let x = if op == U::AInt { x.trunc() } else { x.round_ties_even() };
            let lim = (1u64 << (w - 1)) as f64;
            // Fuera de rango, el procesador entrega el entero más negativo.
            if x >= -lim && x < lim { x as i64 as u64 } else { 1 << (w - 1) }
        }
    };
    r & masc(w)
}

pub fn fma(a: u64, b: u64, c: u64, w: u8) -> u64 {
    if w == 32 {
        let f = |x: u64| f32::from_bits(x as u32);
        f(a).mul_add(f(b), f(c)).to_bits() as u64
    } else {
        f64::from_bits(a).mul_add(f64::from_bits(b), f64::from_bits(c)).to_bits()
    }
}

pub fn bin(op: B, a: u64, b: u64, w: u8) -> u64 {
    let (sa, sb) = (signo(a, w), signo(b, w));
    let fl = |g: fn(f64, f64) -> f64, h: fn(f32, f32) -> f32| {
        if w == 32 { h(f32::from_bits(a as u32), f32::from_bits(b as u32)).to_bits() as u64 } else { g(f64::from_bits(a), f64::from_bits(b)).to_bits() }
    };
    let r = match op {
        B::Add => a.wrapping_add(b),
        B::Sub => a.wrapping_sub(b),
        B::Mul => a.wrapping_mul(b),
        B::MulHU => ((a as u128 * b as u128) >> w) as u64,
        B::MulHS => ((sa as i128 * sb as i128) >> w) as u64,
        B::And => a & b,
        B::Or => a | b,
        B::Xor => a ^ b,
        B::Shl => if b >= w as u64 { 0 } else { a << b },
        B::Shr => if b >= w as u64 { 0 } else { a >> b },
        B::Sar => (sa >> b.min(63)) as u64,
        B::Eq => return (a == b) as u64,
        B::Ult => return (a < b) as u64,
        B::Slt => return (sa < sb) as u64,
        B::FAdd => fl(|x, y| x + y, |x, y| x + y),
        B::FSub => fl(|x, y| x - y, |x, y| x - y),
        B::FMul => fl(|x, y| x * y, |x, y| x * y),
        B::FDiv => fl(|x, y| x / y, |x, y| x / y),
        // Como MINSD/MAXSD: ante NaN o ceros de distinto signo, el segundo operando.
        B::FMin => if f(a, w) < f(b, w) { a } else { b },
        B::FMax => if f(a, w) > f(b, w) { a } else { b },
        B::FEq => return (f(a, w) == f(b, w)) as u64,
        B::FLt => return (f(a, w) < f(b, w)) as u64,
        B::FDesord => return (f(a, w).is_nan() || f(b, w).is_nan()) as u64,
    };
    r & masc(w)
}

/// Cociente y resto de hi:lo entre d, o `None` si el procesador fallaría.
pub fn dividir(hi: u64, lo: u64, d: u64, w: u8, con_signo: bool) -> Option<(u64, u64)> {
    let n = (hi as u128) << w | lo as u128;
    if con_signo {
        let s = 128 - 2 * w as u32;
        let (n, d) = (((n << s) as i128) >> s, signo(d, w) as i128);
        let (q, r) = (n.checked_div(d)?, n.checked_rem(d)?);
        let lim = 1i128 << (w - 1);
        (-lim..lim).contains(&q).then_some((q as u64 & masc(w), r as u64 & masc(w)))
    } else {
        let (q, r) = (n.checked_div(d as u128)?, n.checked_rem(d as u128)?);
        (q <= masc(w) as u128).then_some((q as u64, r as u64))
    }
}

pub trait Memoria {
    fn leer(&mut self, dir: u64, bytes: u8) -> Option<u64>;
    fn escribir(&mut self, dir: u64, bytes: u8, v: u64) -> Option<()>;
}

/// Evalúa valores con memorización para una sola instrucción o bloque.
pub struct Evaluador<'a> {
    pub g: &'a Grafo,
    pub regs: &'a [u64],
    pub tmps: FxHashMap<u32, u64>,
    /// Valor que toma lo indefinido.
    pub indef: u64,
    cache: FxHashMap<Id, u64>,
}
impl<'a> Evaluador<'a> {
    pub fn nuevo(g: &'a Grafo, regs: &'a [u64]) -> Self {
        Self { g, regs, tmps: FxHashMap::default(), indef: 0, cache: FxHashMap::default() }
    }
    pub fn valor(&mut self, raiz: Id) -> u64 {
        // Pila explícita: las expresiones pueden ser muy profundas.
        let mut pila = vec![raiz];
        while let Some(&i) = pila.last() {
            if self.cache.contains_key(&i) {
                pila.pop();
                continue;
            }
            let falta = pila.len();
            let mut pide = |x: Id, c: &FxHashMap<Id, u64>| c.get(&x).copied().or_else(|| { pila.push(x); None });
            let (n, w) = (self.g.n(i), self.g.w(i));
            let v = match n {
                Nodo::Const(c) => Some(c),
                Nodo::Reg(r) => Some(self.regs[r.0 as usize] & masc(w)),
                Nodo::Tmp(t) => Some(self.tmps.get(&t).copied().unwrap_or(0) & masc(w)),
                Nodo::Phi(_) | Nodo::Indef(_) => Some(self.indef & masc(w)),
                Nodo::Un(op, a) => pide(a, &self.cache).map(|x| un(op, x, self.g.w(a), w)),
                Nodo::Bin(op, a, b) => match (pide(a, &self.cache), pide(b, &self.cache)) {
                    (Some(x), Some(y)) => Some(bin(op, x, y, self.g.w(a))),
                    _ => None,
                },
                #[cfg(feature = "ampliado")]
                Nodo::Fma(a, b, c) => match (pide(a, &self.cache), pide(b, &self.cache), pide(c, &self.cache)) {
                    (Some(x), Some(y), Some(z)) => Some(fma(x, y, z, w)),
                    _ => None,
                },
                #[cfg(feature = "ampliado")]
                Nodo::Real80(op, p, v) => match v.map(|x| pide(x, &self.cache)) {
                    [Some(a), Some(b), Some(c), Some(d)] => Some(crate::f80::opera(op, p, [a, b, c, d], w)),
                    _ => None,
                },
                Nodo::Si(c, a, b) => pide(c, &self.cache).and_then(|c| pide(if c != 0 { a } else { b }, &self.cache)),
            };
            if let Some(v) = v {
                self.cache.insert(i, v);
                pila.truncate(falta - 1);
            }
        }
        self.cache[&raiz]
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Siguiente {
    Ir(Destino),
    Llama { a: u64, vuelve: u64 },
    Retorna(u64),
}

/// Ejecuta un paso. `None`: la instrucción falla (memoria inválida, división, trampa).
pub fn paso(g: &Grafo, p: &Paso, regs: &mut [u64], m: &mut dyn Memoria, indef: u64) -> Option<Siguiente> {
    let mut e = Evaluador::nuevo(g, regs);
    e.indef = indef;
    for ef in &p.efectos {
        match *ef {
            Efecto::Leer { t, w, dir } => {
                let v = m.leer(e.valor(dir), w / 8)?;
                e.tmps.insert(t, v);
            }
            Efecto::Escribir { w, dir, val } => m.escribir(e.valor(dir), w / 8, e.valor(val))?,
            Efecto::Dividir { q, r, w, signo, hi, lo, d } => {
                let (x, y) = dividir(e.valor(hi), e.valor(lo), e.valor(d), w, signo)?;
                e.tmps.insert(q, x);
                e.tmps.insert(r, y);
            }
        }
    }
    let nuevos: Vec<_> = p.regs.iter().map(|(r, v)| (*r, e.valor(*v))).collect();
    let fin = match p.fin {
        Fin::Sigue(d) => Siguiente::Ir(d),
        Fin::Rama { c, si, no } => Siguiente::Ir(if e.valor(c) != 0 { si } else { no }),
        Fin::Indirecto(a) => Siguiente::Ir(Destino(e.valor(a), 0)),
        Fin::Llama { a, vuelve } => Siguiente::Llama { a: e.valor(a), vuelve },
        Fin::RetornaA(a) => Siguiente::Retorna(e.valor(a)),
        Fin::Retorna => Siguiente::Retorna(m.leer(e.regs[Reg::RSP.0 as usize], 8)?),
        Fin::Trampa => return None,
    };
    for (r, v) in nuevos {
        regs[r.0 as usize] = v;
    }
    Some(fin)
}
