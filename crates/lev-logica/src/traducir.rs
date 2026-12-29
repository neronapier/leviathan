//! Traduce valores del `Grafo` a circuitos, bit a bit, con el significado exacto de `emular`.
//!
//! Con `algebra`, además lleva sumas, restas y productos a un polinomio canónico módulo 2^w y reconoce
//! las divisiones por constante hechas con multiplicaciones: así, dos formas de escribir lo mismo
//! acaban en el mismo circuito, sin que el SAT tenga que razonar sobre multiplicadores.
use crate::aig::{Aig, F, Lit, V};
use lev_nucleo::ir::*;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::time::Instant;

pub type Bits = Rc<[Lit]>;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Hoja {
    Reg(Reg),
    Tmp(u32),
    Phi(u32),
    Indef(u32),
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OpF {
    Un(U),
    Bin(B),
    #[cfg(feature = "ampliado")]
    Fma,
    #[cfg(feature = "ampliado")]
    Real80(X, u8),
}
/// Aplicación de una operación de coma flotante, tratada como función sin interpretar.
#[derive(Clone)]
pub struct AppF {
    op: OpF,
    pub args: Vec<Bits>,
    pub sal: Bits,
    /// Nodo que la originó, para simularla con su valor verdadero.
    pub id: Id,
}

impl AppF {
    /// ¿Es la misma operación con los mismos anchos?
    pub fn congruente(&self, o: &AppF) -> bool {
        self.op == o.op && self.sal.len() == o.sal.len() && self.args.iter().map(|a| a.len()).eq(o.args.iter().map(|a| a.len()))
    }
}

/// Operación que se deja sin interpretar. Sin comodines: una operación nueva del núcleo debe clasificarse aquí.
fn sin_interpretar(n: Nodo) -> Option<OpF> {
    match n {
        Nodo::Un(op, _) => match op {
            U::Not | U::Neg | U::Zext | U::Sext | U::Trunc | U::Popcnt | U::Clz | U::Ctz | U::Bswap => None,
            U::FSqrt | U::FConv | U::DeInt | U::DeNat | U::AInt | U::AIntRedondeo => Some(OpF::Un(op)),
            U::FPar | U::FSuelo | U::FTecho | U::FTrunca | U::FLejos => Some(OpF::Un(op)),
        },
        Nodo::Bin(op, ..) => match op {
            B::Add | B::Sub | B::Mul | B::MulHU | B::MulHS | B::And | B::Or | B::Xor | B::Shl | B::Shr | B::Sar => None,
            B::Eq | B::Ult | B::Slt | B::FEq | B::FLt | B::FDesord | B::FMin | B::FMax => None,
            B::FAdd | B::FSub | B::FMul | B::FDiv => Some(OpF::Bin(op)),
        },
        #[cfg(feature = "ampliado")]
        Nodo::Fma(..) => Some(OpF::Fma),
        #[cfg(feature = "ampliado")]
        Nodo::Real80(op, parte, _) => Some(OpF::Real80(op, parte)),
        Nodo::Const(_) | Nodo::Reg(_) | Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Indef(_) | Nodo::Si(..) => None,
    }
}
pub fn hijos(n: Nodo) -> ([Id; 4], usize) {
    match n {
        Nodo::Const(_) | Nodo::Reg(_) | Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Indef(_) => ([Id(0); 4], 0),
        Nodo::Un(_, a) => ([a; 4], 1),
        Nodo::Bin(_, a, b) => ([a, b, b, b], 2),
        Nodo::Si(c, a, b) => ([c, a, b, b], 3),
        #[cfg(feature = "ampliado")]
        Nodo::Fma(a, b, c) => ([a, b, c, c], 3),
        #[cfg(feature = "ampliado")]
        Nodo::Real80(_, _, v) => (v, 4),
    }
}

/// Divisiones del programa: temporal -> (hi, lo, divisor, con signo, es el resto).
pub type Divs = FxHashMap<u32, (Id, Id, Id, bool, bool)>;

/// Nodos de los que dependen `raices`, cada uno detrás de sus operandos. Comprueba que el grafo está bien formado.
pub fn alcance(g: &Grafo, raices: &[Id], divs: &Divs) -> Result<Vec<Id>, String> {
    // 0 sin ver, 1 en curso, 2 terminado
    let mut estado = vec![0u8; g.tam()];
    let mut pila: Vec<Id> = raices.iter().rev().copied().collect();
    let mut v = vec![];
    while let Some(&i) = pila.last() {
        let Some(e) = estado.get_mut(i.0 as usize) else { return Err(format!("nodo inexistente {i:?}")) };
        if *e > 0 {
            pila.pop();
            if *e == 1 {
                *e = 2;
                v.push(i);
            }
            continue;
        }
        *e = 1;
        bien_formado(g, i)?;
        let (h, k) = hijos(g.n(i));
        let mut deps = h[..k].to_vec();
        if let Nodo::Tmp(t) = g.n(i) {
            if let Some(&(hi, lo, d, ..)) = divs.get(&t) {
                deps = vec![hi, lo, d];
            }
        }
        for x in deps {
            match estado.get(x.0 as usize) {
                None => return Err(format!("nodo inexistente {x:?}")),
                Some(1) => return Err(format!("dependencia circular en {i:?}")),
                Some(0) => pila.push(x),
                _ => {}
            }
        }
    }
    Ok(v)
}
fn bien_formado(g: &Grafo, i: Id) -> Result<(), String> {
    let (n, w) = (g.n(i), g.w(i));
    let (h, k) = hijos(n);
    if h[..k].iter().any(|x| x.0 as usize >= g.tam()) {
        return Err(format!("operando inexistente en {i:?}"));
    }
    let wh = |k: usize| g.w(h[k]);
    let real = |w: u8| w == 32 || w == 64;
    let bien = match n {
        Nodo::Const(c) => c & !masc(w) == 0,
        Nodo::Un(op, _) => match op {
            U::FSqrt => wh(0) == w && real(w),
            U::FConv => real(w) && real(wh(0)),
            U::FPar | U::FSuelo | U::FTecho | U::FTrunca | U::FLejos => wh(0) == w && real(w),
            U::DeInt | U::DeNat => real(w),
            U::AInt | U::AIntRedondeo => real(wh(0)),
            U::Not | U::Neg | U::Zext | U::Sext | U::Trunc | U::Popcnt | U::Clz | U::Ctz | U::Bswap => true,
        },
        Nodo::Bin(op, ..) => {
            let r = if matches!(op, B::Eq | B::Ult | B::Slt | B::FEq | B::FLt | B::FDesord) { 1 } else { wh(0) };
            let entera = matches!(op, B::Add | B::Sub | B::Mul | B::MulHU | B::MulHS | B::And | B::Or | B::Xor | B::Shl | B::Shr | B::Sar | B::Eq | B::Ult | B::Slt);
            wh(0) == wh(1) && w == r && (entera || real(wh(0)))
        }
        Nodo::Si(..) => wh(1) == w && wh(2) == w,
        #[cfg(feature = "ampliado")]
        Nodo::Fma(..) => real(w) && (0..3).all(|k| wh(k) == w),
        // Significando de 64 bits y signo con exponente de 16; los operandos que no se usan van como sea.
        #[cfg(feature = "ampliado")]
        Nodo::Real80(..) => true,
        Nodo::Reg(_) | Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Indef(_) => true,
    };
    if bien && (1..=64).contains(&w) { Ok(()) } else { Err(format!("anchos incorrectos en {i:?} {n:?}")) }
}

/// Polinomio módulo 2^w: coeficiente de cada producto de átomos.
type Poli = BTreeMap<Vec<u32>, u64>;
const MAX_TERMINOS: usize = 48;
const MAX_GRADO: usize = 4;
const MAX_BASES: usize = 4;
/// Función de bits como suma de coeficiente·conjunción de bases; la conjunción vacía es 1 en todos los bits.
type Forma = BTreeMap<Vec<Id>, u64>;
/// Unos 160 MB de circuito y simulaciones.
const MAX_PUERTAS: usize = 1 << 20;

/// Valor numérico de un nodo como parte entera (por defecto) de ±base·a/2^n.
#[derive(Clone, Copy, Debug)]
struct Cociente {
    base: Id,
    signo: bool,
    /// El coeficiente es -a (solo con signo).
    neg: bool,
    a: u128,
    n: u32,
}

pub struct Traductor<'g> {
    pub g: &'g Grafo,
    pub algebra: bool,
    pub bits: FxHashMap<Id, Bits>,
    polis: FxHashMap<Id, Rc<Poli>>,
    /// Polinomios de `|` y `^`, que solo se usan si los pide una operación aritmética.
    logicas: FxHashMap<Id, Rc<Poli>>,
    /// Operaciones de bits como combinación de conjunciones de sus bases.
    formas: FxHashMap<Id, Rc<Forma>>,
    /// Primer nodo con unos bits dados, para reconocer bases iguales.
    bases: FxHashMap<Bits, Id>,
    cocs: FxHashMap<Id, Cociente>,
    /// Mayor valor de los temporales que son un cociente sin signo por constante.
    topes: FxHashMap<Id, u128>,
    atomos: Vec<Bits>,
    num_atomo: FxHashMap<Bits, u32>,
    materiales: FxHashMap<(Vec<(Vec<u32>, u64)>, u8), Bits>,
    divisiones: FxHashMap<(Bits, Bits, Bits, bool), (Bits, Bits, Lit)>,
}

/// Lo que comparten las dos traducciones de una misma consulta.
#[derive(Default)]
pub struct Comun {
    pub aig: Aig,
    pub hojas: BTreeMap<Hoja, Vec<Lit>>,
    pub apps: Vec<AppF>,
    pub divs: Divs,
}

fn k(v: u64, w: usize) -> Vec<Lit> {
    (0..w).map(|i| if i < 64 && v >> i & 1 == 1 { V } else { F }).collect()
}
fn valor_k(b: &[Lit]) -> Option<u64> {
    b.iter().enumerate().try_fold(0, |s, (i, l)| l.constante().map(|c| s | (c as u64) << i))
}

impl Aig {
    /// a + b + c; devuelve también el acarreo final.
    pub fn suma(&mut self, a: &[Lit], b: &[Lit], mut c: Lit) -> (Vec<Lit>, Lit) {
        let s = a
            .iter()
            .zip(b)
            .map(|(&x, &y)| {
                let p = self.xor(x, y);
                let s = self.xor(p, c);
                let (g, t) = (self.y(x, y), self.y(p, c));
                c = self.o(g, t);
                s
            })
            .collect();
        (s, c)
    }
    pub fn resta(&mut self, a: &[Lit], b: &[Lit]) -> (Vec<Lit>, Lit) {
        let nb: Vec<_> = b.iter().map(|l| !*l).collect();
        // El acarreo final vale 1 si a >= b.
        self.suma(a, &nb, V)
    }
    pub fn negar(&mut self, a: &[Lit]) -> Vec<Lit> {
        let na: Vec<_> = a.iter().map(|l| !*l).collect();
        self.suma(&na, &vec![F; a.len()], V).0
    }
    pub fn elegir(&mut self, c: Lit, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        a.iter().zip(b).map(|(&x, &y)| self.mux(c, x, y)).collect()
    }
    pub fn alguno(&mut self, a: &[Lit]) -> Lit {
        let mut v = a.to_vec();
        while v.len() > 1 {
            v = v.chunks(2).map(|p| if p.len() == 2 { self.o(p[0], p[1]) } else { p[0] }).collect();
        }
        v.first().copied().unwrap_or(F)
    }
    pub fn menor(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        !self.resta(a, b).1
    }
    pub fn distintos(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        let x: Vec<_> = a.iter().zip(b).map(|(&x, &y)| self.xor(x, y)).collect();
        self.alguno(&x)
    }
    /// Comparación IEEE exacta de dos reales de 32 o 64 bits: iguales, menor, alguno no es número.
    pub fn f_compara(&mut self, a: &[Lit], b: &[Lit]) -> (Lit, Lit, Lit) {
        let w = a.len();
        let mant = if w == 32 { 23 } else { 52 };
        let mut nan = F;
        for x in [a, b] {
            let exp: Vec<Lit> = x[mant..w - 1].iter().map(|l| !*l).collect();
            let (no_max, frac) = (self.alguno(&exp), self.alguno(&x[..mant]));
            let n = self.y(!no_max, frac);
            nan = self.o(nan, n);
        }
        let (sa, sb) = (a[w - 1], b[w - 1]);
        // Los dos ceros son iguales entre sí.
        let (na, nb) = (self.alguno(&a[..w - 1]), self.alguno(&b[..w - 1]));
        let no_ceros = self.o(na, nb);
        let dif = self.distintos(a, b);
        let distinto = self.y(dif, no_ceros);
        // Sin el signo, el patrón de bits crece con el valor absoluto.
        let (ab, ba) = (self.menor(&a[..w - 1], &b[..w - 1]), self.menor(&b[..w - 1], &a[..w - 1]));
        let mismo = self.mux(sa, ba, ab);
        let s = self.xor(sa, sb);
        let l = self.mux(s, sa, mismo);
        let l = self.y(l, no_ceros);
        (self.y(!nan, !distinto), self.y(!nan, l), nan)
    }
    /// Producto truncado a `n` bits.
    pub fn producto(&mut self, a: &[Lit], b: &[Lit], n: usize) -> Vec<Lit> {
        // El operando con más bits constantes decide las filas; si empatan, un orden fijo.
        let ks = |x: &[Lit]| x.iter().filter(|l| l.constante().is_some()).count() + 64 - x.len().min(64);
        let (a, b) = if (ks(a), a) > (ks(b), b) { (b, a) } else { (a, b) };
        let mut r = vec![F; n];
        for (i, &f) in b.iter().enumerate().take(n) {
            if f == F {
                continue;
            }
            let fila: Vec<_> = (0..n - i).map(|j| a.get(j).map_or(F, |x| self.y(*x, f))).collect();
            let s = self.suma(&r[i..], &fila, F).0;
            r[i..].copy_from_slice(&s);
        }
        r
    }
    fn desplazar(&mut self, op: B, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let w = a.len();
        let relleno = if op == B::Sar { a[w - 1] } else { F };
        let mut r = a.to_vec();
        let mut fuera = vec![];
        for (j, &c) in b.iter().enumerate() {
            if j >= 7 || 1 << j >= w {
                fuera.push(c);
                continue;
            }
            let d = 1usize << j;
            r = (0..w)
                .map(|i| {
                    let o = if op == B::Shl { i.checked_sub(d).map_or(F, |x| r[x]) } else { r.get(i + d).copied().unwrap_or(relleno) };
                    self.mux(c, o, r[i])
                })
                .collect();
        }
        let f = self.alguno(&fuera);
        self.elegir(f, &vec![relleno; w], &r)
    }
    /// hi:lo entre d sin signo, por restas sucesivas. Vale solo si hi < d.
    fn dividir_sin_signo(&mut self, hi: &[Lit], lo: &[Lit], d: &[Lit]) -> (Vec<Lit>, Vec<Lit>) {
        let w = d.len();
        let mut resto = hi.to_vec();
        let mut dd = d.to_vec();
        dd.push(F);
        let mut q = vec![F; w];
        for i in (0..w).rev() {
            let mut x = vec![lo[i]];
            x.extend(&resto);
            let (s, c) = self.resta(&x, &dd);
            q[i] = c;
            resto = self.elegir(c, &s[..w], &x[..w]);
        }
        (q, resto)
    }
    /// Cociente, resto y si el procesador completaría la división, como `emular::dividir`.
    pub fn dividir(&mut self, hi: &[Lit], lo: &[Lit], d: &[Lit], signo: bool) -> (Vec<Lit>, Vec<Lit>, Lit) {
        let w = d.len();
        if !signo {
            let vale = self.menor(hi, d);
            let (q, r) = self.dividir_sin_signo(hi, lo, d);
            return (q, r, vale);
        }
        let (sn, sd) = (hi[w - 1], d[w - 1]);
        let n = [lo, hi].concat();
        let nn = self.negar(&n);
        let n = self.elegir(sn, &nn, &n);
        let nd = self.negar(d);
        let d = self.elegir(sd, &nd, d);
        let vale = self.menor(&n[w..], &d);
        let (q, r) = self.dividir_sin_signo(&n[w..], &n[..w], &d);
        let sq = self.xor(sn, sd);
        // |q| <= 2^(w-1) si es negativo; < 2^(w-1) si no.
        let bajos = self.alguno(&q[..w - 1]);
        let t = self.o(!sq, bajos);
        let mal = self.y(q[w - 1], t);
        let (nq, nr) = (self.negar(&q), self.negar(&r));
        (self.elegir(sq, &nq, &q), self.elegir(sn, &nr, &r), self.y(vale, !mal))
    }
}

impl<'g> Traductor<'g> {
    pub fn nuevo(g: &'g Grafo, algebra: bool) -> Self {
        Self {
            g, algebra, bits: FxHashMap::default(), polis: FxHashMap::default(), logicas: FxHashMap::default(), formas: FxHashMap::default(), bases: FxHashMap::default(), cocs: FxHashMap::default(), topes: FxHashMap::default(), atomos: vec![],
            num_atomo: FxHashMap::default(), materiales: FxHashMap::default(), divisiones: FxHashMap::default(),
        }
    }

    fn hoja(&self, c: &mut Comun, h: Hoja, w: u8) -> Vec<Lit> {
        if !c.hojas.contains_key(&h) {
            let v = (0..64).map(|_| c.aig.entrada()).collect();
            c.hojas.insert(h, v);
        }
        c.hojas[&h][..w as usize].to_vec()
    }
    fn division(&mut self, c: &mut Comun, hi: Bits, lo: Bits, d: Bits, signo: bool) -> (Bits, Bits, Lit) {
        let clave = (hi, lo, d, signo);
        if let Some(r) = self.divisiones.get(&clave) {
            return r.clone();
        }
        let (q, r, v) = c.aig.dividir(&clave.0, &clave.1, &clave.2, signo);
        let r: (Bits, Bits, Lit) = (q.into(), r.into(), v);
        self.divisiones.insert(clave, r.clone());
        r
    }
    /// Resultados y validez de una división del programa. Sus operandos ya deben estar traducidos.
    pub fn efecto_dividir(&mut self, c: &mut Comun, t: u32) -> Option<(Bits, Bits, Lit)> {
        let (hi, lo, d, signo, _) = *c.divs.get(&t)?;
        let (h, l, d) = (self.bits.get(&hi)?.clone(), self.bits.get(&lo)?.clone(), self.bits.get(&d)?.clone());
        Some(self.division(c, h, l, d, signo))
    }

    /// Traduce los nodos de `orden` (véase `alcance`). Devuelve `false` si el circuito crece demasiado
    /// o se pasa el plazo.
    pub fn traducir(&mut self, c: &mut Comun, orden: &[Id], plazo: Option<Instant>) -> bool {
        for &i in orden {
            if c.aig.tam() > MAX_PUERTAS || plazo.is_some_and(|p| Instant::now() >= p) {
                return false;
            }
            if self.bits.contains_key(&i) {
                continue;
            }
            let w = self.g.w(i);
            let mut b: Option<Bits> = None;
            if self.algebra {
                if let Some(q) = self.magica(c, i) {
                    b = Some(q);
                } else {
                    self.cociente(i);
                    if let Some(p) = self.polinomio(c, i) {
                        b = Some(self.materializar(c, &p, w));
                        self.polis.insert(i, Rc::new(p));
                    }
                }
            }
            let b = b.unwrap_or_else(|| self.directa(c, i).into());
            debug_assert_eq!(b.len(), w as usize);
            self.bits.insert(i, b);
        }
        true
    }

    fn directa(&mut self, c: &mut Comun, i: Id) -> Vec<Lit> {
        let (n, w) = (self.g.n(i), self.g.w(i));
        let wz = w as usize;
        if let Some(op) = sin_interpretar(n) {
            return self.flotante(c, i, op);
        }
        match n {
            Nodo::Const(v) => k(v, wz),
            Nodo::Reg(r) => self.hoja(c, Hoja::Reg(r), w),
            Nodo::Phi(p) => self.hoja(c, Hoja::Phi(p), w),
            Nodo::Indef(p) => self.hoja(c, Hoja::Indef(p), w),
            Nodo::Tmp(t) => match (self.efecto_dividir(c, t), c.divs.get(&t)) {
                (Some((q, r, _)), Some(d)) => {
                    let mut v = if d.4 { r.to_vec() } else { q.to_vec() };
                    v.resize(wz, F);
                    v
                }
                _ => self.hoja(c, Hoja::Tmp(t), w),
            },
            Nodo::Un(op, a) => {
                let a = self.bits[&a].clone();
                let wa = a.len();
                let g = &mut c.aig;
                let ext = |s: Lit| (0..64).map(|j| a.get(j).copied().unwrap_or(s)).collect::<Vec<_>>();
                let mut r: Vec<Lit> = match op {
                    // `emular` opera con el valor ampliado con ceros a 64 bits.
                    U::Not => ext(F).iter().map(|l| !*l).collect(),
                    U::Neg => g.negar(&ext(F)[..wz.max(wa)]),
                    U::Zext | U::Trunc => ext(F),
                    U::Sext => ext(a[wa - 1]),
                    U::Popcnt => {
                        let mut v: Vec<Vec<Lit>> = a.iter().map(|l| vec![*l]).collect();
                        while v.len() > 1 {
                            v = v
                                .chunks(2)
                                .map(|p| {
                                    if p.len() == 1 {
                                        return p[0].clone();
                                    }
                                    let m = p[0].len().max(p[1].len());
                                    let mut x = p[0].clone();
                                    let mut y = p[1].clone();
                                    x.resize(m, F);
                                    y.resize(m, F);
                                    let (mut s, t) = g.suma(&x, &y, F);
                                    s.push(t);
                                    s
                                })
                                .collect();
                        }
                        v.pop().unwrap()
                    }
                    U::Clz => (0..wa).fold(k(wa as u64, 8), |r, j| g.elegir(a[j], &k((wa - 1 - j) as u64, 8), &r)),
                    U::Ctz => (0..wa).rev().fold(k(wa as u64, 8), |r, j| g.elegir(a[j], &k(j as u64, 8), &r)),
                    U::Bswap => {
                        let mut r = vec![F; 64];
                        for (j, l) in a.iter().enumerate() {
                            let p = 56 - 8 * (j / 8) + j % 8;
                            if p >= 64 - wa {
                                r[p - (64 - wa)] = *l;
                            }
                        }
                        r
                    }
                    U::FSqrt | U::FConv | U::DeInt | U::DeNat | U::AInt | U::AIntRedondeo | U::FPar | U::FSuelo | U::FTecho | U::FTrunca | U::FLejos => {
                        unreachable!("sin interpretar")
                    }
                };
                r.resize(64, F);
                r.truncate(wz);
                r
            }
            Nodo::Bin(op, x, y) => {
                let (a, b) = (self.bits[&x].clone(), self.bits[&y].clone());
                let wa = a.len();
                if self.algebra {
                    let r = match op {
                        B::Eq => self.igualdad(c, x, y).map(|l| vec![l]),
                        B::Ult => self.divisible(c, x, y).map(|l| vec![l]),
                        B::Or if wa == 1 => self.divisible_o_igual(c, x, y).or_else(|| self.divisible_o_igual(c, y, x)).map(|l| vec![l]),
                        B::MulHU | B::MulHS => self.mitad_alta(c, x, y, op == B::MulHS),
                        _ => None,
                    };
                    if let Some(r) = r {
                        return r;
                    }
                }
                let g = &mut c.aig;
                match op {
                    B::Add => g.suma(&a, &b, F).0,
                    B::Sub => g.resta(&a, &b).0,
                    B::Mul => g.producto(&a, &b, wa),
                    B::MulHU => g.producto(&a, &b, 2 * wa)[wa..].to_vec(),
                    B::MulHS => {
                        // Un orden fijo hace que conmutar dé el mismo circuito.
                        let (a, b) = if a > b { (b, a) } else { (a, b) };
                        // Alta con signo = alta sin signo - (a<0 ? b : 0) - (b<0 ? a : 0).
                        let h = g.producto(&a, &b, 2 * wa)[wa..].to_vec();
                        let cero = vec![F; wa];
                        let (p, q) = (g.elegir(a[wa - 1], &b, &cero), g.elegir(b[wa - 1], &a, &cero));
                        let h = g.resta(&h, &p).0;
                        g.resta(&h, &q).0
                    }
                    B::And => a.iter().zip(b.iter()).map(|(&x, &y)| g.y(x, y)).collect(),
                    B::Or => a.iter().zip(b.iter()).map(|(&x, &y)| g.o(x, y)).collect(),
                    B::Xor => a.iter().zip(b.iter()).map(|(&x, &y)| g.xor(x, y)).collect(),
                    B::Shl | B::Shr | B::Sar => g.desplazar(op, &a, &b),
                    B::Eq => vec![!g.distintos(&a, &b)],
                    B::Ult => vec![g.menor(&a, &b)],
                    B::Slt => {
                        let (mut a, mut b) = (a.to_vec(), b.to_vec());
                        a[wa - 1] = !a[wa - 1];
                        b[wa - 1] = !b[wa - 1];
                        vec![g.menor(&a, &b)]
                    }
                    B::FEq => vec![g.f_compara(&a, &b).0],
                    B::FLt => vec![g.f_compara(&a, &b).1],
                    B::FDesord => vec![g.f_compara(&a, &b).2],
                    // El primero solo si es estrictamente menor (mayor); si no, el segundo.
                    B::FMin => {
                        let l = g.f_compara(&a, &b).1;
                        g.elegir(l, &a, &b)
                    }
                    B::FMax => {
                        let l = g.f_compara(&b, &a).1;
                        g.elegir(l, &a, &b)
                    }
                    B::FAdd | B::FSub | B::FMul | B::FDiv => unreachable!("sin interpretar"),
                }
            }
            Nodo::Si(x, a, b) => {
                let s = c.aig.alguno(&self.bits[&x]);
                c.aig.elegir(s, &self.bits[&a], &self.bits[&b])
            }
            #[cfg(feature = "ampliado")]
            Nodo::Fma(..) | Nodo::Real80(..) => unreachable!("sin interpretar"),
        }
    }

    fn flotante(&mut self, c: &mut Comun, i: Id, op: OpF) -> Vec<Lit> {
        let n = self.g.n(i);
        let (h, m) = hijos(n);
        let args: Vec<Bits> = h[..m].iter().map(|x| self.bits[x].clone()).collect();
        let w = self.g.w(i) as usize;
        if let Some(a) = c.apps.iter().find(|a| a.op == op && a.args == args && a.sal.len() == w) {
            return a.sal.to_vec();
        }
        let sal: Bits = (0..w).map(|_| c.aig.entrada()).collect();
        c.apps.push(AppF { op, args, sal: sal.clone(), id: i });
        sal.to_vec()
    }

    // ----- Polinomios -----

    fn atomo(&mut self, b: &[Lit], sal: &mut Poli, coef: u64) {
        // Una constante no es un átomo: se suma al término independiente.
        let clave = match valor_k(b) {
            Some(v) => return sumar(sal, vec![], coef.wrapping_mul(v), b.len() as u8),
            None => Bits::from(b),
        };
        let n = self.atomos.len() as u32;
        let a = *self.num_atomo.entry(clave.clone()).or_insert(n);
        if a == n {
            self.atomos.push(clave);
        }
        sumar(sal, vec![a], coef, b.len() as u8);
    }
    /// Polinomio de un nodo ya traducido, truncado a `w` bits.
    fn poli(&mut self, i: Id, w: u8) -> Poli {
        let mut r = Poli::new();
        let Some(p) = self.polis.get(&i).or_else(|| self.logicas.get(&i)).cloned() else {
            let b = self.bits[&i].clone();
            self.atomo(&b[..w as usize], &mut r, 1);
            return r;
        };
        for (m, k) in p.iter() {
            let mut t = Poli::from([(vec![], *k & masc(w))]);
            for a in m {
                let b = self.atomos[*a as usize].clone();
                let mut u = Poli::new();
                self.atomo(&b[..w as usize], &mut u, 1);
                t = por(&t, &u, w);
            }
            for (m, k) in t {
                sumar(&mut r, m, k, w);
            }
        }
        r
    }
    fn forma(&mut self, i: Id) -> Rc<Forma> {
        if let Some(f) = self.formas.get(&i) {
            return f.clone();
        }
        let v = match self.g.constante(i) {
            Some(0) => Forma::new(),
            Some(k) if k == masc(self.g.w(i)) => Forma::from([(vec![], 1)]),
            _ => {
                let b = *self.bases.entry(self.bits[&i].clone()).or_insert(i);
                Forma::from([(vec![b], 1)])
            }
        };
        Rc::new(v)
    }
    /// En cada bit, a&b es el producto de los valores 0 o 1, a|b = a + b - ab, a^b = a + b - 2ab y ~a = 1 - a.
    /// Desarrollado sobre conjunciones de bases queda una forma única. Devuelve su polinomio de enteros.
    fn de_bits(&mut self, c: &mut Comun, i: Id) -> Option<Poli> {
        let w = self.g.w(i);
        let r = match self.g.n(i) {
            Nodo::Un(U::Not, a) if self.g.w(a) == w => {
                let mut r = Forma::from([(vec![], 1)]);
                self.forma(a).iter().for_each(|(m, k)| sumar(&mut r, m.clone(), k.wrapping_neg(), w));
                r
            }
            // Una máscara es una base más: desarrollarla no aclara nada.
            Nodo::Bin(B::And, _, k) if self.g.constante(k).is_some_and(|k| k != 0 && k != masc(w)) => return None,
            Nodo::Bin(op @ (B::And | B::Or | B::Xor), a, b) => {
                let (a, b) = (self.forma(a), self.forma(b));
                let (sueltos, juntos) = match op {
                    B::And => (0, 1),
                    B::Or => (1, u64::MAX),
                    _ => (1, u64::MAX - 1),
                };
                let mut r = Forma::new();
                a.iter().chain(b.iter()).for_each(|(m, k)| sumar(&mut r, m.clone(), k.wrapping_mul(sueltos), w));
                for (x, j) in a.iter() {
                    for (y, k) in b.iter() {
                        let mut m = [&x[..], &y[..]].concat();
                        m.sort_unstable();
                        m.dedup();
                        sumar(&mut r, m, j.wrapping_mul(*k).wrapping_mul(juntos), w);
                    }
                }
                r
            }
            _ => return None,
        };
        let mut bases: Vec<Id> = r.keys().flatten().copied().collect();
        bases.sort_unstable();
        bases.dedup();
        if bases.len() > MAX_BASES {
            return None;
        }
        let mut p = Poli::new();
        for (m, k) in &r {
            match m[..] {
                [] => sumar(&mut p, vec![], k.wrapping_neg(), w),
                [x] => self.poli(x, w).into_iter().for_each(|(m, j)| sumar(&mut p, m, j.wrapping_mul(*k), w)),
                _ => {
                    let mut y = self.bits[&m[0]].to_vec();
                    for x in &m[1..] {
                        let x = self.bits[x].clone();
                        y.iter_mut().zip(x.iter()).for_each(|(y, x)| *y = c.aig.y(*y, *x));
                    }
                    self.atomo(&y, &mut p, *k);
                }
            }
        }
        self.formas.insert(i, Rc::new(r));
        Some(p)
    }
    fn polinomio(&mut self, c: &mut Comun, i: Id) -> Option<Poli> {
        let (g, w) = (self.g, self.g.w(i));
        let de_bits = self.de_bits(c, i);
        if let (Some(p), Nodo::Bin(..)) = (&de_bits, g.n(i)) {
            if manejable(p) {
                self.logicas.insert(i, Rc::new(p.clone()));
            }
            return None;
        }
        let mas = |mut a: Poli, b: Poli, s: u64| {
            for (m, k) in b {
                sumar(&mut a, m, k.wrapping_mul(s), w);
            }
            a
        };
        let uno = |k: u64| Poli::from([(vec![], k & masc(w))]);
        let p = match g.n(i) {
            Nodo::Bin(B::Add, a, b) => mas(self.poli(a, w), self.poli(b, w), 1),
            Nodo::Bin(B::Sub, a, b) => mas(self.poli(a, w), self.poli(b, w), u64::MAX),
            Nodo::Bin(B::Mul, a, b) => por(&self.poli(a, w), &self.poli(b, w), w),
            Nodo::Bin(B::Shl, a, b) => {
                let k = g.constante(b).filter(|k| *k < w as u64)?;
                mas(Poli::new(), self.poli(a, w), 1 << k)
            }
            Nodo::Un(U::Neg, a) if g.w(a) == w => mas(Poli::new(), self.poli(a, w), u64::MAX),
            Nodo::Un(U::Not, a) if g.w(a) == w => mas(uno(u64::MAX), self.poli(a, w), u64::MAX),
            Nodo::Un(U::Trunc | U::Zext, a) if g.w(a) >= w && self.polis.contains_key(&a) => self.poli(a, w),
            // a|b = a + b - (a&b); a^b = a + b - 2(a&b)
            Nodo::Bin(op @ (B::Or | B::Xor), a, b) => {
                let (x, y) = (self.bits[&a].clone(), self.bits[&b].clone());
                let ambos: Vec<Lit> = x.iter().zip(y.iter()).map(|(&x, &y)| c.aig.y(x, y)).collect();
                let mut p = mas(self.poli(a, w), self.poli(b, w), 1);
                self.atomo(&ambos, &mut p, if op == B::Or { u64::MAX } else { u64::MAX - 1 });
                if manejable(&p) {
                    self.logicas.insert(i, Rc::new(p));
                }
                return None;
            }
            // Resto = dividendo - cociente·divisor, que vale siempre que la división no falle.
            Nodo::Tmp(t) => {
                let (_, lo, d, _, true) = *c.divs.get(&t)? else { return None };
                let q = self.efecto_dividir(c, t)?.0;
                (g.w(lo) == w).then_some(())?;
                self.resto(lo, &q, d)
            }
            _ => return None,
        };
        manejable(&p).then_some(p)
    }
    fn resto(&mut self, lo: Id, q: &Bits, d: Id) -> Poli {
        let w = self.g.w(lo);
        let mut t = Poli::new();
        self.atomo(q, &mut t, u64::MAX);
        let mut p = self.poli(lo, w);
        for (m, k) in por(&t, &self.poli(d, w), w) {
            sumar(&mut p, m, k, w);
        }
        p
    }
    fn materializar(&mut self, c: &mut Comun, p: &Poli, w: u8) -> Bits {
        let clave: (Vec<_>, u8) = (p.iter().map(|(m, k)| (m.clone(), *k)).collect(), w);
        if let Some(b) = self.materiales.get(&clave) {
            return b.clone();
        }
        let wz = w as usize;
        let mut pos = vec![];
        let mut neg = vec![];
        for (m, &q) in p {
            let mut t = match m.split_first() {
                None => k(q, wz),
                Some((a, resto)) => resto.iter().fold(self.atomos[*a as usize].to_vec(), |t, b| c.aig.producto(&t, &self.atomos[*b as usize], wz)),
            };
            let resta = !m.is_empty() && q > masc(w) / 2 + 1;
            if !m.is_empty() {
                let q = if resta { q.wrapping_neg() & masc(w) } else { q };
                t = c.aig.producto(&t, &k(q, wz), wz);
            }
            if resta { neg.push(t) } else { pos.push(t) }
        }
        let r = pos.into_iter().reduce(|a, b| c.aig.suma(&a, &b, F).0).unwrap_or_else(|| vec![F; wz]);
        let r: Bits = neg.into_iter().fold(r, |a, b| c.aig.resta(&a, &b).0).into();
        self.materiales.insert(clave, r.clone());
        r
    }
    /// a == b como «diferencia nula», si alguno de los dos es aritmético.
    pub fn igualdad(&mut self, c: &mut Comun, a: Id, b: Id) -> Option<Lit> {
        if !self.polis.contains_key(&a) && !self.polis.contains_key(&b) {
            return None;
        }
        let w = self.g.w(a);
        let mut d = self.poli(a, w);
        for (m, k) in self.poli(b, w) {
            sumar(&mut d, m, k.wrapping_neg(), w);
        }
        if !manejable(&d) {
            return None;
        }
        Some(self.nulo(c, d, w))
    }
    fn nulo(&mut self, c: &mut Comun, mut d: Poli, w: u8) -> Lit {
        // d y -d se anulan a la vez: se elige una de las dos formas.
        if d.values().next_back().is_some_and(|k| *k > masc(w) / 2 + 1) {
            d.values_mut().for_each(|k| *k = k.wrapping_neg() & masc(w));
        }
        let r = self.materializar(c, &d, w);
        !c.aig.alguno(&r)
    }
    /// Mitad alta de un producto, tomada del producto de doble ancho para que coincida con esa otra forma.
    fn mitad_alta(&mut self, c: &mut Comun, a: Id, b: Id, con_signo: bool) -> Option<Vec<Lit>> {
        let w = self.g.w(a) as usize;
        if w > 32 {
            return None;
        }
        let mut p = Poli::from([(vec![], 1)]);
        for x in [a, b] {
            let mut x = self.bits[&x].to_vec();
            x.resize(2 * w, if con_signo { x[w - 1] } else { F });
            let mut t = Poli::new();
            self.atomo(&x, &mut t, 1);
            p = por(&p, &t, 2 * w as u8);
        }
        Some(self.materializar(c, &p, 2 * w as u8)[w..].to_vec())
    }
    /// rotd(x·m + c, s) < k equivale a que d = o·2^s divida a x, siendo o el inverso del impar m. Multiplicar,
    /// sumar y rotar son biyecciones: los x que dan un valor j < k <= 2^(w-s) son j·d - c·o. Sin signo, eso son
    /// los múltiplos de d si c = 0 y k = máx/d + 1; con signo, si c = A·2^s y k = A + máx_s/d + 1, con A = 2^(w-1)/d.
    fn divisible(&mut self, c: &mut Comun, a: Id, b: Id) -> Option<Lit> {
        match (self.g.constante(a), self.g.constante(b)) {
            (None, Some(k)) => self.multiplo(c, a, k),
            (Some(k), None) => self.multiplo(c, b, k.checked_add(1)?).map(|l| !l),
            _ => None,
        }
    }
    /// p < k || u == v, si u - v es ±(p - k): es p < k + 1, que puede ser una prueba de divisibilidad.
    fn divisible_o_igual(&mut self, c: &mut Comun, a: Id, b: Id) -> Option<Lit> {
        let g = self.g;
        let (Nodo::Bin(B::Ult, p, k), Nodo::Bin(B::Eq, u, v)) = (g.n(a), g.n(b)) else { return None };
        let (kk, w) = (g.constante(k)?, g.w(p));
        if g.w(u) != w || kk == masc(w) {
            return None;
        }
        let resta = |x: Poli, y: Poli| {
            let mut d = x;
            y.into_iter().for_each(|(m, k)| sumar(&mut d, m, k.wrapping_neg(), w));
            d
        };
        let d = resta(self.poli(p, w), self.poli(k, w));
        if d != resta(self.poli(u, w), self.poli(v, w)) && d != resta(self.poli(v, w), self.poli(u, w)) {
            return None;
        }
        self.multiplo(c, p, kk + 1)
    }
    fn multiplo(&mut self, c: &mut Comun, p: Id, k: u64) -> Option<Lit> {
        let (g, w) = (self.g, self.g.w(p));
        let max = masc(w);
        let (p, s) = self.rotada(p).unwrap_or((p, 0));
        let (p, suma) = match g.n(p) {
            Nodo::Bin(B::Add, x, c) if g.constante(c).is_some() => (x, g.constante(c)?),
            _ => (p, 0),
        };
        let Nodo::Bin(B::Mul, x, m) = g.n(p) else { return None };
        let m = g.constante(m).filter(|m| m & 1 == 1)?;
        // Cada paso duplica los bits correctos del inverso.
        let o = (0..6).fold(m, |d, _| d.wrapping_mul(2u64.wrapping_sub(m.wrapping_mul(d)))) & max;
        (o > 1 && o <= max >> s).then_some(())?;
        let d = o << s;
        let negativos = (max / 2 + 1) / d;
        let signo = if suma == 0 && k == max / d + 1 {
            false
        } else if d <= max / 2 && suma == negativos << s && k == negativos + max / 2 / d + 1 {
            true
        } else {
            return None;
        };
        let q = self.entre(c, x, d, signo);
        let mut t = Poli::new();
        self.atomo(&q, &mut t, d.wrapping_neg());
        for (m, k) in self.poli(x, w) {
            sumar(&mut t, m, k, w);
        }
        manejable(&t).then(|| self.nulo(c, t, w))
    }
    /// Valor y cantidad de una rotación a la derecha por constante.
    fn rotada(&self, i: Id) -> Option<(Id, u32)> {
        let g = self.g;
        let Nodo::Bin(B::Or, a, b) = g.n(i) else { return None };
        let (a, b) = if matches!(g.n(a), Nodo::Bin(B::Shr, ..)) { (a, b) } else { (b, a) };
        let (Nodo::Bin(B::Shr, x, s), Nodo::Bin(B::Shl, y, t)) = (g.n(a), g.n(b)) else { return None };
        let (s, t, w) = (g.constante(s)?, g.constante(t)?, g.w(i) as u64);
        (x == y && s > 0 && s < w && t == w - s).then_some((x, s as u32))
    }

    // ----- División por constante -----

    /// Anota el valor del nodo como parte entera de base·a/2^n, si se sabe con exactitud.
    fn cociente(&mut self, i: Id) {
        for signo in [false, true] {
            if let Some(q) = self.lineal(i, signo) {
                // Se guarda solo lo que no es trivial.
                self.cocs.insert(i, q);
                return;
            }
        }
    }
    fn previo(&self, i: Id, signo: bool) -> Cociente {
        match self.cocs.get(&i) {
            Some(q) if q.signo == signo => *q,
            _ => Cociente { base: i, signo, neg: false, a: 1, n: 0 },
        }
    }
    /// Mayor valor absoluto de una base; con signo, 2^(w-1) por el negativo.
    fn cota(&self, base: Id, signo: bool) -> u128 {
        let w = self.g.w(base);
        match self.cocs.get(&base) {
            _ if signo => 1u128 << (w - 1),
            // Una base que ya viene de un desplazamiento es más corta que su tipo.
            Some(p) if !p.signo && p.a == 1 && p.n < 64 => masc(self.g.w(p.base)) as u128 >> p.n,
            // Lo mismo si es el cociente de otra base: no pasa del cociente de la mayor.
            Some(p) if !p.signo => por_entre(p.a, masc(self.g.w(p.base)) as u128, p.n).unwrap_or(u128::MAX).min(masc(w) as u128),
            _ => self.topes.get(&base).copied().unwrap_or(masc(w) as u128),
        }
    }
    /// ¿Cabe el valor de `q` en `w` bits (con el signo que tenga)?
    fn cabe(&self, q: Cociente, w: u8) -> Option<()> {
        let v = por_entre(q.a, self.cota(q.base, q.signo), q.n)?;
        let propio = q.a == 1 && q.n == 0 && !q.neg && self.g.w(q.base) <= w;
        // Con signo se exige margen: así también cabe el redondeo hacia abajo de un negativo.
        (propio || if q.signo { v + 1 < 1u128 << (w - 1) } else { v < 1u128 << w }).then_some(())
    }
    fn lineal(&self, i: Id, con_signo: bool) -> Option<Cociente> {
        let (g, w) = (self.g, self.g.w(i));
        let kte = |x: Id| g.constante(x);
        let q = match self.alta(i).unwrap_or(g.n(i)) {
            Nodo::Un(U::Zext, a) if !con_signo && g.w(a) <= w => self.previo(a, false),
            Nodo::Un(U::Sext, a) if con_signo && g.w(a) <= w => self.previo(a, true),
            Nodo::Un(U::Trunc, a) if self.cocs.contains_key(&a) => self.previo(a, con_signo),
            Nodo::Bin(B::Shr, a, b) if !con_signo => {
                let q = self.previo(a, false);
                Cociente { n: q.n + kte(b).filter(|k| *k < w as u64)? as u32, ..q }
            }
            Nodo::Bin(B::Sar, a, b) if con_signo => {
                let q = self.previo(a, true);
                Cociente { n: q.n + kte(b).filter(|k| *k < w as u64)? as u32, ..q }
            }
            Nodo::Bin(B::Mul, a, b) => {
                let mut q = self.previo(a, con_signo);
                if q.n > 0 {
                    q = Cociente { base: a, signo: con_signo, neg: false, a: 1, n: 0 };
                }
                let k = kte(b).filter(|k| *k > 0)?;
                let neg = con_signo && k > masc(w) / 2;
                let k = if neg { k.wrapping_neg() & masc(w) } else { k };
                Cociente { a: q.a.checked_mul(k as u128)?, neg: q.neg ^ neg, ..q }
            }
            Nodo::Bin(B::MulHU, a, b) if !con_signo => {
                let mut q = self.previo(a, false);
                if q.n > 0 {
                    q = Cociente { base: a, signo: con_signo, neg: false, a: 1, n: 0 };
                }
                Cociente { a: q.a.checked_mul(kte(b).filter(|k| *k > 0)? as u128)?, n: w as u32, ..q }
            }
            Nodo::Bin(B::MulHS, a, b) if con_signo => {
                let mut q = self.previo(a, true);
                if q.n > 0 {
                    q = Cociente { base: a, signo: con_signo, neg: false, a: 1, n: 0 };
                }
                let k = signo(kte(b)? & masc(w), w);
                (k != 0).then_some(())?;
                Cociente { a: q.a.checked_mul(k.unsigned_abs() as u128)?, neg: q.neg ^ (k < 0), n: w as u32, ..q }
            }
            Nodo::Bin(B::Add, a, b) => return self.con_suma(a, b, w, con_signo).or_else(|| self.con_suma(b, a, w, con_signo)),
            // alta(x·M) - x = parte entera de -x·(2^w - M)/2^w
            Nodo::Bin(B::Sub, a, x) if con_signo => {
                let Nodo::Bin(B::MulHS, y, m) = self.alta(a).unwrap_or(g.n(a)) else { return None };
                let m = signo(kte(m)? & masc(w), w);
                (x == y && m > 0).then_some(())?;
                Cociente { base: x, signo: true, neg: true, a: (1u128 << w) - m as u128, n: w as u32 }
            }
            _ => return None,
        };
        self.cabe(q, w)?;
        (q.n < 128).then_some(q)
    }
    /// Trunc_w((Sext(x)·K) >> w) es la mitad alta con signo de x·K; el multiplicador conserva su ancho doble.
    fn alta(&self, i: Id) -> Option<Nodo> {
        let (g, w) = (self.g, self.g.w(i));
        let Nodo::Un(U::Trunc, d) = g.n(i) else { return None };
        let Nodo::Bin(B::Shr | B::Sar, p, s) = g.n(d) else { return None };
        let Nodo::Bin(B::Mul, x, k) = g.n(p) else { return None };
        let Nodo::Un(U::Sext, x) = g.n(x) else { return None };
        let (wp, c) = (g.w(p), g.constante(k)?);
        let cabe = signo(c & masc(w), w) as u64 & masc(wp) == c;
        (g.w(x) == w && wp == 2 * w && g.constante(s) == Some(w as u64) && cabe).then_some(Nodo::Bin(B::MulHS, x, k))
    }
    /// Multiplicadores de w+1 bits: ((x - t) >> 1) + t, y con signo alta(x, M - 2^w) + x.
    fn con_suma(&self, a: Id, t: Id, w: u8, signo: bool) -> Option<Cociente> {
        let g = self.g;
        if signo {
            // t = x; a = MulHS(x, M) con M negativo: parte entera de x·(M + 2^w)/2^w.
            let Nodo::Bin(B::MulHS, x, m) = self.alta(a).unwrap_or(g.n(a)) else { return None };
            let m = g.constante(m)? & masc(w);
            let q = Cociente { base: x, signo, neg: false, a: m as u128, n: w as u32 };
            (x == t && g.w(x) == w && m > masc(w) / 2).then_some(())?;
            self.cabe(q, w)?;
            return Some(q);
        }
        let q = *self.cocs.get(&t)?;
        let Nodo::Bin(B::Shr, d, uno) = g.n(a) else { return None };
        let Nodo::Bin(B::Sub, x, t2) = g.n(d) else { return None };
        (t2 == t && g.constante(uno) == Some(1) && q.base == x && !q.signo && q.n < 120 && q.a <= 1 << q.n).then_some(())?;
        let q = Cociente { a: q.a + (1 << q.n), n: q.n + 1, ..q };
        self.cabe(q, w)?;
        Some(q)
    }
    /// Si el nodo calcula base/d con multiplicaciones, lo traduce con el divisor exacto.
    fn magica(&mut self, c: &mut Comun, i: Id) -> Option<Bits> {
        let (g, w) = (self.g, self.g.w(i));
        if let Nodo::Tmp(t) = g.n(i) {
            if let Some(&(hi, _, d, false, false)) = c.divs.get(&t) {
                if let (Some(0), Some(d)) = (g.constante(hi), g.constante(d).filter(|d| *d > 0)) {
                    self.topes.insert(i, masc(w) as u128 / d as u128);
                }
            }
        }
        // x & -2^j es (x >> j) << j: si x >> j es un cociente conocido, sus bits son los de la división.
        if let Nodo::Bin(B::And, x, m) = g.n(i) {
            let j = g.constante(m)?.trailing_zeros();
            let q = self.previo(x, false);
            if j == 0 || j >= w as u32 || g.constante(m) != Some(masc(w) << j & masc(w)) || q.a == 1 || q.n == 0 {
                return None;
            }
            let q = self.exacto(c, Cociente { n: q.n + j, ..q })?;
            return Some((0..w as usize).map(|k| if k < j as usize { F } else { q.get(k - j as usize).copied().unwrap_or(F) }).collect());
        }
        let sin = match g.n(i) {
            Nodo::Bin(B::Shr | B::MulHU | B::Add, ..) | Nodo::Un(U::Trunc, _) => self.lineal(i, false).filter(|q| !q.signo),
            _ => None,
        };
        if let Some(q) = sin.filter(|q| q.a > 1 && q.n > 0) {
            let mut b = self.exacto(c, q)?.to_vec();
            self.cocs.insert(i, q);
            b.resize(w as usize, F);
            return Some(b.into());
        }
        // Con signo: el cociente por defecto más uno si la base es negativa.
        let (t, s, negada) = match g.n(i) {
            Nodo::Bin(B::Sub, a, b) if self.es_signo(b, a) => (a, b, false),
            Nodo::Bin(B::Sub, a, b) if self.es_signo(a, b) => (b, a, true),
            _ => (Id(0), Id(0), false),
        };
        let (t, negada) = if t != s {
            (t, negada)
        } else if let Nodo::Bin(B::Add, a, b) = g.n(i) {
            if self.es_bit_signo(b, a) {
                (a, false)
            } else if self.es_bit_signo(a, b) {
                (b, false)
            } else {
                return None;
            }
        } else {
            return None;
        };
        let q = self.cocs.get(&t).copied().filter(|q| q.signo && q.a > 1 && q.n > 0)?;
        let wb = g.w(q.base);
        let d = divisor(q, 1u128 << (wb - 1), true)?;
        if d > (masc(wb) / 2) as u128 || wb > w {
            return None;
        }
        let b = self.entre(c, q.base, d as u64, true);
        let b = if negada != q.neg { c.aig.negar(&b) } else { b.to_vec() };
        let s = b[wb as usize - 1];
        // -(x/d) con d > 1 siempre cabe, así que ampliar el signo es exacto.
        Some((0..w as usize).map(|j| b.get(j).copied().unwrap_or(s)).collect())
    }
    /// Bits de un cociente sin signo cuyo multiplicador equivale a dividir por una constante.
    fn exacto(&mut self, c: &mut Comun, q: Cociente) -> Option<Bits> {
        let (g, wb) = (self.g, self.g.w(q.base));
        let d = divisor(q, self.cota(q.base, false), false)?;
        // Dividir antes por una potencia de dos es dividir por el producto.
        let (base, d) = match self.cocs.get(&q.base) {
            Some(p) if !p.signo && p.a == 1 && g.w(p.base) <= wb && d.checked_shl(p.n).is_some_and(|x| x >> p.n == d && x <= masc(g.w(p.base)) as u128) => (p.base, d << p.n),
            _ => (q.base, d),
        };
        (d <= masc(g.w(base)) as u128).then(|| self.entre(c, base, d as u64, false))
    }
    fn entre(&mut self, c: &mut Comun, base: Id, d: u64, signo: bool) -> Bits {
        let lo = self.bits[&base].clone();
        let w = lo.len();
        let hi: Bits = vec![if signo { lo[w - 1] } else { F }; w].into();
        self.division(c, hi, lo, k(d, w).into(), signo).0
    }
    /// ¿Vale `s` -1 si la base de `t` es negativa y 0 si no?
    fn es_signo(&self, s: Id, t: Id) -> bool {
        self.llena_de_signo(s, t, true)
    }
    /// ¿Vale `s` 1 si la base de `t` es negativa y 0 si no?
    fn es_bit_signo(&self, s: Id, t: Id) -> bool {
        self.llena_de_signo(s, t, false)
    }
    fn llena_de_signo(&self, s: Id, t: Id, todo: bool) -> bool {
        let g = self.g;
        let Some(q) = self.cocs.get(&t).filter(|q| q.signo) else { return false };
        let mut s = s;
        // Truncar o ampliar -1, 0 o 1 no cambia su valor.
        while let Nodo::Un(op, a) = g.n(s) {
            let vale = match op {
                U::Trunc => todo || g.w(s) > 1,
                U::Sext => todo,
                U::Zext => !todo,
                _ => false,
            };
            if !vale {
                return false;
            }
            s = a;
        }
        let Nodo::Bin(op, y, k) = g.n(s) else { return false };
        // Debe ser el signo de ±base: de la propia base, de su extensión o del cociente por defecto.
        let x = self.cocs.get(&y).filter(|p| p.signo).map_or((y, false), |p| (p.base, p.neg));
        let signo = match op {
            // Un solo bit que se amplía después: -1 con signo, 1 sin él.
            B::Slt => g.constante(k) == Some(0),
            B::Sar if todo => g.constante(k) == Some(g.w(y) as u64 - 1),
            B::Shr if !todo => g.constante(k) == Some(g.w(y) as u64 - 1),
            _ => false,
        };
        signo && x == (q.base, q.neg)
    }
}

/// Parte entera de a·x/2^n sin desbordar, con x de 64 bits.
fn por_entre(a: u128, x: u128, n: u32) -> Option<u128> {
    let bajo = (a & u64::MAX as u128) * x;
    let alto = (a >> 64).checked_mul(x)?.checked_add(bajo >> 64)?;
    if n >= 64 {
        return Some(alto.checked_shr(n - 64).unwrap_or(0));
    }
    (alto >> (n + 63) == 0).then(|| alto << (64 - n) | (bajo & u64::MAX as u128) >> n)
}
/// d tal que la parte entera de x·a/2^n es x/d para todo |x| <= `max` (con signo, tras el ajuste).
///
/// Sea a·d = 2^n + e. Entonces x·a/2^n = (x + x·e/2^n)/d, y la parte entera es la de x/d si
/// x%d + x·e/2^n < d. El peor x es el mayor con resto d-1; los que le siguen tienen resto <= d-2 y,
/// como no llegan al doble de ese, su error es menor que 2. Donde se redondea hacia arriba basta <=.
fn divisor(q: Cociente, max: u128, signo: bool) -> Option<u128> {
    let p = 1u128.checked_shl(q.n)?;
    let vale = |e: u128, d: u128, max: u128, arriba: bool| {
        d <= max && e.checked_mul((max + 1) / d * d - 1).is_some_and(|m| m < p || arriba && m == p)
    };
    [p / q.a, p / q.a + 1].into_iter().find(|&d| {
        let Some(e) = q.a.checked_mul(d).and_then(|m| m.checked_sub(p)) else { return false };
        // Con signo, `max` es el valor absoluto del mínimo; los positivos llegan a uno menos.
        // Se redondea hacia arriba (en valor absoluto) cuando ±base es negativo.
        d > 1 && if signo { e > 0 && vale(e, d, max, !q.neg) && vale(e, d, max - 1, q.neg) } else { vale(e, d, max, false) }
    })
}

fn manejable(p: &Poli) -> bool {
    p.len() <= MAX_TERMINOS && p.keys().all(|m| m.len() <= MAX_GRADO)
}
fn sumar<M: Ord>(p: &mut BTreeMap<Vec<M>, u64>, m: Vec<M>, k: u64, w: u8) {
    let v = p.entry(m).or_insert(0);
    *v = v.wrapping_add(k) & masc(w);
    if *v == 0 {
        p.retain(|_, k| *k != 0);
    }
}
fn por(a: &Poli, b: &Poli, w: u8) -> Poli {
    let mut r = Poli::new();
    for (m, k) in a {
        for (n, q) in b {
            let mut t = [&m[..], n].concat();
            t.sort_unstable();
            sumar(&mut r, t, k.wrapping_mul(*q), w);
        }
    }
    r
}
