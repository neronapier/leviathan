//! Aritmética mixta booleana lineal: sumas de múltiplos de expresiones de bits. Su valor queda determinado
//! por lo que vale cuando cada variable es todo ceros o todo unos, así que de esa tabla se reconstruyen
//! formas cortas. Son candidatas: quien llama las demuestra antes de usarlas.
use crate::lengua::*;
use egg::{Id, Language, RecExpr};
use lev_nucleo::ir::{B, U, masc};
use rustc_hash::FxHashMap;
use std::sync::OnceLock;

const MAX_VARIABLES: usize = 3;

#[derive(Clone, Copy, PartialEq)]
enum Clase {
    Bits,
    Lineal,
    Atomo,
}
/// Clasifica cada nodo de `x` según sirva para una combinación lineal de expresiones de bits.
fn clases(x: &[E]) -> Vec<Clase> {
    let mut c: Vec<Clase> = vec![];
    for e in x {
        let h: Vec<usize> = e.children().iter().map(|i| usize::from(*i)).collect();
        let k = |i: usize| if let Op::K(k) = x[h[i]].op { Some(k) } else { None };
        // Un átomo se comporta como una variable de bits.
        let de = |i: usize| if c[h[i]] == Clase::Atomo { Clase::Bits } else { c[h[i]] };
        c.push(match e.op {
            _ if e.w < 8 => Clase::Atomo,
            Op::K(k) => if k == 0 || k == masc(e.w) { Clase::Bits } else { Clase::Lineal },
            Op::Un(U::Not) if e.wa == e.w => de(0),
            Op::Un(U::Neg) if e.wa == e.w => Clase::Lineal,
            Op::Bin(B::And | B::Or | B::Xor) if de(0) == Clase::Bits && de(1) == Clase::Bits => Clase::Bits,
            Op::Bin(B::Add | B::Sub) => Clase::Lineal,
            Op::Bin(B::Mul) if k(0).is_some() || k(1).is_some() => Clase::Lineal,
            Op::Bin(B::Shl) if k(1).is_some() => Clase::Lineal,
            _ => Clase::Atomo,
        });
    }
    c
}

/// Expresión de bits más corta para cada tabla de verdad de hasta tres variables.
#[derive(Clone, Copy)]
enum Bool {
    Var(u8),
    No(u8),
    Op(B, u8, u8),
}
fn tablas(n: usize) -> &'static Vec<Option<(Bool, u32)>> {
    static T: OnceLock<Vec<Vec<Option<(Bool, u32)>>>> = OnceLock::new();
    &T.get_or_init(|| {
        (0..=MAX_VARIABLES)
            .map(|n| {
                let filas = 1usize << n;
                let lleno = ((1u32 << filas) - 1) as u8;
                let mut t: Vec<Option<(Bool, u32)>> = vec![None; 256];
                for v in 0..n {
                    let m = (0..filas).fold(0u8, |m, j| m | ((j >> v & 1) as u8) << j);
                    t[m as usize] = Some((Bool::Var(v as u8), 1));
                }
                // Hasta que nada mejore; las tablas son pocas.
                loop {
                    let mut cambia = false;
                    let hay: Vec<(u8, u32)> = (0..256).filter_map(|i| t[i].map(|x| (i as u8, x.1))).collect();
                    let mut prueba = |i: u8, b: Bool, c: u32| {
                        if t[i as usize].is_none_or(|x| c < x.1) {
                            t[i as usize] = Some((b, c));
                            cambia = true;
                        }
                    };
                    for &(a, ca) in &hay {
                        prueba(!a & lleno, Bool::No(a), ca + 1);
                        for &(b, cb) in hay.iter().filter(|x| x.0 > a) {
                            for (op, r) in [(B::And, a & b), (B::Or, a | b), (B::Xor, a ^ b)] {
                                prueba(r, Bool::Op(op, a, b), ca + cb + 1);
                            }
                        }
                    }
                    if !cambia {
                        return t;
                    }
                }
            })
            .collect()
    })[n]
}

struct Obra<'a> {
    x: RecExpr<E>,
    w: u8,
    atomos: &'a [E],
}
impl Obra<'_> {
    fn bin(&mut self, op: B, a: Id, b: Id) -> Id {
        self.x.add(E::nuevo(Op::Bin(op), self.w, self.w, &[a, b]))
    }
    fn bits(&mut self, tabla: u8) -> Option<Id> {
        Some(match tablas(self.atomos.len())[tabla as usize]?.0 {
            Bool::Var(v) => self.x.add(self.atomos[v as usize]),
            Bool::No(a) => {
                let a = self.bits(a)?;
                self.x.add(E::nuevo(Op::Un(U::Not), self.w, self.w, &[a]))
            }
            Bool::Op(op, a, b) => {
                let (a, b) = (self.bits(a)?, self.bits(b)?);
                self.bin(op, a, b)
            }
        })
    }
    /// Suma de coeficiente·tabla más una constante.
    fn suma(mut self, t: &[(u64, u8)], k: u64) -> Option<RecExpr<E>> {
        let m = masc(self.w);
        let mut r: Option<Id> = None;
        let mut t: Vec<(u64, u8)> = t.iter().map(|x| (x.0 & m, x.1)).filter(|x| x.0 != 0).collect();
        // Primero lo que se suma, para poder restar lo demás.
        t.sort_by_key(|x| x.0 > m / 2);
        for (c, b) in t {
            let resta = c > m / 2 && r.is_some();
            let c = if resta { c.wrapping_neg() & m } else { c };
            let mut v = self.bits(b)?;
            if c == m {
                v = self.x.add(E::nuevo(Op::Un(U::Neg), self.w, self.w, &[v]));
            } else if c != 1 {
                let c = self.x.add(E::k(c, self.w));
                v = self.bin(B::Mul, v, c);
            }
            r = Some(match r {
                None => v,
                Some(a) => self.bin(if resta { B::Sub } else { B::Add }, a, v),
            });
        }
        if k & m != 0 || r.is_none() {
            let k = self.x.add(E::k(k, self.w));
            r = Some(match r { None => k, Some(a) => self.bin(B::Add, a, k) });
        }
        // La raíz debe quedar la última.
        let r = r?;
        Some(self.x[r].build_recexpr(|i| self.x[i]))
    }
}

/// Un nodo que es MBA lineal. Los átomos son hojas numeradas según la expresión: `Hoja(i)` es su nodo i-ésimo.
pub struct Lineal {
    pub nodo: usize,
    pub original: RecExpr<E>,
    pub formas: Vec<RecExpr<E>>,
}
pub fn candidatas(x: &[E]) -> Vec<Lineal> {
    let c = clases(x);
    let mut sal = vec![];
    for i in 0..x.len() {
        if c[i] != Clase::Lineal && c[i] != Clase::Bits || matches!(x[i].op, Op::K(_)) {
            continue;
        }
        // Átomos y operaciones de los que depende.
        let (mut atomos, mut ops, mut pila) = (vec![], vec![], vec![i]);
        while let Some(j) = pila.pop() {
            if ops.contains(&j) || atomos.contains(&j) {
                continue;
            }
            if c[j] == Clase::Atomo {
                atomos.push(j);
                continue;
            }
            ops.push(j);
            pila.extend(x[j].children().iter().map(|h| usize::from(*h)));
        }
        let mezcla = ops.iter().filter(|j| !matches!(x[**j].op, Op::K(_))).count();
        if atomos.len() > MAX_VARIABLES || mezcla < 2 || ops.len() > 200 {
            continue;
        }
        atomos.sort_unstable();
        ops.sort_unstable();
        let (w, m) = (x[i].w, masc(x[i].w));
        let n = atomos.len();
        let hojas: Vec<E> = atomos.iter().map(|j| E::hoja(*j as u32, w)).collect();
        // s[j]: suma de los coeficientes de las expresiones de bits que valen 1 en la fila j.
        let s: Option<Vec<u64>> = (0..1usize << n)
            .map(|fila| {
                let mut v: FxHashMap<usize, u64> = atomos.iter().enumerate().map(|(k, j)| (*j, if fila >> k & 1 == 1 { m } else { 0 })).collect();
                for j in &ops {
                    let h: Vec<u64> = x[*j].children().iter().map(|h| v[&usize::from(*h)]).collect();
                    v.insert(*j, evaluar(&x[*j], &h)?);
                }
                Some(v[&i].wrapping_neg() & m)
            })
            .collect();
        let Some(s) = s else { continue };
        let obra = || Obra { x: RecExpr::default(), w, atomos: &hojas };
        let mut r = vec![];
        // El valor más repetido pasa a ser la constante; cada uno de los demás, una expresión de bits.
        let mut valores = s.clone();
        valores.sort_unstable();
        valores.dedup();
        if valores.len() <= 4 {
            for &u in &valores {
                let t: Vec<(u64, u8)> = valores
                    .iter()
                    .filter(|v| **v != u)
                    .map(|v| (v.wrapping_sub(u), s.iter().enumerate().fold(0, |b, (j, y)| b | ((y == v) as u8) << j)))
                    .collect();
                r.extend(obra().suma(&t, u.wrapping_neg()));
            }
        }
        // Base de conjunciones, y con dos variables también las otras tres operaciones.
        let mut coef = s.clone();
        for v in 0..n {
            for j in 0..1usize << n {
                if j >> v & 1 == 1 {
                    coef[j] = coef[j].wrapping_sub(coef[j ^ 1 << v]);
                }
            }
        }
        let conj = |j: usize| (0..1usize << n).fold(0u8, |b, f| b | ((f & j == j) as u8) << f);
        let k = coef[0].wrapping_neg();
        let t: Vec<(u64, u8)> = (1..1usize << n).map(|j| (coef[j], conj(j))).collect();
        r.extend(obra().suma(&t, k));
        if n == 2 {
            let (a, b, d) = (coef[1], coef[2], coef[3] & m);
            // x|y = x + y - x&y
            r.extend(obra().suma(&[(a.wrapping_add(d), 0b1010), (b.wrapping_add(d), 0b1100), (d.wrapping_neg(), 0b1110)], k));
            if d & 1 == 0 {
                // x^y = x + y - 2(x&y)
                let e = (lev_nucleo::ir::signo(d, w) / 2) as u64;
                r.extend(obra().suma(&[(a.wrapping_add(e), 0b1010), (b.wrapping_add(e), 0b1100), (e.wrapping_neg(), 0b0110)], k));
            }
        }
        let mut o = RecExpr::default();
        let mut en: FxHashMap<usize, Id> = FxHashMap::default();
        for j in atomos.iter().copied() {
            en.insert(j, o.add(E::hoja(j as u32, w)));
        }
        for j in &ops {
            en.insert(*j, o.add(x[*j].map_children(|h| en[&usize::from(h)])));
        }
        sal.push(Lineal { nodo: i, original: o, formas: r });
    }
    sal
}
