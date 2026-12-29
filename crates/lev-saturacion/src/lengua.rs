//! Lenguaje de expresiones para `egg`. Cada operación lleva su ancho y el de sus operandos, de modo que un
//! patrón solo casa con los anchos para los que se demostró su regla.
use rustc_hash::FxHashSet;
use egg::{Analysis, DidMerge, EGraph, ENodeOrVar, Id, Language, RecExpr, Var};
use lev_nucleo::emular;
use lev_nucleo::ir::{self, B, Efecto, Grafo, Nodo, U, masc};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Op {
    K(u64),
    /// Valor opaco: el nodo del grafo de partida con ese número.
    Hoja(u32),
    Un(U),
    Bin(B),
    Si,
    /// Cociente y resto; el segundo operando es siempre una constante distinta de 0 y de -1.
    Div { signo: bool },
    Resto { signo: bool },
    /// Rotación a la izquierda; la cantidad se toma módulo el ancho. En el grafo se escribe con dos desplazamientos.
    Rota,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct E {
    pub op: Op,
    pub w: u8,
    /// Ancho de los operandos (en `Si`, de la condición).
    pub wa: u8,
    n: u8,
    h: [Id; 3],
}
impl E {
    pub fn nuevo(op: Op, w: u8, wa: u8, hijos: &[Id]) -> E {
        let mut h = [Id::from(0); 3];
        h[..hijos.len()].copy_from_slice(hijos);
        E { op, w, wa, n: hijos.len() as u8, h }
    }
    pub fn k(v: u64, w: u8) -> E {
        E::nuevo(Op::K(v & masc(w)), w, 0, &[])
    }
    pub fn hoja(i: u32, w: u8) -> E {
        E::nuevo(Op::Hoja(i), w, 0, &[])
    }
}
impl Language for E {
    type Discriminant = (Op, u8, u8);
    fn discriminant(&self) -> Self::Discriminant {
        (self.op, self.w, self.wa)
    }
    fn matches(&self, o: &Self) -> bool {
        self.discriminant() == o.discriminant()
    }
    fn children(&self) -> &[Id] {
        &self.h[..self.n as usize]
    }
    fn children_mut(&mut self) -> &mut [Id] {
        &mut self.h[..self.n as usize]
    }
}

/// Valor de una operación con operandos conocidos, según `emular`.
pub fn evaluar(e: &E, v: &[u64]) -> Option<u64> {
    let dividir = |signo: bool| {
        let hi = if signo { emular::bin(B::Sar, v[0], 63, e.w) } else { 0 };
        emular::dividir(hi, v[0], v[1], e.w, signo)
    };
    Some(match e.op {
        Op::K(k) => k,
        Op::Hoja(_) => return None,
        // La coma flotante no se pliega: basta con dejarla como está.
        Op::Un(U::Not | U::Neg | U::Zext | U::Sext | U::Trunc | U::Popcnt | U::Clz | U::Ctz | U::Bswap) => {
            let Op::Un(op) = e.op else { return None };
            emular::un(op, v[0], e.wa, e.w)
        }
        Op::Un(_) => return None,
        Op::Bin(B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FEq | B::FLt | B::FDesord) => return None,
        Op::Bin(op) => emular::bin(op, v[0], v[1], e.wa),
        Op::Si => if v[0] != 0 { v[1] } else { v[2] },
        Op::Div { signo } => dividir(signo)?.0,
        Op::Resto { signo } => dividir(signo)?.1,
        Op::Rota => {
            let k = v[1] % e.w as u64;
            emular::bin(B::Shl, v[0], k, e.w) | emular::bin(B::Shr, v[0], e.w as u64 - k, e.w)
        }
    })
}

/// Análisis de `egg`: valor constante de cada clase.
#[derive(Clone, Debug)]
pub struct Constantes {
    /// Dos constantes distintas en la misma clase: alguna regla sería falsa y nada de esto vale.
    pub contradiccion: bool,
    /// Trabajo que queda para demostrar divisiones; véase `Opciones::trabajo`.
    pub queda: u64,
    /// Demostraciones de este trabajo ya cobradas: (regla, constantes).
    pub cobradas: FxHashSet<ClaveMagica>,
}
pub type ClaveMagica = (String, Vec<(egg::Var, u64)>);
impl Default for Constantes {
    fn default() -> Self {
        Self { contradiccion: false, queda: u64::MAX, cobradas: FxHashSet::default() }
    }
}
impl Analysis<E> for Constantes {
    type Data = Option<u64>;
    fn make(g: &mut EGraph<E, Self>, e: &E, _: Id) -> Option<u64> {
        let mut v = [0; 3];
        for (k, h) in e.children().iter().enumerate() {
            v[k] = g[*h].data?;
        }
        evaluar(e, &v[..e.children().len()])
    }
    fn merge(&mut self, a: &mut Option<u64>, b: Option<u64>) -> DidMerge {
        match (*a, b) {
            (Some(x), Some(y)) => {
                self.contradiccion |= x != y;
                DidMerge(false, false)
            }
            (None, Some(_)) => {
                *a = b;
                DidMerge(true, false)
            }
            (Some(_), None) => DidMerge(false, true),
            (None, None) => DidMerge(false, false),
        }
    }
    fn modify(g: &mut EGraph<E, Self>, id: Id) {
        if let Some(k) = g[id].data {
            let Some(w) = g[id].nodes.first().map(|n| n.w) else { return };
            let c = g.add(E::k(k, w));
            g.union(id, c);
        }
    }
}
pub type GrafoE = EGraph<E, Constantes>;
pub type Patron = RecExpr<ENodeOrVar<E>>;

/// Escribe una expresión (o un patrón) en un `Grafo`. Las divisiones pasan a ser temporales definidos por un
/// efecto, que es como las representa el núcleo.
pub struct Salida<'a> {
    pub g: &'a mut Grafo,
    pub ef: &'a mut Vec<Efecto>,
}
impl Salida<'_> {
    pub fn nodo(&mut self, e: &E, h: &[ir::Id], hojas: &FxHashMap<u32, ir::Id>) -> ir::Id {
        match e.op {
            Op::K(k) => self.g.k(k, e.w),
            Op::Hoja(i) => hojas[&i],
            Op::Un(op) => self.g.crudo(Nodo::Un(op, h[0]), e.w),
            Op::Bin(op) => {
                // El orden de los conmutativos es el que usa `Grafo::bin`.
                let (mut a, mut b) = (h[0], h[1]);
                let conmuta = matches!(op, B::Add | B::Mul | B::MulHU | B::MulHS | B::And | B::Or | B::Xor | B::Eq);
                if conmuta && (self.g.constante(a).is_some() || (self.g.constante(b).is_none() && b < a)) {
                    (a, b) = (b, a);
                }
                self.g.crudo(Nodo::Bin(op, a, b), e.w)
            }
            Op::Si => self.g.crudo(Nodo::Si(h[0], h[1], h[2]), e.w),
            Op::Rota => {
                let (x, n, w) = (h[0], h[1], e.w);
                let (i, d) = match self.g.constante(n).map(|k| k % w as u64) {
                    Some(k) => (self.g.k(k, w), self.g.k(w as u64 - k, w)),
                    None => {
                        let m = self.g.k(w as u64 - 1, w);
                        let i = self.g.crudo(Nodo::Bin(B::And, n, m), w);
                        let d = self.g.crudo(Nodo::Un(U::Neg, n), w);
                        (i, self.g.crudo(Nodo::Bin(B::And, d, m), w))
                    }
                };
                let (i, d) = (self.g.crudo(Nodo::Bin(B::Shl, x, i), w), self.g.crudo(Nodo::Bin(B::Shr, x, d), w));
                let (i, d) = (i.min(d), i.max(d));
                self.g.crudo(Nodo::Bin(B::Or, i, d), w)
            }
            Op::Div { signo } | Op::Resto { signo } => {
                let (lo, d, w) = (h[0], h[1], e.w);
                let hi = if signo {
                    let k = self.g.k(w as u64 - 1, w);
                    self.g.crudo(Nodo::Bin(B::Sar, lo, k), w)
                } else {
                    self.g.k(0, w)
                };
                let previo = self.ef.iter().find_map(|x| match *x {
                    Efecto::Dividir { q, r, w: w2, signo: s, hi: h2, lo: l2, d: d2 } if (w, signo, hi, lo, d) == (w2, s, h2, l2, d2) => Some((q, r)),
                    _ => None,
                });
                let (q, r) = previo.unwrap_or_else(|| {
                    let (q, r) = (self.g.tmp(w).0, self.g.tmp(w).0);
                    self.ef.push(Efecto::Dividir { q, r, w, signo, hi, lo, d });
                    (q, r)
                });
                self.g.crudo(Nodo::Tmp(if matches!(e.op, Op::Div { .. }) { q } else { r }), w)
            }
        }
    }
    pub fn expresion(&mut self, x: &RecExpr<E>, hojas: &FxHashMap<u32, ir::Id>) -> ir::Id {
        let mut v: Vec<ir::Id> = vec![];
        for e in x.as_ref() {
            let h: Vec<ir::Id> = e.children().iter().map(|i| v[usize::from(*i)]).collect();
            v.push(self.nodo(e, &h, hojas));
        }
        v[v.len() - 1]
    }
    pub fn patron(&mut self, x: &Patron, vars: &FxHashMap<Var, ir::Id>) -> ir::Id {
        let mut v: Vec<ir::Id> = vec![];
        let nada = FxHashMap::default();
        for e in x.as_ref() {
            v.push(match e {
                ENodeOrVar::Var(n) => vars[n],
                ENodeOrVar::ENode(e) => {
                    let h: Vec<ir::Id> = e.children().iter().map(|i| v[usize::from(*i)]).collect();
                    self.nodo(e, &h, &nada)
                }
            });
        }
        v[v.len() - 1]
    }
}
