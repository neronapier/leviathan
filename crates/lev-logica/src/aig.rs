//! Grafo de puertas AND con negación en las aristas, sin duplicados y simplificado al construirse.
use rustc_hash::FxHashMap;

/// Literal: variable * 2 + negado. La variable 0 es la constante falsa.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Lit(pub u32);
pub const F: Lit = Lit(0);
pub const V: Lit = Lit(1);
impl Lit {
    pub fn var(self) -> usize {
        (self.0 >> 1) as usize
    }
    pub fn neg(self) -> bool {
        self.0 & 1 == 1
    }
    pub fn si(self, negar: bool) -> Lit {
        Lit(self.0 ^ negar as u32)
    }
    pub fn constante(self) -> Option<bool> {
        (self.0 < 2).then_some(self.0 == 1)
    }
}
impl std::ops::Not for Lit {
    type Output = Lit;
    fn not(self) -> Lit {
        Lit(self.0 ^ 1)
    }
}

const ENTRADA: Lit = Lit(u32::MAX);

pub struct Aig {
    /// Hijos de cada puerta; las entradas llevan `ENTRADA`.
    nodos: Vec<(Lit, Lit)>,
    indice: FxHashMap<(Lit, Lit), Lit>,
}
impl Default for Aig {
    fn default() -> Self {
        Self { nodos: vec![(ENTRADA, ENTRADA)], indice: FxHashMap::default() }
    }
}
impl Aig {
    pub fn tam(&self) -> usize {
        self.nodos.len()
    }
    pub fn entrada(&mut self) -> Lit {
        self.nodos.push((ENTRADA, ENTRADA));
        Lit((self.nodos.len() as u32 - 1) * 2)
    }
    /// Hijos de una puerta AND, o `None` si es una entrada o la constante.
    pub fn puerta(&self, v: usize) -> Option<(Lit, Lit)> {
        let n = self.nodos[v];
        (n.0 != ENTRADA).then_some(n)
    }
    pub fn y(&mut self, mut a: Lit, mut b: Lit) -> Lit {
        // Cada vuelta sustituye un operando por uno de sus hijos, así que termina.
        loop {
            if a > b {
                (a, b) = (b, a);
            }
            if a == F || a == !b {
                return F;
            }
            if a == V || a == b {
                return b;
            }
            let (pa, pb) = (self.puerta(a.var()), self.puerta(b.var()));
            let mut cambio = None;
            for (l, p, o) in [(a, pa, b), (b, pb, a)] {
                let Some((x, y)) = p else { continue };
                if !l.neg() {
                    if o == x || o == y {
                        return l;
                    }
                    if o == !x || o == !y {
                        return F;
                    }
                } else {
                    if o == !x || o == !y {
                        return o;
                    }
                    if o == x {
                        cambio = Some((x, !y));
                    } else if o == y {
                        cambio = Some((y, !x));
                    }
                }
            }
            if let Some(c) = cambio {
                (a, b) = c;
                continue;
            }
            if let (Some((x, y)), Some((z, t))) = (pa, pb) {
                match (a.neg(), b.neg()) {
                    (false, false) if x == !z || x == !t || y == !z || y == !t => return F,
                    // no(p y q) y no(p y no q) = no p
                    (true, true) if (x == z && y == !t) || (x == t && y == !z) => return !x,
                    (true, true) if (y == z && x == !t) || (y == t && x == !z) => return !y,
                    _ => {}
                }
            }
            break;
        }
        if let Some(l) = self.indice.get(&(a, b)) {
            return *l;
        }
        self.nodos.push((a, b));
        let l = Lit((self.nodos.len() as u32 - 1) * 2);
        self.indice.insert((a, b), l);
        l
    }
    pub fn o(&mut self, a: Lit, b: Lit) -> Lit {
        !self.y(!a, !b)
    }
    pub fn xor(&mut self, a: Lit, b: Lit) -> Lit {
        let s = a.neg() ^ b.neg();
        let (a, b) = (a.si(a.neg()), b.si(b.neg()));
        let (p, q) = (self.y(a, b), self.y(!a, !b));
        self.y(!p, !q).si(s)
    }
    pub fn mux(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        if a == b {
            return a;
        }
        if a == !b {
            return self.xor(c, b);
        }
        let (c, a, b) = if c.neg() { (!c, b, a) } else { (c, a, b) };
        let s = a.neg();
        let (a, b) = (a.si(s), b.si(s));
        let (p, q) = (self.y(c, a), self.y(!c, b));
        self.o(p, q).si(s)
    }
    /// Variables de las que dependen `raices`, en orden topológico (el de creación).
    pub fn cono(&self, raices: &[Lit]) -> Vec<usize> {
        let mut visto = vec![false; self.nodos.len()];
        let mut pila: Vec<usize> = raices.iter().map(|l| l.var()).collect();
        let mut v = vec![];
        while let Some(n) = pila.pop() {
            if n == 0 || std::mem::replace(&mut visto[n], true) {
                continue;
            }
            v.push(n);
            if let Some((a, b)) = self.puerta(n) {
                pila.extend([a.var(), b.var()]);
            }
        }
        v.sort_unstable();
        v
    }
    /// Completa 64 simulaciones a la vez: `val` trae las entradas y recibe las puertas desde `desde`.
    pub fn simular(&self, val: &mut Vec<u64>, desde: usize) {
        val.resize(self.nodos.len(), 0);
        for i in desde.max(1)..self.nodos.len() {
            if let Some((a, b)) = self.puerta(i) {
                val[i] = leer(val, a) & leer(val, b);
            }
        }
    }
}
pub fn leer(val: &[u64], l: Lit) -> u64 {
    val[l.var()] ^ if l.neg() { u64::MAX } else { 0 }
}
