//! Texto al estilo de C, solo para medir y depurar: no sustituye al generador del núcleo.
use lev_nucleo::ir::*;
use rustc_hash::FxHashMap;

pub struct Texto<'a> {
    pub g: &'a Grafo,
    div: FxHashMap<u32, (Id, Id, bool, bool)>,
    /// Zona de direcciones del programa: sus constantes no son mágicas, son datos con nombre.
    pub direcciones: std::ops::Range<u64>,
}
/// Medidas independientes de la función de coste.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Medida {
    /// Operandos, operadores y conversiones del texto, repitiendo lo que se repita.
    pub simbolos: u64,
    /// Lo que no tiene forma directa en C, o la tiene críptica: mitades altas y constantes mágicas.
    pub opacos: u64,
}
impl<'a> Texto<'a> {
    pub fn nuevo(g: &'a Grafo, ef: &[Efecto]) -> Self {
        let mut div = FxHashMap::default();
        for e in ef {
            if let Efecto::Dividir { q, r, signo, lo, d, .. } = *e {
                div.insert(q, (lo, d, signo, false));
                div.insert(r, (lo, d, signo, true));
            }
        }
        Self { g, div, direcciones: 0..0 }
    }
    fn hijos(&self, i: Id) -> Vec<Id> {
        match self.g.n(i) {
            Nodo::Un(_, a) => vec![a],
            Nodo::Bin(_, a, b) => vec![a, b],
            Nodo::Si(c, a, b) => vec![c, a, b],
            Nodo::Tmp(t) => self.div.get(&t).map_or(vec![], |d| vec![d.0, d.1]),
            _ => vec![],
        }
    }
    /// Mide sin construir el texto, que podría ser exponencial.
    pub fn medir(&self, raiz: Id) -> Medida {
        let mut m: FxHashMap<Id, Medida> = FxHashMap::default();
        let mut pila = vec![raiz];
        while let Some(&i) = pila.last() {
            let h = self.hijos(i);
            let n = pila.len();
            pila.extend(h.iter().copied().filter(|x| !m.contains_key(x)));
            if pila.len() > n {
                continue;
            }
            pila.pop();
            let mut s = Medida { simbolos: 1, opacos: 0 };
            match self.g.n(i) {
                Nodo::Const(k) => s.opacos += (crate::coste::rara(k, self.g.w(i)) && !self.direcciones.contains(&k)) as u64,
                Nodo::Bin(B::MulHU | B::MulHS, ..) => s = Medida { simbolos: 4, opacos: 1 },
                // Las comparaciones con signo y los desplazamientos aritméticos llevan conversión.
                Nodo::Bin(B::Slt | B::Sar, ..) => s.simbolos = 2,
                // Quedarse con un bit se escribe `x & 1`.
                Nodo::Un(U::Trunc, _) if self.g.w(i) == 1 => s.simbolos = 2,
                Nodo::Un(U::Not, a) if matches!(self.g.n(a), Nodo::Bin(B::Eq | B::Ult | B::Slt, ..)) => s.simbolos = 0,
                _ => {}
            }
            for x in h {
                s.simbolos = s.simbolos.saturating_add(m[&x].simbolos);
                s.opacos = s.opacos.saturating_add(m[&x].opacos);
            }
            m.insert(i, s);
        }
        m[&raiz]
    }
    pub fn texto(&self, i: Id, hondo: u32) -> String {
        if hondo == 0 {
            return "…".into();
        }
        let t = |x: Id| self.texto(x, hondo - 1);
        let w = self.g.w(i);
        match self.g.n(i) {
            Nodo::Const(k) => {
                let s = signo(k, w);
                if w > 1 && s < 0 && s > -4096 { format!("{s}") } else if k < 4096 { format!("{k}") } else { format!("{k:#x}") }
            }
            Nodo::Reg(r) => format!("r{}", r.0),
            Nodo::Tmp(n) => match self.div.get(&n) {
                Some((a, d, s, r)) => format!("({}{} {} {})", if *s { "(int)" } else { "" }, t(*a), if *r { "%" } else { "/" }, t(*d)),
                None => format!("t{n}"),
            },
            Nodo::Phi(n) => format!("v{n}"),
            Nodo::Indef(n) => format!("indef{n}"),
            Nodo::Un(op, a) => {
                let x = t(a);
                match op {
                    U::Not if w == 1 => format!("!{x}"),
                    U::Not => format!("~{x}"),
                    U::Neg => format!("-{x}"),
                    U::Trunc if w == 1 => format!("({x} & 1)"),
                    U::Zext | U::Trunc => format!("(u{w}){x}"),
                    U::Sext => format!("(i{w}){x}"),
                    _ => format!("{op:?}({x})"),
                }
            }
            Nodo::Bin(op, a, b) => {
                let o = match op {
                    B::Add => "+", B::Sub => "-", B::Mul => "*", B::And => "&", B::Or => "|", B::Xor => "^", B::Shl => "<<", B::Shr => ">>", B::Sar => ">>s",
                    B::Eq => "==", B::Ult => "<", B::Slt => "<s",
                    _ => return format!("{op:?}({}, {})", t(a), t(b)),
                };
                format!("({} {o} {})", t(a), t(b))
            }
            Nodo::Si(c, a, b) => format!("({} ? {} : {})", t(c), t(a), t(b)),
            #[allow(unreachable_patterns)]
            n => format!("{n:?}"),
        }
    }
}
