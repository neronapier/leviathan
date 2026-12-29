//! Reconstrucción de `match`: sigue el camino en que cada patrón acierta y anota, para cada valor de
//! la pila, de qué parte del sujeto procede.

use crate::ast::*;
use crate::exec::*;
use crate::grafo::*;
use crate::instr::*;
use crate::marshal::Valor;
use std::collections::{HashMap, HashSet};

pub type Casos = Vec<(Patron, Option<E>, B)>;
type Pos = (B, usize);
const PASOS: usize = 200_000;

/// Índice de la primera instrucción del `match` (el sujeto ya está en la pila), si el bloque lo inicia.
pub fn empieza(g: &Grafo, pila: &[V], ins: &[Ins], t: &Term) -> Option<usize> {
    if g.ver < 10 || !matches!(t, Term::Cond { ks: false, kc: false, .. }) {
        return None;
    }
    let propias = ins.iter().any(|i| matches!(i.op, Op::MatchSec | Op::MatchMapa | Op::MatchClase(_)));
    let copia = ins.iter().any(|i| i.op == Op::Dup(1));
    if !propias && !copia {
        return None;
    }
    let mut ej = Ej::nuevo(g.codigos, g.ver, pila.to_vec());
    ej.modo = g.modo;
    let mut unico = None;
    for (i, x) in ins.iter().enumerate() {
        let sujeto = ej.pila.last().is_some_and(plana) && !ej.pila[..ej.pila.len() - 1].iter().any(plana);
        if sujeto {
            unico = Some(i);
            if x.op == Op::Dup(1) && inicia_patron(&ins[i..]) {
                return Some(i);
            }
        }
        match x.op {
            Op::MatchSec | Op::MatchMapa => return unico.filter(|&u| u == i),
            Op::MatchClase(_) => return unico,
            _ => {}
        }
        ej.corre(&ins[i..=i]).ok()?;
    }
    None
}

/// `ins` empieza copiando el sujeto: ¿sigue una prueba de patrón?
fn inicia_patron(ins: &[Ins]) -> bool {
    let mut i = 0;
    while ins.get(i).is_some_and(|x| x.op == Op::Dup(1)) {
        i += 1;
    }
    let r = &ins[i..];
    match r.first().map(|x| &x.op) {
        Some(Op::MatchSec | Op::MatchMapa) => true,
        Some(Op::EsNone(_)) => r.len() == 1,
        Some(Op::Guarda(..)) => {
            // `case x if …`: el sujeto sigue en la pila bajo la guarda. Tras `:=` el valor se consume.
            let mut h = 1i32;
            for x in &r[1..] {
                h += match x.op {
                    Op::Carga(..) | Op::Const(_) => 1,
                    Op::Cmp(_) | Op::Bin(..) | Op::Subscr => -1,
                    Op::Attr(_, false) | Op::EsNone(_) | Op::Un(_) => 0,
                    _ => return false,
                };
            }
            h == 2 && r.len() > 2 && matches!(r[1].op, Op::Carga(..))
        }
        Some(Op::Carga(..) | Op::Const(_)) => {
            let j = 1 + r[1..].iter().take_while(|x| matches!(x.op, Op::Attr(_, false))).count();
            match r.get(j).map(|x| &x.op) {
                Some(Op::Cmp(OpCmp::Ig | OpCmp::Es)) => r.len() == j + 1,
                Some(Op::Const(_)) => matches!(r.get(j + 1).map(|x| &x.op), Some(Op::MatchClase(_))),
                _ => false,
            }
        }
        _ => false,
    }
}

#[derive(Clone, Debug)]
enum Tp {
    Nada,
    Valor(E),
    Sec { largo: Option<(bool, i64)>, partes: Vec<(i64, usize)>, estrella: Option<(usize, usize)>, total: Option<usize> },
    Mapa { claves: Vec<E>, hijos: Vec<usize>, resto: Option<usize> },
    Clase { clase: E, posic: usize, nombres: Vec<N>, hijos: Vec<usize> },
}

struct Pn {
    tp: Tp,
    /// Copias del mismo valor, con la altura de la pila al crearlas.
    alias: Vec<(usize, usize)>,
    nombres: Vec<N>,
    alts: Vec<usize>,
}

/// Valor de la pila durante un patrón.
#[derive(Clone, Debug)]
enum Q {
    S(usize),
    X(E),
    Largo(usize),
    LargoMenos(usize, i64),
    Vals(usize),
    Claves,
    Clave,
    Dicc,
    /// Resultado de una prueba y si acierta cuando es cierta.
    Prueba(Ef, bool),
}

#[derive(Clone, Debug)]
enum Ef {
    Nada,
    Sec(usize),
    Mapa(usize),
    Largo(usize, bool, i64),
    Valor(usize, E),
}

enum Final {
    /// El patrón acaba aquí.
    En(Pos),
    /// Se une a un camino ya recorrido.
    Junta(B),
}

struct Ruta<'g, 'a> {
    g: &'g Grafo<'a>,
    n: Vec<Pn>,
    traza: HashMap<B, Vec<Q>>,
    fallos: Vec<(B, Vec<Q>)>,
    pasos: usize,
}

fn entero(x: &E) -> Option<i64> {
    if let Expr::Const(Valor::Ent(i)) = &**x { Some(*i) } else { None }
}

impl Ruta<'_, '_> {
    fn nodo(&mut self) -> usize {
        self.n.push(Pn { tp: Tp::Nada, alias: vec![], nombres: vec![], alts: vec![] });
        self.n.len() - 1
    }

    fn cuenta(&mut self) -> R<()> {
        self.pasos += 1;
        if self.pasos > PASOS { Err("match demasiado complejo".into()) } else { Ok(()) }
    }

    /// Avanza por los saltos hasta una posición con instrucción o con bifurcación.
    fn normal(&self, (mut b, mut i): Pos) -> Pos {
        for _ in 0..self.g.b.len() {
            match self.g.b[b].t {
                Term::Salta(s) if i >= self.g.b[b].ins.len() => {
                    b = s;
                    i = 0;
                }
                _ => break,
            }
        }
        (b, i)
    }

    fn op(&self, p: Pos) -> Option<&Op> {
        self.g.b[p.0].ins.get(p.1).map(|x| &x.op)
    }

    /// Sigue las instrucciones que retiran restos del patrón fallido.
    fn limpia(&self, b: B, mut pila: Vec<Q>) -> (Pos, Vec<Q>) {
        let mut p = self.normal((b, 0));
        while !pila.is_empty() && self.op(p) == Some(&Op::Pop) {
            pila.pop();
            p = self.normal((p.0, p.1 + 1));
        }
        (p, pila)
    }

    /// Recorre el camino de acierto. `alto`: altura con la que termina una alternativa (0: caso entero).
    fn recorre(&mut self, ini: Pos, mut pila: Vec<Q>, alterna: bool) -> R<(Final, Vec<Q>)> {
        let copiado = !alterna && self.op(ini) == Some(&Op::Dup(1));
        let mut p = ini;
        let mut primero = true;
        loop {
            self.cuenta()?;
            if p.1 >= self.g.b[p.0].ins.len() {
                let t = self.g.b[p.0].t.clone();
                let s = match &t {
                    Term::Salta(s) => *s,
                    Term::Cond { ks: false, kc: false, .. } => {
                        let Some(Q::Prueba(ef, positiva)) = pila.pop() else { return Err("prueba de patrón no reconocida".into()) };
                        let Some((va, fa)) = t.verdad() else { return Err("match no reconocido".into()) };
                        let (si, no) = if positiva { (va, fa) } else { (fa, va) };
                        self.fallos.push((no, pila.clone()));
                        self.aplica(ef)?;
                        si
                    }
                    _ => return Err("patrón interrumpido".into()),
                };
                if self.traza.get(&s).is_some_and(|q| q.len() == pila.len()) && alterna {
                    return Ok((Final::Junta(s), pila));
                }
                self.traza.entry(s).or_insert_with(|| pila.clone());
                p = (s, 0);
            }
            if !alterna && !primero {
                let q = self.normal(p);
                if pila.is_empty() || pila.len() == 1 && copiado && !matches!(self.op(q), Some(Op::Pop | Op::Guarda(..))) {
                    return Ok((Final::En(q), pila));
                }
            }
            if p.1 < self.g.b[p.0].ins.len() {
                let op = self.g.b[p.0].ins[p.1].op.clone();
                self.paso(&op, &mut pila)?;
                p.1 += 1;
                primero = false;
                if !alterna && pila.is_empty() {
                    let q = self.normal(p);
                    if q.1 == 0 {
                        self.traza.entry(q.0).or_default();
                    }
                    return Ok((Final::En(q), pila));
                }
            }
        }
    }

    fn aplica(&mut self, ef: Ef) -> R<()> {
        let (n, tp) = match ef {
            Ef::Nada => return Ok(()),
            Ef::Largo(n, exacto, k) => match &mut self.n[n].tp {
                Tp::Sec { largo, .. } if largo.is_none() => {
                    *largo = Some((exacto, k));
                    return Ok(());
                }
                Tp::Mapa { .. } => return Ok(()),
                _ => return Err("longitud de patrón extraña".into()),
            },
            Ef::Sec(n) => (n, Tp::Sec { largo: None, partes: vec![], estrella: None, total: None }),
            Ef::Mapa(n) => (n, Tp::Mapa { claves: vec![], hijos: vec![], resto: None }),
            Ef::Valor(n, x) => (n, Tp::Valor(x)),
        };
        if !matches!(self.n[n].tp, Tp::Nada) {
            return Err("patrón con dos pruebas sobre el mismo valor".into());
        }
        self.n[n].tp = tp;
        Ok(())
    }

    fn paso(&mut self, op: &Op, pila: &mut Vec<Q>) -> R<()> {
        const VACIA: &str = "pila vacía en un patrón";
        let raro = || Err(format!("patrón no reconocido ({op:?})"));
        let l = pila.len();
        let saca = |p: &mut Vec<Q>| p.pop().ok_or(VACIA.to_string());
        match op {
            Op::Nop => {}
            Op::Pop => {
                saca(pila)?;
            }
            Op::Dup(k) => {
                let k = *k as usize;
                if k == 0 || k > l {
                    return Err(VACIA.into());
                }
                let v = match &pila[l - k] {
                    Q::S(n) if k == 1 => {
                        let n = *n;
                        let c = self.nodo();
                        self.n[n].alias.push((c, l + 1));
                        Q::S(c)
                    }
                    q => q.clone(),
                };
                pila.push(v);
            }
            Op::Swap(k) | Op::Rot(k) => {
                let k = *k as usize;
                if k == 0 || k > l {
                    return Err(VACIA.into());
                }
                if matches!(op, Op::Swap(_)) { pila.swap(l - 1, l - k) } else { pila[l - k..].rotate_right(1) }
            }
            Op::Const(x) | Op::Valor(x) => pila.push(Q::X(x.clone())),
            Op::Carga(_, n) => pila.push(Q::X(nombre(n))),
            Op::Attr(a, false) => match saca(pila)? {
                Q::X(x) => pila.push(Q::X(e(Expr::Attr(x, a.clone())))),
                _ => return raro(),
            },
            Op::Tupla(k) => {
                let k = *k as usize;
                if k > l {
                    return Err(VACIA.into());
                }
                let v = pila.split_off(l - k).into_iter().map(|q| if let Q::X(x) = q { Ok(x) } else { Err("clave de patrón extraña".to_string()) }).collect::<R<Vec<_>>>()?;
                pila.push(Q::X(e(Expr::Tupla(v))));
            }
            Op::MatchSec | Op::MatchMapa => {
                let Some(Q::S(n)) = pila.last() else { return raro() };
                let ef = if *op == Op::MatchSec { Ef::Sec(*n) } else { Ef::Mapa(*n) };
                pila.push(Q::Prueba(ef, true));
            }
            Op::GetLen => {
                let Some(Q::S(n)) = pila.last() else { return raro() };
                pila.push(Q::Largo(*n));
            }
            Op::Bin(OpBin::Menos, false) => {
                let (b, a) = (saca(pila)?, saca(pila)?);
                match (a, b) {
                    (Q::Largo(n), Q::X(x)) => pila.push(Q::LargoMenos(n, entero(&x).ok_or("índice de patrón extraño")?)),
                    _ => return raro(),
                }
            }
            Op::Cmp(o) => {
                let (b, a) = (saca(pila)?, saca(pila)?);
                let ef = match (a, b, o) {
                    (Q::Largo(n), Q::X(x), OpCmp::Ig | OpCmp::MaI) => Ef::Largo(n, *o == OpCmp::Ig, entero(&x).ok_or("longitud de patrón extraña")?),
                    (Q::S(n), Q::X(x), OpCmp::Ig) => Ef::Valor(n, x),
                    (Q::S(n), Q::X(x), OpCmp::Es) if matches!(&*x, Expr::Const(Valor::Nada | Valor::Si | Valor::No)) => Ef::Valor(n, x),
                    _ => return raro(),
                };
                pila.push(Q::Prueba(ef, true));
            }
            Op::EsNone(no) => match saca(pila)? {
                Q::S(n) => pila.push(Q::Prueba(Ef::Valor(n, constante(Valor::Nada)), !no)),
                Q::Vals(_) => pila.push(Q::Prueba(Ef::Nada, *no)),
                _ => return raro(),
            },
            Op::Desempaca(k) => {
                let k = *k as usize;
                let hijos = match saca(pila)? {
                    Q::S(n) => {
                        if k > 4096 {
                            return Err("patrón de secuencia desmesurado".into());
                        }
                        let v: Vec<usize> = (0..k).map(|_| self.nodo()).collect();
                        let Tp::Sec { partes, total, .. } = &mut self.n[n].tp else { return raro() };
                        *partes = v.iter().enumerate().map(|(i, &x)| (i as i64, x)).collect();
                        *total = Some(k);
                        v
                    }
                    Q::Vals(n) => match &self.n[n].tp {
                        Tp::Mapa { hijos, .. } | Tp::Clase { hijos, .. } if hijos.len() == k => hijos.clone(),
                        _ => return raro(),
                    },
                    Q::Claves if k <= 4096 => {
                        pila.extend((0..k).map(|_| Q::Clave));
                        return Ok(());
                    }
                    _ => return raro(),
                };
                pila.extend(hijos.into_iter().rev().map(Q::S));
            }
            Op::DesempacaEx(a, d) => {
                let (a, d) = (*a as usize, *d as usize);
                let Q::S(n) = saca(pila)? else { return raro() };
                if a + d > 4096 {
                    return Err("patrón de secuencia desmesurado".into());
                }
                let v: Vec<usize> = (0..=a + d).map(|_| self.nodo()).collect();
                let Tp::Sec { partes, estrella, total, .. } = &mut self.n[n].tp else { return raro() };
                *partes = v.iter().enumerate().filter(|(i, _)| *i != a).map(|(i, &x)| (if i < a { i as i64 } else { i as i64 - (a + d + 1) as i64 }, x)).collect();
                *estrella = Some((a, v[a]));
                *total = Some(a + d);
                pila.extend(v.into_iter().rev().map(Q::S));
            }
            Op::Subscr => {
                let (i, a) = (saca(pila)?, saca(pila)?);
                let (n, k) = match (a, i) {
                    (Q::Vals(n), Q::X(x)) => {
                        let k = entero(&x).ok_or("índice de patrón extraño")?;
                        let h = match &self.n[n].tp {
                            Tp::Mapa { hijos, .. } | Tp::Clase { hijos, .. } => hijos.get(k as usize).copied(),
                            _ => None,
                        };
                        pila.push(Q::S(h.ok_or("índice de patrón fuera de rango")?));
                        return Ok(());
                    }
                    (Q::S(n), Q::X(x)) => (n, entero(&x).ok_or("índice de patrón extraño")?),
                    (Q::S(n), Q::LargoMenos(m, k)) if self.dueno(n) == self.dueno(m) => (n, -k),
                    _ => return raro(),
                };
                let h = self.nodo();
                // La copia sobre la que se indexa es otro alias de la secuencia.
                let n = self.dueno(n);
                let Tp::Sec { partes, .. } = &mut self.n[n].tp else { return raro() };
                partes.push((k, h));
                pila.push(Q::S(h));
            }
            Op::MatchClase(p) => {
                let (Q::X(ns), Q::X(clase), Q::S(n)) = (saca(pila)?, saca(pila)?, saca(pila)?) else { return raro() };
                let nombres = lista(&ns)?.iter().map(|x| if let Expr::Const(Valor::Txt(t)) = &**x { Ok(t.clone()) } else { Err("atributo de patrón extraño".to_string()) }).collect::<R<Vec<N>>>()?;
                let p = *p as usize;
                if p > 4096 || !matches!(self.n[n].tp, Tp::Nada) {
                    return raro();
                }
                let hijos = (0..p + nombres.len()).map(|_| self.nodo()).collect();
                self.n[n].tp = Tp::Clase { clase, posic: p, nombres, hijos };
                pila.push(Q::Vals(n));
                if self.g.ver == 10 {
                    pila.push(Q::Prueba(Ef::Nada, true));
                }
            }
            Op::MatchClaves => {
                let (Some(Q::S(n)), Some(Q::X(x))) = (pila.get(l.wrapping_sub(2)).cloned(), pila.last().cloned()) else { return raro() };
                let v = lista(&x)?;
                let h: Vec<usize> = v.iter().map(|_| self.nodo()).collect();
                let Tp::Mapa { claves, hijos, .. } = &mut self.n[n].tp else { return raro() };
                *claves = v;
                *hijos = h;
                pila[l - 1] = Q::Claves;
                pila.push(Q::Vals(n));
                if self.g.ver == 10 {
                    pila.push(Q::Prueba(Ef::Nada, true));
                }
            }
            Op::Mapa(0) => pila.push(Q::Dicc),
            Op::MapaExt(k) => {
                let Q::S(n) = saca(pila)? else { return raro() };
                let i = pila.len().checked_sub(*k as usize).ok_or(VACIA)?;
                if !matches!(pila.get(i), Some(Q::Dicc)) {
                    return raro();
                }
                pila[i] = Q::S(self.resto(n)?);
            }
            Op::CopiaDictSin => {
                let (Some(Q::Claves), Some(Q::S(n))) = (pila.last(), pila.get(l.wrapping_sub(2))) else { return raro() };
                pila[l - 1] = Q::S(self.resto(*n)?);
            }
            Op::BorraSub => {
                let (Q::Clave, _) = (saca(pila)?, saca(pila)?) else { return raro() };
            }
            Op::Guarda(_, x) => {
                let Q::S(n) = saca(pila)? else { return raro() };
                self.n[n].nombres.push(x.clone());
            }
            _ => return raro(),
        }
        Ok(())
    }

    fn resto(&mut self, n: usize) -> R<usize> {
        let r = self.nodo();
        match &mut self.n[n].tp {
            Tp::Mapa { resto, .. } if resto.is_none() => *resto = Some(r),
            _ => return Err("resto de diccionario extraño".into()),
        }
        Ok(r)
    }

    /// Nodo que tiene la prueba de secuencia de la que `n` es copia.
    fn dueno(&self, n: usize) -> usize {
        if !matches!(self.n[n].tp, Tp::Nada) {
            return n;
        }
        // Los nodos se crean después de aquel del que son copia.
        (0..n).rev().find(|&k| self.n[k].alias.iter().any(|a| a.0 == n)).unwrap_or(n)
    }

    fn patron(&self, n: usize, hondo: u32) -> R<Patron> {
        if hondo > 400 {
            return Err("patrón demasiado anidado".into());
        }
        let x = &self.n[n];
        let mut nombres = x.nombres.clone();
        let mut partes = vec![];
        for (a, _) in &x.alias {
            match self.patron(*a, hondo + 1)? {
                Patron::Todo => {}
                Patron::Captura(c) => nombres.insert(0, c),
                p => partes.push(p),
            }
        }
        let sub = |h: usize| self.patron(h, hondo + 1);
        match &x.tp {
            Tp::Nada => {}
            Tp::Valor(v) => partes.push(Patron::Valor(v.clone())),
            Tp::Clase { clase, posic, nombres, hijos } => {
                let v = hijos.iter().map(|&h| sub(h)).collect::<R<Vec<_>>>()?;
                let mut v = v.into_iter();
                let pos = v.by_ref().take(*posic).collect();
                partes.push(Patron::Clase(clase.clone(), pos, nombres.iter().cloned().zip(v).collect()));
            }
            Tp::Mapa { claves, hijos, resto } => {
                let v = claves.iter().cloned().zip(hijos.iter().map(|&h| sub(h)).collect::<R<Vec<_>>>()?).collect();
                let r = match resto {
                    None => None,
                    Some(r) => match sub(*r)? {
                        Patron::Captura(c) => Some(c),
                        _ => return Err("resto de diccionario sin nombre".into()),
                    },
                };
                partes.push(Patron::Mapa(v, r));
            }
            Tp::Sec { largo, partes: h, estrella, total } => {
                let resto = |k: usize| match sub(k)? {
                    Patron::Todo => Ok(Patron::Resto(None)),
                    Patron::Captura(c) => Ok(Patron::Resto(Some(c))),
                    _ => Err("elemento con estrella extraño".to_string()),
                };
                let (n, pos) = match (total, largo, estrella) {
                    (Some(t), _, Some((p, _))) => (*t, Some(*p)),
                    (Some(t), Some((true, k)), None) if *t as i64 == *k => (*t, None),
                    (None, Some((true, k)), None) => (*k as usize, None),
                    (None, Some((false, k)), None) => {
                        let atras = h.iter().map(|x| -x.0).filter(|k| *k > 0).max().unwrap_or(0);
                        (*k as usize, Some(usize::try_from(k - atras).map_err(|_| "secuencia incoherente")?))
                    }
                    (None, None, None) => (0, Some(0)),
                    _ => return Err("patrón de secuencia no reconocido".into()),
                };
                if n > 4096 {
                    return Err("patrón de secuencia desmesurado".into());
                }
                let mut v = vec![Patron::Todo; n];
                for (i, k) in h {
                    let i = if *i < 0 { n as i64 + i } else { *i };
                    *v.get_mut(i as usize).ok_or("elemento de patrón fuera de rango")? = sub(*k)?;
                }
                if let Some(p) = pos {
                    let r = match estrella {
                        Some((_, k)) => resto(*k)?,
                        None => Patron::Resto(None),
                    };
                    if p > v.len() {
                        return Err("secuencia incoherente".into());
                    }
                    v.insert(p, r);
                }
                partes.push(Patron::Sec(v));
            }
        }
        if partes.len() > 1 {
            return Err("patrón con dos pruebas sobre el mismo valor".into());
        }
        let mut p = match partes.pop() {
            Some(p) => p,
            None if nombres.is_empty() => Patron::Todo,
            None => Patron::Captura(nombres.remove(0)),
        };
        for c in nombres {
            p = Patron::Como(Box::new(p), c);
        }
        if !x.alts.is_empty() {
            let mut v = vec![p];
            for &a in &x.alts {
                v.push(self.patron(a, hondo + 1)?);
            }
            p = Patron::O(v);
        }
        Ok(p)
    }
}

/// Elementos de una tupla, constante o construida.
fn lista(x: &E) -> R<Vec<E>> {
    match &**x {
        Expr::Tupla(v) => Ok(v.clone()),
        Expr::Const(Valor::Tupla(c)) => Ok(c.v.iter().cloned().map(constante).collect()),
        _ => Err("claves de patrón extrañas".into()),
    }
}

struct Caso1 {
    patron: Patron,
    guarda: Option<E>,
    cuerpo: Pos,
    /// Dónde sigue si falla y si el sujeto continúa en la pila.
    sigue: Option<(Pos, bool)>,
}

fn caso(g: &Grafo, ini: Pos) -> R<Caso1> {
    let mut r = Ruta { g, n: vec![], traza: HashMap::new(), fallos: vec![], pasos: 0 };
    let raiz = r.nodo();
    let (Final::En(mut fin), pila) = r.recorre(ini, vec![Q::S(raiz)], false)? else { return Err("match no reconocido".into()) };
    let mut sigue: Option<(Pos, bool)> = None;
    let apunta = |s: &mut Option<(Pos, bool)>, p: Pos, queda: bool| match s {
        Some(x) if *x != (p, queda) => Err("un patrón falla hacia sitios distintos".to_string()),
        _ => {
            *s = Some((p, queda));
            Ok(())
        }
    };
    let mut hechos = HashSet::new();
    let mut iguales = vec![];
    let mut suplente: HashMap<usize, usize> = HashMap::new();
    let mut i = 0;
    while i < r.fallos.len() {
        let (b, st) = r.fallos[i].clone();
        i += 1;
        let (p, mut st) = r.limpia(b, st);
        match st.len() {
            0 => apunta(&mut sigue, p, false)?,
            1 => apunta(&mut sigue, p, true)?,
            alto => {
                if !hechos.insert(p) {
                    continue;
                }
                let Some(Q::S(m)) = st.last().cloned() else { return Err("alternativa de patrón no reconocida".into()) };
                let c = match suplente.get(&m) {
                    Some(&c) => c,
                    None => r.n[m].alias.iter().rev().find(|a| a.1 == alto + 1).ok_or("alternativa sin origen")?.0,
                };
                let m2 = r.nodo();
                suplente.insert(m2, c);
                st[alto - 1] = Q::S(m2);
                r.n[c].alts.push(m2);
                let (Final::Junta(j), q) = r.recorre(p, st, true)? else { return Err("alternativa de patrón sin unir".into()) };
                for (a, b) in q.iter().zip(&r.traza[&j]) {
                    if let (Q::S(a), Q::S(b)) = (a, b) {
                        if a != b && *a != m2 {
                            iguales.push((*a, *b));
                        }
                    }
                }
            }
        }
    }
    // Las alternativas ligan los mismos nombres que la primera.
    for (a, b) in iguales {
        if r.n[a].nombres.is_empty() {
            let v = r.n[b].nombres.clone();
            r.n[a].nombres.extend(v);
        }
    }
    let mut guarda = None;
    let (b, k) = fin;
    if let Term::Cond { si, salto, cae, ks: false, kc: false } = g.b[b].t {
        let fuera = r.limpia(salto, pila.clone());
        let queda = !pila.is_empty();
        let mismo = sigue.is_some_and(|s| s == (fuera.0, !fuera.1.is_empty()));
        if queda || mismo {
            let x = g.pura_ins(&g.b[b].ins[k..]).ok_or("guarda de un case no reconocida")?;
            guarda = Some(if si { niega(&x) } else { x });
            apunta(&mut sigue, fuera.0, !fuera.1.is_empty())?;
            let (p, q) = r.limpia(cae, pila);
            if !q.is_empty() {
                return Err("sujeto de un match sin retirar".into());
            }
            fin = p;
        }
    } else if !pila.is_empty() {
        return Err("sujeto de un match sin retirar".into());
    }
    Ok(Caso1 { patron: r.patron(raiz, 0)?, guarda, cuerpo: fin, sigue })
}

pub fn casos(g: &mut Grafo, k: B, inicio: usize) -> R<(Casos, Option<B>)> {
    let mut v = vec![];
    let mut p = (k, inicio);
    let mut visto = HashSet::new();
    let resto = loop {
        if !visto.insert(p) || v.len() > 20_000 {
            return Err("match circular".into());
        }
        let c = caso(g, p)?;
        let s = c.sigue;
        v.push(c);
        match s {
            None => break None,
            Some((q, false)) => break Some(q),
            Some((q, true)) => p = q,
        }
    };
    // Separa en bloques propios los cuerpos que empiezan a mitad de otro.
    let mut cortes: Vec<Pos> = v.iter().map(|c| c.cuerpo).chain(resto).collect();
    cortes.sort_unstable();
    cortes.dedup();
    let mut nuevo: HashMap<Pos, B> = HashMap::new();
    for &(b, i) in cortes.iter().rev() {
        if i == 0 {
            nuevo.insert((b, 0), b);
            continue;
        }
        let mut x = g.b[b].clone();
        x.ins.drain(..i);
        x.ord += i as u32;
        g.b.push(x);
        let n = g.b.len() - 1;
        g.b[b].ins.truncate(i);
        g.b[b].t = Term::Salta(n);
        nuevo.insert((b, i), n);
    }
    Ok((v.into_iter().map(|c| (c.patron, c.guarda, nuevo[&c.cuerpo])).collect(), resto.map(|q| nuevo[&q])))
}
