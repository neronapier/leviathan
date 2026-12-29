//! Comprobación de la estructuración: el código estructurado debe recorrer, por todos los caminos,
//! las mismas sentencias que el grafo del que procede, con los mismos manejadores activos.

use crate::ast::*;
use crate::estructura::{Nodo, T};
use crate::grafo::*;
use crate::instr::Op;
use crate::marshal::Valor;
use std::collections::HashSet;

enum K<'a> {
    Ir,
    /// Fin del código sin `return`.
    Fin,
    /// Fin de un manejador: la excepción sigue.
    Relanza,
    Sent(&'a Sent),
    DestinoFor(&'a E),
    DestinoWith(&'a E),
    NombreExc(&'a E),
    Cond(&'a E),
    Coincide(&'a E, bool),
    Asercion(&'a Option<E>),
    Para(bool, &'a E),
    Con(bool, &'a E),
    Intenta,
    Match(&'a E, &'a [Caso]),
}

struct P<'a> {
    k: K<'a>,
    s: Vec<usize>,
    ctx: usize,
    prof: u32,
}

#[derive(Clone, Copy)]
struct Env {
    cont: usize,
    romp: usize,
    ctx: usize,
    prof: u32,
}

struct Plano<'a> {
    p: Vec<P<'a>>,
    /// Región exterior, manejador y si es de un `with`.
    ctx: Vec<(usize, usize, bool)>,
}

const NINGUNO: usize = usize::MAX;

impl<'a> Plano<'a> {
    fn pon(&mut self, k: K<'a>, s: Vec<usize>, v: Env) -> usize {
        self.p.push(P { k, s, ctx: v.ctx, prof: v.prof });
        self.p.len() - 1
    }

    fn lista(&mut self, l: &'a [St], sig: usize, v: Env) -> usize {
        l.iter().rev().fold(sig, |sig, s| self.sent(&s.s, sig, v))
    }

    fn sent(&mut self, s: &'a Sent, sig: usize, v: Env) -> usize {
        match s {
            Sent::Break => self.pon(K::Ir, vec![v.romp], v),
            Sent::Continue => self.pon(K::Ir, vec![v.cont], v),
            Sent::Return(_) | Sent::Raise(..) => self.pon(K::Sent(s), vec![], v),
            Sent::Si(c, a, b) => {
                let a = self.lista(a, sig, v);
                let b = self.lista(b, sig, v);
                self.pon(K::Cond(c), vec![a, b], v)
            }
            Sent::Assert(c, m) => {
                let r = self.pon(K::Asercion(m), vec![], v);
                self.pon(K::Cond(c), vec![sig, r], v)
            }
            Sent::Mientras(c, a, b) => {
                let sin_fin = matches!(&**c, Expr::Const(Valor::Si));
                let cab = self.pon(if sin_fin { K::Ir } else { K::Cond(c) }, vec![], v);
                let a = self.lista(a, cab, Env { cont: cab, romp: sig, ..v });
                let b = self.lista(b, sig, v);
                self.p[cab].s = if sin_fin { vec![a] } else { vec![a, b] };
                cab
            }
            Sent::Para(asinc, d, it, a, b) => {
                let cab = self.pon(K::Para(*asinc, it), vec![], v);
                let w = Env { cont: cab, romp: sig, ..v };
                let a = self.lista(a, cab, w);
                let a = self.pon(K::DestinoFor(d), vec![a], w);
                let b = self.lista(b, sig, v);
                self.p[cab].s = vec![a, b];
                cab
            }
            Sent::Con(asinc, l, a) => {
                let mut v = v;
                let mut ent = vec![];
                for (x, d) in l {
                    let k = self.pon(K::Con(*asinc, x), vec![], v);
                    self.ctx.push((v.ctx, sig, true));
                    v.ctx = self.ctx.len() - 1;
                    ent.push((k, d, v));
                }
                let mut sig = self.lista(a, sig, v);
                for (k, d, w) in ent.into_iter().rev() {
                    if let Some(d) = d {
                        sig = self.pon(K::DestinoWith(d), vec![sig], w);
                    }
                    self.p[k].s = vec![sig];
                    sig = k;
                }
                sig
            }
            Sent::Intenta { cuerpo, manejadores, grupo, sino, fin } => {
                let ent = self.pon(K::Intenta, vec![], v);
                let mut v = v;
                if !fin.is_empty() {
                    let w = Env { prof: v.prof + 1, ..v };
                    let r = self.pon(K::Relanza, vec![], w);
                    let h = self.lista(fin, r, w);
                    self.ctx.push((v.ctx, h, false));
                    v.ctx = self.ctx.len() - 1;
                }
                let sino = self.lista(sino, sig, v);
                if !manejadores.is_empty() {
                    let w = Env { prof: v.prof + 1, ..v };
                    let mut h = self.pon(K::Relanza, vec![], w);
                    for m in manejadores.iter().rev() {
                        let mut b = self.lista(&m.cuerpo, sig, w);
                        if let Some(n) = &m.nombre {
                            b = self.pon(K::NombreExc(n), vec![b], w);
                        }
                        h = match &m.tipo {
                            Some(t) => self.pon(K::Coincide(t, *grupo), vec![b, h], w),
                            None => b,
                        };
                    }
                    self.ctx.push((v.ctx, h, false));
                    v.ctx = self.ctx.len() - 1;
                }
                self.p[ent].s = vec![self.lista(cuerpo, sino, v)];
                ent
            }
            Sent::Match(x, c) => {
                let mut l: Vec<usize> = c.iter().map(|k| self.lista(&k.cuerpo, sig, v)).collect();
                l.push(sig);
                self.pon(K::Match(x, c), l, v)
            }
            _ => self.pon(K::Sent(s), vec![sig], v),
        }
    }
}

/// Profundidad de excepciones en curso al entrar en cada nodo.
pub fn profundidad(g: &Grafo, nodos: &[Nodo]) -> Vec<u32> {
    let mut v = vec![u32::MAX; nodos.len()];
    let mut cola = vec![g.entrada];
    v[g.entrada] = 0;
    while let Some(k) = cola.pop() {
        let sale = g.b[k].ins.iter().filter(|i| i.op == Op::PopExcept).count() as u32;
        let d = v[k].saturating_sub(sale);
        let mut va = |s: B, d: u32| {
            if v[s] == u32::MAX {
                v[s] = d;
                cola.push(s);
            }
        };
        match &nodos[k].t {
            T::Intenta { cuerpo, man, .. } => {
                va(*cuerpo, d);
                va(*man, d + 1);
            }
            t => t.sucs().into_iter().for_each(|s| va(s, d)),
        }
    }
    // Con el final del `except` al principio del nodo, sus sentencias ya están fuera.
    for (k, d) in v.iter_mut().enumerate().filter(|x| *x.1 != u32::MAX) {
        let previas = g.b[k].ins.iter().take_while(|i| matches!(i.op, Op::Pop | Op::PopExcept | Op::Nop | Op::Rot(_) | Op::Swap(_)));
        *d = d.saturating_sub(previas.filter(|i| i.op == Op::PopExcept).count() as u32);
    }
    v
}

fn nada(x: &Option<E>) -> bool {
    x.as_ref().is_none_or(|x| **x == Expr::Const(Valor::Nada))
}

/// ¿Es `b` la misma condición que `a` (Some(true)) o su contraria?
fn condicion(a: &E, b: &E) -> Option<bool> {
    let opuesta = |a: &E, b: &E| matches!(&**b, Expr::Un(OpUn::No, x) if x == a);
    if a == b {
        Some(true)
    } else if opuesta(a, b) || opuesta(b, a) || niega(a) == *b || niega(b) == *a {
        Some(false)
    } else {
        None
    }
}

/// Compara el código estructurado `v` con el grafo.
pub fn equivale(g: &Grafo, nodos: &[Nodo], prof: &[u32], v: &[St]) -> Result<(), String> {
    let mal = |k: B, porque: &str| Err(format!("la estructura no equivale al flujo original: {porque} (línea {})", nodos[k].linea));
    let mut p = Plano { p: vec![], ctx: vec![(NINGUNO, NINGUNO, false)] };
    let raiz = Env { cont: NINGUNO, romp: NINGUNO, ctx: 0, prof: 0 };
    let fin = p.pon(K::Fin, vec![], raiz);
    let ini = p.lista(v, fin, raiz);
    // Regiones que cuentan para cada nodo, de dentro afuera.
    let regiones = |k: B| -> Vec<usize> {
        let mut c = g.b[k].ctx;
        let mut v = vec![];
        while c != 0 {
            if g.reg[g.ctxs[c].1].tipo != Tipo::Limpieza {
                v.push(g.ctxs[c].1);
            }
            c = g.ctxs[c].0;
        }
        v
    };
    // Una comprensión incrustada empieza ya dentro de las regiones que la rodean.
    let base = regiones(g.entrada).len();
    // Los manejadores pueden haberse redirigido al estructurar.
    let mut man: Vec<Option<B>> = vec![None; g.reg.len()];
    for x in nodos {
        if let T::Intenta { man: m, r, .. } = &x.t {
            man[*r] = Some(*m);
        }
    }
    let mut cola: Vec<(B, usize, usize)> = vec![(g.entrada, 0, ini)];
    let mut visto = HashSet::new();
    let tope = 64 * (nodos.len() + p.p.len()) + nodos.iter().map(|n| n.st.len()).sum::<usize>() * 8;
    while let Some((mut b, mut i, mut q)) = cola.pop() {
        // Avanza por los pasos sin efecto.
        let mut vueltas = 0;
        while i == nodos[b].st.len() && vueltas <= nodos.len() {
            let T::Salta(s) = nodos[b].t else { break };
            (b, i) = (s, 0);
            vueltas += 1;
        }
        let gira = vueltas > nodos.len();
        vueltas = 0;
        while q != NINGUNO && matches!(p.p[q].k, K::Ir) && vueltas <= p.p.len() {
            q = p.p[q].s[0];
            vueltas += 1;
        }
        if q == NINGUNO {
            return mal(b, "salto fuera de un bucle");
        }
        if gira || vueltas > p.p.len() {
            if gira && vueltas > p.p.len() {
                continue;
            }
            return mal(b, "bucle vacío");
        }
        if !visto.insert((b, i, q)) {
            continue;
        }
        if visto.len() > tope {
            return mal(b, "demasiados caminos");
        }
        let x = &p.p[q];
        // Un retorno constante no depende de los manejadores.
        let inerte = match nodos[b].st.get(i).map(|s| &s.s) {
            Some(Sent::Return(r)) => r.as_ref().is_none_or(|r| matches!(&**r, Expr::Const(_))),
            Some(Sent::DestinoFor(_) | Sent::DestinoWith(_) | Sent::NombreExc(_)) => true,
            Some(_) => false,
            None => !matches!(nodos[b].t, T::Cond { .. }) && !matches!(&nodos[b].t, T::Intenta { con: Some(_), .. }) && !matches!(nodos[b].t, T::Match { .. }),
        };
        if !inerte {
            let mut rs = regiones(b);
            rs.truncate(rs.len().saturating_sub(base));
            let mut c = x.ctx;
            for (n, &r) in rs.iter().enumerate() {
                if c == 0 {
                    return mal(b, "código fuera de su bloque protegido");
                }
                let (padre, h, con) = p.ctx[c];
                if con != (g.reg[r].tipo == Tipo::Con) {
                    return mal(b, "bloque protegido de otra clase");
                }
                if n == 0 {
                    let Some(m) = man[r] else { return mal(b, "manejador perdido") };
                    cola.push((m, 0, h));
                }
                c = padre;
            }
            if c != 0 {
                return mal(b, "código dentro de un bloque protegido ajeno");
            }
            if prof[b] != u32::MAX && prof[b] != x.prof {
                return mal(b, "código a un lado y otro del final de un except");
            }
        }
        if let Some(s) = nodos[b].st.get(i) {
            let igual = match (&s.s, &x.k) {
                (Sent::DestinoFor(a), K::DestinoFor(b)) | (Sent::DestinoWith(a), K::DestinoWith(b)) | (Sent::NombreExc(a), K::NombreExc(b)) => a == *b,
                (Sent::Return(a), K::Fin) => nada(a),
                (Sent::Return(a), K::Sent(Sent::Return(b))) => a == b || nada(a) && nada(b),
                (Sent::Raise(Some(a), None), K::Asercion(m)) => match (&**a, m) {
                    (Expr::ErrorAsercion, None) => true,
                    (Expr::Llamada(f, v), Some(m)) => **f == Expr::ErrorAsercion && matches!(&v[..], [Arg::Pos(y)] if y == m),
                    _ => false,
                },
                (a, K::Sent(b)) => a == *b,
                _ => false,
            };
            if !igual {
                return mal(b, "sentencia distinta");
            }
            if !matches!(s.s, Sent::Return(_) | Sent::Raise(..)) {
                cola.push((b, i + 1, x.s[0]));
            }
            continue;
        }
        match (&nodos[b].t, &x.k) {
            (T::Fin, K::Relanza | K::Fin) => {}
            (T::Cond { e, si, salto, cae }, k) => {
                let (va, no) = if *si { (*salto, *cae) } else { (*cae, *salto) };
                let igual = match (&**e, k) {
                    (Expr::Marca(Marca::CoincideExc(t, g)), K::Coincide(u, h)) => (t == *u && g == h).then_some(true),
                    (_, K::Cond(c)) => condicion(e, c),
                    _ => None,
                };
                let Some(igual) = igual else { return mal(b, "condición distinta") };
                let (a, n) = if igual { (x.s[0], x.s[1]) } else { (x.s[1], x.s[0]) };
                cola.push((no, 0, n));
                cola.push((va, 0, a));
            }
            (T::Para { asinc, iter, cuerpo, salida }, K::Para(a, it)) if asinc == a && iter == *it => {
                cola.push((*salida, 0, x.s[1]));
                cola.push((*cuerpo, 0, x.s[0]));
            }
            // La limpieza del nombre de una excepción no se escribe.
            (T::Intenta { cuerpo, r, .. }, _) if g.reg[*r].tipo == Tipo::Limpieza => cola.push((*cuerpo, 0, q)),
            (T::Intenta { cuerpo, con: Some((c, a)), .. }, K::Con(a2, c2)) if a == a2 && c == *c2 => cola.push((*cuerpo, 0, x.s[0])),
            (T::Intenta { cuerpo, con: None, .. }, K::Intenta) => cola.push((*cuerpo, 0, x.s[0])),
            (T::Match { sujeto, casos, resto }, K::Match(s2, c2)) if sujeto == *s2 => {
                let extra = c2.len() == casos.len() + 1 && c2.last().is_some_and(|c| c.patron == Patron::Todo && c.guarda.is_none());
                if !(extra || c2.len() == casos.len()) || !casos.iter().zip(*c2).all(|(a, b)| a.0 == b.patron && a.1 == b.guarda) {
                    return mal(b, "casos distintos");
                }
                casos.iter().zip(&x.s).for_each(|(a, &s)| cola.push((a.2, 0, s)));
                match resto {
                    Some(r) => cola.push((*r, 0, x.s[casos.len()])),
                    None if extra => return mal(b, "casos distintos"),
                    None => {}
                }
            }
            _ => return mal(b, "estructura distinta"),
        }
    }
    Ok(())
}
