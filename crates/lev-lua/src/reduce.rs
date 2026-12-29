//! Reducción: junta expresiones partidas en registros y convierte saltos en condiciones.
//!
//! Se recorre cada lista metiendo sentencias una a una; con cada una se intentan reglas locales que
//! conservan el orden de evaluación. Lo que ninguna regla explica queda como variable propia.

use crate::flujo::Var;
use crate::ir::*;
use std::collections::VecDeque;

/// Guardas que se anidan como mucho en un bloque.
const HONDO: usize = 3000;

pub struct Red<'a> {
    vars: &'a [Var],
    refs: Vec<u32>,
    defs: Vec<u32>,
    usos: Vec<u32>,
    /// Tablas que reciben una lista de valores posicionales.
    listas: Vec<bool>,
    jit: bool,
    pub error: Option<String>,
}

pub fn reduce(cuerpo: Vec<S>, vars: &[Var], etiquetas: u32, jit: bool) -> Result<(Vec<S>, u32), String> {
    let mut r = Red { vars, refs: vec![0; etiquetas as usize], defs: vec![0; vars.len()], usos: vec![0; vars.len()], listas: vec![false; vars.len()], jit, error: None };
    r.cuenta(&cuerpo);
    let v = r.lista(cuerpo);
    match r.error {
        Some(e) => Err(e),
        None => Ok((v, r.refs.len() as u32)),
    }
}

/// Cómo se evalúa `v` dentro de `x`: nada impuro antes y no puede omitirse.
fn lugar(x: &E, v: V) -> Option<Lugar> {
    if *x == E::Var(v) {
        return Some(Lugar { limpio: true, tras_llamada: false });
    }
    if matches!(x, E::Fn(..)) {
        return x.usa(v).then_some(Lugar { limpio: false, tras_llamada: false });
    }
    let h = x.hijos();
    let (i, mut l) = h.iter().enumerate().find_map(|(i, h)| lugar(h, v).map(|l| (i, l)))?;
    l.limpio &= !h[..i].iter().any(|h| h.impura()) && !(i > 0 && matches!(x, E::Ylog(..) | E::Olog(..)));
    // Un operando que es una variable se lee al operar, no al evaluarlo: detrás no puede haber llamadas.
    if matches!(x, E::Bin(..) | E::Ind(..)) {
        l.tras_llamada |= h[i + 1..].iter().any(|h| h.llama());
    }
    Some(l)
}

struct Lugar {
    limpio: bool,
    tras_llamada: bool,
}

fn cambia(x: &mut E, v: V, por: &mut E) -> bool {
    if *x == E::Var(v) {
        *x = por.toma();
        return true;
    }
    x.hijos_mut().into_iter().any(|h| cambia(h, v, por))
}

fn asignadas(x: &E, f: &mut dyn FnMut(V)) {
    if let E::Asig(v, ..) = x {
        f(*v);
    }
    x.hijos().into_iter().for_each(|h| asignadas(h, f));
}

/// La condición asigna `r` solo cuando salta: viene de un `and` u `or`.
fn decide(x: &E, r: V) -> bool {
    matches!(x, E::Asig(v, _, Some(_)) if *v == r) || x.hijos().into_iter().any(|h| decide(h, r))
}

fn con_asig(x: &E) -> bool {
    let mut si = false;
    asignadas(x, &mut |_| si = true);
    si
}

/// Todo final cierto de `k` deja en `r` el valor de `k`: por asignación, o porque la rama pone `x`, que es ese valor.
fn si_cierta(k: &E, r: V, x: Option<&E>) -> bool {
    match k {
        E::Ylog(_, q) => si_cierta(q, r, x),
        E::Olog(p, q) => si_cierta(p, r, x) && si_cierta(q, r, x),
        E::Asig(v, _, m) => *v == r && x.is_none() && *m != Some(false),
        k if k.booleana() => x == Some(&E::Bool(true)),
        k => x.is_some_and(|x| x == k && (x.cte() || matches!(x, E::Var(_)))),
    }
}

fn si_falsa(k: &E, r: V, y: Option<&E>) -> bool {
    match k {
        E::Olog(_, q) => si_falsa(q, r, y),
        E::Ylog(p, q) => si_falsa(p, r, y) && si_falsa(q, r, y),
        E::Asig(v, _, m) => *v == r && y.is_none() && *m != Some(true),
        k if k.booleana() => y == Some(&E::Bool(false)),
        k => y.is_some_and(|y| y == k && (y.cte() || matches!(y, E::Var(_)))),
    }
}

/// Expresión equivalente a `if k then r = x else r = y end`; sin `x` o `y`, lo que dejó la propia condición.
fn valor(k: &E, r: V, x: Option<&E>, y: Option<&E>) -> Option<E> {
    if x.is_some_and(|x| x.usa(r)) || y.is_some_and(|y| y.usa(r)) || k.usa(r) {
        return None;
    }
    let mut e = forma(k, r, x, y)?;
    let hecha = e.clone();
    while primera(&mut e, r).is_some() {}
    (!con_asig(&e)).then_some(hecha)
}

/// Se prueba la condición tal cual y negada, que intercambia los dos valores.
fn forma(k: &E, r: V, x: Option<&E>, y: Option<&E>) -> Option<E> {
    let k2 = || pela(k.clone(), r);
    let no = niega(k.clone());
    for (k, x, y) in [(k, x, y), (&no, y, x)] {
        let k2 = || pela(k.clone(), r);
        if si_cierta(k, r, x) {
            match y {
                Some(E::Bool(false)) if k.booleana() => return Some(k2()),
                Some(y) => return Some(E::Olog(b(k2()), b(y.clone()))),
                None if si_falsa(k, r, None) => return Some(k2()),
                None => {}
            }
        }
        if let Some(x) = x
            && si_falsa(k, r, y)
        {
            return Some(E::Ylog(b(k2()), b(x.clone())));
        }
    }
    // Por partes: cada operando ya decidió su valor o lo decide el siguiente.
    for (k, x, y) in [(k, x, y), (&no, y, x)] {
        match k {
            E::Olog(p, q) if si_cierta(p, r, x) => {
                if let Some(e) = forma(q, r, x, y) {
                    return Some(E::Olog(b(pela((**p).clone(), r)), b(e)));
                }
            }
            E::Ylog(p, q) if si_falsa(p, r, y) => {
                if let Some(e) = forma(q, r, x, y) {
                    return Some(E::Ylog(b(pela((**p).clone(), r)), b(e)));
                }
            }
            E::Olog(p, q) => {
                if let Some(x) = x
                    && x.cte()
                    && x.siempre_cierta()
                    && let Some(e) = forma(q, r, Some(x), y)
                {
                    return Some(E::Olog(b(E::Ylog(b(pela((**p).clone(), r)), b(x.clone()))), b(e)));
                }
            }
            _ => {}
        }
    }
    for (k, x, y) in [(k2(), x, y), (pela(no.clone(), r), y, x)] {
        if let (Some(x), Some(y)) = (x, y)
            && x.siempre_cierta()
        {
            return Some(E::Olog(b(E::Ylog(b(k), b(x.clone()))), b(y.clone())));
        }
    }
    None
}

/// Saca la asignación que se evalúa la primera, si no es a `r`, y deja la variable en su lugar.
fn primera(x: &mut E, r: V) -> Option<S> {
    if let E::Asig(v, e, None) = x {
        if *v == r {
            return None;
        }
        let v = *v;
        let s = S::Pon(v, e.toma(), u32::MAX);
        *x = E::Var(v);
        return Some(s);
    }
    x.primero_mut().and_then(|h| primera(h, r))
}

fn primera_var(x: &E) -> V {
    match x {
        E::Var(v) => *v,
        x => x.hijos().first().map_or(0, |h| primera_var(h)),
    }
}

fn cuenta_a(s: &S, l: L) -> u32 {
    (matches!(s, S::Salta(m) if *m == l)) as u32 + s.cuerpos().into_iter().flatten().map(|s| cuenta_a(s, l)).sum::<u32>()
}

/// Primera sentencia que salta a `l`, sabiendo cuántos saltos hay: se busca desde el final.
fn primera_que_salta(v: &[S], l: L, saltos: u32) -> usize {
    let mut n = 0;
    v.iter().rposition(|s| {
        n += cuenta_a(s, l);
        n >= saltos
    }).unwrap_or(0)
}

fn salta_a(s: &S, l: L) -> bool {
    matches!(s, S::Salta(m) if *m == l) || s.cuerpos().into_iter().flatten().any(|s| salta_a(s, l))
}

/// Quita las asignaciones a `r`.
fn pela(x: E, r: V) -> E {
    match x {
        E::Asig(v, e, _) if v == r => pela(*e, r),
        mut x => {
            for h in x.hijos_mut() {
                *h = pela(h.toma(), r);
            }
            x
        }
    }
}

fn b(x: E) -> Box<E> {
    Box::new(x)
}

impl Red<'_> {
    fn cuenta(&mut self, v: &[S]) {
        for s in v {
            self.cuenta_s(s, 1);
        }
    }

    fn cuenta_e(&mut self, x: &E, d: i32) {
        x.vars(&mut |v| self.usos[v as usize] = self.usos[v as usize].wrapping_add_signed(d));
        asignadas(x, &mut |v| self.defs[v as usize] = self.defs[v as usize].wrapping_add_signed(d));
    }

    fn cuenta_s(&mut self, s: &S, d: i32) {
        s.exs().into_iter().for_each(|e| self.cuenta_e(e, d));
        for v in s.pone() {
            self.defs[v as usize] = self.defs[v as usize].wrapping_add_signed(d);
        }
        match s {
            S::Salta(l) => self.refs[*l as usize] = self.refs[*l as usize].wrapping_add_signed(d),
            // La tabla en construcción y las variables de bucle nunca son temporales de un solo uso.
            S::Lista(t, ..) => {
                self.usos[*t as usize] = self.usos[*t as usize].wrapping_add_signed(d);
                self.listas[*t as usize] = true;
            }
            S::PorCerrar(t) => self.usos[*t as usize] = self.usos[*t as usize].wrapping_add_signed(2 * d),
            S::ParaN(_, v, ..) => self.defs[*v as usize] = self.defs[*v as usize].wrapping_add_signed(2 * d),
            S::ParaG(_, v, ..) => v.iter().for_each(|v| self.defs[*v as usize] = self.defs[*v as usize].wrapping_add_signed(2 * d)),
            _ => {}
        }
        for c in s.cuerpos() {
            c.iter().for_each(|s| self.cuenta_s(s, d));
        }
    }

    /// Temporal de un solo uso.
    fn temporal(&self, v: V) -> bool {
        let x = &self.vars[v as usize];
        x.nombre.is_none() && x.param.is_none() && !x.capt && self.defs[v as usize] == 1 && self.usos[v as usize] == 1
    }

    /// Aún se está calculando su valor inicial (o nunca tuvo nombre).
    fn naciendo(&self, v: V, pc: u32) -> bool {
        let x = &self.vars[v as usize];
        x.param.is_none() && pc < x.ini
    }

    fn termina(&self, v: &[S]) -> bool {
        match v.last() {
            Some(S::Salta(_) | S::Retorna(_)) => true,
            Some(S::Si(_, a, b)) => self.termina(a) && self.termina(b),
            Some(S::Bloque(l, a)) => self.refs[*l as usize] == 0 && self.termina(a),
            Some(S::Bucle(_, a)) => self.termina(a),
            _ => false,
        }
    }

    fn falla(&mut self, m: &str) {
        self.error.get_or_insert_with(|| m.into());
    }

    fn lista(&mut self, v: Vec<S>) -> Vec<S> {
        let mut out: Vec<S> = vec![];
        let mut resto = VecDeque::from(v);
        while let Some(s) = resto.pop_front() {
            match s {
                S::Bloque(l, c) => {
                    let c = self.lista(c);
                    let c = self.recorta(c, l);
                    self.bloque(l, c, &mut out);
                }
                S::Bucle(l, c) => {
                    let c = self.lista(c);
                    self.mete(&mut out, S::Bucle(l, c));
                }
                S::ParaN(l, v, e, c) => {
                    let c = self.lista(c);
                    self.mete(&mut out, S::ParaN(l, v, e, c));
                }
                S::ParaG(l, v, e, c) => {
                    let c = self.lista(c);
                    self.mete(&mut out, S::ParaG(l, v, e, c));
                }
                s => self.mete(&mut out, s),
            }
            if self.termina(&out) {
                for s in std::mem::take(&mut resto) {
                    self.cuenta_s(&s, -1);
                }
            }
        }
        out
    }

    fn bloque(&mut self, l: L, mut c: Vec<S>, out: &mut Vec<S>) {
        for _ in 0..HONDO {
            if self.refs[l as usize] == 0 {
                break;
            }
            let desde = primera_que_salta(&c, l, self.refs[l as usize]);
            // Guarda `if (k) { …; salta l }`: lo que sigue, que acaba en `l`, es su `else`.
            // Un bucle que solo sale hacia `l` hace lo mismo.
            let n = c.len();
            let acaba = |a: &[S]| a.last() == Some(&S::Salta(l)) || matches!(a.last(), Some(s @ S::Bucle(..)) if self.termina(a) && salta_a(s, l));
            let Some(i) = (desde..n).rev().find(|i| matches!(&c[*i], S::Si(_, a, z) if z.is_empty() && acaba(a) && (i + 1 < n || a.last() == Some(&S::Salta(l))))) else { break };
            // El final del ámbito de una variable `<close>` no puede quedar dentro de una rama.
            if c[i + 1..].iter().any(|s| matches!(s, S::Cierra(_))) {
                break;
            }
            let cola = c.split_off(i + 1);
            let Some(S::Si(k, mut a, _)) = c.pop() else { return };
            if a.last() == Some(&S::Salta(l)) {
                a.pop();
                self.refs[l as usize] -= 1;
            }
            let s = if a.is_empty() { S::Si(niega(k), cola, a) } else { S::Si(k, a, cola) };
            self.mete(&mut c, s);
        }
        if self.refs[l as usize] > 0 {
            // El bloque empieza en la primera sentencia que salta a su final.
            let c2 = c.split_off(primera_que_salta(&c, l, self.refs[l as usize]));
            if out.is_empty() {
                *out = c;
            } else {
                c.into_iter().for_each(|s| self.mete(out, s));
            }
            self.mete(out, S::Bloque(l, c2));
        } else if out.is_empty() {
            *out = c;
        } else {
            c.into_iter().for_each(|s| self.mete(out, s));
        }
    }

    /// Quita los saltos finales a `l` cuando `l` es justo lo que sigue.
    fn recorta(&mut self, mut c: Vec<S>, l: L) -> Vec<S> {
        match c.last() {
            Some(S::Salta(m)) if *m == l => {
                c.pop();
                self.refs[l as usize] -= 1;
                self.recorta(c, l)
            }
            Some(S::Si(..)) => {
                if let Some(S::Si(k, a, z)) = c.pop() {
                    let (a, z) = (self.recorta(a, l), self.recorta(z, l));
                    self.mete(&mut c, S::Si(k, a, z));
                }
                c
            }
            _ => c,
        }
    }

    fn mete(&mut self, out: &mut Vec<S>, mut s: S) {
        // Las dos ramas acaban en el mismo salto.
        if let S::Si(_, a, z) = &mut s
            && let (Some(S::Salta(l)), Some(S::Salta(m))) = (a.last(), z.last())
            && l == m
        {
            let l = *l;
            a.pop();
            z.pop();
            self.refs[l as usize] -= 1;
            self.mete(out, s);
            out.push(S::Salta(l));
            return;
        }
        loop {
            s = self.simplifica(s);
            // Una asignación ajena que se evalúa la primera es una sentencia anterior.
            if let S::Pon(r, x, _) = &mut s
                && let Some(p) = primera(x, *r)
            {
                self.mete(out, p);
                self.usos[primera_var(x) as usize] += 1;
                continue;
            }
            match self.une(out, s) {
                Ok(t) => s = t,
                Err(t) => {
                    out.push(t);
                    return;
                }
            }
        }
    }

    /// Reglas que miran solo la sentencia.
    fn simplifica(&mut self, s: S) -> S {
        let S::Si(k, mut a, mut z) = s else { return s };
        if a.is_empty() && !z.is_empty() {
            return self.simplifica(S::Si(niega(k), z, a));
        }
        // `if x then if y then … end end`
        if z.is_empty()
            && let [S::Si(_, _, w)] = &a[..]
            && w.is_empty()
            && let Some(S::Si(q, a, _)) = a.pop()
        {
            return self.simplifica(S::Si(E::Ylog(b(k), b(q)), a, z));
        }
        // `if v then r = v; salta` → condición que asigna `r` cuando salta.
        if z.is_empty()
            && let [S::Pon(r, x @ E::Var(v), pc), S::Salta(_)] = &a[..]
            && (k == *x || matches!(&k, E::No(n) if **n == *x))
            && (!self.vars[*r as usize].capt || self.naciendo(*r, *pc))
        {
            let (r, v) = (*r, *v);
            self.usos[v as usize] -= 1;
            a.remove(0);
            let no = matches!(k, E::No(_));
            let e = E::Asig(r, b(E::Var(v)), Some(!no));
            return S::Si(if no { E::No(b(e)) } else { e }, a, z);
        }
        // Las dos ramas dan valor a la misma variable, o una la da la propia condición.
        let (r, pc) = match (&a[..], &z[..]) {
            ([S::Pon(r, _, pc)], [S::Pon(q, ..)]) if r == q => (*r, *pc),
            ([S::Pon(r, _, pc)], []) => (*r, *pc),
            _ => return S::Si(k, a, z),
        };
        // Con la variable ya nacida, solo si el bytecode delata un `and` u `or`.
        if !self.naciendo(r, pc) && !decide(&k, r) || self.vars[r as usize].capt && self.vars[r as usize].ini <= pc {
            return S::Si(k, a, z);
        }
        let toma = |v: &mut Vec<S>| if let Some(S::Pon(_, x, _)) = v.pop() { Some(x) } else { None };
        let (x, y) = (toma(&mut a), toma(&mut z));
        if let Some(e) = valor(&k, r, x.as_ref(), y.as_ref()) {
            let antes = [Some(&k), x.as_ref(), y.as_ref()];
            antes.iter().flatten().for_each(|e| self.cuenta_e(e, -1));
            self.defs[r as usize] = self.defs[r as usize].wrapping_sub(x.is_some() as u32 + y.is_some() as u32);
            self.cuenta_e(&e, 1);
            self.defs[r as usize] = self.defs[r as usize].wrapping_add(1);
            return S::Pon(r, e, pc);
        }
        let vuelve = |e: Option<E>| e.map(|x| S::Pon(r, x, pc)).into_iter().collect::<Vec<S>>();
        let (a, z) = (vuelve(x), vuelve(y));
        S::Si(k, a, z)
    }

    /// Reglas entre la última sentencia y la nueva. `Err` devuelve la que no se pudo unir.
    fn une(&mut self, out: &mut Vec<S>, mut s: S) -> Result<S, S> {
        match out.last_mut() {
            Some(S::Pon(t, x, _)) if self.temporal(*t) => {
                let t = *t;
                // Elemento de una lista cuya tabla sigue en construcción.
                if let Some(s) = self.tabla(out, &mut s) {
                    return s;
                }
                let Some(S::Pon(_, x, _)) = out.last_mut() else { return Err(s) };
                let mut bien = false;
                let mut previas = false;
                for e in s.exs() {
                    if let Some(l) = lugar(e, t) {
                        bien = l.limpio && !(previas && (x.impura() || self.compartida(x))) && !(l.tras_llamada && matches!(x, E::Var(_)));
                        bien |= x.cte() && !matches!(e, E::Fn(..));
                        break;
                    }
                    previas |= e.impura();
                }
                // Las comparaciones se compilan a veces con los operandos cambiados.
                if !bien && self.gira(&mut s, t) {
                    return Ok(s);
                }
                if bien && x.cabe(4000) {
                    let mut x = x.toma();
                    out.pop();
                    for e in s.exs_mut() {
                        if cambia(e, t, &mut x) {
                            break;
                        }
                    }
                    self.usos[t as usize] = 0;
                    self.defs[t as usize] = 0;
                    return Ok(s);
                }
                Err(s)
            }
            Some(S::Pon(t, _, pc)) => {
                let (t, pc) = (*t, *pc);
                if let Some(s) = self.tabla(out, &mut s) {
                    return s;
                }
                let Some(S::Pon(_, x, _)) = out.last_mut() else { return Err(s) };
                // `r = c; if r then salta` → condición que asigna, por si forma un `and` u `or`.
                if let S::Si(k, a, z) = &mut s
                    && z.is_empty()
                    && matches!(a[..], [S::Salta(_)])
                    && self.naciendo(t, pc.saturating_add(1))
                    && !x.usa(t)
                {
                    let neg = match k {
                        E::Var(v) if *v == t => false,
                        E::No(n) if **n == E::Var(t) => true,
                        _ => return Err(s),
                    };
                    let e = E::Asig(t, b(x.toma()), None);
                    out.pop();
                    self.usos[t as usize] -= 1;
                    *k = if neg { E::No(b(e)) } else { e };
                    return Ok(s);
                }
                Err(s)
            }
            Some(S::Metodo(f, o, x, n)) => {
                let (f, o) = (*f, *o);
                if !(self.unico(f) && self.unico(o)) {
                    return Err(s);
                }
                let mut hecho = false;
                let mut limpio = true;
                for e in s.exs_mut() {
                    if metodo(e, f, o, x, n, &mut limpio) {
                        hecho = true;
                        break;
                    }
                    limpio &= !e.impura();
                }
                if hecho {
                    out.pop();
                    for v in [f, o] {
                        self.usos[v as usize] = 0;
                        self.defs[v as usize] = 0;
                    }
                    return Ok(s);
                }
                Err(s)
            }
            // Dos guardas seguidas al mismo sitio son una sola.
            Some(S::Si(_, a, z)) if z.is_empty() && matches!(a[..], [S::Salta(_)]) => {
                if let S::Si(_, c, w) = &s
                    && w.is_empty()
                    && c == a
                    && let S::Salta(l) = a[0]
                    && let Some(S::Si(p, a, _)) = out.pop()
                    && let S::Si(q, ..) = s
                {
                    self.refs[l as usize] -= 1;
                    return Ok(S::Si(E::Olog(b(p), b(q)), a, vec![]));
                }
                Err(s)
            }
            // `a, b = f()`: los valores pasan por temporales y se reparten de derecha a izquierda.
            Some(S::PonV(vs, _))
                if let S::Pon(d, E::Var(t), _) = &s
                    && let Some(i) = vs.iter().position(|v| v == t)
                    && self.temporal(*t)
                    && !self.temporal(*d)
                    && vs[i + 1..].iter().all(|v| !self.temporal(*v)) =>
            {
                vs[i] = *d;
                self.usos[*t as usize] = 0;
                self.defs[*t as usize] = 0;
                // Ya está dicho: la sentencia que sigue es la propia asignación múltiple.
                out.pop().ok_or(s)
            }
            // `for k, v in f()`: los valores de control vienen de una sola expresión.
            Some(S::PonV(vs, x)) => {
                if let S::ParaG(_, _, e, _) = &mut s
                    && e.len() >= vs.len()
                    && e[e.len() - vs.len()..].iter().zip(vs.iter()).all(|(e, v)| *e == E::Var(*v))
                    && vs.iter().all(|v| self.temporal(*v))
                {
                    let n = e.len() - vs.len();
                    e.truncate(n);
                    e.push(E::Todos(b(x.toma())));
                    for v in vs.iter() {
                        self.usos[*v as usize] = 0;
                        self.defs[*v as usize] = 0;
                    }
                    out.pop();
                    return Ok(s);
                }
                Err(s)
            }
            _ => Err(s),
        }
    }

    /// Lee una variable que otra función puede cambiar.
    fn compartida(&self, x: &E) -> bool {
        let mut si = false;
        x.vars(&mut |v| si |= self.vars[v as usize].capt);
        si
    }

    fn unico(&self, v: V) -> bool {
        self.temporal(v)
    }

    /// `b < a`, con `a` calculada antes que `b`, es `a > b`.
    fn gira(&self, s: &mut S, t: V) -> bool {
        fn f(e: &mut E, t: V) -> bool {
            if let E::Bin(o @ (Bo::Me | Bo::MeI | Bo::Ma | Bo::MaI), x, y) = e
                && **y == E::Var(t)
                && x.impura()
            {
                *o = match o {
                    Bo::Me => Bo::Ma,
                    Bo::MeI => Bo::MaI,
                    Bo::Ma => Bo::Me,
                    _ => Bo::MeI,
                };
                std::mem::swap(x, y);
                return true;
            }
            e.hijos_mut().into_iter().any(|h| f(h, t))
        }
        s.exs_mut().into_iter().any(|e| f(e, t))
    }

    /// Escrituras en una tabla recién creada: forman parte de su constructor.
    fn tabla(&mut self, out: &mut Vec<S>, s: &mut S) -> Option<Result<S, S>> {
        let (t, pc) = match s {
            S::PonInd(E::Var(t), _, _, pc) => (*t, *pc),
            S::Lista(t, ..) => (*t, 0),
            _ => return None,
        };
        // Entre la tabla y la escritura solo puede haber elementos posicionales en espera.
        let mut i = out.len();
        let reg = self.vars[t as usize].reg;
        loop {
            i = i.checked_sub(1)?;
            match &out[i] {
                S::Pon(v, E::Tab(_), _) if *v == t => break,
                S::Pon(v, ..) if self.listas[t as usize] && !self.jit && self.temporal(*v) && self.vars[*v as usize].reg > reg => {}
                _ => return None,
            }
        }
        if !self.naciendo(t, pc) || self.vars[t as usize].capt && out.len() - i > 1 {
            return None;
        }
        if s.exs().into_iter().skip(matches!(s, S::PonInd(..)) as usize).any(|e| e.usa(t)) {
            return None;
        }
        let esperan: Vec<S> = out.drain(i + 1..).collect();
        // Los valores de la propia sentencia no son elementos en espera.
        let suyos = |v: V| s.exs().into_iter().any(|e| e.usa(v));
        if matches!(s, S::PonInd(..)) && esperan.iter().any(|x| matches!(x, S::Pon(v, ..) if suyos(*v))) {
            out.extend(esperan);
            return None;
        }
        if let S::Lista(_, _, vals) = s {
            // Los que esperan han de ser, en orden, los primeros de la lista; si no, aún faltan valores por juntar.
            let Some(S::Pon(_, E::Tab(items), _)) = out.last() else { return None };
            let antes = items.iter().filter_map(|i| if let Item::Pos(_, w) = i { *w } else { None });
            let todos: Vec<V> = antes.chain(esperan.iter().flat_map(|x| x.pone())).collect();
            if todos.len() > vals.len() || todos.iter().zip(vals.iter()).any(|(v, e)| *e != E::Var(*v)) {
                out.extend(esperan);
                return None;
            }
        }
        if let (true, S::Lista(_, ini, _), Some(S::Pon(_, E::Tab(items), _))) = (self.jit, &*s, out.last_mut()) {
            // En la plantilla había índices explícitos que la lista vuelve a escribir.
            let pos: Vec<usize> = (0..items.len()).filter(|i| matches!(items[*i], Item::Pos(..))).collect();
            let sobran = pos.get((*ini - 1).max(0) as usize..).unwrap_or(&[]);
            if pos.len() < (*ini - 1).max(0) as usize || sobran.iter().any(|i| !matches!(&items[*i], Item::Pos(e, _) if e.cte())) {
                return None;
            }
            for (n, i) in (*ini..).zip(sobran) {
                if let Item::Pos(e, _) = &mut items[*i] {
                    items[*i] = Item::Par(E::num(n as f64), e.toma());
                }
            }
        }
        // LuaJIT adelanta los campos constantes a la plantilla: uno que repite clave ha de ir fuera.
        if let (true, S::PonInd(_, k, x, _), Some(S::Pon(_, E::Tab(items), _))) = (self.jit, &*s, out.last())
            && x.cte()
            && (items.iter().any(|i| matches!(i, Item::Par(q, e) if q == k && !e.cte()))
                || items.iter().filter(|i| matches!(i, Item::Pos(..))).zip(1..).any(|(i, n)| *k == E::num(n as f64) && matches!(i, Item::Pos(e, _) if !e.cte())))
        {
            return None;
        }
        let Some(S::Pon(_, E::Tab(items), _)) = out.last_mut() else { return None };
        for x in esperan {
            if let S::Pon(v, e, _) = x {
                items.push(Item::Pos(e, Some(v)));
            }
        }
        self.usos[t as usize] -= 1;
        match std::mem::replace(s, S::Rompe) {
            S::PonInd(_, k, v, _) => jit_o_par(items, k, v, self.jit),
            S::Lista(_, ini, vals) => {
                let hechos = items.iter().filter(|i| matches!(i, Item::Pos(_, None))).count() as i64;
                let mut espera = vec![];
                for i in items.iter_mut() {
                    if let Item::Pos(_, w @ Some(_)) = i {
                        espera.extend(w.take());
                    }
                }
                if ini != hechos + 1 {
                    self.falla("constructor de tabla incoherente");
                    return Some(Err(S::Rompe));
                }
                for v in &espera {
                    self.usos[*v as usize] = 0;
                    self.defs[*v as usize] = 0;
                }
                items.extend(vals.into_iter().skip(espera.len()).map(|e| Item::Pos(e, None)));
            }
            _ => {}
        }
        // La tabla vuelve a ser la sentencia en curso.
        out.pop().map(Ok)
    }
}

/// `t[k] = v` dentro del constructor.
fn jit_o_par(items: &mut Vec<Item>, k: E, v: E, jit: bool) {
    // LuaJIT escribe los elementos posicionales con su índice.
    if jit && let E::Num(n) = k {
        let i = f64::from_bits(n);
        let pos: Vec<usize> = items.iter().enumerate().filter(|(_, i)| matches!(i, Item::Pos(..))).map(|x| x.0).collect();
        if i == pos.len() as f64 + 1.0 {
            items.push(Item::Pos(v, None));
            return;
        }
        if i >= 1.0 && i <= pos.len() as f64 {
            let j = pos[i as usize - 1];
            if matches!(items[j], Item::Pos(E::Nil, None)) && items[j + 1..].iter().all(|x| match x {
                Item::Pos(e, _) => e.cte(),
                Item::Par(a, e) => a.cte() && e.cte(),
            }) {
                items[j] = Item::Pos(v, None);
                return;
            }
        }
    }
    items.push(Item::Par(k, v));
}

fn metodo(e: &mut E, f: V, o: V, x: &mut E, n: &Texto, limpio: &mut bool) -> bool {
    if let E::Llama(g, a) = e
        && **g == E::Var(f)
    {
        if !*limpio || a.first() != Some(&E::Var(o)) {
            return false;
        }
        a.remove(0);
        let a = std::mem::take(a);
        *e = E::Met(b(x.toma()), n.clone(), a);
        return true;
    }
    let perezosa = matches!(e, E::Ylog(..) | E::Olog(..));
    for (i, h) in e.hijos_mut().into_iter().enumerate() {
        if i > 0 && perezosa {
            *limpio = false;
        }
        if metodo(h, f, o, x, n, limpio) {
            return true;
        }
        *limpio &= !h.impura();
    }
    false
}
