//! De bloques con etiquetas a `if`, `while`, `do`, `switch`, `break` y `continue`.
//!
//! 1. `junta`: absorbe el código que sigue a un bloque en la única rama que salta a él.
//! 2. `resuelve`: cada salto pasa a `break`, `continue`, `return`, nada o `goto`.
//! 3. `pule`: forma los bucles y simplifica las condiciones.
//! 4. `variables`: quita copias intermedias.

use crate::ir::*;
use std::collections::HashMap;

const HONDO_IF: u32 = 24;

pub fn limpia(cuerpo: Vec<S>, etiquetas: u32, vacia: bool, params: usize) -> Vec<S> {
    let mut a = Junta { refs: vec![0; etiquetas as usize] };
    a.cuenta(&cuerpo);
    let cuerpo = a.lista(cuerpo, None);
    let mut r = Resuelve { punto: vec![0; a.refs.len()], usado: vec![false], vacia };
    let cuerpo = r.lista(cuerpo, Ctx { sig: 0, brk: None, cont: None, hondo: 0 });
    let cuerpo = (0..4).fold(cuerpo, |c, _| colas(c));
    let cuerpo = pule(cuerpo);
    variables(cuerpo, params)
}

// ---------- 1. Absorción ----------

struct Junta {
    refs: Vec<u32>,
}

impl Junta {
    fn cuenta(&mut self, v: &[S]) {
        for s in v {
            match s {
                S::Salta(l) => self.refs[*l as usize] += 1,
                S::Si(_, a, b) => {
                    self.cuenta(a);
                    self.cuenta(b);
                }
                S::Bloque(_, a) | S::Bucle(_, a) => self.cuenta(a),
                S::Conmuta(_, c) => c.iter().for_each(|c| self.cuenta(&c.cuerpo)),
                _ => {}
            }
        }
    }

    fn termina(&self, v: &[S]) -> bool {
        match v.last() {
            Some(S::Salta(_) | S::Retorna(_) | S::Trampa) => true,
            Some(S::Si(_, a, b)) => self.termina(a) && self.termina(b),
            Some(S::Bloque(l, a)) => self.refs[*l as usize] == 0 && self.termina(a),
            Some(S::Bucle(_, a)) => self.termina(a),
            Some(S::Conmuta(_, c)) => c.iter().all(|c| c.cae || self.termina(&c.cuerpo)),
            _ => false,
        }
    }

    fn olvida(&mut self, v: &[S]) {
        for s in v {
            match s {
                S::Salta(l) => self.refs[*l as usize] -= 1,
                S::Si(_, a, b) => {
                    self.olvida(a);
                    self.olvida(b);
                }
                S::Bloque(_, a) | S::Bucle(_, a) => self.olvida(a),
                S::Conmuta(_, c) => c.iter().for_each(|c| self.olvida(&c.cuerpo)),
                _ => {}
            }
        }
    }

    /// `propia`: etiqueta cuyo punto es el final de esta lista.
    fn lista(&mut self, v: Vec<S>, propia: Option<L>) -> Vec<S> {
        let mut nueva = None;
        let mut out: Vec<S> = vec![];
        let mut resto = std::collections::VecDeque::from(v);
        while let Some(s) = resto.pop_front() {
            let s = match s {
                S::Si(c, a, b) => {
                    let (a, b) = (self.lista(a, None), self.lista(b, None));
                    S::Si(condicion(c), a, b)
                }
                S::Bucle(l, a) => S::Bucle(l, self.lista(a, None)),
                S::Conmuta(x, c) => S::Conmuta(x, c.into_iter().map(|mut c| {
                    c.cuerpo = self.lista(c.cuerpo, None);
                    c
                }).collect()),
                S::Bloque(l, b) => {
                    let mut b = self.lista(b, Some(l));
                    // Un salto al final del propio bloque, en su última posición, sobra.
                    if b.last() == Some(&S::Salta(l)) {
                        b.pop();
                        self.refs[l as usize] -= 1;
                    }
                    if self.refs[l as usize] == 0 {
                        out.extend(b);
                        if self.termina(&out) {
                            let r: Vec<S> = resto.drain(..).collect();
                            self.olvida(&r);
                        }
                        continue;
                    }
                    if !resto.is_empty() && self.termina(&b) {
                        let donde = self.unico(&b, l);
                        if let Some(d) = donde {
                            let r: Vec<S> = resto.drain(..).collect();
                            let mut r = self.lista(r, None);
                            if !self.termina(&r) {
                                let e = propia.or(nueva).unwrap_or_else(|| {
                                    self.refs.push(0);
                                    self.refs.len() as u32 - 1
                                });
                                if propia.is_none() {
                                    nueva = Some(e);
                                }
                                self.refs[e as usize] += 1;
                                r.push(S::Salta(e));
                            }
                            self.absorbe(&mut b, l, d, r);
                            out.extend(b);
                            continue;
                        }
                    }
                    if let Some(i) = self.guarda(&b, l) {
                        let cola = b.split_off(i + 1);
                        if let Some(S::Si(c, _, _)) = b.pop() {
                            self.refs[l as usize] -= 1;
                            b.push(S::Si(niega(c), cola, vec![]));
                        }
                        out.extend(b);
                        continue;
                    }
                    S::Bloque(l, b)
                }
                s => s,
            };
            // Dos guardas seguidas al mismo sitio son una sola.
            if let (Some(S::Si(_, a, b)), S::Si(_, c, d)) = (out.last(), &s)
                && a.len() == 1
                && a == c
                && b.is_empty()
                && d.is_empty()
                && let S::Salta(l) = a[0]
                && let Some(S::Si(x, a, _)) = out.pop()
                && let S::Si(y, ..) = s
            {
                self.refs[l as usize] -= 1;
                out.push(S::Si(Ex::OLog(Box::new(x), Box::new(y)), a, vec![]));
                continue;
            }
            out.push(s);
            if self.termina(&out) {
                let r: Vec<S> = resto.drain(..).collect();
                self.olvida(&r);
            }
        }
        match nueva {
            Some(e) => vec![S::Bloque(e, out)],
            None => out,
        }
    }

    /// Guarda `if (c) salta l` cuya cola llega al mismo sitio.
    fn guarda(&self, b: &[S], l: L) -> Option<usize> {
        if self.refs[l as usize] != 1 {
            return None;
        }
        b.iter().position(|s| matches!(s, S::Si(_, a, b) if b.is_empty() && matches!(a[..], [S::Salta(k)] if k == l)))
    }

    /// Lugar del único salto a `l` que puede recibir el código siguiente.
    fn unico(&self, b: &[S], l: L) -> Option<Lugar> {
        let n = self.refs[l as usize];
        if let Some(S::Conmuta(_, casos)) = b.last() {
            let puro = casos.iter().position(|c| c.cuerpo[..] == [S::Salta(l)] && !c.cae)?;
            if puro > 0 && casos[puro - 1].cae {
                return None;
            }
            let caen: Vec<usize> = casos.iter().enumerate().filter(|(i, c)| *i != puro && !c.cae && c.cuerpo.last() == Some(&S::Salta(l))).map(|x| x.0).collect();
            return match (n, &caen[..]) {
                (1, []) => Some(Lugar::Caso(puro, None)),
                (2, [q]) => Some(Lugar::Caso(puro, Some(*q))),
                _ => None,
            };
        }
        if n != 1 {
            return None;
        }
        b.iter().position(|s| matches!(s, S::Si(_, a, b) if b.is_empty() && a.last() == Some(&S::Salta(l)))).map(Lugar::Si)
    }

    fn absorbe(&mut self, b: &mut Vec<S>, l: L, d: Lugar, r: Vec<S>) {
        match d {
            Lugar::Caso(puro, cae) => {
                let Some(S::Conmuta(_, casos)) = b.last_mut() else { return };
                self.refs[l as usize] -= 1;
                casos[puro].cuerpo = r;
                if let Some(q) = cae {
                    self.refs[l as usize] -= 1;
                    casos[q].cuerpo.pop();
                    casos[q].cae = true;
                    let c = casos.remove(puro);
                    casos.insert(if puro < q { q } else { q + 1 }, c);
                }
            }
            Lugar::Si(i) => {
                let cola = b.split_off(i + 1);
                let Some(S::Si(c, mut a, _)) = b.pop() else { return };
                self.refs[l as usize] -= 1;
                a.pop();
                let s = if a.is_empty() { S::Si(niega(c), cola, r) } else {
                    a.extend(r);
                    S::Si(c, a, cola)
                };
                b.push(s);
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Lugar {
    /// Caso que recibe el código y caso que cae en él.
    Caso(usize, Option<usize>),
    Si(usize),
}

// ---------- 2. Saltos ----------

type P = u32;

#[derive(Clone, Copy)]
struct Ctx {
    /// Punto al que se llega por el final de la lista.
    sig: P,
    brk: Option<P>,
    cont: Option<P>,
    hondo: u32,
}

/// El punto 0 es el final de la función.
struct Resuelve {
    punto: Vec<P>,
    usado: Vec<bool>,
    vacia: bool,
}

impl Resuelve {
    fn nuevo(&mut self) -> P {
        self.usado.push(false);
        self.usado.len() as u32 - 1
    }

    fn salto(&mut self, p: P, c: Ctx) -> Option<S> {
        if p == c.sig {
            return None;
        }
        Some(if c.brk == Some(p) {
            S::Rompe
        } else if c.cont == Some(p) {
            S::Continua
        } else if p == 0 && self.vacia {
            S::Retorna(vec![])
        } else {
            self.usado[p as usize] = true;
            S::Salta(p)
        })
    }

    fn lista(&mut self, v: Vec<S>, c: Ctx) -> Vec<S> {
        let mut out = vec![];
        let mut resto = std::collections::VecDeque::from(v);
        while let Some(s) = resto.pop_front() {
            let fin = resto.is_empty();
            // `if (c) { …; salta al final } resto` es `if (c) { … } else { resto }`.
            if let S::Si(_, a, b) = &s
                && !fin
                && b.is_empty()
                && c.hondo < HONDO_IF
                && let Some(S::Salta(l)) = a.last()
                && self.punto[*l as usize] == c.sig
                && c.brk != Some(c.sig)
                && c.cont != Some(c.sig)
                && !(c.sig == 0 && self.vacia)
                && let S::Si(x, a, _) = s
            {
                let r = resto.drain(..).collect();
                let c = Ctx { hondo: c.hondo + 1, ..c };
                let (a, r) = (self.lista(a, c), self.lista(r, c));
                out.push(S::Si(x, a, r));
                break;
            }
            let f = if fin { c.sig } else { self.nuevo() };
            let d = Ctx { sig: f, ..c };
            match s {
                S::Salta(l) => out.extend(self.salto(self.punto[l as usize], d)),
                S::Bloque(l, b) => {
                    self.punto[l as usize] = f;
                    out.extend(self.lista(b, d));
                }
                S::Si(x, a, b) => {
                    let (a, b) = (self.lista(a, d), self.lista(b, d));
                    out.push(S::Si(x, a, b));
                }
                S::Bucle(l, mut b) => {
                    let p = self.nuevo();
                    self.punto[l as usize] = p;
                    if !acaba(&b) {
                        self.punto.push(f);
                        b.push(S::Salta(self.punto.len() as u32 - 1));
                    }
                    let mut b = self.lista(b, Ctx { sig: p, brk: Some(f), cont: Some(p), hondo: c.hondo });
                    self.etiqueta(p, &mut b);
                    out.push(S::Siempre(b));
                }
                S::Conmuta(x, casos) => {
                    let mut v = vec![];
                    for mut k in casos {
                        let q = if k.cae { self.nuevo() } else { f };
                        k.cuerpo = self.lista(k.cuerpo, Ctx { sig: q, brk: Some(f), ..c });
                        if k.cae {
                            self.etiqueta(q, &mut k.cuerpo);
                        }
                        v.push(k);
                    }
                    out.push(S::Conmuta(x, v));
                }
                s => out.push(s),
            }
            if !fin {
                self.etiqueta(f, &mut out);
            }
        }
        out
    }

    fn etiqueta(&self, p: P, v: &mut Vec<S>) {
        if self.usado[p as usize] {
            v.push(S::Etiqueta(p));
        }
    }
}

/// Como `Junta::termina`, cuando ya no quedan bloques sin saltos.
fn acaba(v: &[S]) -> bool {
    match v.last() {
        Some(S::Salta(_) | S::Retorna(_) | S::Trampa) => true,
        Some(S::Si(_, a, b)) => acaba(a) && acaba(b),
        Some(S::Bucle(_, a)) => acaba(a),
        Some(S::Conmuta(_, c)) => c.iter().all(|c| c.cae || acaba(&c.cuerpo)),
        _ => false,
    }
}

/// Un `goto` a un final corto se sustituye por ese final; si es su único origen, se traslada.
fn colas(v: Vec<S>) -> Vec<S> {
    let mut usos = HashMap::new();
    saltos(&v, &mut usos);
    if usos.is_empty() {
        return v;
    }
    let mut finales = HashMap::new();
    busca(&v, &usos, &mut finales);
    let v = pega(v, &finales);
    let mut usos = HashMap::new();
    saltos(&v, &mut usos);
    poda(v, &usos)
}

fn saltos(v: &[S], u: &mut HashMap<L, u32>) {
    for s in v {
        match s {
            S::Salta(l) => *u.entry(*l).or_default() += 1,
            S::Si(_, a, b) => {
                saltos(a, u);
                saltos(b, u);
            }
            S::Siempre(b) => saltos(b, u),
            S::Conmuta(_, c) => c.iter().for_each(|c| saltos(&c.cuerpo, u)),
            _ => {}
        }
    }
}

fn cuantas(v: &[S], tope: usize) -> usize {
    let mut n = 0;
    for s in v {
        n += match s {
            S::Si(_, a, b) => 1 + cuantas(a, tope) + cuantas(b, tope),
            S::Siempre(b) => 1 + cuantas(b, tope),
            S::Conmuta(_, c) => 1 + c.iter().map(|c| cuantas(&c.cuerpo, tope)).sum::<usize>(),
            _ => 1,
        };
        if n > tope {
            break;
        }
    }
    n
}

fn etiquetada(v: &[S]) -> bool {
    v.iter().any(|s| match s {
        S::Etiqueta(_) => true,
        S::Si(_, a, b) => etiquetada(a) || etiquetada(b),
        S::Siempre(b) => etiquetada(b),
        S::Conmuta(_, c) => c.iter().any(|c| etiquetada(&c.cuerpo)),
        _ => false,
    })
}

fn busca(v: &[S], usos: &HashMap<L, u32>, f: &mut HashMap<L, Vec<S>>) {
    for (i, s) in v.iter().enumerate() {
        match s {
            S::Etiqueta(l) => {
                let sola = usos.get(l) == Some(&1) && i > 0 && corta(&v[i - 1..i]);
                let tope = if sola { 60 } else { 4 };
                let mut c: Vec<S> = vec![];
                for s in v[i + 1..].iter().take(tope + 8) {
                    if !matches!(s, S::Etiqueta(_)) {
                        c.push(s.clone());
                    }
                    if corta(&c) || cuantas(&c[c.len().saturating_sub(1)..], tope) > tope {
                        break;
                    }
                }
                if corta(&c) && cuantas(&c, tope) <= tope && !sale(&c, &S::Rompe, false) && !sale(&c, &S::Continua, false) && !etiquetada(&c) {
                    f.insert(*l, c);
                }
            }
            S::Si(_, a, b) => {
                busca(a, usos, f);
                busca(b, usos, f);
            }
            S::Siempre(b) => busca(b, usos, f),
            S::Conmuta(_, c) => c.iter().for_each(|c| busca(&c.cuerpo, usos, f)),
            _ => {}
        }
    }
}

fn pega(v: Vec<S>, f: &HashMap<L, Vec<S>>) -> Vec<S> {
    let mut out = Vec::with_capacity(v.len());
    for s in v {
        match s {
            S::Salta(l) if f.contains_key(&l) => out.extend(f[&l].iter().cloned()),
            s => out.push(dentro(s, &mut |b| pega(b, f))),
        }
    }
    out
}

/// Quita las etiquetas sin saltos y el código al que ya no se llega.
fn poda(v: Vec<S>, usos: &HashMap<L, u32>) -> Vec<S> {
    let mut out: Vec<S> = Vec::with_capacity(v.len());
    let mut muerto = false;
    for s in v {
        if let S::Etiqueta(l) = &s {
            if usos.contains_key(l) {
                muerto = false;
                out.push(s);
            }
            continue;
        }
        if muerto {
            continue;
        }
        out.push(dentro(s, &mut |b| poda(b, usos)));
        muerto = corta(&out[out.len() - 1..]);
    }
    out
}

// ---------- 3. Formas de C ----------

fn corta(v: &[S]) -> bool {
    match v.last() {
        Some(S::Rompe | S::Continua | S::Retorna(_) | S::Trampa | S::Salta(_)) => true,
        Some(S::Si(_, a, b)) => corta(a) && corta(b),
        _ => false,
    }
}

/// ¿Contiene un `break` o `continue` de este mismo nivel de bucle?
fn sale(v: &[S], cual: &S, en_switch: bool) -> bool {
    v.iter().any(|s| match s {
        S::Rompe => !en_switch && *cual == S::Rompe,
        S::Continua => *cual == S::Continua,
        S::Si(_, a, b) => sale(a, cual, en_switch) || sale(b, cual, en_switch),
        S::Conmuta(_, c) => c.iter().any(|c| sale(&c.cuerpo, cual, true)),
        _ => false,
    })
}

fn pule(v: Vec<S>) -> Vec<S> {
    let mut out: Vec<S> = Vec::with_capacity(v.len());
    for s in v {
        match s {
            S::Si(c, a, b) => {
                let (c, a, b) = (condicion(c), pule(a), pule(b));
                si(c, a, b, &mut out);
            }
            S::Siempre(b) => bucle(pule(b), &mut out),
            S::Conmuta(x, casos) => out.push(S::Conmuta(x, casos.into_iter().map(|mut c| {
                c.cuerpo = pule(c.cuerpo);
                c
            }).collect())),
            s => out.push(s),
        }
    }
    out
}

fn si(c: Ex, mut a: Vec<S>, mut b: Vec<S>, out: &mut Vec<S>) {
    match (a.is_empty(), b.is_empty()) {
        (true, true) => {
            // La condición puede fallar o llamar: se conserva.
            out.push(S::Ex(c));
            return;
        }
        (true, false) => return si(niega(c), b, a, out),
        (false, false) => {
            if let ([S::Pon(v, x)], [S::Pon(w, y)]) = (&mut a[..], &mut b[..])
                && v == w
                && talla(x) + talla(y) + talla(&c) < 24
            {
                let x = if *x == Ex::I32(1) && *y == Ex::I32(0) && booleana(&c) { c } else { Ex::Sel(Box::new(c), Box::new(x.toma()), Box::new(y.toma())) };
                out.push(S::Pon(*v, x));
                return;
            }
            if corta(&a) {
                out.push(S::Si(c, a, vec![]));
                out.extend(b);
                return;
            }
            if corta(&b) && b.len() < 4 {
                out.push(S::Si(niega(c), b, vec![]));
                out.extend(a);
                return;
            }
        }
        (false, true) => {
            if let [S::Si(_, _, z)] = &a[..]
                && z.is_empty()
                && let Some(S::Si(d, x, _)) = a.pop()
            {
                out.push(S::Si(Ex::YLog(Box::new(c), Box::new(d)), x, vec![]));
                return;
            }
        }
    }
    out.push(S::Si(c, a, b));
}

fn bucle(mut b: Vec<S>, out: &mut Vec<S>) {
    // `if (c) { …; continue… } break;` → `if (!c) break; …; break;`
    while let [.., S::Si(_, a, z), S::Rompe] = &b[..]
        && z.is_empty()
        && a.last() != Some(&S::Continua)
        && sale(a, &S::Continua, false)
        && !corta(a)
    {
        b.pop();
        let Some(S::Si(c, a, _)) = b.pop() else { break };
        b.push(S::Si(niega(c), vec![S::Rompe], vec![]));
        b.extend(a);
        b.push(S::Rompe);
    }
    // `…; if (c) { a; continue; } z; break;` → `…; if (!c) { z; break; } a;`
    if b.last() == Some(&S::Rompe)
        && let Some(i) = b.iter().rposition(|s| matches!(s, S::Si(_, a, z) if z.is_empty() && a.last() == Some(&S::Continua)))
        && !b[i..].iter().any(|s| matches!(s, S::Etiqueta(_)))
    {
        let z = b.split_off(i + 1);
        if let Some(S::Si(c, mut a, _)) = b.pop() {
            a.pop();
            b.push(S::Si(niega(c), z, vec![]));
            b.extend(a);
        }
    }
    if b.last() == Some(&S::Continua) {
        b.pop();
    }
    // Código que solo se ejecuta al salir: va detrás del bucle.
    let mut tras = vec![];
    if let Some(S::Si(_, a, z)) = b.last_mut()
        && z.is_empty()
        && a.len() > 1
        && a.last() == Some(&S::Rompe)
    {
        let previo: Vec<S> = a.drain(..a.len() - 1).collect();
        let n = b.len() - 1;
        if sale(&b[..n], &S::Rompe, false) || sale(&previo, &S::Rompe, false) || sale(&previo, &S::Continua, false) || previo.iter().any(|s| matches!(s, S::Etiqueta(_))) {
            if let Some(S::Si(_, a, _)) = b.last_mut() {
                a.splice(0..0, previo);
            }
        } else {
            tras = previo;
        }
    }
    let rompe = |s: Option<&S>| matches!(s, Some(S::Si(_, a, z)) if z.is_empty() && a[..] == [S::Rompe]);
    if b.len() > 1 && rompe(b.last()) && !sale(&b, &S::Continua, false) {
        if let Some(S::Si(c, ..)) = b.pop() {
            out.push(S::Hasta(b, condicion(niega(c))));
        }
    } else if rompe(b.first()) {
        if let S::Si(c, ..) = b.remove(0) {
            out.push(S::Mientras(condicion(niega(c)), b));
        }
    } else {
        out.push(S::Siempre(b));
    }
    out.extend(tras);
}

// ---------- 4. Variables ----------

pub fn talla(x: &Ex) -> usize {
    1 + x.hijos().into_iter().map(talla).sum::<usize>()
}

const LEE: u8 = 1;
const FALLA: u8 = 2;
const ESCRIBE: u8 = 4;

fn propio(x: &Ex) -> u8 {
    match x {
        Ex::Glob(..) => LEE,
        Ex::Carga(..) => LEE | FALLA,
        Ex::Llama(..) | Ex::Indirecta(..) => LEE | FALLA | ESCRIBE,
        Ex::Bin(Bo::DivS | Bo::DivU | Bo::RemS | Bo::RemU, _, _, b) if !matches!(**b, Ex::I32(k) if k != 0 && k != -1) && !matches!(**b, Ex::I64(k) if k != 0 && k != -1) => FALLA,
        Ex::Fn(n, ..) => {
            if n.starts_with("w_i") || n.starts_with("w_u") {
                if n.contains("_sat_") { 0 } else { FALLA }
            } else if n.starts_with('(') || n.starts_with("w_ref(") || PURAS.contains(&&**n) {
                0
            } else {
                LEE | FALLA | ESCRIBE
            }
        }
        _ => 0,
    }
}

const PURAS: &[&str] = &[
    "w_clz32", "w_ctz32", "w_popcnt32", "w_rotl32", "w_rotr32", "w_clz64", "w_ctz64", "w_popcnt64", "w_rotl64", "w_rotr64", "fabsf", "ceilf", "floorf", "truncf", "rintf", "sqrtf", "w_min32",
    "w_max32", "copysignf", "fabs", "ceil", "floor", "trunc", "rint", "sqrt", "w_min64", "w_max64", "copysign", "w_bits_f32", "w_bits_f64", "w_f32_bits", "w_f64_bits", "w_nula", "w_es_nula",
];

pub fn efecto(x: &Ex) -> u8 {
    x.hijos().into_iter().fold(propio(x), |a, h| a | efecto(h))
}

/// Efectos de lo que se evalúa junto a `v` sin depender de él, y si `v` puede no evaluarse.
fn entorno(x: &Ex, v: V) -> Option<(u8, bool)> {
    if matches!(x, Ex::Var(w, _) if *w == v) {
        return Some((0, false));
    }
    let h = x.hijos();
    let (i, (mut e, mut p)) = h.iter().enumerate().find_map(|(i, h)| entorno(h, v).map(|r| (i, r)))?;
    for (j, k) in h.iter().enumerate() {
        if j != i {
            e |= efecto(k);
        }
    }
    p |= i > 0 && matches!(x, Ex::Sel(..) | Ex::YLog(..) | Ex::OLog(..));
    Some((e, p))
}

/// Expresiones que la sentencia evalúa una sola vez, antes que nada.
fn directas(s: &mut S) -> Vec<&mut Ex> {
    match s {
        S::Pon(_, x) | S::PonGlob(_, x) | S::Ex(x) | S::Varios(_, x, _) | S::Si(x, ..) | S::Conmuta(x, _) => vec![x],
        S::Guarda(_, p, _, x) => vec![p, x],
        S::Retorna(v) => v.iter_mut().collect(),
        _ => vec![],
    }
}

fn cambia(x: &mut Ex, v: V, por: &Ex) {
    if matches!(x, Ex::Var(w, _) if *w == v) {
        *x = por.clone();
        return;
    }
    x.hijos_mut().into_iter().for_each(|h| cambia(h, v, por));
}

#[derive(Clone, Default)]
pub struct Uso {
    pub defs: u32,
    pub usos: u32,
    pos: u32,
    lista: u32,
    min: u32,
    max: u32,
}

#[derive(Default)]
pub struct Usos {
    locales: Vec<Uso>,
    temps: Vec<Uso>,
    /// Final y última etiqueta de cada lista.
    listas: Vec<(u32, u32)>,
    n: u32,
}

impl Usos {
    pub fn de(v: &[S]) -> Usos {
        let mut u = Usos::default();
        u.lista(v);
        u
    }

    pub fn ve(&self, v: V) -> Option<&Uso> {
        match v {
            V::Local(i) => self.locales.get(i as usize),
            V::Temp(i) => self.temps.get(i as usize),
        }
    }

    fn m(&mut self, v: V) -> &mut Uso {
        let (l, i) = match v {
            V::Local(i) => (&mut self.locales, i as usize),
            V::Temp(i) => (&mut self.temps, i as usize),
        };
        if l.len() <= i {
            l.resize(i + 1, Uso { min: u32::MAX, ..Uso::default() });
        }
        &mut l[i]
    }

    fn ex(&mut self, x: &Ex) {
        if let Ex::Var(v, _) = x {
            let n = self.n;
            let u = self.m(*v);
            u.usos += 1;
            u.min = u.min.min(n);
            u.max = u.max.max(n);
        }
        x.hijos().into_iter().for_each(|h| self.ex(h));
    }

    fn def(&mut self, v: V, lista: u32) {
        let n = self.n;
        let u = self.m(v);
        u.defs += 1;
        u.pos = n;
        u.lista = lista;
    }

    fn lista(&mut self, v: &[S]) {
        let id = self.listas.len();
        self.listas.push((0, 0));
        for s in v {
            self.n += 1;
            match s {
                S::Pon(v, x) => {
                    self.ex(x);
                    self.def(*v, id as u32);
                }
                S::PonGlob(_, x) | S::Ex(x) => self.ex(x),
                S::Guarda(_, p, _, x) => {
                    self.ex(p);
                    self.ex(x);
                }
                S::Varios(t, x, _) => {
                    self.ex(x);
                    t.iter().for_each(|t| self.def(t.0, u32::MAX));
                }
                S::Si(x, a, b) => {
                    self.ex(x);
                    self.lista(a);
                    self.lista(b);
                }
                S::Conmuta(x, c) => {
                    self.ex(x);
                    c.iter().for_each(|c| self.lista(&c.cuerpo));
                }
                S::Mientras(x, b) | S::Hasta(b, x) => {
                    self.ex(x);
                    self.lista(b);
                }
                S::Siempre(b) | S::Bloque(_, b) | S::Bucle(_, b) => self.lista(b),
                S::Retorna(v) => v.iter().for_each(|x| self.ex(x)),
                S::Etiqueta(_) => self.listas[id].1 = self.n,
                S::Salta(_) | S::Trampa | S::Rompe | S::Continua => {}
            }
        }
        self.listas[id].0 = self.n;
    }

    /// ¿Se asigna una vez y se usa solo después, en la misma lista? Entonces puede declararse ahí.
    pub fn declarable(&self, v: V, params: usize) -> bool {
        let Some(u) = self.ve(v) else { return false };
        if u.defs != 1 || u.lista == u32::MAX || matches!(v, V::Local(i) if (i as usize) < params) {
            return false;
        }
        let (fin, etiqueta) = self.listas[u.lista as usize];
        etiqueta < u.pos && (u.usos == 0 || u.min > u.pos && u.max <= fin)
    }
}

fn variables(v: Vec<S>, params: usize) -> Vec<S> {
    // Constantes con nombre propio.
    let u = Usos::de(&v);
    let mut fijas = HashMap::new();
    let v = constantes(v, &u, params, &mut fijas);
    let u = Usos::de(&v);
    inlina(v, &u, params)
}

fn constantes(v: Vec<S>, u: &Usos, params: usize, f: &mut HashMap<V, Ex>) -> Vec<S> {
    let mut out = Vec::with_capacity(v.len());
    for mut s in v {
        if let S::Pon(d, x @ (Ex::I32(_) | Ex::I64(_) | Ex::F32(_) | Ex::F64(_))) = &s
            && u.declarable(*d, params)
        {
            f.insert(*d, x.clone());
            continue;
        }
        if !f.is_empty() {
            for x in directas(&mut s) {
                fija(x, f);
            }
            if let S::Mientras(x, _) | S::Hasta(_, x) = &mut s {
                fija(x, f);
            }
        }
        out.push(dentro(s, &mut |b| constantes(b, u, params, f)));
    }
    out
}

fn fija(x: &mut Ex, f: &HashMap<V, Ex>) {
    if let Ex::Var(v, _) = x {
        if let Some(k) = f.get(v) {
            *x = k.clone();
        }
        return;
    }
    x.hijos_mut().into_iter().for_each(|h| fija(h, f));
}

fn dentro(s: S, f: &mut dyn FnMut(Vec<S>) -> Vec<S>) -> S {
    match s {
        S::Si(c, a, b) => {
            let a = f(a);
            S::Si(c, a, f(b))
        }
        S::Conmuta(x, c) => S::Conmuta(x, c.into_iter().map(|mut c| {
            c.cuerpo = f(c.cuerpo);
            c
        }).collect()),
        S::Mientras(c, b) => S::Mientras(c, f(b)),
        S::Hasta(b, c) => S::Hasta(f(b), c),
        S::Siempre(b) => S::Siempre(f(b)),
        s => s,
    }
}

fn inlina(v: Vec<S>, u: &Usos, params: usize) -> Vec<S> {
    let mut out: Vec<S> = Vec::with_capacity(v.len());
    for s in v {
        let mut s = dentro(s, &mut |b| inlina(b, u, params));
        // Resultado que nadie lee.
        if let S::Pon(d, x) = &mut s
            && u.ve(*d).is_none_or(|u| u.usos == 0)
        {
            if efecto(x) & (FALLA | ESCRIBE) == 0 {
                continue;
            }
            s = S::Ex(x.toma());
        }
        if matches!(&s, S::Ex(x) if efecto(x) & (FALLA | ESCRIBE) == 0) {
            continue;
        }
        while let Some(S::Pon(d, x)) = out.last() {
            let d = *d;
            if u.ve(d).is_none_or(|u| u.usos != 1) || !u.declarable(d, params) {
                break;
            }
            let (ex, tx) = (efecto(x), talla(x));
            let guarda = matches!(s, S::Guarda(..));
            let mut ds = directas(&mut s);
            let mut total = 0;
            let mut lugar = None;
            let mut otros = 0;
            for (i, y) in ds.iter().enumerate() {
                total += talla(y);
                match entorno(y, d) {
                    Some(e) => lugar = Some((i, e)),
                    None => otros |= efecto(y),
                }
            }
            let Some((i, (e, perezosa))) = lugar else { break };
            let e = e | otros;
            let choca = ex & ESCRIBE != 0 && (e != 0 || guarda) || e & ESCRIBE != 0 && ex != 0 || perezosa && ex & (FALLA | ESCRIBE) != 0;
            if choca || tx + total > 40 {
                break;
            }
            let Some(S::Pon(_, x)) = out.pop() else { break };
            cambia(ds[i], d, &x);
        }
        if let S::Si(c, ..) = &mut s {
            *c = condicion(c.toma());
        }
        out.push(s);
    }
    out
}
