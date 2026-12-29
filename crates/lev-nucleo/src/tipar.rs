//! Reescribe el C con los tipos recuperados: campos (`p->campo`), elementos (`v[i]`) y bucles `for`.
//! No decide si el resultado es correcto: quien lo pide vuelve a comparar la función y, si no iguala a la
//! de partida, se queda con esta.
use crate::c::{tipo, Dest, FuncionC, E, S, Ty};
use crate::ir::{masc, signo, B, U};
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// Un campo de una estructura.
pub struct Campo {
    pub desp: u64,
    pub nombre: Arc<str>,
    /// `None`: puntero.
    pub t: Option<Ty>,
    /// Estructura a la que apunta.
    pub apunta: Option<usize>,
}
pub struct Estructura {
    /// Con su palabra clave: `struct cuenta`.
    pub nombre: Arc<str>,
    /// Ordenados por desplazamiento.
    pub campos: Vec<Campo>,
}
/// Lo que se sabe de los punteros que cruzan funciones.
#[derive(Default)]
pub struct Tipos {
    pub estructuras: Vec<Estructura>,
    /// (función, parámetro) -> estructura a la que apunta.
    pub params: FxHashMap<(u64, usize), usize>,
    /// Función -> estructura a la que apunta lo que devuelve.
    pub retornos: FxHashMap<u64, usize>,
    /// (dato, si se trata de lo que contiene y no de su dirección) -> estructura a la que apunta.
    pub globales: FxHashMap<(u64, bool), usize>,
    /// (función, parámetro) -> elementos a los que apunta, dicho por el usuario. Manda sobre lo deducido.
    pub elementos: FxHashMap<(u64, usize), Ty>,
}
const N64: Ty = Ty::N(64);

/// La función reescrita, o `None` si no hay nada que cambiar. `para`: también los bucles.
pub fn tipar(f: &FuncionC, dir: u64, ts: &Tipos, para: bool) -> Option<FuncionC> {
    let mut r = f.clone();
    let mut t = Tipador { ts, var: FxHashMap::default(), esc: FxHashMap::default(), hecho: 0 };
    if !f.variadica {
        t.deduce(f, dir);
        t.escalares(f);
        for (k, (n, _)) in f.params.iter().enumerate() {
            if let Some(x) = ts.elementos.get(&(dir, k)) && matches!(t.var.get(n), Some(A::Otro)) { t.esc.insert(n.clone(), *x); t.hecho += 1 }
        }
    }
    r.cuerpo.iter_mut().for_each(|s| t.sentencia(s));
    if para { t.hecho += bucles(&mut r.cuerpo) }
    // Solo se declara como puntero lo que se usa como tal.
    r.punteros = f.params.iter().chain(&f.vars).filter_map(|(n, _)| Some((n.clone(), t.de_var(n)?))).collect();
    (t.hecho > 0).then_some(r)
}

/// A qué apunta una expresión mientras se deduce.
#[derive(Clone, Copy, PartialEq, Debug)]
enum A {
    /// Aún no se ha visto nada, o solo ceros.
    Nada,
    Est(usize),
    Otro,
}
fn junta(a: A, b: A) -> A {
    match (a, b) {
        (A::Nada, x) | (x, A::Nada) => x,
        (x, y) if x == y => x,
        _ => A::Otro,
    }
}

struct Tipador<'a> {
    ts: &'a Tipos,
    /// Variables que apuntan a una estructura.
    var: FxHashMap<String, A>,
    /// Variables que apuntan a escalares.
    esc: FxHashMap<String, Ty>,
    hecho: usize,
}

fn numero(e: &E) -> Option<i64> {
    match e { E::Num(v, t) if matches!(t, Ty::I(64) | Ty::N(64)) => Some(*v as i64), _ => None }
}
fn entero(t: Ty) -> bool {
    matches!(t, Ty::I(_) | Ty::N(_))
}
/// Quita las conversiones que no cambian los 64 bits.
fn pelar(e: &E) -> &E {
    match e {
        E::Cast(t, x) if t.bits() == 64 && entero(*t) && tipo(x).bits() == 64 && entero(tipo(x)) => pelar(x),
        E::Apunta(x, _) => pelar(x),
        _ => e,
    }
}
/// Sumandos de una dirección y la constante.
fn sumandos<'e>(e: &'e E, v: &mut Vec<&'e E>, k: &mut i64) {
    let e = pelar(e);
    match e {
        E::Bin(B::Add, t, a, b) if t.bits() == 64 && entero(*t) => { sumandos(a, v, k); sumandos(b, v, k) }
        E::Bin(B::Sub, t, a, b) if t.bits() == 64 && entero(*t) && numero(b).is_some() => { sumandos(a, v, k); *k = k.wrapping_sub(numero(b).unwrap_or(0)) }
        E::Num(..) if numero(e).is_some() => *k = k.wrapping_add(numero(e).unwrap_or(0)),
        _ => v.push(e),
    }
}
/// `x` y por cuánto se multiplica. El índice se queda con su tipo: C lo extiende igual.
fn escalado(e: &E) -> (E, u64) {
    let e = pelar(e);
    let (x, m) = match e {
        E::Bin(B::Shl, t, a, b) if t.bits() == 64 => match &**b { E::Num(k, _) if *k < 4 => (&**a, 1u64 << k), _ => (e, 1) },
        E::Bin(B::Mul, t, a, b) if t.bits() == 64 && entero(*t) => match numero(b) { Some(k) if k > 0 => (&**a, k as u64), _ => (e, 1) },
        _ => (e, 1),
    };
    let x = pelar(x);
    // (int64_t)i con i de menos bits: el propio índice se extiende así.
    let x = match x { E::Cast(t, y) if t.bits() == 64 && entero(*t) && entero(tipo(y)) => &**y, x => x };
    (x.clone(), m)
}

/// Aplica `f` a cada expresión de la sentencia, sin entrar en las de sus bloques.
fn expresiones<'e>(s: &'e S, f: &mut dyn FnMut(&'e E)) {
    match s {
        S::Asigna(_, _, e, _) | S::Retorna(Some(e)) | S::Si(e, ..) | S::Mientras(e, _) | S::Hasta(_, e) | S::Conmuta(e, ..) | S::Para(_, e, ..) => f(e),
        S::Guarda(_, a, b, _) | S::RetornaPar(a, b) => { f(a); f(b) }
        S::RetornaVarios(v) => v.iter().for_each(&mut *f),
        S::Llama { a, args, .. } => { args.iter().for_each(&mut *f); if let Dest::Puntero(e) = a { f(e) } }
        _ => {}
    }
}
fn bloques(s: &S) -> Vec<&[S]> {
    match s {
        S::Si(_, a, b) => vec![a, b],
        S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) | S::Para(_, _, _, a) => vec![a],
        S::Conmuta(_, c, d) => c.iter().map(|x| &x.1[..]).chain([&d[..]]).collect(),
        _ => vec![],
    }
}
fn visita<'e>(v: &'e [S], f: &mut dyn FnMut(&'e S)) {
    for s in v {
        f(s);
        bloques(s).into_iter().for_each(|b| visita(b, f));
    }
}
fn hijos(e: &E) -> Vec<&E> {
    match e {
        E::Var(..) | E::Num(..) | E::Marco(_) | E::Entrada(_) | E::Dato(..) => vec![],
        E::Cast(_, a) | E::Bits(_, a) | E::Un(_, _, a) | E::Mem(_, a) | E::Campo { base: a, .. } | E::Apunta(a, _) => vec![a],
        E::Bin(_, _, a, b) | E::Div { a, b, .. } | E::Rotl(_, a, b) | E::Indice { base: a, i: b, .. } => vec![a, b],
        E::Si(a, b, c) | E::DivLarga { hi: a, lo: b, b: c, .. } => vec![a, b, c],
        E::Fma(_, v) => v.iter().collect(),
        E::X87(_, _, _, v) => v.iter().collect(),
    }
}
fn hijos_mut(e: &mut E) -> Vec<&mut E> {
    match e {
        E::Var(..) | E::Num(..) | E::Marco(_) | E::Entrada(_) | E::Dato(..) => vec![],
        E::Cast(_, a) | E::Bits(_, a) | E::Un(_, _, a) | E::Mem(_, a) | E::Campo { base: a, .. } | E::Apunta(a, _) => vec![a],
        E::Bin(_, _, a, b) | E::Div { a, b, .. } | E::Rotl(_, a, b) | E::Indice { base: a, i: b, .. } => vec![a, b],
        E::Si(a, b, c) | E::DivLarga { hi: a, lo: b, b: c, .. } => vec![a, b, c],
        E::Fma(_, v) => v.iter_mut().collect(),
        E::X87(_, _, _, v) => v.iter_mut().collect(),
    }
}
fn usa(e: &E, n: &str) -> bool {
    matches!(e, E::Var(m, _) if m == n) || hijos(e).into_iter().any(|x| usa(x, n))
}
fn lee_memoria(e: &E) -> bool {
    matches!(e, E::Mem(..)) || hijos(e).into_iter().any(lee_memoria)
}

impl Tipador<'_> {
    /// Propaga los tipos de parámetros, campos, datos y resultados por las variables. Una variable apunta a
    /// una estructura si algo de lo que se le asigna, o el sitio al que se pasa, lo dice y nada lo contradice.
    /// Equivocarse solo estropea la lectura: las direcciones siguen siendo exactas.
    fn deduce(&mut self, f: &FuncionC, dir: u64) {
        let mut asigna: Vec<(&str, Option<&E>, A)> = vec![];
        visita(&f.cuerpo, &mut |s| match s {
            S::Asigna(n, t, e, _) => asigna.push((n, Some(e), if t.bits() == 64 { A::Nada } else { A::Otro })),
            S::Llama { r, r2, mas, a, args, .. } => {
                for m in mas { asigna.push((&m.1, None, A::Otro)) }
                let k = match a { Dest::Func(d, _) => self.ts.retornos.get(d).map_or(A::Nada, |k| A::Est(*k)), _ => A::Nada };
                if let Dest::Func(d, _) = a {
                    for (j, x) in args.iter().enumerate() {
                        if let E::Var(n, _) = pelar(x) && let Some(k) = self.ts.params.get(&(*d, j)) { asigna.push((n, None, A::Est(*k))) }
                    }
                }
                if let Some((n, _)) = r { asigna.push((n, None, k)) }
                if let Some(n) = r2 { asigna.push((n, None, A::Otro)) }
            }
            S::Retorna(Some(e)) => if let E::Var(n, _) = pelar(e) && let Some(k) = self.ts.retornos.get(&dir) { asigna.push((n, None, A::Est(*k))) },
            _ => {}
        });
        let apto = |n: &str, t: Ty| t == N64 && !n.contains('.');
        for (k, (n, t)) in f.params.iter().enumerate() {
            self.var.insert(n.clone(), if apto(n, *t) && !self.ts.elementos.contains_key(&(dir, k)) { self.ts.params.get(&(dir, k)).map_or(A::Nada, |k| A::Est(*k)) } else { A::Otro });
        }
        for (n, t) in &f.vars { self.var.insert(n.clone(), if apto(n, *t) { A::Nada } else { A::Otro }); }
        for (n, _) in &f.registros { self.var.insert(n.clone(), A::Otro); }
        loop {
            let mut cambia = false;
            for (n, e, k) in &asigna {
                let v = junta(*k, e.map_or(A::Nada, |e| self.apunta(e)));
                let a = self.var.get(*n).copied().unwrap_or(A::Otro);
                let b = junta(a, v);
                if a != b { self.var.insert(n.to_string(), b); cambia = true }
            }
            if !cambia { break }
        }
    }
    fn apunta(&self, e: &E) -> A {
        match pelar(e) {
            E::Num(0, _) => A::Nada,
            E::Var(n, _) => self.var.get(n).copied().unwrap_or(A::Otro),
            E::Dato(d, _) => self.ts.globales.get(&(*d, false)).map_or(A::Nada, |k| A::Est(*k)),
            E::Mem(t, d) if t.bits() == 64 && entero(*t) => match pelar(d) {
                E::Dato(d, _) => self.ts.globales.get(&(*d, true)).copied(),
                _ => self.campo(d).and_then(|(_, k, c)| self.ts.estructuras[k].campos[c].apunta),
            }.map_or(A::Nada, A::Est),
            E::Si(_, a, b) => junta(self.apunta(a), self.apunta(b)),
            _ => A::Otro,
        }
    }
    /// Base, estructura y campo si `d` es exactamente la dirección de un campo.
    fn campo<'e>(&self, d: &'e E) -> Option<(&'e E, usize, usize)> {
        let (mut v, mut k) = (vec![], 0);
        sumandos(d, &mut v, &mut k);
        let [b] = v[..] else { return None };
        let A::Est(e) = self.apunta(b) else { return None };
        let c = self.ts.estructuras.get(e)?.campos.binary_search_by_key(&k, |c| c.desp as i64).ok()?;
        Some((b, e, c))
    }
    /// Variables con las que se accede siempre a elementos del mismo ancho y tipo.
    fn escalares(&mut self, f: &FuncionC) {
        #[derive(Default)]
        struct Uso { tipos: Vec<(Ty, u32)>, mal: bool, otros: u32 }
        let mut u: FxHashMap<&str, Uso> = FxHashMap::default();
        for (n, _) in f.params.iter().chain(&f.vars).filter(|x| x.1 == N64 && !x.0.contains('.') && !matches!(self.var.get(&x.0), Some(A::Est(_)))) { u.insert(n, Uso::default()); }
        fn mira<'e>(e: &'e E, u: &mut FxHashMap<&'e str, Uso>) {
            if let E::Mem(t, d) = e { acceso(*t, d, u); return }
            if let E::Var(n, _) = e && let Some(x) = u.get_mut(n.as_str()) { x.otros += 1 }
            hijos(e).into_iter().for_each(|x| mira(x, u));
        }
        fn acceso<'e>(t: Ty, d: &'e E, u: &mut FxHashMap<&'e str, Uso>) {
            let (mut v, mut k) = (vec![], 0);
            sumandos(d, &mut v, &mut k);
            // La base es la única variable de 64 bits sin escalar.
            let bases: Vec<&str> = v.iter().filter_map(|x| match x { E::Var(n, _) if u.contains_key(n.as_str()) => Some(n.as_str()), _ => None }).collect();
            let b = t.bits() as u64 / 8;
            if let [n] = bases[..] && b > 0 {
                let resto: Vec<&&E> = v.iter().filter(|x| !matches!(x, E::Var(m, _) if m == n)).collect();
                let x = u.get_mut(n).unwrap();
                // Con ancho de un byte, cualquier suma sería un índice: no dice nada de una estructura.
                if k % b as i64 == 0 && resto.len() <= 1 && resto.iter().all(|r| escalado(r).1 == b) {
                    match x.tipos.iter_mut().find(|y| y.0 == t) { Some(y) => y.1 += 1, None => x.tipos.push((t, 1)) }
                } else { x.mal = true }
                resto.into_iter().for_each(|r| mira(r, u));
            } else {
                hijos(d).into_iter().chain(matches!(d, E::Var(..)).then_some(d)).for_each(|x| mira(x, u));
            }
        }
        visita(&f.cuerpo, &mut |s| {
            if let S::Guarda(t, d, e, _) = s { acceso(*t, d, &mut u); mira(e, &mut u); return }
            expresiones(s, &mut |e| mira(e, &mut u));
        });
        for (n, x) in u {
            let Some(b) = x.tipos.first().map(|t| t.0.bits()) else { continue };
            let total: u32 = x.tipos.iter().map(|t| t.1).sum();
            if x.mal || x.tipos.iter().any(|t| t.0.bits() != b) || x.otros > 2 * total { continue }
            // El más usado; a igualdad, el que no lleva signo.
            if let Some(t) = x.tipos.iter().max_by_key(|t| (t.1, matches!(t.0, Ty::N(_)))) && t.0 != Ty::Bool { self.esc.insert(n.into(), t.0); }
        }
    }
    fn de_var(&self, n: &str) -> Option<Arc<str>> {
        match self.var.get(n) {
            Some(A::Est(k)) => Some(format!("{} *", self.ts.estructuras[*k].nombre).into()),
            _ => self.esc.get(n).map(|t| format!("{} *", t.nombre()).into()),
        }
    }

    // ---- Reescritura ----

    fn sentencia(&mut self, s: &mut S) {
        match s {
            S::Asigna(_, _, e, _) | S::Retorna(Some(e)) | S::Mientras(e, _) | S::Hasta(_, e) | S::Conmuta(e, ..) | S::Si(e, ..) => self.exp(e),
            S::Guarda(t, d, e, _) => { *d = self.direccion(d, *t); self.exp(e) }
            S::RetornaPar(a, b) => { self.exp(a); self.exp(b) }
            S::RetornaVarios(v) => v.iter_mut().for_each(|e| self.exp(e)),
            S::Llama { a, args, .. } => { args.iter_mut().for_each(|e| self.exp(e)); if let Dest::Puntero(e) = a { self.exp(e) } }
            _ => {}
        }
        match s {
            S::Si(_, a, b) => { a.iter_mut().for_each(|s| self.sentencia(s)); b.iter_mut().for_each(|s| self.sentencia(s)) }
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) => a.iter_mut().for_each(|s| self.sentencia(s)),
            S::Conmuta(_, c, d) => c.iter_mut().flat_map(|c| &mut c.1).chain(d).for_each(|s| self.sentencia(s)),
            _ => {}
        }
    }
    /// `n + k` como elemento de `n`, si `n` apunta a elementos de tipo `t`.
    fn elemento(&self, e: &E, t: Ty, n: &str) -> Option<E> {
        let (mut v, mut k) = (vec![], 0);
        sumandos(e, &mut v, &mut k);
        let b = t.bits() as i64 / 8;
        if !matches!(v[..], [E::Var(m, _)] if m == n) || k == 0 || k % b != 0 { return None }
        Some(E::Indice { base: Box::new(self.variable(n)), t, i: Box::new(E::Num((k / b) as u64, Ty::I(64))) })
    }
    fn variable(&self, n: &str) -> E {
        let v = E::Var(n.into(), N64);
        match self.de_var(n) { Some(t) => E::Apunta(Box::new(v), t), None => v }
    }
    fn exp(&mut self, e: &mut E) {
        match e {
            E::Mem(t, d) => {
                let t = *t;
                let x = self.direccion(d, t);
                let ap = if let E::Campo { t: None, .. } = &x && t.bits() == 64 {
                    Some(match self.apunta(e) { A::Est(k) => format!("{} *", self.ts.estructuras[k].nombre).into(), _ => Arc::from("void *") })
                } else { None };
                *e = E::Mem(t, Box::new(x));
                // Un campo que es puntero se usa como tal; si se leía con signo, se convierte, y si se leía como
                // real, se toman sus bits.
                if let (Some(a), E::Mem(t, x)) = (ap, &*e) {
                    let m = E::Apunta(Box::new(E::Mem(N64, x.clone())), a);
                    *e = match *t { N64 => m, Ty::F(_) => E::Bits(*t, Box::new(m)), t => E::Cast(t, Box::new(m)) };
                }
            }
            E::Var(n, t) if *t == N64 => { let n = n.clone(); *e = self.variable(&n) }
            E::Bin(B::Add | B::Sub, t, ..) if t.bits() == 64 && entero(*t) => {
                // La dirección de un campo que se guarda o se pasa.
                match self.campo(e).filter(|x| self.ts.estructuras[x.1].campos[x.2].desp > 0 && tipo(e) == N64).map(|(b, k, c)| (b.clone(), k, c)) {
                    Some((mut b, k, c)) => { self.exp(&mut b); *e = self.nodo(b, k, c); self.hecho += 1 }
                    None => {
                        let base = { let (mut v, mut k) = (vec![], 0); sumandos(e, &mut v, &mut k); if let [E::Var(n, _)] = v[..] { Some(n.clone()) } else { None } };
                        match base.and_then(|n| self.elemento(e, *self.esc.get(&n)?, &n)).filter(|_| tipo(e) == N64) {
                            Some(x) => { *e = x; self.hecho += 1 }
                            None => hijos_mut(e).into_iter().for_each(|x| self.exp(x)),
                        }
                    }
                }
            }
            _ => {
                hijos_mut(e).into_iter().for_each(|x| self.exp(x));
                // La conversión de un puntero a entero ya se escribe donde hace falta.
                if let E::Cast(t, x) = e && *t == N64 && matches!(**x, E::Apunta(..)) { *e = (**x).clone() }
            }
        }
    }
    fn nodo(&self, base: E, k: usize, c: usize) -> E {
        let (s, c) = (&self.ts.estructuras[k], &self.ts.estructuras[k].campos[c]);
        E::Campo { base: Box::new(base), tipo: s.nombre.clone(), campo: c.nombre.clone(), desp: c.desp, t: c.t }
    }
    /// La dirección de un acceso de tipo `t`, con campos y elementos si se reconocen.
    fn direccion(&mut self, d: &E, t: Ty) -> E {
        let (mut v, mut k) = (vec![], 0);
        sumandos(d, &mut v, &mut k);
        let b = t.bits() as u64 / 8;
        let como_estaba = |yo: &mut Self| { let mut x = d.clone(); yo.exp(&mut x); x };
        if b == 0 || v.is_empty() || v.len() > 2 { return como_estaba(self) }
        // Con dos sumandos, uno es la base y otro el índice.
        let es_base = |yo: &Self, x: &E| matches!(yo.apunta(x), A::Est(_)) || matches!(x, E::Var(n, _) if yo.esc.contains_key(n));
        let pb = match v[..] { [_] => 0, [x, y] => match (es_base(self, x), es_base(self, y)) { (true, false) => 0, (false, true) => 1, _ => return self.suelto(d, &v, k, t) }, _ => unreachable!() };
        let base = v[pb].clone();
        let indice = (v.len() == 2).then(|| escalado(v[1 - pb]));
        let mut nb = base.clone();
        let r = if let A::Est(e) = self.apunta(&base) {
            let cs = &self.ts.estructuras[e].campos;
            let Ok(c) = cs.binary_search_by_key(&k, |c| c.desp as i64) else { return como_estaba(self) };
            let ancho = cs[c].t.map_or(64, |t| t.bits());
            self.exp(&mut nb);
            let n = self.nodo(nb, e, c);
            match indice {
                // `*(uint32_t *)&p->campo` con un campo de otro ancho se lee peor que con el campo.
                None if ancho == t.bits() => n,
                Some((mut i, m)) if m == b => { self.exp(&mut i); E::Indice { base: Box::new(n), t, i: Box::new(i) } }
                _ => return como_estaba(self),
            }
        } else if let E::Var(n, _) = &base && let Some(x) = self.esc.get(n).copied() {
            let w = x.bits() as i64 / 8;
            if x.bits() != t.bits() || k % w != 0 { return como_estaba(self) }
            // Con otro signo se lee el elemento tal como se declara y luego se convierte (véase `esc`).
            let base = Box::new(self.variable(n));
            match indice {
                None if k == 0 => *base,
                None => E::Indice { base, t: x, i: Box::new(E::Num((k / w) as u64, Ty::I(64))) },
                Some((mut i, m)) if m == b => {
                    self.exp(&mut i);
                    let i = if k == 0 { i } else {
                        // i + k en 64 bits, para no desbordar en menos.
                        let i = if tipo(&i) == Ty::I(64) { i } else { E::Cast(Ty::I(64), Box::new(i)) };
                        E::Bin(B::Add, Ty::I(64), Box::new(i), Box::new(E::Num((k / w) as u64, Ty::I(64))))
                    };
                    E::Indice { base, t: x, i: Box::new(i) }
                }
                _ => return como_estaba(self),
            }
        } else {
            return self.suelto(d, &v, k, t);
        };
        self.hecho += 1;
        r
    }
    /// `base + i * ancho` sin saber a qué apunta la base: `((t *)base)[i]`.
    fn suelto(&mut self, d: &E, v: &[&E], k: i64, t: Ty) -> E {
        let b = t.bits() as u64 / 8;
        if k == 0 && b > 1 && let [x, y] = v {
            let (p, q) = (escalado(x), escalado(y));
            let par = match (p.1 == b, q.1 == b) { (false, true) if p.1 == 1 => Some((*x, q.0)), (true, false) if q.1 == 1 => Some((*y, p.0)), _ => None };
            if let Some((base, mut i)) = par {
                let mut base = base.clone();
                self.exp(&mut base);
                self.exp(&mut i);
                self.hecho += 1;
                return E::Indice { base: Box::new(base), t, i: Box::new(i) };
            }
        }
        let mut x = d.clone();
        self.exp(&mut x);
        x
    }
}

// ---- Bucles ----

/// `x = a; while (c) { ...; x = x + k; }` pasa a `for (x = a; c; x = x + k) { ... }`. También el bucle sin
/// condición, y el que la mira al final si al empezar se cumple seguro.
fn bucles(v: &mut Vec<S>) -> usize {
    let mut n = 0;
    for s in v.iter_mut() {
        match s {
            S::Si(_, a, b) => n += bucles(a) + bucles(b),
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) | S::Para(_, _, _, a) => n += bucles(a),
            S::Conmuta(_, c, d) => n += c.iter_mut().map(|c| bucles(&mut c.1)).sum::<usize>() + bucles(d),
            _ => {}
        }
    }
    let mut k = 1;
    while k < v.len() {
        if let Some(j) = inicio(v, k) {
            let (c, mut b) = match v.remove(k) { S::Mientras(c, b) | S::Hasta(b, c) => (c, b), S::Bucle(b) => (E::Num(1, Ty::Bool), b), _ => unreachable!() };
            let ini = v.remove(j);
            let paso = b.pop().unwrap();
            // `goto` al paso es lo que hace `continue`.
            if let Some(S::Etiqueta(l)) = b.last() {
                let l = *l;
                if salta(&mut b, l, true) { b.pop(); }
            }
            v.insert(k - 1, S::Para(Box::new(ini), c, Box::new(paso), b));
            n += 1;
        } else { k += 1 }
    }
    n
}
/// Posición de la asignación que da comienzo al bucle de `v[k]`, si puede ser un `for`.
fn inicio(v: &[S], k: usize) -> Option<usize> {
    let (c, b) = match &v[k] { S::Mientras(c, b) | S::Hasta(b, c) => (Some(c), b), S::Bucle(b) => (None, b), _ => return None };
    let Some(S::Asigna(x, _, e, _)) = b.last() else { return None };
    // Avanza por sí misma y la condición depende de ella.
    let avanza = match e {
        E::Bin(B::Add | B::Sub, _, a, k) => matches!(pelar(a), E::Var(n, _) if n == x) && !usa(k, x) && !lee_memoria(k),
        E::Indice { base, i, .. } => matches!(pelar(base), E::Var(n, _) if n == x) && !usa(i, x) && !lee_memoria(i),
        _ => false,
    };
    let mira = match c {
        Some(c) => usa(c, x),
        None => { let mut n = false; visita(&b[..b.len() - 1], &mut |s| expresiones(s, &mut |e| n |= usa(e, x))); n }
    };
    if !avanza || !mira || continua(b) || b.len() < 2 { return None }
    // Entre el comienzo y el bucle solo puede haber asignaciones que no se estorben.
    for j in (0..k).rev() {
        let S::Asigna(y, _, e, _) = &v[j] else { return None };
        if y == x {
            let libre = v[j + 1..k].iter().all(|s| matches!(s, S::Asigna(z, _, f, _) if !usa(f, x) && !usa(e, z)));
            let entra = !matches!(v[k], S::Hasta(..)) || c.and_then(|c| constante(c, x, e)).is_some_and(|v| v != 0);
            return (libre && entra).then_some(j);
        }
    }
    None
}
/// Valor de `e` cuando `x` vale `a`, si solo depende de constantes.
fn constante(e: &E, x: &str, a: &E) -> Option<u64> {
    let v = |e: &E| constante(e, x, a);
    Some(match e {
        E::Num(k, _) => *k,
        E::Var(n, t) if n == x => { if tipo(a).bits() != t.bits() || !matches!(a, E::Num(..)) { return None } v(a)? }
        E::Un(U::Not, Ty::Bool, y) => (v(y)? == 0) as u64,
        E::Bin(op @ (B::Eq | B::Ult | B::Slt), t, y, z) if entero(tipo(y)) && tipo(y).bits() == t.bits() && tipo(z).bits() == t.bits() => {
            let (y, z, w) = (v(y)? & masc(t.bits()), v(z)? & masc(t.bits()), t.bits());
            match op { B::Eq => y == z, B::Ult => y < z, _ => signo(y, w) < signo(z, w) }.into()
        }
        _ => return None,
    })
}
/// Hay un `continue` de este mismo bucle.
fn continua(v: &[S]) -> bool {
    v.iter().any(|s| match s {
        S::Continua => true,
        S::Si(_, a, b) => continua(a) || continua(b),
        S::Conmuta(_, c, d) => c.iter().any(|c| continua(&c.1)) || continua(d),
        _ => false,
    })
}
/// Cambia los saltos a `l` por `continue`. Devuelve si no queda ninguno (los de bucles interiores se quedan).
fn salta(v: &mut [S], l: usize, propio: bool) -> bool {
    let mut limpio = true;
    for s in v {
        match s {
            S::Ve(x) if *x == l => if propio { *s = S::Continua } else { limpio = false },
            S::Si(_, a, b) => limpio &= salta(a, l, propio) & salta(b, l, propio),
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) | S::Para(_, _, _, a) => limpio &= salta(a, l, false),
            S::Conmuta(_, c, d) => { for c in c { limpio &= salta(&mut c.1, l, propio) } limpio &= salta(d, l, propio) }
            _ => {}
        }
    }
    limpio
}
