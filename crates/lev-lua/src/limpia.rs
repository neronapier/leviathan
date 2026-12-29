//! De saltos a `break`, `else` o `goto`, y formas finales de los bucles.

use crate::flujo::Var;
use crate::ir::*;
use std::collections::HashMap;

/// Lua admite unos 200 niveles; más allá se prefiere el `goto`.
const HONDO: u32 = 120;

/// `con_goto`: la versión lo tiene. Sin él, un salto que no sea `break` es un fallo.
pub fn limpia(cuerpo: Vec<S>, vars: &mut Vec<Var>, etiquetas: u32, con_goto: bool) -> Result<Vec<S>, String> {
    // Las cadenas de `elseif` no anidan: primero sin límite, y solo si resulta hondo de verdad, con él.
    let nuevo = |hondo| Resuelve { punto: vec![0; etiquetas as usize], usado: vec![false], hondo };
    let ctx = Ctx { sig: 0, brk: None, cont: None, hondo: 0 };
    let mut r = nuevo(4000);
    let mut c = r.lista(cuerpo.clone(), ctx);
    if con_goto && nivel(&c) > 170 {
        r = nuevo(HONDO);
        c = r.lista(cuerpo, ctx);
    }
    // Repetir un final dentro de un bloque con `<close>` cambiaría cuándo se cierra.
    let c = if cierra(&c) { c } else { (0..4).fold(c, |c, _| colas(c)) };
    let c = expande(c, vars)?;
    let mut c = continuas(pule(c), &mut r.usado);
    if !con_goto {
        c = sin_goto(c, vars);
    }
    endereza(&mut c);
    comprueba(&c, con_goto)?;
    Ok(c)
}

fn cierra(v: &[S]) -> bool {
    v.iter().any(|s| matches!(s, S::PorCerrar(_)) || s.cuerpos().into_iter().any(|c| cierra(c)))
}

/// Niveles de bloque, sin contar los `elseif`.
fn nivel(v: &[S]) -> u32 {
    v.iter().map(|s| match s {
        S::Si(_, a, b) if matches!(b[..], [S::Si(..)]) => (1 + nivel(a)).max(nivel(b)),
        s => s.cuerpos().into_iter().map(|c| 1 + nivel(c)).max().unwrap_or(0),
    }).max().unwrap_or(0)
}

// ---------- Saltos ----------

type P = u32;

#[derive(Clone, Copy)]
struct Ctx {
    sig: P,
    brk: Option<P>,
    cont: Option<P>,
    hondo: u32,
}

/// El punto 0 es el final de la función.
struct Resuelve {
    punto: Vec<P>,
    usado: Vec<bool>,
    hondo: u32,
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
        } else if p == 0 {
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
                && c.hondo < self.hondo
                && !resto.iter().any(|s| matches!(s, S::Cierra(_)))
                && let Some(S::Salta(l)) = a.last()
                && self.punto[*l as usize] == c.sig
                && let S::Si(x, a, _) = s
            {
                let r = resto.drain(..).collect();
                let c = Ctx { hondo: c.hondo + 1, ..c };
                let (a, r) = (self.lista(a, c), self.lista(r, c));
                out.push(S::Si(x, a, r));
                break;
            }
            // Lo que cae en un salto cae en su destino.
            let f = match resto.front() {
                None => c.sig,
                Some(S::Salta(l)) => self.punto[*l as usize],
                Some(S::Retorna(v)) if v.is_empty() => 0,
                _ => self.nuevo(),
            };
            let nuevo = !matches!(resto.front(), None | Some(S::Salta(_))) && f != 0;
            let d = Ctx { sig: f, hondo: c.hondo + 1, ..c };
            match s {
                S::Salta(l) => out.extend(self.salto(self.punto[l as usize], Ctx { sig: f, ..c })),
                S::Bloque(l, b) => {
                    self.punto[l as usize] = f;
                    out.extend(self.lista(b, Ctx { sig: f, ..c }));
                }
                S::Si(x, a, b) => {
                    let (a, b) = (self.lista(a, d), self.lista(b, d));
                    out.push(S::Si(x, a, b));
                }
                S::Bucle(l, mut b) => {
                    let p = self.nuevo();
                    self.punto[l as usize] = p;
                    // Al final del cuerpo se sale: el salto se reparte entre todos sus finales.
                    self.punto.push(f);
                    self.reparte(&mut b, self.punto.len() as u32 - 1);
                    let mut b = self.lista(b, Ctx { sig: p, brk: Some(f), cont: Some(p), hondo: c.hondo + 1 });
                    self.etiqueta(p, &mut b);
                    out.push(S::Siempre(b));
                }
                S::ParaN(l, v, e, b) => {
                    let b = self.cuerpo(l, f, b, c);
                    out.push(S::ParaN(l, v, e, b));
                }
                S::ParaG(l, v, e, b) => {
                    let b = self.cuerpo(l, f, b, c);
                    out.push(S::ParaG(l, v, e, b));
                }
                s => out.push(s),
            }
            if nuevo {
                self.etiqueta(f, &mut out);
            }
        }
        out
    }

    fn reparte(&mut self, v: &mut Vec<S>, l: L) {
        while let Some(S::Bloque(..)) = v.last() {
            if let Some(S::Bloque(m, c)) = v.pop() {
                self.punto[m as usize] = self.punto[l as usize];
                v.extend(c);
            }
        }
        if let Some(S::Si(_, a, b)) = v.last_mut() {
            self.reparte(a, l);
            self.reparte(b, l);
        } else if !acaba(v) {
            v.push(S::Salta(l));
        }
    }

    fn cuerpo(&mut self, l: L, f: P, b: Vec<S>, c: Ctx) -> Vec<S> {
        let p = self.nuevo();
        self.punto[l as usize] = p;
        let mut b = self.lista(b, Ctx { sig: p, brk: Some(f), cont: Some(p), hondo: c.hondo + 1 });
        self.etiqueta(p, &mut b);
        b
    }

    fn etiqueta(&self, p: P, v: &mut Vec<S>) {
        if self.usado[p as usize] {
            v.push(S::Etiqueta(p));
        }
    }
}

fn acaba(v: &[S]) -> bool {
    match v.last() {
        Some(S::Salta(_) | S::Retorna(_)) => true,
        Some(S::Si(_, a, b)) => acaba(a) && acaba(b),
        Some(S::Bucle(_, a)) => acaba(a),
        _ => false,
    }
}

// ---------- Finales repetidos ----------

fn corta(v: &[S]) -> bool {
    match v.last() {
        Some(S::Rompe | S::Continua | S::Retorna(_) | S::Salta(_)) => true,
        Some(S::Si(_, a, b)) => corta(a) && corta(b),
        _ => false,
    }
}

/// ¿Contiene un `break` o `continue` de este mismo nivel de bucle?
fn sale(v: &[S], cual: &S) -> bool {
    v.iter().any(|s| s == cual || !s.bucle() && s.cuerpos().into_iter().any(|c| sale(c, cual)))
}

fn cuantas(v: &[S], tope: usize) -> usize {
    let mut n = 0;
    for s in v {
        n += 1 + s.cuerpos().into_iter().map(|c| cuantas(c, tope)).sum::<usize>() + s.exs().iter().map(|e| e.talla() / 12).sum::<usize>();
        if n > tope {
            break;
        }
    }
    n
}

fn saltos(v: &[S], u: &mut HashMap<L, u32>) {
    for s in v {
        if let S::Salta(l) = s {
            *u.entry(*l).or_default() += 1;
        }
        s.cuerpos().into_iter().for_each(|c| saltos(c, u));
    }
}

/// Algo que no puede escribirse dos veces: funciones, declaraciones de cierre o etiquetas.
fn unica(v: &[S]) -> bool {
    fn f(e: &E) -> bool {
        matches!(e, E::Fn(..)) || e.hijos().into_iter().any(f)
    }
    v.iter().any(|s| matches!(s, S::Etiqueta(_) | S::PorCerrar(_)) || s.exs().into_iter().any(f) || s.cuerpos().into_iter().any(|c| unica(c)))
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

fn busca(v: &[S], usos: &HashMap<L, u32>, f: &mut HashMap<L, Vec<S>>) {
    for (i, s) in v.iter().enumerate() {
        if let S::Etiqueta(l) = s {
            let sola = usos.get(l) == Some(&1) && i > 0 && corta(&v[i - 1..i]);
            let tope = if sola { 400 } else { 3 };
            let mut c: Vec<S> = vec![];
            for s in v[i + 1..].iter().take(tope + 8) {
                if !matches!(s, S::Etiqueta(_)) {
                    c.push(s.clone());
                }
                if corta(&c) || cuantas(&c[c.len().saturating_sub(1)..], tope) > tope {
                    break;
                }
            }
            if corta(&c) && cuantas(&c, tope) <= tope && !sale(&c, &S::Rompe) && !sale(&c, &S::Continua) && !unica(&c) {
                f.insert(*l, c);
            }
        }
        s.cuerpos().into_iter().for_each(|c| busca(c, usos, f));
    }
}

fn pega(v: Vec<S>, f: &HashMap<L, Vec<S>>) -> Vec<S> {
    let mut out = Vec::with_capacity(v.len());
    for s in v {
        match s {
            S::Salta(l) if f.contains_key(&l) => out.extend(f[&l].iter().cloned()),
            s => out.push(s.dentro(&mut |b| pega(b, f))),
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
        out.push(s.dentro(&mut |b| poda(b, usos)));
        muerto = corta(&out[out.len() - 1..]);
    }
    out
}

// ---------- Condiciones que asignan ----------

fn asigna(x: &E) -> bool {
    matches!(x, E::Asig(..)) || x.hijos().into_iter().any(asigna)
}

fn pendiente(i: &Item) -> bool {
    matches!(i, Item::Pos(_, Some(_)))
}

/// Deshace las que ninguna regla convirtió en `and` u `or`.
fn expande(v: Vec<S>, vars: &mut Vec<Var>) -> Result<Vec<S>, String> {
    let mut out = Vec::with_capacity(v.len());
    for mut s in v {
        for c in s.cuerpos_mut() {
            *c = expande(std::mem::take(c), vars)?;
        }
        match s {
            S::Pon(t, E::Tab(v), pc) if v.iter().any(pendiente) => {
                // Constructor que no se pudo completar: se deshace desde el primer valor en espera.
                let mut v = v;
                let i = v.iter().position(pendiente).unwrap_or(0);
                let resto = v.split_off(i);
                out.push(S::Pon(t, E::Tab(v), pc));
                let mut n = out.last().map_or(0, |s| s.exs().iter().map(|e| if let E::Tab(v) = e { v.iter().filter(|i| matches!(i, Item::Pos(..))).count() } else { 0 }).sum::<usize>()) as i64;
                for x in resto {
                    out.push(match x {
                        Item::Pos(e, Some(v)) => S::Pon(v, e, pc),
                        Item::Pos(e, None) => {
                            n += 1;
                            S::PonInd(E::Var(t), E::Int(n), e, pc)
                        }
                        Item::Par(k, e) => S::PonInd(E::Var(t), k, e, pc),
                    });
                }
            }
            S::Si(k, a, z) if asigna(&k) => si(k, a, z, &mut out, vars)?,
            s if s.exs().into_iter().any(asigna) => return Err("condición con asignación sin explicar".into()),
            s => out.push(s),
        }
    }
    Ok(out)
}

/// Expresión que se puede escribir dos veces; si no lo es, su valor en una variable.
fn una_vez(e: E, out: &mut Vec<S>, vars: &mut Vec<Var>) -> E {
    if matches!(e, E::Var(_)) || e.cte() || asigna(&e) {
        return e;
    }
    let t = vars.len() as V;
    vars.push(Var { reg: u32::MAX, ini: u32::MAX, ..Var::default() });
    out.push(S::Pon(t, e, u32::MAX));
    E::Var(t)
}

fn si(k: E, mut a: Vec<S>, mut z: Vec<S>, out: &mut Vec<S>, vars: &mut Vec<Var>) -> Result<(), String> {
    if !asigna(&k) {
        out.push(S::Si(k, a, z));
        return Ok(());
    }
    match k {
        E::Asig(r, e, sola) => {
            if let Some(cierta) = sola {
                let e = una_vez(*e, out, vars);
                (if cierta { &mut a } else { &mut z }).insert(0, S::Pon(r, e.clone(), u32::MAX));
                return si(e, a, z, out, vars);
            }
            if asigna(&e) {
                return Err("condición con asignación sin explicar".into());
            }
            out.push(S::Pon(r, *e, u32::MAX));
            out.push(S::Si(E::Var(r), a, z));
        }
        E::No(e) => {
            let mut v = vec![];
            si(*e, z, a, &mut v, vars)?;
            // Se conserva la forma positiva.
            if let Some(S::Si(c, a, z)) = v.pop() {
                if a.is_empty() { v.push(S::Si(niega(c), z, a)) } else { v.push(S::Si(c, a, z)) }
            }
            out.append(&mut v);
        }
        E::Ylog(p, q) if z.is_empty() => {
            let mut v = vec![];
            si(*q, a, z, &mut v, vars)?;
            si(*p, v, vec![], out, vars)?;
        }
        E::Ylog(p, q) if corta(&z) && cuantas(&z, 3) <= 3 && !unica(&z) => {
            // `if not p then z end; if not q then z end; a`
            si(niega(*p), z.clone(), vec![], out, vars)?;
            si(niega(*q), std::mem::take(&mut z), vec![], out, vars)?;
            out.append(&mut a);
        }
        E::Olog(p, q) if corta(&a) && cuantas(&a, 3) <= 3 && !unica(&a) => {
            si(*p, a.clone(), vec![], out, vars)?;
            si(*q, a, vec![], out, vars)?;
            out.append(&mut z);
        }
        E::Olog(p, q) if a.is_empty() => return si(E::Ylog(Box::new(niega(*p)), Box::new(niega(*q))), z, a, out, vars),
        E::Olog(p, q) => {
            let mut v = vec![];
            si(E::Ylog(Box::new(niega(*p)), Box::new(niega(*q))), z, a, &mut v, vars)?;
            out.append(&mut v);
        }
        E::Ylog(p, q) => {
            // El resultado de la condición se guarda aparte.
            let t = vars.len() as V;
            vars.push(Var { reg: u32::MAX, ini: u32::MAX, ..Var::default() });
            out.push(S::Pon(t, E::Bool(false), u32::MAX));
            si(E::Ylog(p, q), vec![S::Pon(t, E::Bool(true), u32::MAX)], vec![], out, vars)?;
            out.push(S::Si(E::Var(t), a, z));
        }
        _ => return Err("condición con asignación sin explicar".into()),
    }
    Ok(())
}

// ---------- Formas finales ----------

fn pule(v: Vec<S>) -> Vec<S> {
    let mut out: Vec<S> = Vec::with_capacity(v.len());
    for s in v {
        let s = s.dentro(&mut pule);
        match s {
            S::Si(k, a, b) => {
                if corta(&a) && !b.is_empty() {
                    // Tras una salida no hace falta `else`.
                    out.push(S::Si(k, a, vec![]));
                    out.extend(b);
                } else if a.is_empty() && b.is_empty() {
                    // La condición puede fallar o llamar: se conserva.
                    out.push(S::Si(k, a, b));
                } else if a.is_empty() {
                    out.push(S::Si(niega(k), b, a));
                } else if !b.is_empty() && matches!(k, E::No(_)) {
                    out.push(S::Si(niega(k), b, a));
                } else if b.is_empty() && matches!(&a[..], [S::Si(_, _, z)] if z.is_empty()) {
                    let mut a = a;
                    if let Some(S::Si(q, x, _)) = a.pop() {
                        out.push(S::Si(E::Ylog(Box::new(k), Box::new(q)), x, vec![]));
                    }
                } else {
                    out.push(S::Si(k, a, b));
                }
            }
            S::Siempre(b) => bucle(b, &mut out),
            S::ParaN(l, v, e, mut b) => {
                if b.last() == Some(&S::Continua) {
                    b.pop();
                }
                out.push(S::ParaN(l, v, e, b));
            }
            S::ParaG(l, v, e, mut b) => {
                if b.last() == Some(&S::Continua) {
                    b.pop();
                }
                out.push(S::ParaG(l, v, e, b));
            }
            s => out.push(s),
        }
    }
    out
}

fn bucle(mut b: Vec<S>, out: &mut Vec<S>) {
    if b.last() == Some(&S::Continua) {
        b.pop();
    }
    // `…; if (c) { a } break` → `…; if (not c) break; a`, y lo mismo con `else break`.
    if let Some(S::Si(k, a, z)) = b.last_mut()
        && z[..] == [S::Rompe]
        && !a.is_empty()
    {
        let (k, a) = (k.toma(), std::mem::take(a));
        b.pop();
        b.push(S::Si(niega(k), vec![S::Rompe], vec![]));
        b.extend(a);
    }
    let rompe = |s: Option<&S>| matches!(s, Some(S::Si(_, a, z)) if z.is_empty() && a[..] == [S::Rompe]);
    // Lo que solo se ejecuta al salir va detrás del bucle.
    let mut tras = vec![];
    if let Some(S::Si(_, a, z)) = b.last()
        && z.is_empty()
        && a.len() > 1
        && a.last() == Some(&S::Rompe)
    {
        let n = b.len() - 1;
        let previo = &a[..a.len() - 1];
        // Fuera del bucle no se ven sus variables: solo se mueve si nada de dentro las comparte.
        let propias = asignadas(&b[..n]);
        if !sale(&b[..n], &S::Rompe) && !sale(previo, &S::Rompe) && !sale(previo, &S::Continua) && !unica(previo) && !lee(previo, &propias) {
            if let Some(S::Si(_, a, _)) = b.last_mut() {
                tras = a.drain(..a.len() - 1).collect();
            }
        }
    }
    if rompe(b.first()) {
        if let S::Si(c, ..) = b.remove(0) {
            out.push(S::Mientras(niega(c), b));
        }
    } else if b.len() > 1 && rompe(b.last()) && !sale(&b, &S::Continua) {
        if let Some(S::Si(c, ..)) = b.pop() {
            out.push(S::Hasta(b, c));
        }
    } else {
        out.push(S::Siempre(b));
    }
    out.extend(tras);
}

fn asignadas(v: &[S]) -> Vec<V> {
    v.iter().flat_map(|s| s.pone().into_iter().chain(s.cuerpos().into_iter().flat_map(|c| asignadas(c)))).collect()
}

fn lee(v: &[S], de: &[V]) -> bool {
    v.iter().any(|s| s.exs().into_iter().any(|e| {
        let mut si = false;
        e.vars(&mut |v| si |= de.contains(&v));
        si
    }) || s.cuerpos().into_iter().any(|c| lee(c, de)))
}

/// `continue` que no se pudo evitar: `goto` al final del cuerpo.
fn continuas(v: Vec<S>, usado: &mut Vec<bool>) -> Vec<S> {
    v.into_iter()
        .map(|s| {
            let es = s.bucle();
            s.dentro(&mut |c| {
                let mut c = continuas(c, usado);
                if es && sale(&c, &S::Continua) {
                    usado.push(true);
                    let l = usado.len() as u32 - 1;
                    c = pon_goto(c, l);
                    c.push(S::Etiqueta(l));
                }
                c
            })
        })
        .collect()
}

fn va_a(s: &S, l: L) -> bool {
    matches!(s, S::Salta(m) if *m == l) || s.cuerpos().into_iter().flatten().any(|s| va_a(s, l))
}

/// Lua 5.1 no tiene `goto`: cada salto hacia delante pone una marca, y lo que se salta la comprueba.
fn sin_goto(v: Vec<S>, vars: &mut Vec<Var>) -> Vec<S> {
    let mut out: Vec<S> = vec![];
    for s in v {
        let S::Etiqueta(l) = s else {
            out.push(s.dentro(&mut |c| sin_goto(c, vars)));
            continue;
        };
        let Some(i) = out.iter().position(|s| va_a(s, l)) else { continue };
        let t = vars.len() as V;
        vars.push(Var { reg: u32::MAX, ini: u32::MAX, ..Var::default() });
        let resto = out.split_off(i);
        out.push(S::Pon(t, E::Bool(false), u32::MAX));
        out.extend(marca(resto, l, t, false));
    }
    out
}

fn marca(v: Vec<S>, l: L, t: V, en_bucle: bool) -> Vec<S> {
    let mut out = vec![];
    let mut it = v.into_iter();
    while let Some(s) = it.next() {
        if s == S::Salta(l) {
            out.push(S::Pon(t, E::Bool(true), u32::MAX));
            if en_bucle {
                out.push(S::Rompe);
            }
            break;
        }
        if !va_a(&s, l) {
            out.push(s);
            continue;
        }
        let bucle = s.bucle();
        out.push(s.dentro(&mut |c| marca(c, l, t, bucle || en_bucle)));
        if !en_bucle {
            let resto = marca(it.by_ref().collect(), l, t, false);
            if !resto.is_empty() {
                out.push(S::Si(E::No(Box::new(E::Var(t))), resto, vec![]));
            }
        } else if bucle {
            out.push(S::Si(E::Var(t), vec![S::Rompe], vec![]));
        }
    }
    out
}

fn pon_goto(v: Vec<S>, l: L) -> Vec<S> {
    v.into_iter().map(|s| if s == S::Continua { S::Salta(l) } else if s.bucle() { s } else { s.dentro(&mut |c| pon_goto(c, l)) }).collect()
}

/// `3 < x` se lee mejor como `x > 3`, que se compila igual.
fn endereza(v: &mut [S]) {
    fn f(e: &mut E) {
        e.hijos_mut().into_iter().for_each(f);
        if let E::Bin(o, x, y) = e
            && x.cte()
            && !y.cte()
        {
            *o = match o {
                Bo::Me => Bo::Ma,
                Bo::MeI => Bo::MaI,
                Bo::Ma => Bo::Me,
                Bo::MaI => Bo::MeI,
                Bo::Ig | Bo::Dis => *o,
                _ => return,
            };
            std::mem::swap(x, y);
        }
    }
    for s in v {
        s.exs_mut().into_iter().for_each(f);
        s.cuerpos_mut().into_iter().for_each(|c| endereza(c));
    }
}

fn comprueba(v: &[S], con_goto: bool) -> Result<(), String> {
    fn pendiente(e: &E) -> bool {
        matches!(e, E::Tab(v) if v.iter().any(|i| matches!(i, Item::Pos(_, Some(_))))) || e.hijos().into_iter().any(pendiente)
    }
    for s in v {
        match s {
            S::Salta(_) | S::Continua if !con_goto => return Err("salto que Lua 5.1 no puede expresar".into()),
            S::Continua => return Err("salto sin destino".into()),
            s if s.exs().into_iter().any(pendiente) => return Err("constructor de tabla incompleto".into()),
            _ => {}
        }
        for c in s.cuerpos() {
            comprueba(c, con_goto)?;
        }
    }
    Ok(())
}
