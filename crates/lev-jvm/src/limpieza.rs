//! Convierte los bloques etiquetados y bucles infinitos del estructurador en construcciones normales de Java.
//! Cada reescritura conserva el significado por sí sola.
use crate::ast::*;
use crate::modelo::*;

/// Saltos equivalentes a llegar al final de la lista.
type Nat = Vec<S>;

pub fn limpiar(v: &mut Vec<S>) {
    for _ in 0..12 {
        let mut c = false;
        lista(v, &vec![S::Ret(None)], &mut c);
        if !c {
            break;
        }
    }
}

fn es_salto(s: &S) -> bool {
    matches!(s, S::Break(_) | S::Continue(_) | S::Ret(None))
}

fn cambiar_salto(v: &mut [S], de: &S, a: &S) {
    for s in v {
        if s == de {
            *s = a.clone();
        } else {
            s.bloques_mut(&mut |b| cambiar_salto(b, de, a));
        }
    }
}

fn mas(n: &Nat, s: S) -> Nat {
    let mut n = n.clone();
    if !n.contains(&s) {
        n.push(s);
    }
    n
}

fn lista(v: &mut Vec<S>, sig: &Nat, c: &mut bool) {
    let antes = v.len();
    v.retain(|s| !matches!(s, S::Expr(E::Asig(l, r)) if matches!((&**l, &**r), (E::Var(a), E::Var(b)) if a == b)));
    *c |= v.len() < antes;
    // Código tras un salto: no puede ejecutarse.
    if let Some(i) = v.iter().position(|s| no_sigue(std::slice::from_ref(s))) {
        if i + 1 < v.len() {
            v.truncate(i + 1);
            *c = true;
        }
    }
    let vacio: Nat = vec![];
    // De atrás adelante, para conocer lo que sigue a cada sentencia.
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        let n: Nat = if i + 1 == v.len() {
            sig.clone()
        } else if es_salto(&v[i + 1]) {
            let mut n = vec![v[i + 1].clone()];
            if sig.contains(&n[0]) && i + 2 == v.len() {
                n = sig.clone();
            }
            n
        } else {
            vacio.clone()
        };
        match &mut v[i] {
            S::Si(_, a, b) => {
                lista(a, &n, c);
                lista(b, &n, c);
            }
            S::Etiq(e, d) => {
                let n = mas(&n, S::Break(*e));
                lista(d, &n, c);
            }
            S::Bucle(e, d) | S::Mientras(e, _, d) | S::Hacer(e, d, _) | S::Para(e, _, _, _, d) | S::ParaCada(e, _, _, d) => {
                // Salir a donde ya se llega al acabar el bucle es su propio `break`.
                for s in n.iter().filter(|s| matches!(s, S::Break(l) if l != e)) {
                    if usa_break(d, if let S::Break(l) = s { *l } else { continue }) {
                        cambiar_salto(d, s, &S::Break(*e));
                        *c = true;
                    }
                }
                let n = vec![S::Continue(*e)];
                lista(d, &n, c);
            }
            S::Switch(e, _, cs) => {
                for s in n.iter().filter(|s| matches!(s, S::Break(l) if l != e)) {
                    for k in cs.iter_mut() {
                        if usa_break(&k.cuerpo, if let S::Break(l) = s { *l } else { continue }) {
                            cambiar_salto(&mut k.cuerpo, s, &S::Break(*e));
                            *c = true;
                        }
                    }
                }
                let n = mas(&n, S::Break(*e));
                for k in cs {
                    lista(&mut k.cuerpo, if k.cae { &vacio } else { &n }, c);
                }
            }
            S::Try(_, d, k, f) => {
                lista(d, &n, c);
                k.iter_mut().for_each(|k| lista(&mut k.cuerpo, &n, c));
                if let Some(f) = f {
                    lista(f, &vacio, c);
                }
            }
            S::Sync(_, d) => lista(d, &n, c),
            _ => {}
        }
        reescribir(v, i, sig, c);
    }
    if v.last().is_some_and(|s| es_salto(s) && sig.contains(s)) {
        v.pop();
        *c = true;
    }
}

fn reescribir(v: &mut Vec<S>, i: usize, sig: &Nat, c: &mut bool) {
    if i >= v.len() {
        return;
    }
    match &mut v[i] {
        S::Etiq(l, d) => {
            let l = *l;
            if d.is_empty() {
                v.remove(i);
                *c = true;
                return;
            }
            // Lo que va delante y no usa la etiqueta sale fuera.
            let k = d.iter().position(|s| usa_break(std::slice::from_ref(s), l)).unwrap_or(d.len());
            if k > 0 {
                let resto = d.split_off(k);
                let mut fuera = std::mem::replace(d, resto);
                if d.is_empty() {
                    v.splice(i..=i, fuera);
                } else {
                    // Las definiciones previas a un bucle vuelven a buscarse dentro de la etiqueta cuando hace falta.
                    let e = v.remove(i);
                    let n = fuera.len();
                    fuera.push(e);
                    v.splice(i..i, fuera);
                    reescribir(v, i + n, sig, c);
                }
                *c = true;
                return;
            }
            if d.len() == 1 {
                // La salida de un bucle o switch es su propio `break`.
                if let S::Bucle(e, _) | S::Mientras(e, _, _) | S::Hacer(e, _, _) | S::Para(e, _, _, _, _) | S::ParaCada(e, _, _, _) | S::Switch(e, _, _) = d[0] {
                    let mut s = d.remove(0);
                    s.bloques_mut(&mut |b| cambiar_salto(b, &S::Break(l), &S::Break(e)));
                    v[i] = s;
                    *c = true;
                } else if let S::Etiq(l2, _) = d[0] {
                    let mut s = d.remove(0);
                    s.bloques_mut(&mut |b| cambiar_salto(b, &S::Break(l), &S::Break(l2)));
                    v[i] = s;
                    *c = true;
                }
            }
        }
        S::Si(..) => condicion(v, i, sig, c),
        S::Bucle(..) => bucle(v, i, c),
        S::Mientras(..) => mientras(v, i, c),
        S::Try(..) => intento(v, i, c),
        S::Sync(..) => {}
        _ => {}
    }
}

fn condicion(v: &mut Vec<S>, i: usize, sig: &Nat, c: &mut bool) {
    let ultimo = i + 1 == v.len();
    let S::Si(k, a, b) = &mut v[i] else { return };
    if a.is_empty() && !b.is_empty() {
        let x = std::mem::replace(k, E::Este);
        *k = negar(x);
        std::mem::swap(a, b);
        *c = true;
    }
    if a.is_empty() && b.is_empty() {
        let ef = efectos(k);
        if ef.pura() {
            v.remove(i);
            *c = true;
        }
        return;
    }
    let natural = |x: &[S]| x.last().is_some_and(|s| es_salto(s) && sig.contains(s));
    if !ultimo {
        // `if (c) { A; salto-al-final } resto` → `if (c) { A } else { resto }`.
        if natural(a) && !no_sigue(b) {
            a.pop();
            let resto = v.split_off(i + 1);
            if let S::Si(_, _, b) = &mut v[i] {
                b.extend(resto);
            }
            *c = true;
            condicion(v, i, sig, c);
            return;
        }
        if natural(b) && !no_sigue(a) {
            b.pop();
            let resto = v.split_off(i + 1);
            if let S::Si(_, a, _) = &mut v[i] {
                a.extend(resto);
            }
            *c = true;
            condicion(v, i, sig, c);
            return;
        }
    }
    let S::Si(k, a, b) = &mut v[i] else { return };
    if !b.is_empty() {
        // Sin «else» cuando el «entonces» no continúa.
        if no_sigue(a) {
            let resto = std::mem::take(b);
            v.splice(i + 1..i + 1, resto);
            *c = true;
        } else if no_sigue(b) && (b.len() == 1 || matches!(b.last(), Some(S::Lanzar(_)))) {
            let x = std::mem::replace(k, E::Este);
            *k = negar(x);
            let resto = std::mem::replace(a, std::mem::take(b));
            v.splice(i + 1..i + 1, resto);
            *c = true;
        }
    }
}

fn bucle(v: &mut [S], i: usize, c: &mut bool) {
    let S::Bucle(e, d) = &mut v[i] else { return };
    let e = *e;
    let sale = |x: &[S]| x.len() == 1 && x[0] == S::Break(e);
    // Condición al principio.
    if let Some(S::Si(k, a, b)) = d.first_mut() {
        let (sa, sb) = (sale(a), sale(b));
        if sa || sb {
            let k = std::mem::replace(k, E::Este);
            let (cond, dentro) = if sa { (negar(k), std::mem::take(b)) } else { (k, std::mem::take(a)) };
            d.splice(0..1, dentro);
            let d = std::mem::take(d);
            v[i] = S::Mientras(e, cond, d);
            *c = true;
            return;
        }
    }
    // Condición al final.
    let n = d.len();
    if n >= 2 {
        if let Some(S::Si(_, a, b)) = d.last() {
            let (sa, sb) = (sale(a) && b.is_empty(), sale(b) && a.is_empty());
            if (sa || sb) && !usa_continue(&d[..n - 1], e) {
                let Some(S::Si(k, _, _)) = d.pop() else { return };
                let mut d = std::mem::take(d);
                if let [S::Etiq(l, x)] = &mut d[..] {
                    let l = *l;
                    let mut x = std::mem::take(x);
                    cambiar_salto(&mut x, &S::Break(l), &S::Continue(e));
                    d = x;
                }
                v[i] = S::Hacer(e, d, if sa { negar(k) } else { k });
                *c = true;
                return;
            }
        }
        // `for (;; act)`
        if let S::Etiq(l, _) = d[0] {
            if d[1..].iter().all(es_actualizacion) && !usa_continue(d, e) {
                let act = d.drain(1..).filter_map(|s| if let S::Expr(x) = s { Some(x) } else { None }).collect();
                let Some(S::Etiq(_, mut x)) = d.pop() else { return };
                cambiar_salto(&mut x, &S::Break(l), &S::Continue(e));
                v[i] = S::Para(e, vec![], None, act, x);
                *c = true;
            }
        }
    }
}

fn es_actualizacion(s: &S) -> bool {
    matches!(s, S::Expr(E::Asig(..) | E::AsigOp(..) | E::Inc(..) | E::Llamar(..)))
}

fn mientras(v: &mut [S], i: usize, c: &mut bool) {
    let S::Mientras(e, k, d) = &mut v[i] else { return };
    let e = *e;
    if d.len() >= 2 {
        if let S::Etiq(l, _) = d[0] {
            if d[1..].iter().all(es_actualizacion) && !usa_continue(d, e) {
                let act = d.drain(1..).filter_map(|s| if let S::Expr(x) = s { Some(x) } else { None }).collect();
                let Some(S::Etiq(_, mut x)) = d.pop() else { return };
                cambiar_salto(&mut x, &S::Break(l), &S::Continue(e));
                let k = std::mem::replace(k, E::Este);
                v[i] = S::Para(e, vec![], Some(k), act, x);
                *c = true;
            }
        }
    }
}

fn intento(v: &mut Vec<S>, i: usize, c: &mut bool) {
    let S::Try(r, d, k, f) = &mut v[i] else { return };
    if d.len() != 1 {
        return;
    }
    let S::Try(r2, d2, k2, f2) = &mut d[0] else { return };
    let externo_solo_finally = r.is_empty() && k.is_empty() && f2.is_none();
    let interno_solo_recursos = !r2.is_empty() && r2.iter().all(|r| r.valor.is_some()) && k2.is_empty() && f2.is_none();
    if externo_solo_finally || interno_solo_recursos {
        let mut rs = std::mem::take(r);
        rs.append(r2);
        let d2 = std::mem::take(d2);
        let ks = if externo_solo_finally { std::mem::take(k2) } else { std::mem::take(k) };
        let f = f.take();
        v[i] = S::Try(rs, d2, ks, f);
        *c = true;
    }
}

/// Número de apariciones de una variable (lecturas y escrituras).
pub fn usos(v: &[S], x: u32) -> u32 {
    let mut n = 0;
    v.iter().for_each(|s| {
        s.todo_e(&mut |e| n += (*e == E::Var(x)) as u32);
        s.todo_s(&mut |s| {
            n += match s {
                S::Decl(y, _) | S::ParaCada(_, y, _, _) => (*y == x) as u32,
                S::Try(r, _, k, _) => r.iter().filter(|r| r.var == x).count() as u32 + k.iter().filter(|k| k.var == Some(x)).count() as u32,
                _ => 0,
            }
        });
    });
    n
}

/// `catch (T t) { e = t; … }` → `catch (T e) { … }`, si ninguna de las dos se usa fuera.
pub fn copias_captura(raiz: &mut Vec<S>) {
    let mut n: std::collections::HashMap<u32, u32> = Default::default();
    raiz.iter().for_each(|s| s.todo_e(&mut |e| if let E::Var(v) = e { *n.entry(*v).or_default() += 1 }));
    fn rec(v: &mut Vec<S>, n: &std::collections::HashMap<u32, u32>) {
        // Copia que nadie lee.
        v.retain(|s| !matches!(s, S::Expr(E::Asig(l, r)) if matches!((&**l, &**r), (E::Var(x), E::Var(_) | E::Excepcion) if n.get(x) == Some(&1))));
        for s in v {
            if let S::Try(_, _, k, _) = s {
                for k in k {
                    while let (Some(x), Some(S::Expr(E::Asig(l, r)))) = (k.var, k.cuerpo.first()) {
                        let E::Var(y) = **l else { break };
                        if **r != E::Var(x) || n.get(&x) != Some(&1) || n.get(&y).copied().unwrap_or(0) != usos(&k.cuerpo, y) {
                            break;
                        }
                        k.var = Some(y);
                        k.cuerpo.remove(0);
                    }
                }
            }
            s.bloques_mut(&mut |b| rec(b, n));
        }
    }
    rec(raiz, &n);
}

/// Primera sentencia real, atravesando etiquetas.
fn primera(s: &mut S) -> &mut S {
    if matches!(s, S::Etiq(_, d) if !d.is_empty()) {
        let S::Etiq(_, d) = s else { unreachable!() };
        return primera(&mut d[0]);
    }
    s
}

/// Une `monitorenter` con su bloque y cada recurso con su inicialización.
pub fn unir_ambitos(raiz: &mut Vec<S>) -> Result<(), String> {
    // Cuenta global de usos por variable.
    let mut n: std::collections::HashMap<u32, u32> = Default::default();
    raiz.iter().for_each(|s| {
        s.todo_e(&mut |e| if let E::Var(v) = e { *n.entry(*v).or_default() += 1 });
    });
    ambitos(raiz, &n)?;
    if busca_s(raiz, &|s| matches!(s, S::MonEnt(_) | S::MonSal(_)) || matches!(s, S::Sync(E::Lit(Lit::Nulo), _))) {
        return Err("monitorenter/monitorexit sin estructura de synchronized".into());
    }
    Ok(())
}

/// Saca `monitorenter` del principio del cuerpo de su `synchronized`.
fn toma(v: &mut Vec<S>) -> Option<E> {
    match v.first_mut()? {
        S::MonEnt(_) => match v.remove(0) {
            S::MonEnt(e) => Some(e),
            _ => None,
        },
        S::Etiq(_, d) => toma(d),
        _ => None,
    }
}

fn ambitos(v: &mut Vec<S>, n: &std::collections::HashMap<u32, u32>) -> Result<(), String> {
    let mut i = 0;
    while i < v.len() {
        // La toma del monitor es la primera sentencia de su propio bloque.
        if let S::Sync(x, d) = primera(&mut v[i]) {
            if *x == E::Lit(Lit::Nulo) {
                if let Some(e) = toma(d) {
                    *x = match e {
                        E::Asig(l, r) if matches!(*l, E::Var(l) if n.get(&l) == Some(&1)) => *r,
                        e => e,
                    };
                    if let (S::Sync(E::Var(x), _), Some(j)) = (&*primera(&mut v[i]), i.checked_sub(1)) {
                        let x = *x;
                        if let S::Expr(E::Asig(l, r)) = &mut v[j] {
                            // `l = X` justo antes, si nadie más usa l.
                            if **l == E::Var(x) && n.get(&x) == Some(&2) {
                                let r = std::mem::replace(&mut **r, E::Este);
                                if let S::Sync(x, _) = primera(&mut v[i]) {
                                    *x = r;
                                }
                                v.remove(j);
                                i = j;
                            }
                        }
                    }
                }
            }
        }
        if i + 1 < v.len() {
            let (izq, der) = v.split_at_mut(i + 1);
            let p = primera(&mut der[0]);
            match (&mut izq[i], p) {
                (S::MonEnt(e), S::Sync(x, _)) if *x == E::Lit(Lit::Nulo) => {
                    let e = std::mem::replace(e, E::Este);
                    *x = match e {
                        E::Asig(l, r) if matches!(*l, E::Var(l) if n.get(&l) == Some(&1)) => *r,
                        e => e,
                    };
                    v.remove(i);
                    // `l = X` justo antes, si nadie más usa l.
                    if i > 0 {
                        let (izq, der) = v.split_at_mut(i);
                        if let (S::Expr(E::Asig(l, r)), S::Sync(E::Var(x), _)) = (&mut izq[i - 1], primera(&mut der[0])) {
                            if **l == E::Var(*x) && n.get(x) == Some(&2) {
                                let r = std::mem::replace(&mut **r, E::Este);
                                if let S::Sync(x, _) = primera(&mut der[0]) {
                                    *x = r;
                                }
                                v.remove(i - 1);
                                i -= 1;
                            }
                        }
                    }
                    continue;
                }
                (S::Expr(E::Asig(l, r)), S::Try(rs, d, _, _)) if rs.len() == 1 && rs[0].valor.is_none() && **l == E::Var(rs[0].var) => {
                    let x = rs[0].var;
                    // Solo si la variable no se usa fuera del try.
                    if n.get(&x).copied().unwrap_or(0) == usos(d, x) + 1 {
                        rs[0].valor = Some(std::mem::replace(&mut **r, E::Este));
                        v.remove(i);
                        continue;
                    }
                }
                _ => {}
            }
        }
        let mut r = Ok(());
        v[i].bloques_mut(&mut |b| {
            if r.is_ok() {
                r = ambitos(b, n);
            }
        });
        r?;
        i += 1;
    }
    Ok(())
}
