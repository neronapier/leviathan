//! Dónde nace cada variable local.

use crate::flujo::Var;
use crate::ir::*;
use std::collections::HashMap;

/// Lua admite 200 locales activas.
const MUCHAS: usize = 150;

struct Lista {
    madre: usize,
    /// Sentencia de la madre que la contiene.
    en: usize,
    bucle: bool,
    hondo: u32,
}

#[derive(Clone, Copy)]
struct Sitio {
    lista: usize,
    i: usize,
}

pub fn declara(cuerpo: Vec<S>, vars: &mut Vec<Var>) -> Result<Vec<S>, String> {
    let c = simples(cuerpo);
    let mut defs = HashMap::new();
    cuenta_defs(&c, &mut defs);
    let c = cierres(c, vars, &defs);
    let mut saltos = HashMap::new();
    cuenta_saltos(&c, &mut saltos);
    let mut c = ambitos(c, vars, &saltos)?;
    crate::sin_cierres(&mut c, None);
    let mut listas = vec![];
    let mut sitios = busca(&c, vars, &mut listas);
    if sitios.iter().flatten().count() > MUCHAS {
        junta(&mut c, vars);
        listas.clear();
        sitios = busca(&c, vars, &mut listas);
    }
    // Por lista: variable y sentencia ante la que nace.
    let mut nacen: HashMap<usize, Vec<(usize, V)>> = HashMap::new();
    let mut ref_listas: Vec<&Vec<S>> = vec![];
    enumera(&c, &mut ref_listas);
    for (v, s) in sitios.iter().enumerate() {
        let Some(mut s) = *s else { continue };
        let v = v as V;
        while !directa(ref_listas[s.lista].get(s.i), v) && en_bucle(&listas, s.lista).is_some() && lee_antes(&ref_listas[s.lista][s.i..], v).0 {
            if vars[v as usize].capt {
                if !vars[v as usize].lleva {
                    // Es nueva en cada vuelta: ningún camino la lee antes de darle valor.
                    break;
                }
                return Err("variable capturada con valor de otra vuelta del bucle".into());
            }
            let Some(x) = en_bucle(&listas, s.lista) else { break };
            s = x;
        }
        nacen.entry(s.lista).or_default().push((s.i, v));
    }
    let mut n = 0;
    let c = coloca(c, &mut nacen, &mut n, false)?;
    Ok(c)
}

/// Sitio, en la lista de fuera, del bucle más cercano que contiene esta.
fn en_bucle(l: &[Lista], mut i: usize) -> Option<Sitio> {
    while i != 0 {
        let x = &l[i];
        if x.bucle {
            return Some(Sitio { lista: x.madre, i: x.en });
        }
        i = x.madre;
    }
    None
}

/// La sentencia es la que da a `v` su primer valor.
fn directa(s: Option<&S>, v: V) -> bool {
    match s {
        Some(S::Pon(w, E::Fn(..), _)) => *w == v,
        Some(s @ (S::Pon(..) | S::PonV(..))) => s.pone().contains(&v) && !s.exs().iter().any(|e| e.usa(v)),
        _ => false,
    }
}

/// Parte las sentencias que no existen en Lua.
fn simples(v: Vec<S>) -> Vec<S> {
    let mut out = Vec::with_capacity(v.len());
    for s in v {
        match s {
            S::Metodo(f, o, x, n) => {
                out.push(S::Pon(o, x, 0));
                out.push(S::Pon(f, E::Ind(Box::new(E::Var(o)), Box::new(E::Str(n))), 0));
            }
            S::Lista(t, i, v) => out.extend(v.into_iter().zip(i..).map(|(x, i)| match x {
                E::Todos(x) => S::Abierta(t, i, *x),
                x => S::PonInd(E::Var(t), E::Int(i), x, 0),
            })),
            s => out.push(s.dentro(&mut simples)),
        }
    }
    out
}

fn cuenta_defs(v: &[S], u: &mut HashMap<V, u32>) {
    for s in v {
        s.pone().into_iter().for_each(|v| *u.entry(v).or_default() += 1);
        s.cuerpos().into_iter().for_each(|c| cuenta_defs(c, u));
    }
}

/// `<close>` acompaña a la declaración: si el valor se calculó antes, lo recibe una variable nueva.
fn cierres(v: Vec<S>, vars: &mut Vec<Var>, defs: &HashMap<V, u32>) -> Vec<S> {
    let mut out: Vec<S> = Vec::with_capacity(v.len());
    for s in v {
        match s {
            S::PorCerrar(v) if !matches!(out.last(), Some(S::Pon(w, x, _)) if *w == v && !x.usa(v) && defs.get(w) == Some(&1)) => {
                let t = vars.len() as V;
                vars.push(Var { reg: vars[v as usize].reg, ini: u32::MAX, ..Var::default() });
                out.push(S::Pon(t, E::Var(v), u32::MAX));
                out.push(S::PorCerrar(t));
            }
            s => out.push(s.dentro(&mut |c| cierres(c, vars, defs))),
        }
    }
    out
}

fn cuenta_saltos(v: &[S], u: &mut HashMap<L, u32>) {
    for s in v {
        if let S::Salta(l) = s {
            *u.entry(*l).or_default() += 1;
        }
        s.cuerpos().into_iter().for_each(|c| cuenta_saltos(c, u));
    }
}

/// ¿Se salta a `l` sin cerrar antes el registro?
fn sin_cerrar(v: &[S], l: L, r: u32) -> bool {
    v.iter().enumerate().any(|(i, s)| match s {
        S::Salta(m) => *m == l && !(i > 0 && matches!(v[i - 1], S::Cierra(k) if k <= r)),
        s => s.cuerpos().into_iter().any(|c| sin_cerrar(c, l, r)),
    })
}

/// Bloques de las variables `<close>`: hasta donde el bytecode las cierra.
fn ambitos(v: Vec<S>, vars: &[Var], saltos: &HashMap<L, u32>) -> Result<Vec<S>, String> {
    let mut out: Vec<S> = Vec::with_capacity(v.len());
    let mut abiertos: Vec<(usize, u32)> = vec![];
    let cierra = |out: &mut Vec<S>, i: usize| {
        let mut d = out.split_off(i);
        // Una etiqueta a la que se llega desde fuera ya no es del bloque.
        let mut dentro = HashMap::new();
        cuenta_saltos(&d, &mut dentro);
        let j = d.iter().position(|s| matches!(s, S::Etiqueta(l) if saltos.get(l) != dentro.get(l))).unwrap_or(d.len());
        let cola = d.split_off(j);
        out.push(S::Ambito(d));
        out.extend(cola);
    };
    let mut it = v.into_iter();
    while let Some(mut s) = it.next() {
        match s {
            S::Cierra(k) => {
                while let Some((i, r)) = abiertos.pop_if(|a| a.1 >= k) {
                    // Si más adelante hay una etiqueta a la que se salta sin cerrar, el bloque aún sigue.
                    if it.as_slice().iter().any(|s| matches!(s, S::Etiqueta(l) if sin_cerrar(&out[i..], *l, r))) {
                        if !matches!(it.as_slice().first(), Some(S::Retorna(_) | S::Salta(_) | S::Rompe | S::Continua)) {
                            return Err("ámbito de una variable <close> sin explicar".into());
                        }
                        abiertos.push((i, r));
                        break;
                    }
                    cierra(&mut out, i);
                }
                // Queda como señal para los niveles de fuera.
                out.push(S::Cierra(k));
            }
            S::Etiqueta(l) => {
                // Se llega desde fuera del bloque: ya ha terminado.
                while let Some((i, _)) = abiertos.pop_if(|a| {
                    let mut dentro = HashMap::new();
                    cuenta_saltos(&out[a.0..], &mut dentro);
                    saltos.get(&l) != dentro.get(&l)
                }) {
                    cierra(&mut out, i);
                }
                out.push(s);
            }
            S::PorCerrar(v) => {
                abiertos.push((out.len().saturating_sub(1), vars[v as usize].reg));
                out.push(s);
            }
            _ => {
                for c in s.cuerpos_mut() {
                    *c = ambitos(std::mem::take(c), vars, saltos)?;
                }
                out.push(s);
            }
        }
    }
    while let Some((i, _)) = abiertos.pop() {
        if out[i..].iter().any(|s| matches!(s, S::Etiqueta(_))) {
            cierra(&mut out, i);
        }
    }
    Ok(out)
}

fn enumera<'a>(v: &'a Vec<S>, l: &mut Vec<&'a Vec<S>>) {
    l.push(v);
    v.iter().for_each(|s| s.cuerpos().into_iter().for_each(|c| enumera(c, l)));
}

/// Lista más interior que contiene todas las apariciones de cada variable, y la primera de ellas.
fn busca(c: &[S], vars: &[Var], listas: &mut Vec<Lista>) -> Vec<Option<Sitio>> {
    let mut propias = vec![false; vars.len()];
    for (p, v) in propias.iter_mut().zip(vars) {
        *p = v.param.is_some();
    }
    let mut r = vec![None; vars.len()];
    recorre(c, 0, listas, &mut r, &mut propias, Lista { madre: 0, en: 0, bucle: false, hondo: 0 });
    r.iter_mut().zip(propias).filter(|(_, p)| *p).for_each(|(s, _)| *s = None);
    r
}

fn recorre(c: &[S], hondo: u32, listas: &mut Vec<Lista>, r: &mut [Option<Sitio>], propias: &mut [bool], esta: Lista) {
    let yo = listas.len();
    listas.push(Lista { hondo, ..esta });
    for (i, s) in c.iter().enumerate() {
        let en = if matches!(s, S::Hasta(..)) { None } else { Some(i) };
        let mut anota = |v: V| une(&mut r[v as usize], Sitio { lista: yo, i }, listas);
        if en.is_some() {
            s.exs().into_iter().for_each(|e| e.vars(&mut anota));
        }
        s.pone().into_iter().for_each(&mut anota);
        match s {
            S::PorCerrar(v) | S::Abierta(v, ..) => anota(*v),
            S::ParaN(_, v, ..) => propias[*v as usize] = true,
            S::ParaG(_, v, ..) => v.iter().for_each(|v| propias[*v as usize] = true),
            _ => {}
        }
        for b in s.cuerpos() {
            let k = listas.len();
            recorre(b, hondo + 1, listas, r, propias, Lista { madre: yo, en: i, bucle: s.bucle(), hondo: 0 });
            // La condición de `until` ve las variables del cuerpo.
            if let S::Hasta(_, x) = s {
                x.vars(&mut |v| une(&mut r[v as usize], Sitio { lista: k, i: b.len() }, listas));
            }
        }
    }
}

fn une(r: &mut Option<Sitio>, mut s: Sitio, l: &[Lista]) {
    let sube = |s: &mut Sitio| *s = Sitio { lista: l[s.lista].madre, i: l[s.lista].en };
    if let Some(mut a) = *r {
        while a.lista != s.lista {
            if l[a.lista].hondo >= l[s.lista].hondo { sube(&mut a) } else { sube(&mut s) }
        }
        s.i = s.i.min(a.i);
    }
    *r = Some(s);
}

/// ¿Puede leerse antes de tener valor? ¿Lo tiene seguro al acabar?
fn lee_antes(v: &[S], x: V) -> (bool, bool) {
    if v.iter().any(|s| matches!(s, S::Etiqueta(_))) {
        return (v.iter().any(|s| lee(s, x)), false);
    }
    for s in v {
        if !matches!(s, S::Hasta(..)) && (s.exs().iter().any(|e| e.usa(x)) || matches!(s, S::Abierta(v, ..) if *v == x)) {
            return (true, false);
        }
        if s.pone().contains(&x) {
            return (false, true);
        }
        match s {
            S::Rompe | S::Retorna(_) | S::Salta(_) | S::Continua => return (false, true),
            S::Si(_, a, b) => {
                let (a, b) = (lee_antes(a, x), lee_antes(b, x));
                if a.0 || b.0 {
                    return (true, false);
                }
                if a.1 && b.1 {
                    return (false, true);
                }
            }
            S::Ambito(a) => {
                let r = lee_antes(a, x);
                if r.0 || r.1 {
                    return r;
                }
            }
            S::Hasta(a, k) => {
                let r = lee_antes(a, x);
                if r.0 || !r.1 && k.usa(x) {
                    return (true, false);
                }
                // Un `break` pudo saltarse la asignación.
                if r.1 && !rompe(a) {
                    return (false, true);
                }
            }
            S::Siempre(a) | S::Mientras(_, a) | S::ParaN(.., a) | S::ParaG(.., a) => {
                if lee_antes(a, x).0 {
                    return (true, false);
                }
            }
            _ => {}
        }
    }
    (false, false)
}

fn rompe(v: &[S]) -> bool {
    v.iter().any(|s| matches!(s, S::Rompe | S::Salta(_)) || s.cuerpos().into_iter().any(|c| rompe(c)))
}

fn lee(s: &S, x: V) -> bool {
    matches!(s, S::Abierta(v, ..) if *v == x) || s.exs().iter().any(|e| e.usa(x)) || s.cuerpos().into_iter().flatten().any(|s| lee(s, x))
}

/// Una sola variable por registro para los temporales sin nombre.
fn junta(c: &mut [S], vars: &mut [Var]) {
    let mut de: HashMap<u32, V> = HashMap::new();
    let mut a: Vec<V> = (0..vars.len() as u32).collect();
    let mut bucle = vec![false; vars.len()];
    marca(c, &mut bucle);
    for (i, v) in vars.iter().enumerate() {
        if v.nombre.is_none() && v.param.is_none() && !v.capt && !bucle[i] {
            a[i] = *de.entry(v.reg).or_insert(i as u32);
        }
    }
    c.iter_mut().for_each(|s| cambia(s, &a));
}

fn marca(c: &[S], b: &mut [bool]) {
    for s in c {
        match s {
            S::ParaN(_, v, ..) | S::PorCerrar(v) => b[*v as usize] = true,
            S::ParaG(_, v, ..) => v.iter().for_each(|v| b[*v as usize] = true),
            _ => {}
        }
        s.cuerpos().into_iter().for_each(|c| marca(c, b));
    }
}

fn cambia(s: &mut S, a: &[V]) {
    fn ex(e: &mut E, a: &[V]) {
        match e {
            E::Var(v) => *v = a[*v as usize],
            E::Fn(_, c) => c.iter_mut().for_each(|c| if let Cap::Var(v) = c { *v = a[*v as usize] }),
            _ => e.hijos_mut().into_iter().for_each(|h| ex(h, a)),
        }
    }
    s.exs_mut().into_iter().for_each(|e| ex(e, a));
    match s {
        S::Pon(v, ..) | S::PorCerrar(v) | S::Abierta(v, ..) => *v = a[*v as usize],
        S::PonV(v, _) => v.iter_mut().for_each(|v| *v = a[*v as usize]),
        _ => {}
    }
    s.cuerpos_mut().into_iter().flatten().for_each(|s| cambia(s, a));
}

fn coloca(v: Vec<S>, nacen: &mut HashMap<usize, Vec<(usize, V)>>, n: &mut usize, hasta: bool) -> Result<Vec<S>, String> {
    let mut aqui = nacen.remove(n).unwrap_or_default();
    *n += 1;
    aqui.sort_unstable();
    let mut aqui = aqui.into_iter().peekable();
    let mut out: Vec<S> = Vec::with_capacity(v.len() + 4);
    for (i, mut s) in v.into_iter().enumerate() {
        let mut nuevas = vec![];
        while let Some((_, v)) = aqui.next_if(|x| x.0 <= i) {
            nuevas.push(v);
        }
        let puestas = s.pone();
        let entera = !nuevas.is_empty() && !puestas.is_empty() && puestas.iter().all(|v| nuevas.contains(v) && directa(Some(&s), *v));
        if entera {
            nuevas.retain(|v| !puestas.contains(v));
        }
        if !nuevas.is_empty() {
            out.push(S::Declara(nuevas));
        }
        let h = matches!(s, S::Hasta(..));
        for c in s.cuerpos_mut() {
            *c = coloca(std::mem::take(c), nacen, n, h)?;
        }
        out.push(match s {
            S::Pon(v, x, _) if entera => S::Local(vec![v], vec![x]),
            S::PonV(v, x) if entera => S::Local(v, vec![E::Todos(Box::new(x))]),
            s => s,
        });
    }
    let resto: Vec<V> = aqui.map(|x| x.1).collect();
    if !resto.is_empty() {
        out.push(S::Declara(resto));
    }
    for i in 0..out.len() {
        if matches!(out[i], S::PorCerrar(_)) && !matches!((i.checked_sub(1).map(|j| &out[j]), &out[i]), (Some(S::Local(v, _)), S::PorCerrar(w)) if v[..] == [*w]) {
            return Err("variable <close> sin valor inicial".into());
        }
    }
    while saltadas(&mut out, hasta)? {}
    Ok(out)
}

fn contiene(s: &S, l: L) -> bool {
    matches!(s, S::Salta(m) if *m == l) || s.cuerpos().into_iter().flatten().any(|s| contiene(s, l))
}

/// Un `goto` no puede entrar en el ámbito de una local: se declara antes de él.
fn saltadas(v: &mut Vec<S>, hasta: bool) -> Result<bool, String> {
    let (mut j, mut algo) = (0, false);
    while j < v.len() {
        let S::Etiqueta(l) = v[j] else {
            j += 1;
            continue;
        };
        let al_final = !hasta && v[j..].iter().all(|s| matches!(s, S::Etiqueta(_)));
        let primero = v[..j].iter().position(|s| contiene(s, l));
        if let (false, Some(i)) = (al_final, primero) {
            let mut suben = vec![];
            let mut k = i + 1;
            while k < j {
                match std::mem::replace(&mut v[k], S::Rompe) {
                    S::Declara(x) => {
                        suben.extend(x);
                        v.remove(k);
                        j -= 1;
                        continue;
                    }
                    S::Local(mut x, mut e) => {
                        if matches!(v.get(k + 1), Some(S::PorCerrar(_))) {
                            return Err("salto por encima de una variable <close>".into());
                        }
                        suben.extend(&x);
                        v[k] = match (x.len(), e.pop()) {
                            (1, Some(e)) if !matches!(e, E::Todos(_)) => S::Pon(x.remove(0), e, 0),
                            (_, Some(E::Todos(e))) => S::PonV(x, *e),
                            _ => return Err("declaración imposible".into()),
                        };
                    }
                    s => v[k] = s,
                }
                k += 1;
            }
            if !suben.is_empty() {
                algo = true;
                v.insert(i, S::Declara(suben));
                j += 1;
            }
        }
        j += 1;
    }
    Ok(algo)
}
