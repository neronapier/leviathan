//! Parámetros: las copias que hace el bytecode vuelven a ser el propio parámetro, y el
//! `if (p === undefined) p = x` del principio, su valor por defecto.
use super::ast::*;
use super::declarar::{Cosa, Fuera};
use super::escribir::Fun;
use super::ir::subir;
use rustc_hash::FxHashMap;

fn cosa(e: &Ex) -> Option<Cosa> { match e { Ex::Var(v) => Some(Cosa::Var(*v)), Ex::Casilla(Ambito::Local(a), s) => Some(Cosa::Casilla(*a, *s)), _ => None } }

/// Sentencias iniciales que no estorban: nacimiento de ámbitos y valores constantes.
fn neutra(s: &St) -> bool { matches!(s, St::Ambito(_)) || matches!(s, St::Ex(Ex::Asigna(a, b)) if cosa(a).is_some() && b.constante()) }

fn igualar(f: &mut Fun, fuera: &[Option<Fuera>]) {
    let Ok(c) = &mut f.cuerpo else { return };
    // Sin optimizar: `x = undefined; x = p`, y `x = p === undefined ? d : p`.
    let mut i = 0;
    let mut lee: FxHashMap<u32, u32> = FxHashMap::default();
    for s in c.iter() { s.todas(&mut |e| if let Ex::Param(p) = e { *lee.entry(*p).or_default() += 1 }) }
    while i < c.len() {
        let St::Ex(Ex::Asigna(a, b)) = &c[i] else { if neutra(&c[i]) || matches!(&c[i], St::Si(e, a, b) if b.is_empty() && defecto(e, a).is_some()) { i += 1; continue } break };
        let Some(k) = cosa(a) else { break };
        let partes = match &**b { Ex::Param(p) => Some((*p, None)), Ex::Cond(x, d, q) => match (&**x, &**q) { (Ex::Bin(Bin::IgE, y, u), Ex::Param(p)) if **u == Ex::Indef && **y == Ex::Param(*p) && lee.get(p) == Some(&2) => Some((*p, Some((**d).clone()))), _ => None }, b if b.constante() => { i += 1; continue } _ => None };
        let Some((p, d)) = partes else { break };
        let x = (**a).clone();
        if let Some(j) = c[..i].iter().position(|s| matches!(s, St::Ex(Ex::Asigna(a, _)) if cosa(a) == Some(k))) {
            let mut usa = false;
            for s in &c[j + 1..i] { s.todas(&mut |e| usa |= *e == x) }
            if usa { break }
            c.remove(j);
            i -= 1;
        }
        i += 1;
        if let Some(d) = d {
            c[i - 1] = St::Ex(Ex::Asigna(x.clone().b(), Ex::Param(p).b()));
            c.insert(i, St::Si(Ex::Bin(Bin::IgE, x.clone().b(), Ex::Indef.b()), vec![St::Ex(Ex::Asigna(x.b(), d.b()))], vec![]));
            i += 1;
        }
    }
    let mut cop: Vec<(Cosa, u32)> = vec![];
    for s in c.iter() {
        match s {
            St::Ex(Ex::Asigna(a, b)) if let (Some(k), Ex::Param(p)) = (cosa(a), &**b) => cop.push((k, *p)),
            St::Si(e, a, b) if b.is_empty() && defecto(e, a).is_some() => {}
            s if neutra(s) => {}
            _ => break,
        }
    }
    if cop.is_empty() { return }
    // Escrituras de cada candidata y lecturas de cada parámetro.
    let mut esc: FxHashMap<Cosa, u32> = FxHashMap::default();
    let mut lee: FxHashMap<u32, u32> = FxHashMap::default();
    let mut args = false;
    let mut pone_param = false;
    fn va(l: &[St], amb: &[Ex], fuera: &[Option<Fuera>], esc: &mut FxHashMap<Cosa, u32>, lee: &mut FxHashMap<u32, u32>, args: &mut bool, pone: &mut bool) {
        for s in l {
            if let St::Intenta(_, Some((Some(v), _)), _) = s { *esc.entry(Cosa::Var(*v)).or_default() += 2 }
            if let St::Cada(_, _, a, ..) = s && let Some(k) = cosa(a) { *esc.entry(k).or_default() += 2 }
            s.exprs(&mut |e| e.cada(&mut |e| match e {
                Ex::Param(p) => *lee.entry(*p).or_default() += 1,
                Ex::Args => *args = true,
                Ex::Asigna(a, _) | Ex::AsignaOp(_, a, _) | Ex::Paso(_, _, a) => { if let Some(k) = cosa(a) { *esc.entry(k).or_default() += 1 } if matches!(**a, Ex::Param(_)) { *pone = true } }
                Ex::Func(g, en) => if let Ex::Entorno(en) = **en && let Some(Some(fu)) = fuera.get(*g as usize) {
                    for (&(n, s), &w) in fu { if w && let Some(Ambito::Local(a)) = subir(amb, en, n) { *esc.entry(Cosa::Casilla(a, s)).or_default() += 1 } }
                },
                _ => {}
            }));
            s.listas(&mut |l| va(l, amb, fuera, esc, lee, args, pone));
        }
    }
    va(c, &f.ambitos, fuera, &mut esc, &mut lee, &mut args, &mut pone_param);
    if pone_param { return }
    let mut mapa: FxHashMap<Cosa, u32> = FxHashMap::default();
    for (k, p) in &cop {
        let escrita = esc.get(k) != Some(&1);
        // Si la copia cambia, ha de ser la única forma de ver el parámetro.
        if escrita && (lee.get(p) != Some(&1) || args && !f.estricta) { continue }
        // Y ninguna otra copia del mismo parámetro puede cambiar.
        if !escrita && cop.iter().any(|(j, q)| q == p && esc.get(j) != Some(&1)) { continue }
        mapa.insert(*k, *p);
    }
    if mapa.is_empty() { return }
    c.retain(|s| !matches!(s, St::Ex(Ex::Asigna(a, b)) if matches!(&**b, Ex::Param(p) if cosa(a).is_some_and(|k| mapa.get(&k) == Some(p)))));
    for s in c.iter_mut() { s.cambia(&mut |e| if let Some(k) = cosa(e) && let Some(p) = mapa.get(&k) { *e = Ex::Param(*p) }) }
    for (k, p) in mapa { if let Cosa::Casilla(a, s) = k { f.alias.insert((a, s), p); } }
}

fn defecto<'a>(e: &Ex, a: &'a [St]) -> Option<(&'a Ex, &'a Ex)> {
    let Ex::Bin(Bin::IgE, x, u) = e else { return None };
    let [St::Ex(Ex::Asigna(y, d))] = a else { return None };
    (x == y && **u == Ex::Indef).then_some((y, d))
}

fn defectos(f: &mut Fun, nparam: u32) {
    let Ok(c) = &mut f.cuerpo else { return };
    let mut min = nparam;
    let mut i = 0;
    while i < c.len() {
        if neutra(&c[i]) { i += 1; continue }
        let St::Si(e, a, b) = &c[i] else { break };
        let Some((Ex::Param(p), d)) = defecto(e, a).filter(|_| b.is_empty()) else { break };
        if *p < min { break }
        let mut vale = true;
        d.cada(&mut |e| vale &= !matches!(e, Ex::Var(_) | Ex::Casilla(Ambito::Local(_), _) | Ex::Func(..) | Ex::Args | Ex::Yield(_) | Ex::YieldDe(_) | Ex::Await(_) | Ex::Entorno(_)) && !matches!(e, Ex::Param(q) if q >= p));
        if !vale { break }
        min = p + 1;
        let (p, d) = (*p, d.clone());
        f.defectos.insert(p, d);
        c.remove(i);
    }
}

fn es_next(s: &St, v: &Ex) -> bool {
    let p = |f: &Ex| matches!(f, Ex::Prop(o, k) if **o == *v && matches!(&**k, Ex::Str(k) if **k == *cad("next")));
    matches!(s, St::Ex(Ex::Llama(f, a)) if a.is_empty() && p(f)) || matches!(s, St::Ex(Ex::LlamaCon(f, t, a)) if a.is_empty() && **t == *v && p(f))
}

/// Sin optimizar, la envoltura también prepara casillas: valores constantes y funciones declaradas dentro.
fn previa(s: &St) -> bool { neutra(s) || matches!(s, St::Ex(Ex::Asigna(a, b)) if cosa(a).is_some() && matches!(**b, Ex::Func(..))) }

/// Función interior de una envoltura de generadora, y si la envoltura la hace avanzar una vez.
fn envoltura(c: &[St]) -> Option<(u32, bool)> {
    let r: Vec<&St> = c.iter().filter(|s| !previa(s)).collect();
    let de = |e: &Ex| match e { Ex::Ayuda(Ay::Generador, a) => match &a[0] { Ex::Func(g, _) => Some(*g), _ => None }, _ => None };
    match &r[..] {
        [St::Ret(Some(e))] => de(e).map(|g| (g, false)),
        [St::Ex(Ex::Asigna(v, e)), n, St::Ret(Some(w))] if w == &**v && es_next(n, v) => de(e).map(|g| (g, true)),
        _ => None,
    }
}

pub fn parametros(funs: &mut [Fun], fuera: &[Option<Fuera>]) {
    use rayon::prelude::*;
    funs.par_iter_mut().for_each(|f| igualar(f, fuera));
    let mut dentro: FxHashMap<u32, (u32, bool)> = FxHashMap::default();
    for (i, f) in funs.iter().enumerate() { if let Ok(c) = &f.cuerpo && let Some((g, n)) = envoltura(c) { dentro.insert(g, (i as u32, n)); } }
    let nps: Vec<u32> = funs.iter().map(|f| f.nparam).collect();
    funs.par_iter_mut().enumerate().for_each(|(i, f)| {
        let np = match dentro.get(&(i as u32)) { Some((w, _)) => f.nparam.max(nps[*w as usize]), None => f.nparam };
        // Desde la versión 97 los parámetros de la interior son los de la máquina de estados, no los del original.
        let np = if f.absorbe { nps[dentro.get(&(i as u32)).map_or(i, |w| w.0 as usize)] } else { np };
        if !f.cede || dentro.contains_key(&(i as u32)) { defectos(f, np) }
    });
    let mut v: Vec<(u32, u32, bool)> = dentro.into_iter().map(|(g, (w, n))| (w, g, n)).collect();
    v.sort_unstable();
    for (w, g, avanza) in v {
        if !avanza { continue }
        // El primer avance solo prepara los parámetros: llega al `yield` vacío del principio.
        let Some(Ok(c)) = funs.get_mut(g as usize).map(|f| &mut f.cuerpo) else { continue };
        let i = c.iter().position(|s| !neutra(s));
        let limpio = i.is_some_and(|i| matches!(&c[i], St::Ex(Ex::Yield(e)) if **e == Ex::Indef));
        if limpio && let Some(i) = i { c.remove(i); }
        let Ok(c) = &mut funs[w as usize].cuerpo else { continue };
        if limpio {
            let mut gen_ = None;
            c.retain_mut(|s| match s { s if previa(s) => true, St::Ex(Ex::Asigna(_, e)) => { gen_ = Some(e.toma()); false } _ => false });
            c.push(St::Ret(gen_));
        } else {
            // Preparación compleja (desestructurar parámetros): se crea la generadora y se avanza a mano.
            for s in c { if let St::Ex(Ex::Asigna(_, e)) = s && let Ex::Ayuda(Ay::Generador, a) = &mut **e { let f = a.remove(0); **e = Ex::Llama(f.prop(Ex::Lit("apply")).b(), vec![Ex::Este, Ex::Args]) } }
        }
    }
}
