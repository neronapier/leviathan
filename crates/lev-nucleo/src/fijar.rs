//! Cambios sobre el C ya generado que no tocan lo que hace: nombres de variables, de funciones y de tipos, y la forma en
//! que se declara un parámetro. Los de declaración los vuelve a comprobar quien los pide.
use crate::c::{tipo, Dest, FuncionC, E, S, Ty};
use rustc_hash::FxHashSet;
use std::sync::Arc;

fn hijos(e: &mut E) -> Vec<&mut E> {
    match e {
        E::Var(..) | E::Num(..) | E::Marco(_) | E::Entrada(_) | E::Dato(..) => vec![],
        E::Cast(_, a) | E::Bits(_, a) | E::Un(_, _, a) | E::Mem(_, a) | E::Campo { base: a, .. } | E::Apunta(a, _) => vec![a],
        E::Bin(_, _, a, b) | E::Div { a, b, .. } | E::Rotl(_, a, b) | E::Indice { base: a, i: b, .. } => vec![a, b],
        E::Si(a, b, c) | E::DivLarga { hi: a, lo: b, b: c, .. } => vec![a, b, c],
        E::Fma(_, v) => v.iter_mut().collect(),
        E::X87(_, _, _, v) => v.iter_mut().collect(),
    }
}
/// Primero los hijos: lo que `f` ponga en un nodo no se vuelve a visitar.
fn expresion(e: &mut E, f: &mut dyn FnMut(&mut E)) {
    hijos(e).into_iter().for_each(|x| expresion(x, f));
    f(e);
}
fn sentencias(v: &mut [S], f: &mut dyn FnMut(&mut S)) {
    for s in v {
        f(s);
        match s {
            S::Si(_, a, b) => { sentencias(a, f); sentencias(b, f) }
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) => sentencias(a, f),
            S::Para(i, _, p, a) => { sentencias(std::slice::from_mut(i), f); sentencias(std::slice::from_mut(p), f); sentencias(a, f) }
            S::Conmuta(_, c, d) => { c.iter_mut().for_each(|c| sentencias(&mut c.1, f)); sentencias(d, f) }
            _ => {}
        }
    }
}
/// Las expresiones que cuelgan directamente de una sentencia.
fn propias(s: &mut S) -> Vec<&mut E> {
    match s {
        S::Asigna(_, _, e, _) | S::Retorna(Some(e)) | S::Si(e, ..) | S::Mientras(e, _) | S::Hasta(_, e) | S::Conmuta(e, ..) | S::Para(_, e, ..) => vec![e],
        S::Guarda(_, a, b, _) | S::RetornaPar(a, b) => vec![a, b],
        S::RetornaVarios(v) => v.iter_mut().collect(),
        S::Llama { a, args, .. } => args.iter_mut().chain(if let Dest::Puntero(e) = a { Some(e) } else { None }).collect(),
        S::Bucle(_) | S::Rompe | S::Continua | S::Ve(_) | S::Etiqueta(_) | S::Retorna(None) | S::Trampa => vec![],
    }
}
fn todas(c: &mut FuncionC, f: &mut dyn FnMut(&mut E)) {
    sentencias(&mut c.cuerpo, &mut |s| propias(s).into_iter().for_each(|e| expresion(e, f)));
}

/// Cambia nombres de variables. `r1.a` es una mitad de `r1`: esas variables no se renombran.
pub fn renombrar(c: &mut FuncionC, de: &dyn Fn(&str) -> Option<String>) {
    let pon = |n: &mut String| if let Some(x) = de(n) { *n = x };
    c.params.iter_mut().chain(&mut c.vars).for_each(|v| pon(&mut v.0));
    c.punteros.iter_mut().for_each(|v| pon(&mut v.0));
    sentencias(&mut c.cuerpo, &mut |s| match s {
        S::Asigna(n, ..) => pon(n),
        S::Llama { r, r2, mas, .. } => {
            if let Some(r) = r { pon(&mut r.0) }
            if let Some(r) = r2 { pon(r) }
            mas.iter_mut().for_each(|m| pon(&mut m.1));
        }
        _ => {}
    });
    todas(c, &mut |e| if let E::Var(n, _) = e { pon(n) });
}
/// Todos los nombres de variables que declara.
pub fn nombres(c: &FuncionC) -> FxHashSet<String> {
    c.params.iter().chain(&c.vars).map(|v| v.0.split('.').next().unwrap_or_default().to_string()).chain(c.registros.iter().map(|r| r.0.clone())).collect()
}
/// Cambia los nombres de las funciones a las que llama, por su dirección, y el suyo.
pub fn renombrar_funciones(c: &mut FuncionC, dir: u64, de: &dyn Fn(u64) -> Option<String>) {
    if let Some(n) = de(dir) { c.nombre = n }
    sentencias(&mut c.cuerpo, &mut |s| if let S::Llama { a: Dest::Func(d, n), .. } = s && let Some(x) = de(*d) { *n = x });
}
/// Cambia los tipos con nombre: `struct x` en los campos y `struct x *` en los punteros. `campo` recibe el tipo de antes.
pub fn renombrar_tipos(c: &mut FuncionC, de: &mut dyn FnMut(&str) -> Option<Arc<str>>, campo: &dyn Fn(&str, u64) -> Option<Arc<str>>) {
    let puntero = |t: &mut Arc<str>, de: &mut dyn FnMut(&str) -> Option<Arc<str>>| if let Some(x) = t.strip_suffix(" *").and_then(de) { *t = format!("{x} *").into() };
    c.punteros.iter_mut().for_each(|p| puntero(&mut p.1, de));
    todas(c, &mut |e| match e {
        E::Apunta(_, t) => puntero(t, de),
        E::Campo { tipo, campo: n, desp, .. } => {
            if let Some(x) = campo(tipo, *desp) { *n = x }
            if let Some(x) = de(tipo) { *tipo = x }
        }
        _ => {}
    });
}
/// Declara un parámetro como puntero `t` (`void *`, `struct x *`).
pub fn apuntar(c: &mut FuncionC, n: &str, t: &str) -> bool {
    if c.punteros.iter().any(|p| p.0 == n) || !c.params.iter().any(|p| p.0 == n && p.1 == Ty::N(64)) { return false }
    let t: Arc<str> = t.into();
    todas(c, &mut |e| if matches!(e, E::Var(m, Ty::N(64)) if m == n) { *e = E::Apunta(Box::new(e.clone()), t.clone()) });
    c.punteros.push((n.into(), t));
    true
}
/// Declara un parámetro con otro tipo entero que contiene al suyo. Donde se usa se convierte al que tenía.
pub fn declarar(c: &mut FuncionC, n: &str, t: Ty) -> bool {
    let entero = |t: Ty| matches!(t, Ty::I(_) | Ty::N(_));
    let Some(k) = c.params.iter().position(|p| p.0 == n) else { return false };
    let viejo = c.params[k].1;
    if viejo == t { return true }
    if !entero(viejo) || !entero(t) || t.bits() < viejo.bits() || c.punteros.iter().any(|p| p.0 == n) { return false }
    c.params[k].1 = t;
    todas(c, &mut |e| if matches!(e, E::Var(m, _) if m == n) { *e = E::Cast(tipo(e), Box::new(E::Var(n.into(), t))) });
    let conv = |e: &mut E| { let x = std::mem::replace(e, E::Num(0, t)); *e = E::Cast(t, Box::new(x)) };
    let mut otra = false;
    sentencias(&mut c.cuerpo, &mut |s| match s {
        S::Asigna(m, w, e, _) if m == n => { *w = t; conv(e) }
        // El resultado de una llamada se guarda tal como llega: ahí no se puede convertir.
        S::Llama { r: Some(r), .. } if r.0 == n => otra = true,
        _ => {}
    });
    !otra
}
