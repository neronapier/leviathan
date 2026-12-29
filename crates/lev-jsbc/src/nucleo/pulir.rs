//! Pulido del árbol: saltos, plegado de temporales, condiciones, bucles y literales.
use super::ast::*;
use super::ir::puro;

#[derive(Default)]
struct Cuenta { usos: Vec<u32>, defs: Vec<u32>, num: Vec<bool>, manejadores: bool }

fn contar(l: &[St], n: u32) -> Cuenta {
    let mut c = Cuenta { usos: vec![0; n as usize], defs: vec![0; n as usize], num: vec![true; n as usize], manejadores: false };
    fn ex(e: &Ex, c: &mut Cuenta) {
        match e {
            Ex::Asigna(a, b) if matches!(**a, Ex::Var(_)) => { if let Ex::Var(v) = **a { c.defs[v as usize] += 1 } ex(b, c) }
            Ex::AsignaOp(_, a, _) | Ex::Paso(_, _, a) if matches!(**a, Ex::Var(_)) => { if let Ex::Var(v) = **a { c.defs[v as usize] += 1; } e.hijos(&mut |h| ex(h, c)) }
            Ex::Var(v) => c.usos[*v as usize] += 1,
            e => e.hijos(&mut |h| ex(h, c)),
        }
    }
    fn lista(l: &[St], c: &mut Cuenta) {
        for s in l {
            match s {
                St::Decl(_, a, b) => { if let Ex::Var(v) = a { c.defs[*v as usize] += 1 } if let Some(b) = b { ex(b, c) } }
                St::Cada(_, _, a, b, _) => { if let Ex::Var(v) = a { c.defs[*v as usize] += 1; c.num[*v as usize] = false } else { ex(a, c) } ex(b, c) }
                s => s.exprs(&mut |e| ex(e, c)),
            }
            if let St::Intenta(_, Some((p, _)), _) = s { c.manejadores = true; if let Some(p) = p { c.defs[*p as usize] += 1; c.num[*p as usize] = false } }
            if matches!(s, St::Intenta(..)) { c.manejadores = true }
            s.listas(&mut |l| lista(l, c));
        }
    }
    lista(l, &mut c);
    // Variables que solo reciben números.
    for v in 0..n as usize { if c.defs[v] == 0 { c.num[v] = false } }
    let mut asig: Vec<(Var, &Ex)> = vec![];
    for s in l { s.todas(&mut |e| if let Ex::Asigna(a, b) = e && let Ex::Var(v) = **a { asig.push((v, b)) }) }
    fn decl<'a>(l: &'a [St], v: &mut Vec<(Var, &'a Ex)>) { for s in l { if let St::Decl(_, Ex::Var(a), Some(b)) = s { v.push((*a, b)) } s.listas(&mut |l| decl(l, v)) } }
    decl(l, &mut asig);
    loop {
        let mut cambio = false;
        for (v, e) in &asig { if c.num[*v as usize] && !numerico(e, &c.num) { c.num[*v as usize] = false; cambio = true } }
        if !cambio { break }
    }
    c
}

/// ¿Da siempre un número (no un entero grande)?
fn numerico(e: &Ex, num: &[bool]) -> bool {
    match e {
        Ex::Num(_) | Ex::Ayuda(Ay::ExpandeEn, _) | Ex::Bin(Bin::DerU, ..) | Ex::Un(Uni::Mas, _) => true,
        Ex::Var(v) => num.get(*v as usize).copied().unwrap_or(false),
        Ex::Bin(Bin::Suma, a, b) => numerico(a, num) && numerico(b, num),
        // Un operando numérico basta: mezclar números y enteros grandes falla.
        Ex::Bin(Bin::Resta | Bin::Mul | Bin::Div | Bin::Mod | Bin::Izq | Bin::Der | Bin::Y | Bin::O | Bin::Xor | Bin::Exp, a, b) => numerico(a, num) || numerico(b, num),
        Ex::Un(Uni::Neg | Uni::NoBit, a) => numerico(a, num),
        Ex::Cond(_, a, b) | Ex::Log(_, a, b) => numerico(a, num) && numerico(b, num),
        Ex::Asigna(_, b) => numerico(b, num),
        Ex::Ayuda(Ay::Mas1 | Ay::Menos1 | Ay::ANumero, a) => numerico(&a[0], num),
        Ex::Paso(_, _, a) | Ex::AsignaOp(_, a, _) => numerico(a, num),
        _ => false,
    }
}

/// Qué hace una expresión al evaluarse.
#[derive(Clone, Default, Debug)]
pub struct Efecto { hace: bool, lee: bool, vars: Vec<Var>, pone: Vec<Var> }

impl Efecto {
    fn suma(&mut self, e: &Ex, num: &[bool]) {
        match e {
            Ex::Var(v) => self.vars.push(*v),
            Ex::Asigna(a, b) => {
                match &**a { Ex::Var(v) => self.pone.push(*v), a => { a.hijos(&mut |h| self.suma(h, num)); self.hace = true } }
                self.suma(b, num);
            }
            Ex::AsignaOp(_, a, b) => {
                match &**a { Ex::Var(v) => { self.pone.push(*v); self.vars.push(*v) } a => { a.hijos(&mut |h| self.suma(h, num)); self.hace = true } }
                self.suma(b, num);
                if !numerico(e, num) { self.hace = true }
            }
            Ex::Paso(_, _, a) => {
                match &**a { Ex::Var(v) => { self.pone.push(*v); self.vars.push(*v) } a => { a.hijos(&mut |h| self.suma(h, num)); self.hace = true } }
                if !numerico(a, num) { self.hace = true }
            }
            Ex::Bin(Bin::IgE | Bin::NoIgE, a, b) => { self.suma(a, num); self.suma(b, num) }
            Ex::Bin(_, a, b) => { self.suma(a, num); self.suma(b, num); if !(simple(a, num) && simple(b, num)) { self.hace = true } }
            Ex::Un(Uni::No | Uni::Typeof, a) => match &**a { Ex::Global(_) => self.lee = true, a => self.suma(a, num) },
            Ex::Un(Uni::Neg | Uni::Mas | Uni::NoBit, a) => { self.suma(a, num); if !simple(a, num) { self.hace = true } }
            Ex::Log(_, a, b) => { self.suma(a, num); self.suma(b, num) }
            Ex::Cond(a, b, c) => { self.suma(a, num); self.suma(b, num); self.suma(c, num) }
            Ex::Casilla(..) => self.lee = true,
            Ex::Func(..) | Ex::Regex(..) | Ex::Resto(_) => {}
            Ex::Matriz(v) => { v.iter().for_each(|x| self.suma(x, num)); }
            Ex::Objeto(v) => v.iter().for_each(|m| match m { Miembro::Valor(k, x) if k.constante() => self.suma(x, num), m => { self.hace = true; m.hijos(&mut |h| self.suma(h, num)) } }),
            // `f.prototype` de una clase recién creada, o el padre de un objeto: lecturas.
            Ex::Ayuda(Ay::Vivo | Ay::Padre | Ay::LeeRanura | Ay::Prototipo, v) => { self.lee = true; v.iter().for_each(|x| self.suma(x, num)) }
            e if e.constante() => {}
            e => { self.hace = true; e.hijos(&mut |h| self.suma(h, num)) }
        }
    }
    fn de(e: &Ex, num: &[bool]) -> Efecto { let mut r = Efecto::default(); r.suma(e, num); r }
    fn conmuta(&self, o: &Efecto, man: bool) -> bool {
        !(self.hace && (o.hace || o.lee) || self.lee && o.hace)
            && !self.pone.iter().any(|v| o.vars.contains(v) || o.pone.contains(v))
            && !o.pone.iter().any(|v| self.vars.contains(v))
            // Con manejadores, una asignación puede verse desde el `catch`.
            && !(man && (self.hace && !o.pone.is_empty() || o.hace && !self.pone.is_empty()))
    }
    fn nada(&self) -> bool { !self.hace && !self.lee && self.vars.is_empty() && self.pone.is_empty() }
}

/// Primitivo seguro: operar con él no llama a código ajeno.
fn simple(e: &Ex, num: &[bool]) -> bool {
    matches!(e, Ex::Num(_) | Ex::Str(_) | Ex::Lit(_) | Ex::Bool(_) | Ex::Nulo | Ex::Indef | Ex::Un(Uni::Typeof | Uni::No, _)) || numerico(e, num)
}

/// Busca el único uso de `v` siguiendo el orden de evaluación. Deja en `antes` lo que se evalúa antes.
/// `Some(true)`: encontrado en un sitio que se evalúa siempre; `Some(false)`: encontrado en una rama.
fn camino(e: &Ex, v: Var, antes: &mut Efecto, num: &[bool]) -> Option<bool> {
    match e {
        Ex::Var(x) if *x == v => return Some(true),
        Ex::Log(_, a, b) => {
            if let Some(r) = camino(a, v, antes, num) { return Some(r) }
            if b.usa(v) { return Some(false) }
        }
        Ex::Cond(a, b, c) => {
            if let Some(r) = camino(a, v, antes, num) { return Some(r) }
            if b.usa(v) || c.usa(v) { return Some(false) }
        }
        Ex::Asigna(a, b) | Ex::AsignaOp(_, a, b) => {
            // Del destino se evalúan antes el objeto y la clave.
            let mut r = None;
            a.hijos(&mut |h| if r.is_none() { r = camino(h, v, antes, num) });
            if r.is_some() { return r }
            if matches!(e, Ex::AsignaOp(..)) { antes.suma(a, num) }
            if let Some(r) = camino(b, v, antes, num) { return Some(r) }
            match &**a { Ex::Var(x) => antes.pone.push(*x), _ => antes.hace = true }
            return None;
        }
        Ex::Paso(..) => { if e.usa(v) { return Some(false) } }
        Ex::Func(..) | Ex::Clase(_) if e.usa(v) => return Some(false),
        Ex::Prop(..) | Ex::Llama(..) | Ex::LlamaCon(..) | Ex::Nuevo(..) | Ex::Bin(..) | Ex::Un(..) | Ex::Matriz(_) | Ex::Objeto(_) | Ex::Ayuda(..) | Ex::Plantilla(..) | Ex::Yield(_) | Ex::Await(_) | Ex::YieldDe(_) | Ex::Expande(_) | Ex::Super(_) | Ex::Coma(_) => {
            let mut r = None;
            e.hijos(&mut |h| if r.is_none() { r = camino(h, v, antes, num) });
            if r.is_some() { return r }
            // Los hijos ya están sumados: falta lo que hace el propio nodo.
            let mut q = Efecto::default();
            q.suma(e, num);
            antes.hace |= q.hace;
            antes.lee |= q.lee;
            return None;
        }
        _ => if e.usa(v) { return Some(false) },
    }
    antes.suma(e, num);
    None
}

fn sustituye(e: &mut Ex, v: Var, x: &mut Option<Ex>) {
    if matches!(e, Ex::Var(y) if *y == v) { if let Some(x) = x.take() { *e = x } return }
    e.hijos_mut(&mut |h| if x.is_some() { sustituye(h, v, x) });
}

/// Expresión que una sentencia evalúa siempre y una sola vez, antes que cualquier otra cosa.
fn primera(s: &St) -> Option<&Ex> {
    match s {
        St::Ex(e) | St::Ret(Some(e)) | St::Lanza(e) | St::Si(e, ..) | St::Elige(_, e, _) | St::Decl(_, _, Some(e)) | St::Cada(_, _, _, e, _) => Some(e),
        St::Bucle(_, Clase_::Para(Some(i), ..), _) => primera(i),
        _ => None,
    }
}
fn primera_mut(s: &mut St) -> Option<&mut Ex> {
    match s {
        St::Ex(e) | St::Ret(Some(e)) | St::Lanza(e) | St::Si(e, ..) | St::Elige(_, e, _) | St::Decl(_, _, Some(e)) | St::Cada(_, _, _, e, _) => Some(e),
        St::Bucle(_, Clase_::Para(Some(i), ..), _) => primera_mut(i),
        _ => None,
    }
}

fn tam(e: &Ex, lim: &mut usize) { if *lim == 0 { return } *lim -= 1; e.hijos(&mut |h| tam(h, lim)) }

/// Lleva cada temporal de un solo uso al sitio donde se usa.
fn plegar(l: &mut Vec<St>, c: &Cuenta, cambio: &mut bool) {
    let viejo = std::mem::take(l);
    let mut sal: Vec<St> = Vec::with_capacity(viejo.len());
    for mut s in viejo {
        s.listas_mut(&mut |l| plegar(l, c, cambio));
        'otra: loop {
            if primera(&s).is_none() { break }
            for k in 0..sal.len().min(24) {
                let i = sal.len() - 1 - k;
                let St::Ex(Ex::Asigna(a, e)) = &sal[i] else { continue };
                let Ex::Var(v) = **a else { continue };
                if c.defs[v as usize] != 1 || c.usos[v as usize] != 1 { continue }
                let Some(p) = primera(&s) else { break };
                if !p.usa(v) { continue }
                let ef = Efecto::de(e, &c.num);
                let mut antes = Efecto::default();
                let r = camino(p, v, &mut antes, &c.num);
                let man = c.manejadores;
                let bien = match r { Some(true) => true, Some(false) => ef.nada() && !matches!(**e, Ex::Func(..) | Ex::Matriz(_) | Ex::Objeto(_) | Ex::Regex(..)) , None => false }
                    && ef.conmuta(&antes, man)
                    && sal[i + 1..].iter().all(|s| match s { St::Ex(x) => ef.conmuta(&Efecto::de(x, &c.num), man), St::Ambito(_) => true, _ => ef.nada() });
                if !bien { continue }
                let mut lim = 4000;
                tam(e, &mut lim); tam(p, &mut lim);
                if lim == 0 { continue }
                let St::Ex(Ex::Asigna(_, e)) = sal.remove(i) else { unreachable!() };
                if let Some(p) = primera_mut(&mut s) { sustituye(p, v, &mut Some(*e)) }
                *cambio = true;
                continue 'otra;
            }
            break;
        }
        sal.push(s);
    }
    *l = sal;
}

pub fn niega(e: Ex) -> Ex {
    match e {
        Ex::Un(Uni::No, a) if booleana(&a) => *a,
        Ex::Bin(Bin::IgE, a, b) => Ex::Bin(Bin::NoIgE, a, b),
        Ex::Bin(Bin::NoIgE, a, b) => Ex::Bin(Bin::IgE, a, b),
        Ex::Bin(Bin::Ig, a, b) => Ex::Bin(Bin::NoIg, a, b),
        Ex::Bin(Bin::NoIg, a, b) => Ex::Bin(Bin::Ig, a, b),
        Ex::Bool(b) => Ex::Bool(!b),
        e => Ex::Un(Uni::No, e.b()),
    }
}
fn booleana(e: &Ex) -> bool {
    match e {
        Ex::Bool(_) | Ex::Un(Uni::No | Uni::Delete, _) | Ex::Bin(Bin::Ig | Bin::NoIg | Bin::IgE | Bin::NoIgE | Bin::Men | Bin::MenIg | Bin::May | Bin::MayIg | Bin::En | Bin::InstanceOf, ..) => true,
        Ex::Log(Log::Y | Log::O, a, b) => booleana(a) && booleana(b),
        _ => false,
    }
}
/// Simplifica una expresión de la que solo importa si es verdadera.
fn verdad(e: Ex) -> Ex {
    match e {
        Ex::Un(Uni::No, a) => match *a {
            Ex::Un(Uni::No, b) => verdad(*b),
            a => match verdad(a) {
                // De Morgan solo cuando deja menos negaciones.
                Ex::Log(o @ (Log::Y | Log::O), a, b) if negable(&a) && negable(&b) => Ex::Log(if o == Log::Y { Log::O } else { Log::Y }, verdad(niega(*a)).b(), verdad(niega(*b)).b()),
                Ex::Un(Uni::No, b) => *b,
                a => niega(a),
            },
        },
        Ex::Log(o @ (Log::Y | Log::O), a, b) => Ex::Log(o, verdad(*a).b(), verdad(*b).b()),
        e => e,
    }
}
fn negable(e: &Ex) -> bool {
    match e { Ex::Un(Uni::No, _) | Ex::Bin(Bin::Ig | Bin::NoIg | Bin::IgE | Bin::NoIgE, ..) => true, Ex::Log(Log::Y | Log::O, a, b) => negable(a) && negable(b), _ => false }
}

fn salta(l: &[St]) -> bool {
    match l.last() {
        Some(St::Ret(_) | St::Lanza(_) | St::Rompe(_) | St::Sigue(_)) => true,
        Some(St::Si(_, a, b)) => salta(a) && salta(b),
        Some(St::Intenta(a, c, f)) => salta(a) && c.as_ref().is_none_or(|c| salta(&c.1)) || f.as_ref().is_some_and(|f| salta(f)),
        Some(St::Bloque(e, l)) => salta(l) && !usa_etiqueta(l, *e),
        Some(St::Bucle(Some(e), Clase_::Siempre, l)) => !rompe(l, *e),
        _ => false,
    }
}
fn recorre_saltos(l: &[St], f: &mut dyn FnMut(&St)) { for s in l { if matches!(s, St::Rompe(_) | St::Sigue(_)) { f(s) } s.listas(&mut |l| recorre_saltos(l, f)) } }
fn usa_etiqueta(l: &[St], e: Eti) -> bool { let mut r = false; recorre_saltos(l, &mut |s| r |= matches!(s, St::Rompe(Some(x)) | St::Sigue(Some(x)) if *x == e)); r }
fn rompe(l: &[St], e: Eti) -> bool { let mut r = false; recorre_saltos(l, &mut |s| r |= matches!(s, St::Rompe(Some(x)) if *x == e)); r }
fn sigue(l: &[St], e: Eti) -> bool { let mut r = false; recorre_saltos(l, &mut |s| r |= matches!(s, St::Sigue(Some(x)) if *x == e)); r }
fn cambia_saltos(l: &mut [St], f: &mut dyn FnMut(&mut St)) { for s in l { if matches!(s, St::Rompe(_) | St::Sigue(_)) { f(s) } s.listas_mut(&mut |l| cambia_saltos(l, f)) } }

/// Quita saltos y etiquetas que sobran. `eq` son los saltos que equivalen a llegar al final de la lista.
fn limpiar(l: &mut Vec<St>, eq: &[St], cambio: &mut bool) {
    // Lo que sigue a un salto no se alcanza.
    if let Some(i) = l.iter().position(|s| salta(std::slice::from_ref(s))) && i + 1 < l.len() { l.truncate(i + 1); *cambio = true }
    // `if (c) { A; salto } resto`: si el salto equivale al final, el resto pasa a la otra rama.
    let mut i = 0;
    while i + 1 < l.len() {
        let resto_sigue = matches!(l[i + 1..], [St::Rompe(_) | St::Sigue(_) | St::Ret(_)]);
        if let St::Si(_, a, b) = &l[i] {
            let fuera = |x: &[St]| salta(x) && x.last().is_some_and(|s| eq.contains(s) && (matches!(s, St::Rompe(_)) || x.len() > 1 || resto_sigue));
            let (fa, fb) = (fuera(a), fuera(b));
            if (fa && !salta(b)) || (fb && !salta(a)) {
                let resto = l.split_off(i + 1);
                if let St::Si(_, a, b) = &mut l[i] { if fa { a.pop(); b.extend(resto) } else { b.pop(); a.extend(resto) } }
                *cambio = true;
                break;
            }
        }
        i += 1;
    }
    let n = l.len();
    let mut i = 0;
    while i < l.len() {
        let ultimo = i + 1 == l.len();
        let mut q: Vec<St> = if ultimo { eq.to_vec() } else { match &l[i + 1] { s @ (St::Rompe(_) | St::Sigue(_)) => { let mut v = vec![s.clone()]; if i + 2 == n && eq.contains(s) { v.extend_from_slice(eq) } v } _ => vec![] } };
        match &mut l[i] {
            St::Bucle(e, c, cu) => {
                if let Some(e) = e {
                    let e = *e;
                    if !q.is_empty() { cambia_saltos(cu, &mut |s| if q.contains(s) { *s = St::Rompe(Some(e)); *cambio = true }) }
                    let fin = [St::Sigue(Some(e))];
                    limpiar(cu, if matches!(c, Clase_::Hasta(_)) { &[] } else { &fin }, cambio);
                }
            }
            St::Cada(e, _, _, _, cu) => if let Some(e) = e {
                let e = *e;
                if !q.is_empty() { cambia_saltos(cu, &mut |s| if q.contains(s) { *s = St::Rompe(Some(e)); *cambio = true }) }
                limpiar(cu, &[St::Sigue(Some(e))], cambio);
            },
            St::Bloque(e, cu) => {
                let e = *e;
                q.push(St::Rompe(Some(e)));
                limpiar(cu, &q, cambio);
                if !usa_etiqueta(cu, e) {
                    let cu = std::mem::take(cu);
                    l.splice(i..=i, cu);
                    *cambio = true;
                    continue;
                }
            }
            St::Intenta(a, b, f) => {
                limpiar(a, &q, cambio);
                if let Some(b) = b { limpiar(&mut b.1, &q, cambio) }
                if let Some(f) = f { limpiar(f, &[], cambio) }
            }
            s => s.listas_mut(&mut |l| limpiar(l, &q, cambio)),
        }
        i += 1;
    }
    if l.last().is_some_and(|s| eq.contains(s)) { l.pop(); *cambio = true }
}

fn una_asigna(l: &[St]) -> Option<(Var, &Ex)> {
    if let [St::Ex(Ex::Asigna(a, b))] = l && let Ex::Var(v) = **a { Some((v, b)) } else { None }
}

/// Condicionales, operadores lógicos y formas de bucle.
fn formas(l: &mut Vec<St>, c: &Cuenta, cambio: &mut bool) {
    for s in l.iter_mut() { s.listas_mut(&mut |l| formas(l, c, cambio)) }
    for s in l.iter_mut() {
        match s {
            St::Si(e, a, b) => {
                let e2 = verdad(e.toma());
                *e = e2;
                if a.is_empty() && !b.is_empty() { std::mem::swap(a, b); *e = verdad(niega(e.toma())); *cambio = true }
                if a.is_empty() && b.is_empty() { *s = St::Ex(e.toma()); *cambio = true; continue }
                // La rama corta que salta, delante; una condición negada con dos ramas se da la vuelta.
                if !a.is_empty() && !b.is_empty() && matches!(e, Ex::Un(Uni::No, _)) { std::mem::swap(a, b); *e = verdad(niega(e.toma())) }
                if let [St::Si(e2, a2, b2)] = &mut a[..] && b.is_empty() && b2.is_empty() {
                    *e = Ex::Log(Log::Y, e.toma().b(), e2.toma().b());
                    *a = std::mem::take(a2);
                    *cambio = true;
                    continue;
                }
                if let (Some((v, x)), Some((w, y))) = (una_asigna(a), una_asigna(b)) && v == w {
                    let (x, y) = (x.clone(), y.clone());
                    *s = St::Ex(Ex::Asigna(Ex::Var(v).b(), Ex::Cond(e.toma().b(), x.b(), y.b()).b()));
                    *cambio = true;
                }
            }
            St::Bucle(Some(et), k, cu) => {
                let et = *et;
                let sale = |l: &[St]| matches!(l, [St::Rompe(Some(x))] if *x == et);
                match k {
                    Clase_::Siempre => {
                        if let Some(St::Si(e, a, b)) = cu.first_mut() {
                            if sale(a) {
                                let e = verdad(niega(e.toma()));
                                let b = std::mem::take(b);
                                cu.splice(0..1, b);
                                *k = Clase_::Mientras(e);
                                *cambio = true;
                                continue;
                            }
                            if sale(b) && cu.len() == 1 {
                                let Some(St::Si(e, a, _)) = cu.pop() else { unreachable!() };
                                *cu = a;
                                *k = Clase_::Mientras(e);
                                *cambio = true;
                                continue;
                            }
                        }
                        let n = cu.len();
                        if n > 1 && !sigue(&cu[..n - 1], et) && let Some(St::Si(_, a, b)) = cu.last() {
                            let (sa, sb) = (sale(a), sale(b));
                            if sa && b.is_empty() || sb && a.is_empty() {
                                let Some(St::Si(e, ..)) = cu.pop() else { unreachable!() };
                                *k = Clase_::Hasta(if sa { verdad(niega(e)) } else { e });
                                *cambio = true;
                                continue;
                            }
                        }
                        // Un cuerpo que siempre sale no es un bucle.
                        if salta(cu) && !sigue(cu, et) && matches!(cu.last(), Some(St::Rompe(_) | St::Ret(_) | St::Lanza(_))) {
                            let cu = std::mem::take(cu);
                            *s = St::Bloque(et, cu);
                            *cambio = true;
                        }
                    }
                    Clase_::Mientras(e) | Clase_::Hasta(e) => { let e2 = verdad(e.toma()); *e = e2 }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    // El mismo final en las dos ramas se saca fuera.
    let mut i = 0;
    while i < l.len() {
        if let St::Si(_, a, b) = &mut l[i] && let (Some(x), Some(y)) = (a.last(), b.last()) && x == y && matches!(x, St::Ret(Some(_)) | St::Ex(_)) && *x != St::Ret(Some(Ex::Indef)) {
            let St::Si(_, a, b) = &mut l[i] else { unreachable!() };
            b.pop();
            let x = a.pop();
            if let Some(x) = x { l.insert(i + 1, x) }
            *cambio = true;
            continue;
        }
        i += 1;
    }
    let mut i = 0;
    while i + 1 < l.len() {
        let (p, q) = l.split_at_mut(i + 1);
        let (x, y) = (&mut p[i], &mut q[0]);
        let mut quita = false;
        match (&mut *x, &mut *y) {
            // `if (a) J; if (b) J;`
            (St::Si(a, ja, ea), St::Si(b, jb, eb)) if ea.is_empty() && eb.is_empty() && ja.len() == 1 && ja == jb && matches!(ja[0], St::Rompe(_) | St::Sigue(_) | St::Ret(None) | St::Ret(Some(Ex::Bool(_) | Ex::Num(_) | Ex::Nulo | Ex::Indef | Ex::Var(_)))) => {
                *b = Ex::Log(Log::O, a.toma().b(), b.toma().b());
                quita = true;
            }
            (St::Ex(Ex::Asigna(a, va)), St::Si(co, r, el)) if el.is_empty() => {
                if let Ex::Var(v) = **a && let Some((w, vb)) = una_asigna(r) && v == w && !vb.usa(v) {
                    let op = match co { Ex::Var(x) if *x == v => Some(Log::Y), Ex::Un(Uni::No, x) if **x == Ex::Var(v) => Some(Log::O), Ex::Bin(Bin::Ig, x, n) if **x == Ex::Var(v) && **n == Ex::Nulo => Some(Log::Nulo), _ => None };
                    if let Some(o) = op {
                        *co = Ex::Indef;
                        let vb = vb.clone();
                        *y = St::Ex(Ex::Asigna(Ex::Var(v).b(), Ex::Log(o, va.toma().b(), vb.b()).b()));
                        quita = true;
                    } else if !co.usa(v) && Efecto::de(va, &c.num).nada() && !c.manejadores {
                        let vb = vb.clone();
                        *y = St::Ex(Ex::Asigna(Ex::Var(v).b(), Ex::Cond(co.toma().b(), vb.b(), va.toma().b()).b()));
                        quita = true;
                    }
                }
            }
            _ => {}
        }
        if quita { l.remove(i); *cambio = true; i = i.saturating_sub(1) } else { i += 1 }
    }
    // `if (c) do {…} while (c)` es un `while`; se admite que `c` use variables recién iniciadas.
    for i in 0..l.len() {
        let St::Si(co, a, b) = &l[i] else { continue };
        let [St::Bucle(e, Clase_::Hasta(ch), _)] = &a[..] else { continue };
        if !b.is_empty() { continue }
        let mut ch2 = ch.clone();
        let mut k = i;
        while k > 0 && let St::Ex(Ex::Asigna(v, x)) = &l[k - 1] && let Ex::Var(v) = **v {
            if x.constante() { ch2.cambia(&mut |e| if *e == Ex::Var(v) { *e = (**x).clone() }) } else if ch2.usa(v) { break }
            k -= 1;
        }
        if ch2 != *co && *ch != *co { continue }
        let e = *e;
        let ch = ch.clone();
        let St::Si(_, a, _) = &mut l[i] else { continue };
        let Some(St::Bucle(_, _, cu)) = a.pop() else { continue };
        l[i] = St::Bucle(e, Clase_::Mientras(ch), cu);
        *cambio = true;
    }
    bucles_para(l, c, cambio);
}

fn objetivo(s: &St) -> Option<&Ex> {
    match s { St::Ex(Ex::Asigna(a, _) | Ex::AsignaOp(_, a, _) | Ex::Paso(_, _, a)) => Some(a), _ => None }
}

/// `i = 0; while (c) { …; i++ }` → `for`.
fn bucles_para(l: &mut Vec<St>, _c: &Cuenta, cambio: &mut bool) {
    let mut i = 0;
    while i < l.len() {
        let mut hecho = false;
        if let St::Bucle(Some(et), k, cu) = &mut l[i] && let Clase_::Mientras(co) = &*k && let Some(p) = cu.last() && let Some(o) = objetivo(p) {
            let paso = matches!(p, St::Ex(Ex::Paso(..) | Ex::AsignaOp(..))) && matches!(o, Ex::Var(_) | Ex::Casilla(..));
            let (o, et) = (o.clone(), *et);
            let mut en_co = false;
            co.cada(&mut |e| en_co |= *e == o);
            let n = cu.len();
            if paso && en_co && !sigue(cu, et) {
                let co = co.clone();
                let Some(St::Ex(p)) = cu.pop() else { unreachable!() };
                if n == 2 && let Some(St::Bloque(..)) = cu.first() {
                    let Some(St::Bloque(x, mut w)) = cu.pop() else { unreachable!() };
                    cambia_saltos(&mut w, &mut |s| if *s == St::Rompe(Some(x)) { *s = St::Sigue(Some(et)) });
                    *cu = w;
                }
                *k = Clase_::Para(None, Some(co), Some(p));
                hecho = true;
            }
        }
        if hecho {
            *cambio = true;
            let St::Bucle(_, Clase_::Para(_, _, Some(p)), _) = &l[i] else { unreachable!() };
            let o = match p { Ex::AsignaOp(_, a, _) | Ex::Paso(_, _, a) => (**a).clone(), _ => Ex::Indef };
            if i > 0 && let St::Ex(Ex::Asigna(a, _)) = &l[i - 1] && **a == o {
                let ini = l.remove(i - 1);
                i -= 1;
                if let St::Bucle(_, Clase_::Para(x, ..), _) = &mut l[i] { *x = Some(ini.into()) }
            }
        }
        i += 1;
    }
}

/// Reglas locales de expresión.
fn expresiones(l: &mut [St], c: &Cuenta, cambio: &mut bool) {
    let mut regla = |e: &mut Ex| {
        match e {
            Ex::LlamaCon(f, t, a) => {
                if let Some(p) = plantilla(f, t, a) { *e = p; *cambio = true; return }
                let igual = matches!(&**f, Ex::Prop(o, _) if **o == **t && puro(o));
                if igual || **t == Ex::Indef {
                    let f2 = f.toma();
                    // `(0, o.f)()`: la función sale de una propiedad pero se llama sin objeto.
                    let f2 = if !igual && matches!(f2, Ex::Prop(..)) { Ex::Coma(vec![Ex::num(0.0), f2]) } else { f2 };
                    *e = Ex::Llama(f2.b(), std::mem::take(a));
                    *cambio = true;
                }
            }
            Ex::Ayuda(Ay::Resto, v) if matches!(v[..], [Ex::Num(_)]) => { if let [Ex::Num(Real(n))] = v[..] { *e = Ex::Resto(n as u32); *cambio = true } }
            Ex::Ayuda(Ay::AClave, v) if v.len() == 1 && matches!(v[0], Ex::Str(_) | Ex::Num(_)) => { *e = v.remove(0); *cambio = true }
            Ex::Ayuda(Ay::ANumero, a) if numerico(&a[0], &c.num) => { *e = a.remove(0); *cambio = true }
            Ex::Ayuda(k @ (Ay::Mas1 | Ay::Menos1), a) if numerico(&a[0], &c.num) => { let o = if *k == Ay::Mas1 { Bin::Suma } else { Bin::Resta }; *e = Ex::Bin(o, a.remove(0).b(), Ex::num(1.0).b()); *cambio = true }
            Ex::Un(Uni::Mas, a) if numerico(a, &c.num) => { *e = a.toma(); *cambio = true }
            Ex::Un(Uni::No, a) if matches!(&**a, Ex::Un(Uni::No, b) if booleana(b)) => { if let Ex::Un(_, b) = &mut **a { *e = b.toma(); *cambio = true } }
            Ex::Un(Uni::No, a) if matches!(**a, Ex::Bin(Bin::Ig | Bin::NoIg | Bin::IgE | Bin::NoIgE, ..)) => { *e = niega(a.toma()); *cambio = true }
            Ex::Un(Uni::Typeof, a) if matches!(&**a, Ex::Prop(o, p) if **o == Ex::ObjGlobal && matches!(**p, Ex::Str(_))) => { if let Ex::Prop(_, p) = &mut **a && let Ex::Str(s) = p.toma() { **a = Ex::Global(s) } }
            Ex::Prop(o, p) if matches!(**o, Ex::Objeto(_)) && matches!(**p, Ex::Lit("value")) => {
                if let Ex::Objeto(m) = &mut **o && let [Miembro::Valor(Ex::Lit("value"), v)] = &mut m[..] { *e = v.toma(); *cambio = true }
            }
            _ => {}
        }
        if let Ex::Llama(_, a) | Ex::Nuevo(_, a) | Ex::LlamaCon(_, _, a) | Ex::Super(a) = e
            && matches!(a.last(), Some(Ex::Expande(x)) if matches!(**x, Ex::Matriz(_)))
            && let Some(Ex::Expande(x)) = a.pop() && let Ex::Matriz(m) = *x {
            a.extend(m.into_iter().map(|x| if x == Ex::Vacio { Ex::Indef } else { x }));
            *cambio = true;
        }
    };
    for s in l.iter_mut() { s.cambia(&mut regla) }
    pasos(l, c, cambio);
}

/// `v = v + 1` → `v++`, `v = v op x` → `v op= x`.
fn pasos(l: &mut [St], c: &Cuenta, cambio: &mut bool) {
    for s in l {
        s.listas_mut(&mut |l| pasos(l, c, cambio));
        let St::Ex(e) = s else { continue };
        let Ex::Asigna(a, b) = e else { continue };
        if !matches!(**a, Ex::Var(_) | Ex::Casilla(..)) { continue }
        // `x = $mas1(x)`, con o sin conversión previa a número.
        let mismo = |x: &Ex| *x == **a || matches!(x, Ex::Ayuda(Ay::ANumero, v) if v[0] == **a) || matches!(x, Ex::Un(Uni::Mas, v) if **v == **a);
        let paso = match &**b {
            Ex::Ayuda(k @ (Ay::Mas1 | Ay::Menos1), v) if mismo(&v[0]) => Some(*k == Ay::Mas1),
            Ex::Bin(Bin::Suma, x, u) if **u == Ex::num(1.0) && **x != **a && mismo(x) => Some(true),
            _ => None,
        };
        if let Some(m) = paso { *e = Ex::Paso(m, false, a.toma().b()); *cambio = true; continue }
        let Ex::Bin(o, x, y) = &mut **b else { continue };
        if **x != **a || matches!(o, Bin::Ig | Bin::NoIg | Bin::IgE | Bin::NoIgE | Bin::Men | Bin::MenIg | Bin::May | Bin::MayIg | Bin::En | Bin::InstanceOf) { continue }
        let uno = **y == Ex::num(1.0);
        *e = match o {
            // `x + 1` con una cadena no es `x++`.
            Bin::Suma if uno && numerico(a, &c.num) => Ex::Paso(true, false, a.toma().b()),
            Bin::Resta if uno && numerico(a, &c.num) => Ex::Paso(false, false, a.toma().b()),
            o => Ex::AsignaOp(*o, a.toma().b(), y.toma().b()),
        };
        *cambio = true;
    }
}

fn clave_igual(a: &Ex, b: &Ex) -> bool {
    match (a, b) { (Ex::Str(a), Ex::Str(b)) => a == b, (Ex::Num(a), Ex::Num(b)) => a.0 == b.0, (Ex::Str(a), Ex::Lit(b)) | (Ex::Lit(b), Ex::Str(a)) => **a == *cad(b), _ => false }
}

/// Junta un literal con las sentencias que lo completan a continuación.
fn literales(l: &mut Vec<St>, c: &Cuenta, cambio: &mut bool) {
    for s in l.iter_mut() { s.listas_mut(&mut |l| literales(l, c, cambio)) }
    let mut i = 0;
    while i + 1 < l.len() {
        let avanza = completa(l, i, c);
        if avanza { *cambio = true } else { i += 1 }
    }
}

/// Un valor nuevo solo puede entrar en el hueco `k` si lo que va detrás no hace nada.
fn quieto(v: &[Ex]) -> bool { v.iter().all(puro) }

fn completa(l: &mut Vec<St>, i: usize, c: &Cuenta) -> bool {
    let St::Ex(Ex::Asigna(a, lit)) = &l[i] else { return false };
    let Ex::Var(v) = **a else { return false };
    if c.defs[v as usize] != 1 { return false }
    match &**lit { Ex::Objeto(_) | Ex::Matriz(_) => {} _ => return false }
    // La siguiente sentencia que menciona el literal; entre medias solo puede haber cosas que conmuten con ella.
    let mut j = i + 1;
    let mut medio = Efecto::default();
    let expansion: Option<Var>;
    loop {
        let Some(St::Ex(e)) = l.get(j) else { return false };
        if e.usa(v) { break }
        // Una sentencia intermedia pasa delante del literal si este es inerte.
        medio.suma(e, &c.num);
        j += 1;
        if j > i + 24 { return false }
    }
    // Todo lo intermedio se adelanta al literal: el literal no debe hacer ni leer nada que cambie.
    if j > i + 1 && !Efecto::de(lit, &c.num).conmuta(&medio, c.manejadores) { return false }
    let St::Ex(e) = &l[j] else { return false };
    let mut nuevo = (**lit).clone();
    let yo = |x: &Ex| *x == Ex::Var(v);
    let ajeno = |x: &Ex| !x.usa(v);
    let mut queda: Option<Ex> = None;
    let bien = match (&mut nuevo, e) {
        (Ex::Objeto(m), Ex::Ayuda(k @ (Ay::Define | Ay::Accesor), a)) if yo(&a[0]) && a[1..].iter().all(ajeno) => {
            // Con una expansión delante, `...` puede haber puesto ya la clave: redefinirla es lo que hace el literal.
            if *k == Ay::Define {
                match m.iter().position(|x| matches!(x, Miembro::Valor(k, Ex::Nulo) if clave_igual(k, &a[1]))) {
                    Some(p) if m[p + 1..].iter().all(|x| matches!(x, Miembro::Valor(k, v) if k.constante() && puro(v))) => m[p] = Miembro::Valor(a[1].clone(), a[2].clone()),
                    _ => m.push(Miembro::Valor(a[1].clone(), a[2].clone())),
                }
                true
            } else {
                let (g, s) = (&a[2], &a[3]);
                let f = |x: &Ex| matches!(x, Ex::Func(..));
                if (f(g) || *g == Ex::Indef) && (f(s) || *s == Ex::Indef) && (f(g) || f(s)) {
                    let mut v = vec![];
                    if f(g) { v.push(Miembro::Get(a[1].clone(), g.clone())) }
                    if f(s) { v.push(Miembro::Set(a[1].clone(), s.clone())) }
                    match m.iter().position(|x| matches!(x, Miembro::Valor(k, Ex::Nulo) if clave_igual(k, &a[1]))) { Some(p) => { let n = p + v.len(); m.splice(p..=p, v); let mut i = 0; m.retain(|x| { i += 1; i <= n || !matches!(x, Miembro::Valor(k, Ex::Nulo) if clave_igual(k, &a[1])) }) } None => m.extend(v) }
                    true
                } else { false }
            }
        }
        (Ex::Objeto(m), Ex::Ayuda(Ay::PonRanura, a)) if yo(&a[0]) && ajeno(&a[2]) => {
            let Ex::Num(Real(k)) = a[1] else { return false };
            let k = k as usize;
            if k < m.len() && m.iter().take(k + 1).all(|x| matches!(x, Miembro::Valor(..))) && m[k + 1..].iter().all(|x| matches!(x, Miembro::Valor(k, v) if k.constante() && puro(v))) {
                let Miembro::Valor(_, x) = &mut m[k] else { return false };
                *x = a[2].clone();
                true
            } else { false }
        }
        // El hueco se declaró con `null` y se rellena con una asignación normal.
        (Ex::Objeto(m), Ex::Asigna(d, x)) if ajeno(x) => {
            let Ex::Prop(o, k) = &**d else { return false };
            if !yo(o) || m.iter().any(|x| !matches!(x, Miembro::Valor(..))) { return false }
            match m.iter().position(|x| matches!(x, Miembro::Valor(q, Ex::Nulo) if clave_igual(q, k))) {
                Some(p) if m[p + 1..].iter().all(|x| matches!(x, Miembro::Valor(k, v) if k.constante() && puro(v))) => { m[p] = Miembro::Valor((**k).clone(), (**x).clone()); true }
                _ => false,
            }
        }
        // `{ __proto__: x }`.
        (Ex::Objeto(m), Ex::Ayuda(Ay::PonPadre, a)) if a.len() == 2 && yo(&a[0]) && ajeno(&a[1]) && !m.iter().any(|x| matches!(x, Miembro::Valor(Ex::Interna(_), _))) => { m.push(Miembro::Valor(Ex::Interna("__proto__"), a[1].clone())); true }
        (Ex::Objeto(m), Ex::Ayuda(Ay::CopiaProps, a)) if a.len() == 2 && yo(&a[0]) && ajeno(&a[1]) => { m.push(Miembro::Expande(a[1].clone())); true }
        (Ex::Objeto(m), Ex::Asigna(d, x)) if matches!(**d, Ex::Var(_)) => match &**x {
            // El resultado de copiar propiedades es el propio objeto.
            Ex::Ayuda(Ay::CopiaProps, a) if a.len() == 2 && yo(&a[0]) && ajeno(&a[1]) && c.usos[v as usize] == 1 => {
                m.push(Miembro::Expande(a[1].clone()));
                let d = (**d).clone();
                let n = nuevo.toma();
                l[j] = St::Ex(Ex::Asigna(d.b(), n.b()));
                l.remove(i);
                return true;
            }
            _ => false,
        },
        (Ex::Matriz(m), Ex::Ayuda(Ay::Define, a)) if yo(&a[0]) && a[1..].iter().all(ajeno) => {
            let Ex::Num(Real(k)) = a[1] else { return false };
            if m.iter().any(|x| matches!(x, Ex::Expande(_))) || k < 0.0 || k.fract() != 0.0 { return false }
            let k = k as usize;
            if k < m.len() && m[k].constante() && quieto(&m[k + 1..]) { m[k] = a[2].clone(); true }
            else if k == m.len() { m.push(a[2].clone()); true } else { false }
        }
        (Ex::Matriz(m), Ex::Ayuda(Ay::Define, a)) if yo(&a[0]) && ajeno(&a[2]) && matches!(&a[1], Ex::Prop(o, k) if yo(o) && matches!(&**k, Ex::Str(k) if **k == *cad("length"))) => { m.push(a[2].clone()); true }
        (Ex::Matriz(m), x) => {
            // `n = expande(v, origen, posición)`: hay que consumir también los usos de `n`.
            let (dst, x) = match x { Ex::Asigna(d, x) => match **d { Ex::Var(d) => (Some(d), &**x), _ => return false }, x => (None, x) };
            let Ex::Ayuda(Ay::ExpandeEn, a) = x else { return false };
            if !yo(&a[0]) || !ajeno(&a[1]) { return false }
            while m.last() == Some(&Ex::Vacio) && !matches!(a[2], Ex::Num(Real(k)) if k as usize == m.len()) { m.pop(); }
            if !matches!(a[2], Ex::Num(Real(k)) if k as usize == m.len()) || m.iter().any(|x| matches!(x, Ex::Expande(_) | Ex::Vacio)) { return false }
            m.push(Ex::Expande(a[1].clone().b()));
            expansion = dst;
            let Some(n) = expansion else { return poner(l, i, j, nuevo, None) };
            // Sigue mientras las sentencias añadan en la posición siguiente.
            let mut pos = Ex::Var(n);
            let mut gastados: Vec<(Var, u32)> = vec![(n, 0)];
            let mut k = j + 1;
            let mas = |p: &Ex| Ex::Bin(Bin::Suma, p.clone().b(), Ex::num(1.0).b());
            loop {
                if gastados.iter().all(|(v, g)| c.usos[*v as usize] == *g) { break }
                let Some(St::Ex(x)) = l.get(k) else { return false };
                match x {
                    Ex::Ayuda(Ay::Define, a) if yo(&a[0]) && a[1] == pos && ajeno(&a[2]) => {
                        m.push(a[2].clone());
                        gasta(&pos, &mut gastados);
                        pos = mas(&pos);
                    }
                    Ex::Asigna(d, x) if matches!(**d, Ex::Var(_)) => {
                        let Ex::Var(d) = **d else { return false };
                        match &**x {
                            Ex::Ayuda(Ay::ExpandeEn, a) if yo(&a[0]) && a[2] == pos && ajeno(&a[1]) => { gasta(&pos, &mut gastados); m.push(Ex::Expande(a[1].clone().b())); gastados.push((d, 0)); pos = Ex::Var(d) }
                            x if *x == pos && !matches!(pos, Ex::Var(_)) => { gasta(&pos, &mut gastados); gastados.push((d, 0)); pos = Ex::Var(d) }
                            _ => return false,
                        }
                    }
                    Ex::Ayuda(Ay::ExpandeEn, a) if yo(&a[0]) && a[2] == pos && ajeno(&a[1]) => { gasta(&pos, &mut gastados); m.push(Ex::Expande(a[1].clone().b())); pos = Ex::Indef }
                    // Cuenta final que nadie usa.
                    x if *x == pos => { gasta(&pos, &mut gastados) }
                    _ => return false,
                }
                k += 1;
                if k > j + 4096 { return false }
            }
            queda = Some(Ex::num(k as f64));
            true
        }
        _ => false,
    };
    if !bien { return false }
    let hasta = match queda { Some(Ex::Num(Real(k))) => k as usize, _ => j + 1 };
    poner(l, i, j, nuevo, Some(hasta))
}
fn gasta(p: &Ex, g: &mut [(Var, u32)]) { p.cada(&mut |e| if let Ex::Var(v) = e { for x in g.iter_mut() { if x.0 == *v { x.1 += 1 } } }) }
/// Deja el literal completado en `j`, borra lo que absorbió (hasta `hasta`) y adelanta lo intermedio.
fn poner(l: &mut Vec<St>, i: usize, j: usize, nuevo: Ex, hasta: Option<usize>) -> bool {
    let St::Ex(Ex::Asigna(a, _)) = &l[i] else { return false };
    let a = a.clone();
    l[j] = St::Ex(Ex::Asigna(a, nuevo.b()));
    if let Some(h) = hasta && h > j + 1 { l.drain(j + 1..h); }
    l.remove(i);
    true
}

/// `for…in` y `for…of` a partir de los ayudantes de recorrido.
fn recorridos(l: &mut Vec<St>, c: &Cuenta, cambio: &mut bool) {
    for s in l.iter_mut() { s.listas_mut(&mut |l| recorridos(l, c, cambio)) }
    let mut i = 0;
    while i < l.len() {
        if en_cada(l, i, c) || de_cada(l, i, c) || de_final(l, i) { *cambio = true }
        i += 1;
    }
}

/// `t = claves(o); if (t !== undefined) for (;;) { k = siguiente(t); if (k === undefined) break; … }`
fn en_cada(l: &mut Vec<St>, i: usize, c: &Cuenta) -> bool {
    let St::Ex(Ex::Asigna(t, x)) = &l[i] else { return false };
    let (Ex::Var(t), Ex::Ayuda(Ay::Claves, o)) = (&**t, &**x) else { return false };
    let (t, o) = (*t, o[0].clone());
    if c.defs[t as usize] != 1 { return false }
    let nulo = |e: &Ex, v: Var, si: Bin| matches!(e, Ex::Bin(b, a, n) if *b == si && **a == Ex::Var(v) && **n == Ex::Indef);
    let mut directo = false;
    let bu = match l.get(i + 1) {
        Some(St::Si(e, a, b)) if b.is_empty() && nulo(e, t, Bin::NoIgE) => match &a[..] { [b @ St::Bucle(..)] => b, _ => return false },
        Some(b @ St::Bucle(..)) => { directo = true; b }
        _ => return false,
    };
    let St::Bucle(et, k, cu) = bu else { return false };
    if c.usos[t as usize] != if directo { 1 } else { 2 } { return false }
    let mut cu = cu.clone();
    // La clave puede estar plegada en la condición.
    let v;
    let sig = |x: &Ex| matches!(x, Ex::Ayuda(Ay::SiguienteClave, a) if a[0] == Ex::Var(t));
    match k {
        Clase_::Siempre => {
            let Some(St::Ex(Ex::Asigna(d, x))) = cu.first() else { return false };
            let Ex::Var(d) = **d else { return false };
            if !sig(x) { return false }
            v = d;
            match cu.get(1) {
                Some(St::Si(e, a, b)) if nulo(e, v, Bin::IgE) && matches!(a[..], [St::Rompe(x)] if x == *et) => { let b = b.clone(); cu.splice(0..2, b); }
                Some(St::Si(e, a, b)) if nulo(e, v, Bin::NoIgE) && matches!(b[..], [St::Rompe(x)] if x == *et) && cu.len() == 2 => { let a = a.clone(); cu = a }
                _ => return false,
            }
        }
        _ => return false,
    }
    let n = St::Cada(*et, false, Ex::Var(v), o, cu);
    l.splice(i..i + 2, [n]);
    true
}

/// `t = iterador(o); for (;;) { x = siguiente(t); if (vivo(t) === undefined) break; try { … } catch (e) { cierra(t, 1); throw e } }`
fn de_cada(l: &mut Vec<St>, i: usize, c: &Cuenta) -> bool {
    let St::Ex(Ex::Asigna(t, x)) = &l[i] else { return false };
    let (Ex::Var(t), Ex::Ayuda(Ay::Iterador, o)) = (&**t, &**x) else { return false };
    let (t, o) = (*t, o[0].clone());
    let Some(St::Bucle(et, Clase_::Siempre, cu)) = l.get(i + 1) else { return false };
    let et = *et;
    let mut cu = cu.clone();
    let Some(St::Ex(Ex::Asigna(d, x))) = cu.first() else { return false };
    let Ex::Var(v) = **d else { return false };
    if !matches!(&**x, Ex::Ayuda(Ay::Siguiente, a) if a[0] == Ex::Var(t)) { return false }
    let vivo = |x: &Ex| matches!(x, Ex::Ayuda(Ay::Vivo, a) if a[0] == Ex::Var(t));
    // El estado puede pasar por otra variable.
    let mut k = 1;
    let mut est = None;
    if let Some(St::Ex(Ex::Asigna(d, x))) = cu.get(1) && vivo(x) { est = Some((**d).clone()); k = 2 }
    let fin = |e: &Ex, si: Bin| matches!(e, Ex::Bin(b, a, n) if *b == si && **n == Ex::Indef && (vivo(a) || est.as_ref().is_some_and(|s| *s == **a) || matches!(&**a, Ex::Asigna(_, x) if vivo(x))));
    match cu.get(k) {
        Some(St::Si(e, a, b)) if fin(e, Bin::IgE) && matches!(a[..], [St::Rompe(x)] if x == et) => { let b = b.clone(); cu.splice(0..=k, b); }
        Some(St::Si(e, a, b)) if fin(e, Bin::NoIgE) && matches!(b[..], [St::Rompe(x)] if x == et) && cu.len() == k + 1 => { let a = a.clone(); cu = a }
        _ => return false,
    }
    // Cierre por excepción: es lo que hace el propio `for…of`.
    fn quita_cierres(l: &mut Vec<St>, t: Var, et: Option<Eti>) {
        let mut i = 0;
        while i < l.len() {
            let cierra = |s: &St, m: f64| matches!(s, St::Ex(Ex::Ayuda(Ay::Cierra, a)) if a.first() == Some(&Ex::Var(t)) && a.get(1) == Some(&Ex::num(m)));
            if let St::Intenta(a, Some((p, m)), None) = &mut l[i] && let [s, St::Lanza(Ex::Var(q))] = &m[..] && cierra(s, 1.0) && *p == Some(*q) {
                let a = std::mem::take(a);
                l.splice(i..=i, a);
                continue;
            }
            // Antes de salir del bucle, el cierre también es automático.
            if cierra(&l[i], 0.0) && matches!(l.get(i + 1), Some(St::Rompe(_) | St::Ret(None))) || cierra(&l[i], 0.0) && matches!(l.get(i + 1), Some(St::Ret(Some(e))) if puro(e)) { l.remove(i); continue }
            let _ = et;
            l[i].listas_mut(&mut |l| quita_cierres(l, t, et));
            i += 1;
        }
    }
    quita_cierres(&mut cu, t, et);
    // Si queda algún uso del iterador, no es un `for…of` corriente.
    let mut usos = 0;
    for s in &cu { s.todas(&mut |e| if *e == Ex::Var(t) { usos += 1 }) }
    for s in l.iter().skip(i + 2) { s.todas(&mut |e| if *e == Ex::Var(t) { usos += 1 }) }
    if usos > 0 { return false }
    // Los saltos que cruzan el bucle sin cierre previo no serían equivalentes; el compilador siempre lo emite.
    let _ = c;
    l.splice(i..i + 2, [St::Cada(et, true, Ex::Var(v), o, cu)]);
    true
}

/// ¿Acaba siempre saltando?
fn abrupta(l: &[St]) -> bool { match l.last() { Some(St::Ret(_) | St::Lanza(_) | St::Rompe(_) | St::Sigue(_)) => true, Some(St::Si(_, a, b)) => abrupta(a) && abrupta(b), _ => false } }

/// `t = iterador(o); try { for (;;) { x = siguiente(t); if (vivo(t) === undefined) break; … } } finally { cierra(t) }`,
/// que es como lo escribe V8. Aquí el cierre cubre cualquier salida, igual que en `for…of`.
fn de_final(l: &mut Vec<St>, i: usize) -> bool {
    let St::Ex(Ex::Asigna(t, x)) = &l[i] else { return false };
    let (Ex::Var(t), Ex::Ayuda(k @ (Ay::Iterador | Ay::IteradorA), o)) = (&**t, &**x) else { return false };
    let (t, asinc) = (*t, *k == Ay::IteradorA);
    let o = if asinc { (**x).clone() } else { o[0].clone() };
    // `it = …; { try …; }`: el iterador nace dentro del bloque.
    if let Some(St::Bloque(_, d)) = l.get(i + 1) {
        let mut d = &d[..];
        while let [St::Bloque(_, e), ..] = d { d = e }
        if !matches!(d, [St::Intenta(_, None, Some(f)), ..] if matches!(&f[..], [St::Ex(Ex::Ayuda(Ay::Cierra | Ay::CierraA, a))] if a[0] == Ex::Var(t))) { return false }
        let s = l.remove(i);
        if let St::Bloque(_, d) = &mut l[i] { d.insert(0, s) }
        return true;
    }
    let Some(St::Intenta(a, None, Some(f))) = l.get(i + 1) else { return false };
    if !matches!(&f[..], [St::Ex(Ex::Ayuda(k, a))] if *k == (if asinc { Ay::CierraA } else { Ay::Cierra }) && a.len() == 1 && a[0] == Ex::Var(t)) { return false }
    // El bucle puede ir en bloques de los que se sale para hacer algo más dentro de la zona: `capas`, de fuera a dentro.
    let mut capas: Vec<(Eti, Vec<St>)> = vec![];
    let mut dentro = &a[..];
    let (et, mut cu, tras) = loop {
        match dentro {
            [St::Bloque(e, d), resto @ ..] => { capas.push((*e, resto.to_vec())); dentro = d }
            [St::Bucle(et, Clase_::Siempre, cu), resto @ ..] => break (*et, cu.clone(), resto.to_vec()),
            // El cuerpo sale siempre a la primera, así que no hay vuelta que ver.
            [x, St::Si(e, a, b), resto @ ..] if matches!(e, Ex::Bin(Bin::IgE | Bin::NoIgE, v, _) if matches!(**v, Ex::Ayuda(Ay::Vivo, _))) => {
                let et = Some((1 << 30) + t);
                let cierra = |l: &[St]| { let mut l = l.to_vec(); if !abrupta(&l) { l.push(St::Rompe(et)) } l };
                break (et, vec![x.clone(), St::Si(e.clone(), cierra(a), cierra(b))], resto.to_vec());
            }
            _ => return false,
        }
    };
    let (mut v, x) = match cu.first() {
        Some(St::Ex(Ex::Asigna(d, x))) => (if let Ex::Var(v) = **d { v } else { return false }, &**x),
        // Nadie usa el valor: sirve la variable del iterador, que desaparece.
        Some(St::Ex(x)) => (t, x),
        _ => return false,
    };
    if !matches!(x, Ex::Ayuda(k, a) if *k == (if asinc { Ay::SiguienteA } else { Ay::Siguiente }) && a[0] == Ex::Var(t)) { return false }
    let fin = |e: &Ex, si: Bin| matches!(e, Ex::Bin(b, a, n) if *b == si && **n == Ex::Indef && matches!(&**a, Ex::Ayuda(Ay::Vivo, a) if a[0] == Ex::Var(t)));
    // Lo que se hace al acabarse: salir del bucle, o algo que no vuelve a él (`return`), que entonces va detrás.
    let (mut acaba, sigue) = match cu.get(1) {
        Some(St::Si(e, a, b)) if fin(e, Bin::IgE) => { let mut b = b.clone(); if abrupta(a) { b.extend_from_slice(&cu[2..]) } else { return false } (a.clone(), b) }
        Some(St::Si(e, a, b)) if fin(e, Bin::NoIgE) => { let mut f = b.clone(); if !abrupta(b) { if !b.is_empty() || !abrupta(&cu[2..]) || !abrupta(a) && !cu[2..].is_empty() { return false } f.extend_from_slice(&cu[2..]) } else if cu.len() > 2 { return false } (f, a.clone()) }
        _ => return false,
    };
    if matches!(acaba[..], [St::Rompe(x)] if x == et) { acaba.clear() }
    fn toca(l: &[St], et: Option<Eti>, rompe: bool) -> bool {
        l.iter().any(|s| match s {
            St::Rompe(x) => *x == et,
            St::Sigue(x) => !rompe && *x == et,
            s => { let mut r = false; s.listas(&mut |l| r |= toca(l, et, rompe)); r }
        })
    }
    cu.truncate(1);
    cu.extend(sigue);
    cu.remove(0);
    let sale = toca(&cu, et, true);
    let simple = |l: &[St]| match l { [] => capas.is_empty(), [St::Rompe(_) | St::Sigue(_)] => true, [St::Ret(e)] => e.as_ref().is_none_or(|e| e.constante()), _ => false };
    if !acaba.is_empty() && (et.is_none() || sale || toca(&acaba, et, false)) { return false }
    // Lo que sigue al bucle se hace con el iterador ya agotado, o es un simple salto: vale también fuera de la zona.
    if acaba.is_empty() {
        if sale && !simple(&tras) || !capas.is_empty() && !abrupta(&tras) { return false }
        acaba = tras;
    }
    if capas.iter().any(|c| toca(&acaba, Some(c.0), false)) || toca(&acaba, et, false) { return false }
    let sigue_tras = !abrupta(&acaba);
    if !capas.is_empty() {
        if et.is_none() { return false }
        if !abrupta(&cu) { cu.push(St::Sigue(et)) }
        while let Some((e, mas)) = capas.pop() { cu = std::iter::once(St::Bloque(e, cu)).chain(mas).collect() }
    }
    // Llegar al final de la zona sin saltar deja atrás también lo que sigue al bucle.
    let mut salta = None;
    if !abrupta(&cu) && matches!(cu.first(), Some(St::Bloque(..))) && cu.len() > 0 && et.is_some() && a.first().is_some_and(|s| matches!(s, St::Bloque(..))) {
        salta = Some((1 << 30) + (1 << 29) + t);
        cu.push(St::Rompe(salta));
    }
    let mut usa = false;
    for s in &acaba { s.todas(&mut |e| usa |= *e == Ex::Var(t) || *e == Ex::Var(v)) }
    if usa { return false }
    let mut usos = 0;
    for s in cu.iter().chain(l.iter().skip(i + 2)) { s.todas(&mut |e| if *e == Ex::Var(t) { usos += 1 }) }
    if usos > 0 { return false }
    // `for (const v of o) { x = v; …`: el nombre bueno es el segundo.
    if let Some(St::Ex(Ex::Asigna(d, x))) = cu.first() && let (Ex::Var(d), true) = (&**d, **x == Ex::Var(v)) {
        let mut n = 0;
        for s in cu.iter().skip(1).chain(l.iter()) { s.todas(&mut |e| if *e == Ex::Var(v) { n += 1 }) }
        // La única mención que queda en la lista es la propia copia y el paso que la llena.
        if n <= 2 && !cu.iter().skip(1).any(|s| { let mut u = false; s.todas(&mut |e| u |= *e == Ex::Var(v)); u }) { v = *d; cu.remove(0); }
    }
    let mut r = vec![St::Cada(et, true, Ex::Var(v), o, cu)];
    r.extend(acaba);
    if let Some(m) = salta { r = vec![St::Bloque(m, r)] }
    // Sin otra salida del bucle, lo que venía detrás no se alcanza.
    else if !sigue_tras && !sale { l.truncate(i + 2) }
    l.splice(i..i + 2, r);
    true
}

pub fn pulir(l: &mut Vec<St>, nvars: u32) {
    // Final de la función: `return undefined` es llegar al final.
    for v in 0..60 {
        let mut cambio = false;
        limpiar(l, &[St::Ret(Some(Ex::Indef)), St::Ret(None)], &mut cambio);
        let c = contar(l, nvars);
        plegar(l, &c, &mut cambio);
        let c = contar(l, nvars);
        expresiones(l, &c, &mut cambio);
        let c = contar(l, nvars);
        literales(l, &c, &mut cambio);
        let c = contar(l, nvars);
        formas(l, &c, &mut cambio);
        let c = contar(l, nvars);
        recorridos(l, &c, &mut cambio);
        muertas(l, nvars, &mut cambio);
        if !cambio || v > 20 && l.len() > 20_000 { break }
    }
}

/// Asignaciones que nadie lee.
fn muertas(l: &mut Vec<St>, n: u32, cambio: &mut bool) {
    let c = contar(l, n);
    fn va(l: &mut Vec<St>, c: &Cuenta, cambio: &mut bool) {
        l.retain_mut(|s| {
            s.listas_mut(&mut |l| va(l, c, cambio));
            match s {
                St::Ex(Ex::Asigna(a, b)) if matches!(**a, Ex::Var(v) if c.usos[v as usize] == 0) => {
                    *cambio = true;
                    if puro(b) || matches!(**b, Ex::Ayuda(Ay::Vivo, _)) { return false }
                    let b = b.toma();
                    *s = St::Ex(b);
                    true
                }
                St::Ex(e) if Efecto::de(e, &c.num).hace || !Efecto::de(e, &c.num).pone.is_empty() => true,
                // Leer una casilla o calcular con números, sin usarlo, no hace nada.
                St::Ex(e) => { let mut g = false; e.cada(&mut |e| g |= matches!(e, Ex::Global(_))); if !g { *cambio = true } g }
                _ => true,
            }
        });
    }
    va(l, &c, cambio);
}

/// `HermesInternal.concat.call("a", x, "b")` es una plantilla.
fn plantilla(f: &Ex, t: &Ex, v: &[Ex]) -> Option<Ex> {
    let (Ex::Interna("HermesInternal.concat"), Ex::Str(t)) = (f, t) else { return None };
    let mut q: Vec<std::sync::Arc<[u16]>> = vec![t.clone()];
    let mut e = vec![];
    for x in v {
        if matches!(x, Ex::Expande(_)) { return None }
        if let Ex::Str(s) = x { let u = q.pop().unwrap_or_default(); q.push(u.iter().chain(s.iter()).copied().collect()) } else { e.push(x.clone()); q.push(std::sync::Arc::from([])) }
    }
    Some(Ex::Plantilla(q, e))
}
