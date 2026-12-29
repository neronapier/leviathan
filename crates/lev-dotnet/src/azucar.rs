//! Azúcar sintáctico sobre el árbol de sentencias. Cada regla exige la forma exacta que genera el compilador.

use crate::importar::negar;
use crate::ir::*;
use crate::metodo::Global;
use crate::patrones::{Patrones, contar_todo};

pub fn aplicar(g: &Global, f: &mut Func, v: &mut Vec<Sent>, asinc: bool) {
    crate::clausuras::convertir(g, f, v);
    let total = contar_todo(v, f.vars.len());
    let mut p = Patrones { m: g.m, vars: &mut f.vars, total };
    p.fijaciones(v);
    p.esperas(v);
    cada_cuerpo_mut(v, &mut |c| bucles(c));
    let total = contar_todo(v, p.vars.len());
    p.total = total;
    p.sentencias(v);
    // `return;` sobrante al final de los cuerpos sin valor.
    fn finales(v: &mut Vec<Sent>) {
        for s in v.iter_mut() {
            cada_expr_mut(s, &mut |e| {
                e.recorrer_mut(&mut |x| {
                    if let K::Lambda(l) = &mut x.k {
                        quitar_retorno_final(&mut l.cuerpo)
                    }
                })
            });
            if let Sent::FuncLocal(l) = s {
                quitar_retorno_final(&mut l.lambda.cuerpo);
                finales(&mut l.lambda.cuerpo);
            }
            cada_lista_mut(s, &mut |l| finales(l));
        }
    }
    finales(v);
    let _ = asinc;
    quitar_retorno_final(v);
}

/// `x = T.op_Increment(e)`: C# solo tiene `++` sobre una variable, así que se copia y se incrementa la copia.
pub fn incrementos(vars: &mut Vec<Var>, v: &mut Vec<Sent>) {
    let suyo = |e: &Expr| matches!(&e.k, K::Llamar { m, args, .. } if matches!(&*m.nombre, "op_Increment" | "op_Decrement" | "op_CheckedIncrement" | "op_CheckedDecrement") && !m.con_this() && args.len() == 1 && !m.decl.es("System", "Decimal"));
    fn lista(v: &mut Vec<Sent>, vars: &mut Vec<Var>, suyo: &dyn Fn(&Expr) -> bool) {
        let mut i = 0;
        while i < v.len() {
            match &mut v[i] {
                // La cabecera de un `for` no admite más sentencias.
                Sent::Para(_, _, _, c) => lista(c, vars, suyo),
                s => cada_lista_mut(s, &mut |l| lista(l, vars, suyo)),
            }
            // Dónde está el operador: el final de una cadena de asignaciones a variables, o lo que se devuelve.
            let mut e = match &mut v[i] {
                Sent::Expr(e) => e,
                Sent::Volver(Some(e)) => e,
                _ => {
                    i += 1;
                    continue;
                }
            };
            let mut previa: Option<V> = None;
            let simple = |l: &Expr| match &l.k {
                K::Var(_) => true,
                K::Campo(o, _) => o.as_ref().is_none_or(|o| o.es_var().is_some()),
                _ => false,
            };
            while matches!(&e.k, K::Asig(l, _) if simple(l)) {
                let K::Asig(l, r) = &mut e.k else { unreachable!() };
                previa = l.es_var();
                e = r;
            }
            if !suyo(e) || matches!(&e.k, K::Llamar { args, .. } if previa.is_some() && args[0].es_var() == previa) {
                i += 1;
                continue;
            }
            let t = e.t.clone();
            vars.push(Var::temporal(t.clone()));
            let x = Expr::var(vars.len() as V - 1, t);
            let mut op = std::mem::replace(e, x.clone());
            let K::Llamar { args, .. } = &mut op.k else { unreachable!() };
            let valor = std::mem::replace(&mut args[0], x.clone());
            v.splice(i..i, [Sent::Expr(Expr::asig(x.clone(), valor)), Sent::Expr(Expr::asig(x, op))]);
            i += 3;
        }
    }
    cada_cuerpo_mut(v, &mut |c| lista(c, vars, &suyo));
}

/// `return;` final sobrante, también al final de las ramas.
pub fn quitar_retorno_final(v: &mut Vec<Sent>) {
    // Un iterador sin ninguna cesión necesita conservar su `yield break`.
    let (mut fines, mut cesiones) = (0, 0);
    recorrer_sents(v, &mut |s| {
        fines += matches!(s, Sent::CederFin) as usize;
        cesiones += matches!(s, Sent::Ceder(_)) as usize;
    });
    if fines > 0 && cesiones == 0 {
        return;
    }
    let locales = v.iter().rev().take_while(|s| matches!(s, Sent::FuncLocal(_))).count();
    let cola = v.split_off(v.len() - locales);
    quitar_ultimo(v);
    v.extend(cola);
}
fn quitar_ultimo(v: &mut Vec<Sent>) {
    if let Some(Sent::Volver(None) | Sent::CederFin) = v.last() {
        v.pop();
    }
    if let Some(Sent::Si(_, a, b)) = v.last_mut() {
        quitar_retorno_final(a);
        quitar_retorno_final(b);
    }
}

fn tiene_directo(v: &[Sent], que: &dyn Fn(&Sent) -> bool) -> bool {
    v.iter().any(|s| {
        if que(s) {
            return true;
        }
        if matches!(s, Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..)) {
            return false;
        }
        let mut r = false;
        cada_lista(s, &mut |l| r = r || tiene_directo(l, que));
        r
    })
}

/// Cambia los `goto` a la etiqueta `n` por `continue` donde sean equivalentes.
fn goto_a_continue(v: &mut [Sent], n: N) -> bool {
    let mut todos = true;
    for s in v {
        match s {
            Sent::Ir(x) if *x == n => *s = Sent::Continuar,
            Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..) => {
                let mut h = false;
                cada_lista(s, &mut |l| h = h || cuenta_goto(l, n) > 0);
                todos &= !h;
            }
            _ => cada_lista_mut(s, &mut |l| todos &= goto_a_continue(l, n)),
        }
    }
    todos
}
pub fn cuenta_goto(v: &[Sent], n: N) -> usize {
    let mut c = 0;
    recorrer_sents(v, &mut |s| c += matches!(s, Sent::Ir(x) if *x == n) as usize);
    c
}

/// Da a los bucles infinitos su forma `while`, `do` o `for`.
pub fn bucles(v: &mut Vec<Sent>) {
    for s in v.iter_mut() {
        cada_lista_mut(s, &mut |l| bucles(l));
    }
    for i in 0..v.len() {
        let Sent::Mientras(None, c) = &mut v[i] else { continue };
        // while: if (cond) { cuerpo } else break;   o   if (!cond) break; cuerpo
        let mut hecho = false;
        if let Some(Sent::Si(e, a, b)) = c.first_mut() {
            if matches!(a.as_slice(), [Sent::Romper]) {
                let e = negar(e.tomar());
                let mut cuerpo = std::mem::take(b);
                c.remove(0);
                cuerpo.append(c);
                v[i] = Sent::Mientras(Some(e), cuerpo);
                hecho = true;
            } else if matches!(b.as_slice(), [Sent::Romper]) {
                let e = e.tomar();
                let mut cuerpo = std::mem::take(a);
                c.remove(0);
                cuerpo.append(c);
                v[i] = Sent::Mientras(Some(e), cuerpo);
                hecho = true;
            }
        }
        if !hecho {
            let Sent::Mientras(None, c) = &mut v[i] else { continue };
            // do-while: la última sentencia decide si se sale.
            if let Some(Sent::Si(_, a, b)) = c.last() {
                let sale = matches!(a.as_slice(), [Sent::Romper]) && b.is_empty();
                if sale {
                    let n = c.len();
                    let et = match n.checked_sub(2).map(|k| &c[k]) {
                        Some(Sent::Etiqueta(l)) => Some(*l),
                        _ => None,
                    };
                    let continua = tiene_directo(&c[..n - 1], &|s| matches!(s, Sent::Continuar));
                    // En `do … while (c)` la condición no ve lo declarado en el cuerpo.
                    let Some(Sent::Si(cond, ..)) = c.last() else { continue };
                    let oculta = c.iter().any(|s| matches!(s, Sent::Decl(x, _) if cond.usa(*x)));
                    if !continua && !oculta {
                        let Some(Sent::Si(e, ..)) = c.pop() else { unreachable!() };
                        if let Some(l) = et {
                            let k = c.len() - 1;
                            if goto_a_continue(&mut c[..k], l) {
                                c.pop();
                            }
                        }
                        let cuerpo = std::mem::take(c);
                        v[i] = Sent::HacerMientras(cuerpo, negar(e));
                    }
                }
            }
        }
    }
    // `continue` final sobrante.
    for s in v.iter_mut() {
        if let Sent::Mientras(_, c) = s {
            quitar_continue_final(c);
        }
    }
    a_for(v);
}

fn quitar_continue_final(c: &mut Vec<Sent>) {
    if let Some(Sent::Continuar) = c.last() {
        c.pop();
    }
    if let Some(Sent::Si(_, a, b)) = c.last_mut() {
        quitar_continue_final(a);
        quitar_continue_final(b);
    }
}

/// `i = a; while (c(i)) { ...; i++; }`  →  `for`
fn a_for(v: &mut Vec<Sent>) {
    let mut i = 1;
    while i < v.len() {
        // Puede haber una etiqueta sin uso entre medias; ya se quitaron.
        let ini = match &v[i - 1] {
            Sent::Expr(Expr { k: K::Asig(l, _), .. }) => l.es_var(),
            _ => None,
        };
        let Some(x) = ini else {
            i += 1;
            continue;
        };
        let Sent::Mientras(Some(e), c) = &mut v[i] else {
            i += 1;
            continue;
        };
        let paso = match c.last() {
            Some(Sent::Expr(Expr { k: K::IncDec(l, ..) | K::AsigOp(_, l, ..), .. })) => l.es_var() == Some(x),
            Some(Sent::Expr(Expr { k: K::Asig(l, r), .. })) => l.es_var() == Some(x) && r.usa(x),
            _ => false,
        };
        if !paso || !e.usa(x) || tiene_directo(&c[..c.len() - 1], &|s| matches!(s, Sent::Continuar)) {
            i += 1;
            continue;
        }
        let Some(Sent::Expr(p)) = c.pop() else { unreachable!() };
        if let Some(Sent::Etiqueta(l)) = c.last() {
            let l = *l;
            let k = c.len() - 1;
            if goto_a_continue(&mut c[..k], l) {
                c.pop();
            }
        }
        let (e, c) = (e.tomar(), std::mem::take(c));
        let a = v.remove(i - 1);
        v[i - 1] = Sent::Para(vec![a], Some(e), vec![p], c);
    }
}

