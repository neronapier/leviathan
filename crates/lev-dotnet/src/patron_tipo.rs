//! `v = x as T; if (v != null) ...` → `if (x is T v) ...`, solo donde C# da `v` por asignada en todos sus usos.

use crate::estructura::completa;
use crate::ir::*;

/// Comprobación `v != null` (`true`) o `v == null` (`false`).
fn prueba(e: &Expr, v: V) -> Option<bool> {
    match &e.k {
        K::Cmp(op @ (Cmp::Dist | Cmp::Igual), a, b, _) if a.es_var() == Some(v) && matches!(b.k, K::Nulo | K::Defecto) => Some(*op == Cmp::Dist),
        _ => None,
    }
}

#[derive(PartialEq)]
enum Antes {
    Hallada,
    Puro,
    Impuro,
}

/// ¿Se evalúa la comprobación antes que nada con efectos?
fn antes(e: &Expr, v: V) -> Antes {
    if prueba(e, v).is_some() {
        return Antes::Hallada;
    }
    let varios = |h: &mut dyn Iterator<Item = &Expr>| {
        for x in h {
            match antes(x, v) {
                Antes::Puro => {}
                r => return r,
            }
        }
        Antes::Puro
    };
    match &e.k {
        K::Var(_) | K::DirVar(_) | K::Hueco | K::TipoDe(_) => Antes::Puro,
        _ if e.es_const() => Antes::Puro,
        K::YLog(a, _) | K::OLog(a, _) | K::Cond(a, ..) | K::Coalesce(a, _) | K::CondAcc(a, _) => match antes(a, v) {
            Antes::Hallada => Antes::Hallada,
            _ => Antes::Impuro,
        },
        K::Lambda(_) => Antes::Puro,
        K::Asig(l, r) => {
            let r1 = match &l.k {
                K::Var(_) => Antes::Puro,
                K::Campo(Some(o), _) => antes(o, v),
                K::Campo(None, _) => Antes::Puro,
                K::Prop { args, .. } => varios(&mut args.iter()),
                _ => Antes::Impuro,
            };
            match r1 {
                Antes::Puro => match antes(r, v) {
                    Antes::Hallada => Antes::Hallada,
                    _ => Antes::Impuro,
                },
                r => r,
            }
        }
        _ => {
            let mut r = Antes::Puro;
            e.cada_hijo(&mut |h| {
                if r == Antes::Puro {
                    r = antes(h, v)
                }
            });
            match r {
                // Conversiones y operaciones sin lectura de memoria no cuentan como efecto.
                Antes::Puro if matches!(e.k, K::Conv(_, false, _) | K::Caja(_) | K::Cmp(..) | K::No(_)) => Antes::Puro,
                Antes::Puro => Antes::Impuro,
                r => r,
            }
        }
    }
}

/// Recorre `e` con `v` asignada o no; devuelve si lo está cuando es verdadera y cuando es falsa. `None` si se usa sin estarlo.
fn flujo(e: &Expr, v: V, d: bool, vista: &mut bool) -> Option<(bool, bool)> {
    if !*vista {
        if let Some(p) = prueba(e, v) {
            *vista = true;
            return Some((p, !p));
        }
    }
    Some(match &e.k {
        K::Var(x) | K::DirVar(x) if *x == v => {
            if !d {
                return None;
            }
            (d, d)
        }
        K::No(x) => {
            let (a, b) = flujo(x, v, d, vista)?;
            (b, a)
        }
        K::YLog(a, b) => {
            let (x, y) = flujo(a, v, d, vista)?;
            let (z, w) = flujo(b, v, x, vista)?;
            (z, y && w)
        }
        K::OLog(a, b) => {
            let (x, y) = flujo(a, v, d, vista)?;
            let (z, w) = flujo(b, v, y, vista)?;
            (x && z, w)
        }
        K::Cond(c, a, b) => {
            let (x, y) = flujo(c, v, d, vista)?;
            let (p, q) = (flujo(a, v, x, vista)?, flujo(b, v, y, vista)?);
            (p.0 && q.0, p.1 && q.1)
        }
        K::Coalesce(a, b) | K::CondAcc(a, b) => {
            let (x, y) = flujo(a, v, d, vista)?;
            flujo(b, v, x && y, vista)?;
            (x && y, x && y)
        }
        K::Lambda(_) | K::CambioE(..) => {
            if !d && e.contar(v) > 0 || matches!(&e.k, K::Lambda(l) if !d && contar_en(&l.cuerpo, v) > 0) {
                return None;
            }
            (d, d)
        }
        _ => {
            let mut d = d;
            let mut mal = false;
            e.cada_hijo(&mut |h| {
                if !mal {
                    match flujo(h, v, d, vista) {
                        Some((a, b)) => d = a && b,
                        None => mal = true,
                    }
                }
            });
            if mal {
                return None;
            }
            (d, d)
        }
    })
}

fn escribe(e: &Expr, v: V) -> bool {
    e.alguna(&mut |x| match &x.k {
        K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) => l.es_var() == Some(v),
        K::DirVar(x) => *x == v,
        K::Es(_, _, Some(x)) => *x == v,
        _ => false,
    })
}

/// Forma `v = x as T` con T por referencia y del mismo tipo que la variable.
pub fn candidata(vars: &[Var], s: &Sent) -> Option<V> {
    let Sent::Expr(Expr { k: K::Asig(l, r), .. }) = s else { return None };
    let (v, K::EsInst(x, t)) = (l.es_var()?, &r.k) else { return None };
    let y = &vars[v as usize];
    let quieta = !x.alguna(&mut |e| matches!(e.k, K::Asig(..) | K::AsigOp(..) | K::IncDec(..) | K::Es(_, _, Some(_)) | K::DirVar(_) | K::Lambda(_)));
    let anulable = t.es("System", "Nullable`1");
    (matches!(y.clase, ClaseVar::Local(_) | ClaseVar::Pila) && !y.dir && !y.fijada && y.t == *t && !anulable && quieta && !x.usa(v)).then_some(v)
}

/// Cambia la primera comprobación de `v` dentro de `e` por el patrón.
fn poner(e: &mut Expr, v: V, r: &mut Option<Expr>) {
    if r.is_none() {
        return;
    }
    if let Some(p) = prueba(e, v) {
        let Some(Expr { k: K::EsInst(x, t), .. }) = r.take() else { return };
        let es = Expr { k: K::Es(x, t, Some(v)), t: crate::tipos::Tipo::Bool };
        *e = if p { es } else { Expr { k: K::No(Box::new(es)), t: crate::tipos::Tipo::Bool } };
        return;
    }
    e.cada_hijo_mut(&mut |h| poner(h, v, r));
}

/// Funde la asignación en la expresión siguiente si ahí están todos los usos de `v`.
pub fn en_expresion(vars: &[Var], s: &mut Sent, e: &mut Expr, usos: usize) -> bool {
    let Some(v) = candidata(vars, s) else { return false };
    if e.contar(v) != usos || escribe(e, v) || antes(e, v) != Antes::Hallada || flujo(e, v, false, &mut false).is_none() {
        return false;
    }
    let Sent::Expr(Expr { k: K::Asig(_, r), .. }) = s else { return false };
    let mut r = Some(r.tomar());
    poner(e, v, &mut r);
    true
}

/// `v = x as T; if (...v != null...) a else b; resto`.
pub fn en_lista(vars: &[Var], l: &mut Vec<Sent>, i: usize, total: u32) -> bool {
    let Some(v) = l.get(i).and_then(|s| candidata(vars, s)) else { return false };
    let Some(Sent::Si(c, a, b)) = l.get(i + 1) else { return false };
    let (na, nb, nr) = (contar_en(a, v), contar_en(b, v), contar_en(&l[i + 2..], v));
    if 1 + c.contar(v) + na + nb + nr != total as usize || escribe(c, v) || antes(c, v) != Antes::Hallada {
        return false;
    }
    let mut otra = false;
    let mut etiquetas = false;
    recorrer_exprs(&l[i + 1..], &mut |e| {
        otra |= match &e.k {
            K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) => l.es_var() == Some(v),
            K::DirVar(x) => *x == v,
            _ => false,
        }
    });
    recorrer_sents(&l[i + 1..], &mut |s| etiquetas |= matches!(s, Sent::Etiqueta(_)));
    let Some((x, y)) = flujo(c, v, false, &mut false) else { return false };
    if otra || na > 0 && !x || nb > 0 && !y || nr > 0 && !((x || !completa(a)) && (y || !completa(b))) || etiquetas && na + nb + nr > 0 {
        return false;
    }
    let Sent::Expr(Expr { k: K::Asig(_, r), .. }) = l.remove(i) else { return false };
    let mut r = Some(*r);
    if let Sent::Si(c, ..) = &mut l[i] {
        poner(c, v, &mut r);
    }
    true
}
