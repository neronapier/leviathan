//! Lo que un constructor hace antes de llamar a `base(...)` o `this(...)`.
//!
//! C# solo admite ahí los argumentos y los inicializadores de campo. Las sentencias previas se evalúan dentro del
//! primer argumento, en el mismo orden que en el IL: `base(e is var v ? v : throw null, f(v))`.

use crate::expresiones::invocar_lambda;
use crate::ir::*;
use crate::modulo::{Modulo, RefCampo, tipo_system};
use crate::tipos::Tipo;
use std::sync::Arc;

fn es_ctor(f: &Func, s: &Sent) -> bool {
    matches!(s, Sent::Expr(Expr { k: K::Llamar { m, args, .. }, .. }) if &*m.nombre == ".ctor" && matches!(args.first(), Some(Expr { k: K::Var(v), .. }) if f.vars[*v as usize].clase == ClaseVar::This))
}
fn llamada(s: &mut Sent) -> Option<(&mut Arc<crate::modulo::RefMetodo>, &mut Vec<Expr>)> {
    match s {
        Sent::Expr(Expr { k: K::Llamar { m, args, .. }, .. }) => Some((m, args)),
        _ => None,
    }
}
/// Variable cuyo valor o dirección es la expresión.
fn lugar(e: &Expr) -> Option<V> {
    match e.k {
        K::Var(v) | K::DirVar(v) => Some(v),
        _ => None,
    }
}
fn local(f: &Func, v: V) -> bool {
    !matches!(f.vars[v as usize].clase, ClaseVar::Param(_) | ClaseVar::This)
}

/// Locales que mencionan unas sentencias, en orden de aparición.
fn locales(f: &Func, l: &[Sent]) -> Vec<V> {
    let mut r = Vec::new();
    let mut pon = |v: V| {
        if local(f, v) && !r.contains(&v) {
            r.push(v)
        }
    };
    recorrer_sents(l, &mut |s| {
        vars_propias(s, &mut pon);
        cada_expr(s, &mut |e| {
            e.recorrer(&mut |x| {
                if let K::Var(v) | K::DirVar(v) | K::Es(_, _, Some(v)) = x.k {
                    pon(v)
                }
            })
        });
    });
    r
}

/// ¿Puede ir en una lambda? Ni `this`, ni referencias, ni `return` propios.
fn capturable(m: &Modulo, f: &Func, l: &[Sent]) -> bool {
    capturable_(m, f, l, false)
}
fn capturable_(m: &Modulo, f: &Func, l: &[Sent], con_this: bool) -> bool {
    let mut ok = true;
    let mut etiquetas = std::collections::HashSet::new();
    recorrer_sents(l, &mut |s| {
        if let Sent::Etiqueta(n) = s {
            etiquetas.insert(*n);
        }
    });
    recorrer_sents(l, &mut |s| ok &= !matches!(s, Sent::Ir(n) if !etiquetas.contains(n)));
    recorrer_sents(l, &mut |s| ok &= !matches!(s, Sent::Volver(_) | Sent::Ceder(_) | Sent::CederFin | Sent::FuncLocal(_)));
    recorrer_exprs(l, &mut |e| {
        ok &= !matches!(e.k, K::Espera(_));
        if let K::Var(v) | K::DirVar(v) = e.k {
            let x = &f.vars[v as usize];
            ok &= (con_this || x.clase != ClaseVar::This) && (local(f, v) || !x.t.es_ref() && !por_ref(m, &x.t));
        }
    });
    ok
}
fn por_ref(m: &Modulo, t: &Tipo) -> bool {
    m.info(t).is_some_and(|i| i.por_ref)
}

/// `if (c) x = a; else x = b;` como expresión (`c ? a : b`), si no anida demasiado.
fn como_expr(l: &[Sent], x: V, t: &Tipo, prof: u32) -> Option<Expr> {
    let [s] = l else { return None };
    match s {
        Sent::Expr(Expr { k: K::Asig(l, e), .. }) if l.es_var() == Some(x) && !e.usa(x) => Some((**e).clone()),
        Sent::Lanzar(Some(e)) if prof > 0 => Some(Expr { k: K::LanzarE(Box::new(e.clone())), t: t.clone() }),
        Sent::Si(c, a, b) if prof < 5 && !c.usa(x) => {
            let (a, b) = (como_expr(a, x, t, prof + 1)?, como_expr(b, x, t, prof + 1)?);
            // `throw` solo puede ir en una de las dos.
            if matches!(a.k, K::LanzarE(_)) && matches!(b.k, K::LanzarE(_)) {
                return None;
            }
            Some(Expr { k: K::Cond(Box::new(c.clone()), Box::new(a), Box::new(b)), t: t.clone() })
        }
        _ => None,
    }
}
/// Deja en asignación los `if` que solo dan valor a una variable.
fn aplanar(f: &Func, l: &mut [Sent]) {
    fn destino(l: &[Sent]) -> Option<V> {
        match l {
            [Sent::Expr(Expr { k: K::Asig(l, _), .. })] => l.es_var(),
            [Sent::Si(_, a, b)] => destino(a).or_else(|| destino(b)),
            _ => None,
        }
    }
    for s in l {
        if !matches!(s, Sent::Si(..)) {
            continue;
        }
        let Some(x) = destino(std::slice::from_ref(s)) else { continue };
        let t = f.vars[x as usize].t.clone();
        if t.es_ref() {
            continue;
        }
        if let Some(e) = como_expr(std::slice::from_ref(s), x, &t, 0) {
            *s = Sent::Expr(Expr::asig(Expr::var(x, t), e));
        }
    }
}
/// El valor `e` tras ejecutar `cuerpo`, en una sola expresión.
fn valor_de(f: &Func, mut cuerpo: Vec<Sent>, mut e: Expr, t: Tipo) -> Expr {
    aplanar(f, &mut cuerpo);
    while let Some(Sent::Expr(Expr { k: K::Asig(l, r), .. })) = cuerpo.last() {
        let Some(x) = l.es_var().filter(|x| e.es_var() == Some(*x) && !r.usa(*x) && f.vars[*x as usize].t == e.t) else { break };
        // Lo que vale es la variable: si el tipo difiere, su conversión.
        let tx = f.vars[x as usize].t.clone();
        e = if r.t == tx || matches!(r.k, K::Cond(..)) { (**r).clone() } else { Expr { k: K::Cast(r.clone()), t: tx } };
        cuerpo.pop();
    }
    if cuerpo.is_empty() {
        return e;
    }
    cuerpo.push(Sent::Volver(Some(e)));
    invocar_lambda(cuerpo, t)
}

/// `x = new T { … }; sentencias; x.P = v;` con `P` de solo inicialización: el valor vuelve al inicializador, con lo
/// que lo prepara, porque fuera de él C# no deja asignarla. El orden de evaluación no cambia.
pub fn iniciales_tardias(m: &Modulo, f: &mut Func, v: &mut Vec<Sent>, estructura: bool) {
    let mut total: Vec<usize> = vec![0; f.vars.len()];
    recorrer_sents(v, &mut |s| vars_propias(s, &mut |x| total[x as usize] += 1));
    recorrer_exprs(v, &mut |e| {
        if let K::Var(x) | K::DirVar(x) | K::Es(_, _, Some(x)) = e.k {
            total[x as usize] += 1
        }
    });
    fn lista(m: &Modulo, f: &Func, l: &mut Vec<Sent>, total: &[usize], est: bool) {
        for s in l.iter_mut() {
            cada_lista_mut(s, &mut |l| lista(m, f, l, total, est));
        }
        // Sin una propiedad así más adelante no hay nada que hacer, y mirar cada sentencia cuesta recorrer la lista entera.
        let ultima = |l: &[Sent]| l.iter().rposition(|s| matches!(s, Sent::Expr(Expr { k: K::Asig(d, _), .. }) if matches!(&d.k, K::Prop { m: mm, .. } if crate::iniciales::es_init(m, mm) || crate::iniciales::obligada(m, mm))));
        let (mut i, mut n) = (0, l.len());
        let mut hasta = ultima(l);
        while hasta.is_some_and(|h| i < h) {
            una(m, f, l, i, total, est);
            i += 1;
            if l.len() != n { (n, hasta) = (l.len(), ultima(l)) }
        }
    }
    fn una(m: &Modulo, f: &Func, l: &mut Vec<Sent>, i: usize, total: &[usize], est: bool) {
        // De una estructura vale cualquier copia: `y = x with { … }`.
        let valor = |x: V| m.es_valor(&f.vars[x as usize].t) == Some(true);
        let vale = |x: V, e: &Expr| matches!(e.k, K::Nuevo(..) | K::IniObj(..) | K::Con(..) | K::Llamar { .. }) || valor(x) && e.t == f.vars[x as usize].t;
        let x = match &l[i] {
            Sent::Expr(Expr { k: K::Asig(l, e), .. }) => l.es_var().filter(|x| vale(*x, e)),
            Sent::Decl(x, Some(e)) if vale(*x, e) => Some(*x),
            _ => None,
        };
        let Some(x) = x.filter(|x| local(f, *x) && contar_en(l, *x) == total[*x as usize]) else { return };
        let mut alias = vec![x];
        // Hasta la última asignación obligada: después no hace falta.
        let mut fin = None;
        let menciona = |s: &Sent, a: &[V]| a.iter().any(|x| contar_en(std::slice::from_ref(s), *x) > 0);
        for j in i + 1..l.len() {
            match &l[j] {
                Sent::Expr(Expr { k: K::Asig(d, e), .. }) if !valor(x) && e.es_var().is_some_and(|y| alias.contains(&y)) && d.es_var().is_some_and(|y| local(f, y) && !alias.contains(&y)) => {
                    let Some(y) = d.es_var() else { return };
                    if contar_en(&l[..j], y) > 0 {
                        break;
                    }
                    alias.push(y);
                }
                Sent::Expr(Expr { k: K::Asig(d, e), .. }) if matches!(&d.k, K::Prop { args, m: mm, nombre, .. } if args.len() == 1 && mm.con_this() && !nombre.contains('.') && lugar(&args[0]).is_some_and(|y| alias.contains(&y))) => {
                    if alias.iter().any(|y| e.usa(*y)) {
                        break;
                    }
                    if let K::Prop { m: mm, .. } = &d.k {
                        if crate::iniciales::es_init(m, mm) || crate::iniciales::obligada(m, mm) {
                            fin = Some(j);
                        }
                    }
                }
                s if menciona(s, &alias) => break,
                Sent::Etiqueta(_) | Sent::Volver(_) | Sent::Ir(_) => break,
                _ => {}
            }
        }
        let Some(fin) = fin else { return };
        let tramo: Vec<Sent> = l[i + 1..=fin].to_vec();
        let mut a = match &l[i] {
            Sent::Expr(Expr { k: K::Asig(_, e), .. }) => (**e).clone(),
            Sent::Decl(_, Some(e)) => e.clone(),
            _ => return,
        };
        if valor(x) && !crate::iniciales::admite(m, &a, false, false) {
            let t = a.t.clone();
            a = Expr { k: K::Con(Box::new(a), vec![]), t };
        }
        let (mut copias, mut grupo): (Vec<Sent>, Vec<Sent>) = (vec![], vec![]);
        for s in tramo {
            match s {
                Sent::Expr(Expr { k: K::Asig(d, e), .. }) if matches!(&d.k, K::Prop { args, .. } if args.first().and_then(lugar).is_some_and(|y| alias.contains(&y))) => {
                    let K::Prop { nombre, .. } = &d.k else { return };
                    let g = std::mem::take(&mut grupo);
                    let e = if g.is_empty() {
                        *e
                    } else {
                        let mut todo = g.clone();
                        todo.push(Sent::Expr((*e).clone()));
                        // Lo que se declara ahí no puede hacer falta fuera.
                        let suyas = locales(f, &g).into_iter().all(|y| {
                            let asigna = {
                                let mut n = false;
                                recorrer_exprs(&g, &mut |e| n |= matches!(&e.k, K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) if l.es_var() == Some(y)) || matches!(e.k, K::DirVar(z) if z == y));
                                n
                            };
                            !asigna || contar_en(&todo, y) == total[y as usize]
                        });
                        if !suyas || !capturable_(m, f, &todo, !est) {
                            return;
                        }
                        valor_de(f, g, *e, d.t.clone())
                    };
                    let e = if e.t == d.t { e } else { Expr { k: K::Cast(Box::new(e)), t: d.t.clone() } };
                    if !crate::iniciales::poner(m, &mut a, Ini::Campo(nombre.clone(), e)) {
                        return;
                    }
                }
                s if menciona(&s, &alias) => copias.push(s),
                s => grupo.push(s),
            }
        }
        match &mut l[i] {
            Sent::Expr(Expr { k: K::Asig(_, e), .. }) => **e = a,
            Sent::Decl(_, Some(e)) => *e = a,
            _ => return,
        }
        // Copias que ya no lee nadie.
        let sobra: Vec<V> = alias[1..].iter().copied().filter(|y| contar_en(l, *y) == total[*y as usize]).collect();
        l.splice(i + 1..=fin, copias);
        for y in sobra {
            if contar_en(l, y) == 1 {
                l.retain(|s| !matches!(s, Sent::Expr(Expr { k: K::Asig(d, e), .. }) if d.es_var() == Some(y) && e.es_var().is_some()));
            }
        }
    }
    cada_cuerpo_mut(v, &mut |c| lista(m, f, c, &total, estructura));
}

/// Copia unas sentencias con variables propias en lugar de `vs`.
fn renovar(f: &mut Func, l: &mut Vec<Sent>, vs: &[V]) {
    let nuevas: Vec<V> = vs
        .iter()
        .map(|v| {
            let x = f.vars[*v as usize].clone();
            f.vars.push(x);
            f.vars.len() as V - 1
        })
        .collect();
    cada_var_mut(l, &mut |x| {
        if let Some(i) = vs.iter().position(|v| v == x) {
            *x = nuevas[i]
        }
    });
}

/// `if (c) { …; base(a); } else { …; base(b); }` → `if (c) { …; t = a; } else { …; t = b; } base(t);`
fn unir_ramas(f: &mut Func, v: &mut Vec<Sent>) {
    let Some(i) = v.iter().position(|s| matches!(s, Sent::Si(_, a, b) if [a, b].iter().all(|r| r.iter().filter(|s| es_ctor(f, s)).count() == 1) || matches!(s, Sent::Si(_, a, _) if a.iter().any(|s| es_ctor(f, s))))) else { return };
    // `if (c) { base(a); return; } base(b);`: lo que sigue es la otra rama.
    if let Sent::Si(_, a, b) = &v[i] {
        if b.is_empty() && matches!(a.last(), Some(Sent::Volver(None))) && v[i + 1..].iter().any(|s| es_ctor(f, s)) {
            let cola = v.split_off(i + 1);
            let Some(Sent::Si(_, a, b)) = v.last_mut() else { return };
            a.pop();
            *b = cola;
            if matches!(b.last(), Some(Sent::Volver(None))) {
                b.pop();
            }
        }
    }
    let Sent::Si(_, a, b) = &mut v[i] else { return };
    let (Some(x), Some(y)) = (a.last_mut().filter(|s| es_ctor(f, s)).and_then(llamada), b.last_mut().filter(|s| es_ctor(f, s)).and_then(llamada)) else { return };
    let mm = x.0.clone();
    let mismo = mm.def == y.0.def && mm.nombre == y.0.nombre && mm.decl == y.0.decl && mm.params == y.0.params;
    if !mismo || mm.params.iter().any(|p| p.es_ref()) || x.1.len() != y.1.len() || x.1.len() < 2 {
        return;
    }
    let este = x.1[0].clone();
    let (x, y) = (std::mem::take(x.1), std::mem::take(y.1));
    let (mut pa, mut pb, mut args) = (vec![], vec![], vec![este]);
    for ((p, q), t) in x.into_iter().skip(1).zip(y.into_iter().skip(1)).zip(&mm.params) {
        // Lo igual y constante no necesita variable.
        if p == q && (p.es_const() || p.es_var().is_some_and(|v| !local(f, v))) {
            args.push(p);
            continue;
        }
        let w = f.nueva_var(ClaseVar::Pila, t.limpio());
        pa.push(Sent::Expr(Expr::asig(f.e(w), p)));
        pb.push(Sent::Expr(Expr::asig(f.e(w), q)));
        args.push(f.e(w));
    }
    if let Sent::Si(_, a, b) = &mut v[i] {
        a.pop();
        b.pop();
        a.extend(pa);
        b.extend(pb);
    }
    v.insert(i + 1, Sent::Expr(Expr { k: K::Llamar { m: mm, virt: false, constr: None, args, forma: 0 }, t: Tipo::Void }));
}

/// Devuelve las variables que quedan declaradas en la propia llamada.
pub fn previas(m: &Modulo, f: &mut Func, v: &mut Vec<Sent>) -> Vec<V> {
    unir_ramas(f, v);
    let Some(i) = v.iter().position(|s| es_ctor(f, s)) else { return vec![] };
    let propio = |s: &Sent| match s {
        Sent::Expr(Expr { k: K::Asig(l, _), .. }) => matches!(&l.k, K::Campo(Some(o), _) if matches!(o.k, K::Var(0))),
        _ => false,
    };
    // Campos: el valor de cada uno, con las sentencias que lo preparan.
    let mut hechas: Vec<Sent> = Vec::new();
    let mut grupo: Vec<Sent> = Vec::new();
    for k in 0..i {
        if !propio(&v[k]) {
            grupo.push(v[k].clone());
            continue;
        }
        let mut todo = std::mem::take(&mut grupo);
        todo.push(v[k].clone());
        let ls = locales(f, &todo);
        if ls.is_empty() && todo.len() == 1 {
            hechas.append(&mut todo);
            continue;
        }
        let Some(Sent::Expr(Expr { k: K::Asig(l, e), t })) = todo.pop() else { return vec![] };
        // Un inicializador no ve los parámetros, y sus variables no salen de él.
        let mut cuerpo = todo;
        cuerpo.push(Sent::Expr((*e).clone()));
        let mut params = false;
        recorrer_exprs(&cuerpo, &mut |x| params |= matches!(x.k, K::Var(p) | K::DirVar(p) if !local(f, p)));
        let resto = |x: V| contar_en(&v[k + 1..], x) + contar_en(&hechas, x) > 0;
        if params || por_ref(m, &l.t) || matches!(l.t, Tipo::Ptr(_) | Tipo::Func(_)) || !capturable(m, f, &cuerpo) || ls.iter().any(|x| resto(*x)) {
            return vec![];
        }
        cuerpo.pop();
        let tl = l.t.clone();
        let valor = valor_de(f, cuerpo, *e, tl);
        hechas.push(Sent::Expr(Expr { k: K::Asig(l, Box::new(valor)), t }));
    }
    let mut cola = v[i..].to_vec();
    traer_lanzamientos(&mut grupo, &mut cola);
    aplanar(f, &mut grupo);
    let mut salen: Vec<V> = Vec::new();
    if !grupo.is_empty() && !antes_del_primero(m, f, &grupo, &mut cola, &mut salen) {
        return vec![];
    }
    // Asignaciones dentro de un argumento: `(t = x as T) != null ? t.P : 0`.
    let (Some((_, args)), resto) = cola.split_first_mut().map(|(a, b)| (llamada(a), &*b)).map_or((None, &[][..]), |x| x) else { return vec![] };
    for j in 1..args.len() {
        let mut dentro = Vec::new();
        sin_lambdas(&args[j], &mut |x| match &x.k {
            K::Asig(l, _) => dentro.extend(l.es_var().filter(|v| local(f, *v))),
            // `x is T t` ya declara su variable, que también vale en el cuerpo.
            K::Es(_, _, Some(v)) if !salen.contains(v) => salen.push(*v),
            _ => {}
        });
        if dentro.is_empty() {
            continue;
        }
        let uno = [Sent::Expr(args[j].clone())];
        let solo = |x: V| (1..args.len()).all(|k| k == j || args[k].contar(x) == 0) && contar_en(resto, x) == 0 && !salen.contains(&x);
        let t = args[j].t.clone();
        if t.es_ref() || por_ref(m, &t) || !capturable(m, f, &uno) || !locales(f, &uno).iter().all(|x| solo(*x)) {
            return vec![];
        }
        let e = args[j].tomar();
        args[j] = condicional(e).unwrap_or_else(|e| invocar_lambda(vec![Sent::Volver(Some(e))], t));
    }
    hechas.append(&mut cola);
    *v = hechas;
    salen
}

/// Un salto a `L: throw e;`, escrito al final del constructor, pasa a ser el propio `throw`.
fn traer_lanzamientos(grupo: &mut [Sent], cola: &mut Vec<Sent>) {
    let mut fin: Vec<(N, Sent)> = Vec::new();
    for w in cola.windows(2) {
        if let (Sent::Etiqueta(n), s @ Sent::Lanzar(Some(_))) = (&w[0], &w[1]) {
            fin.push((*n, s.clone()));
        }
    }
    fn cambiar(l: &mut Vec<Sent>, fin: &[(N, Sent)]) {
        for s in l.iter_mut() {
            if let Sent::Ir(n) = s {
                if let Some(x) = fin.iter().find(|x| x.0 == *n) {
                    *s = x.1.clone();
                }
            }
            cada_lista_mut(s, &mut |l| cambiar(l, fin));
        }
    }
    for s in grupo {
        cada_lista_mut(s, &mut |l| cambiar(l, &fin));
    }
    for (n, _) in fin {
        let mut usos = 0;
        recorrer_sents(cola, &mut |s| usos += matches!(s, Sent::Ir(m) if *m == n) as usize);
        let Some(i) = cola.iter().position(|s| matches!(s, Sent::Etiqueta(m) if *m == n)) else { continue };
        // Solo si nadie más llega: ni saltando ni cayendo.
        if usos == 0 && i > 0 && matches!(cola[i - 1], Sent::Volver(_) | Sent::Lanzar(_)) {
            cola.drain(i..i + 2);
        }
    }
    if matches!(cola.last(), Some(Sent::Volver(None))) {
        cola.pop();
    }
}

fn sin_lambdas(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    e.cada_hijo(&mut |h| sin_lambdas(h, f));
}

/// `(t = x) != null ? t.P : k` → `x?.P ?? k`, con `k` constante y `P` de un tipo por valor.
fn condicional(e: Expr) -> Result<Expr, Expr> {
    let bien = match &e.k {
        K::Cond(c, a, z) => match &c.k {
            K::Cmp(Cmp::Dist, l, n, _) if n.k == K::Nulo && z.es_const() && a.t == z.t && a.t.es_numero() => match &l.k {
                K::Asig(t, _) => t.es_var().is_some_and(|t| a.contar(t) == 1 && matches!(&a.k, K::Prop { args, .. } | K::Llamar { args, .. } if args.len() == 1 && args[0].es_var() == Some(t))),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    };
    if !bien {
        return Err(e);
    }
    let t = e.t.clone();
    let K::Cond(c, mut a, z) = e.k else { unreachable!() };
    let K::Cmp(_, l, ..) = c.k else { unreachable!() };
    let K::Asig(_, x) = l.k else { unreachable!() };
    if let K::Prop { args, .. } | K::Llamar { args, .. } = &mut a.k {
        args[0] = Expr { k: K::Hueco, t: args[0].t.clone() };
    }
    let na = crate::expresiones::anulable(a.t.clone());
    Ok(Expr { k: K::Coalesce(Box::new(Expr { k: K::CondAcc(x, a), t: na }), z), t })
}

/// Mete `grupo` en el primer argumento de la llamada que abre `cola`.
fn antes_del_primero(m: &Modulo, f: &mut Func, grupo: &[Sent], cola: &mut [Sent], salen: &mut Vec<V>) -> bool {
    let fuera: Vec<V> = locales(f, grupo).into_iter().filter(|x| contar_en(cola, *x) > 0).collect();
    {
        let Some((mm, args)) = llamada(&mut cola[0]) else { return false };
        if args.len() < 2 || mm.params[0].es_ref() {
            return false;
        }
    }
    let var = |e: Expr, v: V| Expr { k: K::Es(Box::new(e), Tipo::Desconocido, Some(v)), t: Tipo::Bool };
    let puntero = |t: &Tipo| matches!(t, Tipo::Ptr(_) | Tipo::Func(_));
    // Asignaciones simples: una detrás de otra.
    let simples: Option<Vec<(V, Expr)>> = grupo
        .iter()
        .map(|s| match s {
            Sent::Expr(Expr { k: K::Asig(l, e), .. }) => l.es_var().filter(|x| local(f, *x) && !f.vars[*x as usize].t.es_ref() && !puntero(&f.vars[*x as usize].t)).map(|x| (x, (**e).clone())),
            _ => None,
        })
        .collect();
    let simples = simples.filter(|v| {
        let interna = |e: &Expr| e.alguna(&mut |x| matches!(&x.k, K::Asig(l, _) if l.es_var().is_some()) || matches!(x.k, K::DirVar(y) if local(f, y)));
        v.iter().enumerate().all(|(i, (x, e))| v[..i].iter().all(|y| y.0 != *x) && !e.usa(*x) && !e.usa(0) && !interna(e)) && locales(f, grupo).len() == v.len()
    });
    // Un único valor que solo es el primer argumento se escribe en su sitio.
    if let [Sent::Expr(Expr { k: K::Asig(l, e), .. })] = grupo {
        if let (Some(x), Some((_, args))) = (l.es_var(), llamada(&mut cola[0])) {
            if local(f, x) && args[1].es_var() == Some(x) && args[2..].iter().all(|a| a.contar(x) == 0) && contar_en(&cola[1..], x) == 0 && !e.usa(x) {
                let Some((_, args)) = llamada(&mut cola[0]) else { return false };
                let t = args[1].t.clone();
                args[1] = if e.t == t { (**e).clone() } else { Expr { k: K::Cast(e.clone()), t } };
                return true;
            }
        }
    }
    let conds: Vec<Expr> = if let Some(v) = simples {
        v.into_iter()
            .map(|(x, e)| {
                salen.push(x);
                let t = f.vars[x as usize].t.clone();
                // `var` toma el tipo de la expresión: tiene que ser el de la variable.
                let e = if e.t == t && !e.es_const() { e } else { Expr { k: K::CastCs(Box::new(e), false), t } };
                var(e, x)
            })
            .collect()
    } else {
        if !capturable(m, f, grupo) || fuera.len() > 7 || fuera.iter().any(|x| f.vars[*x as usize].t.es_ref() || por_ref(m, &f.vars[*x as usize].t)) {
            return false;
        }
        // Un puntero no puede ser argumento de tipo: viaja como `nint`.
        if fuera.iter().any(|x| puntero(&f.vars[*x as usize].t) && (contar_en(&cola[1..], *x) > 0 || locales(f, &cola[1..]).contains(x))) {
            return false;
        }
        let mut cuerpo = grupo.to_vec();
        let ti = |f: &Func, x: V| if puntero(&f.vars[x as usize].t) { Tipo::IntPtr } else { f.vars[x as usize].t.clone() };
        let tipos: Vec<Tipo> = fuera.iter().map(|x| ti(f, *x)).collect();
        let sale = |f: &Func, x: V, t: &Tipo| if f.vars[x as usize].t == *t { f.e(x) } else { Expr { k: K::CastCs(Box::new(f.e(x)), false), t: t.clone() } };
        let mut valores: Vec<Expr> = fuera.iter().zip(&tipos).map(|(x, t)| sale(f, *x, t)).collect();
        let (t, e) = match valores.len() {
            0 => (Tipo::Bool, Expr::bool(true)),
            1 => (tipos[0].clone(), valores.remove(0)),
            n => {
                let Tipo::N(nom, _) = tipo_system(&format!("ValueTuple`{n}")) else { return false };
                let t = Tipo::N(nom, tipos.clone().into());
                (t.clone(), Expr { k: K::Tupla(valores), t })
            }
        };
        cuerpo.push(Sent::Volver(Some(e)));
        let ls = locales(f, &cuerpo);
        renovar(f, &mut cuerpo, &ls);
        let valor = invocar_lambda(cuerpo, t.clone());
        // Las que eran punteros se leen de su copia.
        let mut destino = Vec::new();
        for (x, ti) in fuera.iter().zip(&tipos) {
            if f.vars[*x as usize].t == *ti {
                destino.push(*x);
                continue;
            }
            let w = f.nueva_var(ClaseVar::Pila, ti.clone());
            let (tp, copia) = (f.vars[*x as usize].t.clone(), f.e(w));
            recorrer_exprs_mut(&mut cola[..1], &mut |e| {
                if e.es_var() == Some(*x) {
                    *e = Expr { k: K::CastCs(Box::new(copia.clone()), false), t: tp.clone() };
                }
            });
            destino.push(w);
        }
        salen.extend(&destino);
        match destino.as_slice() {
            [] => vec![valor],
            [x] => vec![var(valor, *x)],
            _ => {
                let r = f.nueva_var(ClaseVar::Pila, t.clone());
                salen.push(r);
                let mut c = vec![var(valor, r)];
                for (i, (x, ti)) in destino.iter().zip(&tipos).enumerate() {
                    let campo = RefCampo { decl: t.clone(), nombre: format!("Item{}", i + 1).into(), tipo: ti.clone(), def: 0 };
                    c.push(var(Expr { k: K::Campo(Some(Box::new(f.e(r))), Arc::new(campo)), t: ti.clone() }, *x));
                }
                c
            }
        }
    };
    let Some((mm, args)) = llamada(&mut cola[0]) else { return false };
    let Some(c) = conds.into_iter().reduce(|a, b| Expr { k: K::YLog(Box::new(a), Box::new(b)), t: Tipo::Bool }) else { return true };
    let t = mm.params[0].limpio();
    let a = args[1].tomar();
    let nada = Expr { k: K::LanzarE(Box::new(Expr::nulo())), t: t.clone() };
    args[1] = Expr { k: K::Cond(Box::new(c), Box::new(a), Box::new(nada)), t };
    true
}
