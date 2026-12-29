//! Reducción sobre el grafo de flujo: funde temporales en sus usos sin alterar el orden de evaluación,
//! une bloques y recupera condiciones compuestas, condicionales y operadores de nulos.

use crate::importar::{lugar, negar};
use crate::ir::*;
use crate::modulo::Modulo;
use crate::tipos::Tipo;

/// Efectos observables de evaluar una expresión.
#[derive(Default, Clone, Debug)]
pub struct Ef {
    pub lee: bool,
    pub escribe: bool,
    pub lanza: bool,
    pub lee_v: Vec<V>,
    pub escribe_v: Vec<V>,
}

impl Ef {
    fn puro(&self) -> bool {
        !self.escribe && !self.lanza && self.escribe_v.is_empty()
    }
    /// ¿Puede pasar `self` por delante de `p`, que originalmente iba después?
    fn choca(&self, p: &Ef) -> bool {
        (p.escribe && (self.lee || self.escribe || self.lanza))
            || (p.lanza && (self.escribe || self.lanza || !self.escribe_v.is_empty()))
            || (p.lee && self.escribe)
            || (self.lanza && !p.escribe_v.is_empty())
            || p.escribe_v.iter().any(|v| self.lee_v.contains(v) || self.escribe_v.contains(v))
            || p.lee_v.iter().any(|v| self.escribe_v.contains(v))
    }
}

/// Efecto propio de un nodo, sin sus hijos.
fn ef_nodo(e: &Expr, vars: &[Var], ef: &mut Ef) {
    let no_nulo = |o: &Expr| match &o.k {
        K::Var(v) => vars.get(*v as usize).is_some_and(|x| x.clase == ClaseVar::This) || o.t.es_ref(),
        K::DirVar(_) | K::DirCampo(..) | K::DirElem(..) | K::DirTemp(_) | K::Nuevo(..) => true,
        _ => matches!(o.t, Tipo::Ref(_)),
    };
    match &e.k {
        K::Var(v) => {
            if vars.get(*v as usize).is_some_and(|x| x.dir) {
                ef.lee = true;
            } else {
                ef.lee_v.push(*v)
            }
        }
        K::Campo(o, _) => {
            ef.lee = true;
            if let Some(o) = o {
                ef.lanza |= !no_nulo(o);
            }
        }
        K::DirCampo(Some(o), _) => ef.lanza |= !no_nulo(o),
        K::Elem(..) | K::Deref(_) => {
            ef.lee = true;
            ef.lanza = true;
        }
        K::DirElem(..) | K::Cast(_) | K::Desencajar(_) | K::Largo(_) | K::ValorRef(..) | K::NuevaMat(_) | K::StackAlloc(_) | K::StackAllocT(..) => ef.lanza = true,
        K::Bin(Op::Div | Op::Resto, a, d, _) => ef.lanza |= !a.t.es_flotante() && !matches!(d.k, K::Int(n) if n != 0 && n != -1),
        K::Bin(_, _, _, true) | K::Neg(_, true) | K::Conv(_, true, _) => ef.lanza = true,
        K::Llamar { .. } | K::LlamarPtr(..) | K::Prop { .. } | K::Nuevo(..) | K::Interp(_) | K::IniObj(..) | K::Con(..) | K::Espera(_) | K::LanzarE(_) => {
            ef.lee = true;
            ef.escribe = true;
            ef.lanza = true;
        }
        K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) => match &l.k {
            K::Var(v) if !vars.get(*v as usize).is_some_and(|x| x.dir) => ef.escribe_v.push(*v),
            _ => {
                ef.escribe = true;
                ef.lanza = true;
            }
        },
        // La llamada que recibe la dirección puede leer y modificar la variable.
        K::DirVar(v) if !vars.get(*v as usize).is_some_and(|x| x.dir) => {
            ef.lee_v.push(*v);
            ef.escribe_v.push(*v);
        }
        K::Es(_, _, Some(v)) => ef.escribe_v.push(*v),
        K::CambioE(..) => ef.lanza = true,
        _ => {}
    }
}

/// Efectos de una expresión completa.
pub fn efectos(e: &Expr, vars: &[Var]) -> Ef {
    let mut ef = Ef::default();
    fn ir(e: &Expr, vars: &[Var], ef: &mut Ef) {
        crate::pasos::paso();
        match &e.k {
            K::Campo(Some(o), _) if matches!(o.k, K::DirVar(_)) => {
                if let K::DirVar(v) = o.k {
                    if !vars.get(v as usize).is_some_and(|x| x.dir) {
                        ef.lee_v.push(v);
                    }
                }
            }
            K::Asig(l, r) if matches!(&l.k, K::Campo(Some(o), _) if matches!(o.k, K::DirVar(_))) => {
                ir(r, vars, ef);
                if let K::Campo(Some(o), _) = &l.k {
                    if let K::DirVar(v) = o.k {
                        ef.lee_v.push(v);
                        ef.escribe_v.push(v);
                    }
                }
            }
            // El destino no se lee: solo se evalúan sus partes.
            K::Asig(l, r) => {
                l.cada_hijo(&mut |h| ir(h, vars, ef));
                ir(r, vars, ef);
            }
            _ => e.cada_hijo(&mut |h| ir(h, vars, ef)),
        }
        ef_nodo(e, vars, ef);
    }
    ir(e, vars, &mut ef);
    ef
}

/// Niveles a partir de los cuales una expresión se queda en su temporal: ni el compilador de C# traga anidamientos sin fin.
const HONDURA_MAX: usize = 250;

enum Busca {
    No,
    Hallado,
    Bloqueado,
}

/// Recorre `e` en orden de evaluación buscando el único uso de `t`; `previo` acumula lo evaluado antes.
fn buscar(e: &Expr, t: V, mover: &Ef, vars: &[Var], condicional: bool, choca: &mut bool) -> Busca {
    if let K::Var(v) | K::DirVar(v) = e.k {
        if v == t {
            return if *choca || (condicional && !mover.puro()) { Busca::Bloqueado } else { Busca::Hallado };
        }
    }
    // Tomar una dirección no lee ni escribe: eso lo hará después quien la reciba.
    if let K::DirVar(_) = e.k {
        return Busca::No;
    }
    let mut r = Busca::No;
    let mut paso = |h: &Expr, cond: bool, choca: &mut bool| {
        if matches!(r, Busca::No) {
            r = buscar(h, t, mover, vars, cond, choca);
        }
    };
    match &e.k {
        K::Asig(l, v) => {
            if l.es_var() == Some(t) {
                return Busca::Bloqueado;
            }
            l.cada_hijo(&mut |h| paso(h, condicional, choca));
            paso(v, condicional, choca);
        }
        K::AsigOp(_, l, v, _) => {
            l.cada_hijo(&mut |h| paso(h, condicional, choca));
            // El lugar se lee antes de evaluar el operando.
            let mut p = Ef::default();
            ef_nodo(l, vars, &mut p);
            if mover.choca(&p) {
                *choca = true;
            }
            paso(v, condicional, choca);
        }
        K::Cond(c, a, b) => {
            paso(c, condicional, choca);
            paso(a, true, choca);
            paso(b, true, choca);
        }
        K::YLog(a, b) | K::OLog(a, b) | K::Coalesce(a, b) | K::CondAcc(a, b) => {
            paso(a, condicional, choca);
            paso(b, true, choca);
        }
        K::CambioE(a, v) => {
            paso(a, condicional, choca);
            v.iter().for_each(|x| paso(&x.1, true, choca));
        }
        K::Lambda(_) => {
            if e.usa(t) {
                return Busca::Bloqueado;
            }
        }
        _ => e.cada_hijo(&mut |h| paso(h, condicional, choca)),
    }
    if matches!(r, Busca::No) {
        let mut p = Ef::default();
        ef_nodo(e, vars, &mut p);
        if let K::Campo(Some(o), _) = &e.k {
            if let K::DirVar(v) = o.k {
                p.lee_v.push(v);
            }
        }
        if mover.choca(&p) {
            *choca = true;
        }
    }
    r
}

/// ¿Es `t` lo primero que se evalúa en `e`, de modo que una lectura arbitraria puede ocupar su lugar?
pub fn primero(e: &Expr, t: V, vars: &[Var]) -> bool {
    let todo = Ef { lee: true, escribe: true, lanza: true, ..Ef::default() };
    let mut choca = false;
    matches!(buscar(e, t, &todo, vars, false, &mut choca), Busca::Hallado)
}

/// ¿Es un valor temporal (no un lugar que se pueda modificar)?
fn es_rvalor(m: &Modulo, e: &Expr) -> bool {
    match &e.k {
        K::Var(_) | K::Elem(..) | K::Deref(_) | K::DirVar(_) => false,
        // Los campos de solo lectura se copian siempre antes de llamar.
        K::Campo(_, f) => f.def != 0 && m.meta.celda(crate::meta::t::FIELD, f.def, 0) & 0x20 != 0,
        _ => true,
    }
}

/// El valor con el tipo de la variable a la que sustituye: `conv.u2` guardado en un `char` es un carácter, y de
/// ello dependen la sobrecarga elegida y su texto.
fn con_tipo(m: &Modulo, mut e: Expr, t: &Tipo) -> Expr {
    let chico = |x: &Tipo| x.es_entero() || matches!(x, Tipo::Bool | Tipo::Char);
    if e.t == *t || !chico(&e.t) || !(chico(t) || matches!(t, Tipo::N(..)) && chico(&m.subyacente(t))) {
        return e;
    }
    if matches!(e.k, K::Int(_)) || matches!((&e.k, &e.t, t), (K::Conv(..), Tipo::U2, Tipo::Char)) {
        e.t = t.clone();
        return e;
    }
    Expr { k: K::Cast(Box::new(e)), t: t.clone() }
}

/// Sustituye el único uso de `t` por `e`. `false` si aparece en una posición donde no cabe.
pub fn sustituir(m: &Modulo, donde: &mut Expr, t: V, e: Expr) -> bool {
    // Primero se comprueba que toda dirección de `t` sea receptor de un miembro.
    if donde.alguna(&mut |x| matches!(x.k, K::DirVar(v) if v == t)) && !es_rvalor(m, &e) {
        return false;
    }
    let mut e = Some(e);
    let mut mal = false;
    fn ir(m: &Modulo, x: &mut Expr, t: V, e: &mut Option<Expr>, mal: &mut bool, receptor: bool) {
        if e.is_none() || *mal {
            return;
        }
        match &mut x.k {
            K::Var(v) if *v == t => {
                *x = con_tipo(m, e.take().unwrap(), &x.t);
                return;
            }
            K::DirVar(v) if *v == t => {
                if receptor {
                    let mut v = e.take().unwrap();
                    if let Some(t) = x.t.apuntado() {
                        v = con_tipo(m, v, t);
                    }
                    x.k = K::DirTemp(Box::new(v));
                } else {
                    *mal = true;
                }
                return;
            }
            K::Llamar { m: mm, args, .. } | K::Prop { m: mm, args, .. } if mm.con_this() => {
                for (i, a) in args.iter_mut().enumerate() {
                    ir(m, a, t, e, mal, i == 0);
                }
            }
            K::Campo(Some(o), _) | K::DirCampo(Some(o), _) => ir(m, o, t, e, mal, true),
            _ => x.cada_hijo_mut(&mut |h| ir(m, h, t, e, mal, false)),
        }
        if e.is_none() {
            simplificar_nodo(m, x);
        }
    }
    ir(m, donde, t, &mut e, &mut mal, false);
    !mal
}

/// Simplificaciones locales que aparecen al fundir expresiones.
pub fn simplificar_nodo(m: &Modulo, x: &mut Expr) {
    match &mut x.k {
        K::Deref(d) if matches!(d.k, K::DirVar(_) | K::DirCampo(..) | K::DirElem(..) | K::DirTemp(_)) => {
            let d = d.tomar();
            *x = lugar(m, d, None);
        }
        K::Campo(Some(o), _) if matches!(&o.k, K::DirTemp(_)) => {
            if let K::DirTemp(e) = &mut o.k {
                let e = e.tomar();
                **o = e;
            }
        }
        // &*p es p.
        K::DirTemp(e) if matches!(e.k, K::Deref(_)) => {}
        K::No(e) => {
            if !matches!(e.k, K::Var(_) | K::Llamar { .. } | K::Prop { .. }) {
                let e = e.tomar();
                *x = negar(e);
            }
        }
        // h.ToStringAndClear() sobre una interpolación ya completa.
        K::Llamar { m: mm, args, .. } if &*mm.nombre == "ToStringAndClear" && args.len() == 1 && matches!(&args[0].k, K::DirTemp(i) if matches!(i.k, K::Interp(_))) => {
            if let K::DirTemp(i) = &mut args[0].k {
                *x = Expr { k: i.tomar().k, t: Tipo::Cadena };
            }
        }
        K::Cond(c, a, b) => {
            let (c, a, b) = (c.tomar(), a.tomar(), b.tomar());
            *x = condicional(m, c, a, b, x.t.clone());
        }
        K::Cmp(op @ (Cmp::Igual | Cmp::Dist), a, b, _) if a.t == Tipo::Bool && matches!(b.k, K::Int(0 | 1)) => {
            let v = matches!(b.k, K::Int(1)) == (*op == Cmp::Igual);
            let a = a.tomar();
            *x = if v { a } else { negar(a) };
        }
        K::Cmp(op @ (Cmp::Igual | Cmp::Dist), a, b, _) if matches!(b.k, K::Int(0) | K::Nulo) && matches!(a.k, K::Cond(..)) => {
            // (c ? 1 : 0) != 0
            if let K::Cond(c, p, q) = &mut a.k {
                if let (K::Int(p), K::Int(q)) = (&p.k, &q.k) {
                    if (*p == 0) != (*q == 0) {
                        let v = (*p != 0) == (*op == Cmp::Dist);
                        let c = c.tomar();
                        *x = if v { c } else { negar(c) };
                    }
                }
            }
        }
        _ => {}
    }
}

/// `c ? a : b` simplificado a operadores lógicos cuando los valores son booleanos constantes.
pub fn condicional(m: &Modulo, c: Expr, mut a: Expr, mut b: Expr, t: Tipo) -> Expr {
    let logico = |e: &Expr| e.t == Tipo::Bool || matches!(e.k, K::Int(0 | 1));
    if (t == Tipo::Bool || a.t == Tipo::Bool || b.t == Tipo::Bool) && logico(&a) && logico(&b) {
        a.t = Tipo::Bool;
        b.t = Tipo::Bool;
        let bx = Box::new;
        let k = match (&a.k, &b.k) {
            (K::Int(1), K::Int(0)) => return c,
            (K::Int(0), K::Int(1)) => return negar(c),
            (_, K::Int(0)) => K::YLog(bx(c), bx(a)),
            (_, K::Int(1)) => K::OLog(bx(negar(c)), bx(a)),
            (K::Int(0), _) => K::YLog(bx(negar(c)), bx(b)),
            (K::Int(1), _) => K::OLog(bx(c), bx(b)),
            _ => K::Cond(bx(c), bx(a), bx(b)),
        };
        return Expr { k, t: Tipo::Bool };
    }
    let _ = m;
    // `!c ? a : b` se lee mejor sin la negación.
    if let K::No(_) = c.k {
        return Expr { k: K::Cond(Box::new(negar(c)), Box::new(b), Box::new(a)), t };
    }
    Expr { k: K::Cond(Box::new(c), Box::new(a), Box::new(b)), t }
}

#[derive(Default, Clone, Copy)]
pub struct Cuenta {
    defs: u32,
    usos: u32,
    dirs: u32,
}

pub struct Reductor<'m, 'a> {
    pub m: &'m Modulo<'a>,
    /// Ensamblado de depuración: el compilador guarda condiciones y retornos en locales.
    pub depuracion: bool,
    cuentas: Vec<Cuenta>,
    /// En un constructor sin `try`, un temporal del compilador puede ser una local corriente.
    pub ctor: bool,
}

fn contar_expr(e: &Expr, c: &mut [Cuenta]) {
    e.recorrer(&mut |x| match &x.k {
        K::Var(v) => c[*v as usize].usos = c[*v as usize].usos.wrapping_add(1),
        K::DirVar(v) => c[*v as usize].dirs += 1,
        K::Es(_, _, Some(v)) => c[*v as usize].defs += 1,
        K::Asig(l, _) => {
            if let K::Var(v) = l.k {
                // Se descuenta porque el recorrido lo verá como uso.
                c[v as usize].defs += 1;
                c[v as usize].usos = c[v as usize].usos.wrapping_sub(1);
            }
        }
        K::AsigOp(_, l, ..) | K::IncDec(l, ..) => {
            if let K::Var(v) = l.k {
                c[v as usize].defs += 1;
            }
        }
        _ => {}
    });
}

impl<'m, 'a> Reductor<'m, 'a> {
    pub fn nuevo(m: &'m Modulo<'a>, depuracion: bool) -> Self {
        Reductor { m, depuracion, cuentas: vec![], ctor: false }
    }

    fn contar(&mut self, f: &Func) {
        self.cuentas = vec![Cuenta::default(); f.vars.len()];
        let c = &mut self.cuentas;
        f.cada_expr(&mut |e| contar_expr(e, c));
    }

    /// `T t = default;` con un solo uso: el compilador lo genera para escribir `default` en una expresión.
    fn defectos(&mut self, f: &mut Func) {
        let mut v: Vec<V> = Vec::new();
        for s in f.bloques.iter().filter(|b| b.vivo).flat_map(|b| &b.sents) {
            if let Sent::Expr(Expr { k: K::Asig(l, r), .. }) = s {
                if let (K::Var(t), K::Defecto) = (&l.k, &r.k) {
                    let x = &f.vars[*t as usize];
                    if matches!(x.clase, ClaseVar::Local(_) | ClaseVar::Pila) && fija_en(&f.vars, &self.cuentas, *t) && self.cuentas[*t as usize].usos == 1 {
                        v.push(*t);
                    }
                }
            }
        }
        if v.is_empty() {
            return;
        }
        for b in &mut f.bloques {
            b.sents.retain(|s| !matches!(s, Sent::Expr(Expr { k: K::Asig(l, _), .. }) if l.es_var().is_some_and(|x| v.contains(&x))));
        }
        f.cada_expr_mut(&mut |e| {
            e.recorrer_mut(&mut |x| {
                if x.es_var().is_some_and(|x| v.contains(&x)) {
                    x.k = K::Defecto;
                }
            })
        });
    }

    /// Propaga copias `t = x` cuando ambas variables tienen una sola definición.
    fn propagar_copias(&mut self, f: &mut Func) -> bool {
        self.contar(f);
        let fija = |f: &Func, c: &[Cuenta], v: V| {
            let x = &f.vars[v as usize];
            !x.dir && c[v as usize].dirs == 0 && !x.fijada
                && match x.clase {
                    ClaseVar::This | ClaseVar::Param(_) | ClaseVar::Excep => c[v as usize].defs == 0,
                    _ => c[v as usize].defs == 1 && !x.ini,
                }
        };
        let mut mapa: std::collections::HashMap<V, (V, Tipo)> = Default::default();
        // Constantes que esperan en la pila mientras el flujo se bifurca.
        let mut ctes: std::collections::HashMap<V, Expr> = Default::default();
        for b in &f.bloques {
            for s in &b.sents {
                if let Sent::Expr(Expr { k: K::Asig(l, r), .. }) = s {
                    if let (K::Var(t), true) = (&l.k, r.es_const()) {
                        if f.vars[*t as usize].clase == ClaseVar::Pila && fija(f, &self.cuentas, *t) {
                            ctes.insert(*t, (**r).clone());
                        }
                    }
                    if let (K::Var(t), K::Var(x)) = (&l.k, &r.k) {
                        let de_this = !self.depuracion && f.vars[*x as usize].clase == ClaseVar::This && matches!(f.vars[*t as usize].clase, ClaseVar::Local(_));
                        if (f.vars[*t as usize].clase == ClaseVar::Pila || de_this) && fija(f, &self.cuentas, *t) && fija(f, &self.cuentas, *x) && t != x {
                            mapa.insert(*t, (*x, r.t.clone()));
                        }
                    }
                }
            }
        }
        // `t = e; x = t` con x de una sola definición: x ocupa el lugar de t.
        for b in &mut f.bloques {
            for i in 1..b.sents.len() {
                let (p, q) = b.sents.split_at_mut(i);
                let (Some(Sent::Expr(Expr { k: K::Asig(lt, _), t: tt })), Sent::Expr(Expr { k: K::Asig(lx, rx), .. })) = (p.last_mut(), &mut q[0]) else { continue };
                if let (K::Var(t), K::Var(x), K::Var(t2)) = (&lt.k, &lx.k, &rx.k) {
                    let (t, x) = (*t, *x);
                    if t == *t2
                        && f.vars[t as usize].clase == ClaseVar::Pila
                        && matches!(f.vars[x as usize].clase, ClaseVar::Local(_))
                        && fija_en(&f.vars, &self.cuentas, t)
                        && fija_en(&f.vars, &self.cuentas, x)
                        && self.cuentas[t as usize].usos > 1
                        && misma_repr(self.m, &f.vars[t as usize].t, &f.vars[x as usize].t)
                        && !mapa.contains_key(&t)
                    {
                        let tx = f.vars[x as usize].t.clone();
                        mapa.insert(t, (x, tx.clone()));
                        **lt = Expr::var(x, tx.clone());
                        *tt = tx;
                        q[0] = Sent::Nota(String::new());
                    }
                }
            }
            b.sents.retain(|s| !matches!(s, Sent::Nota(n) if n.is_empty()));
        }
        if mapa.is_empty() && ctes.is_empty() {
            return false;
        }
        let resuelve = |v: V| {
            let mut r = mapa.get(&v)?;
            for _ in 0..64 {
                match mapa.get(&r.0) {
                    Some(n) => r = n,
                    None => break,
                }
            }
            Some(r.clone())
        };
        for b in &mut f.bloques {
            b.sents.retain(|s| !matches!(s, Sent::Expr(Expr { k: K::Asig(l, r), .. }) if matches!((&l.k, &r.k), (K::Var(t), K::Var(_)) if mapa.contains_key(t)) || l.es_var().is_some_and(|t| ctes.contains_key(&t))));
        }
        f.cada_expr_mut(&mut |e| {
            e.recorrer_mut(&mut |x| {
                if let K::Var(v) = x.k {
                    if let Some((n, t)) = resuelve(v) {
                        *x = Expr::var(n, t);
                    }
                }
                if let K::Var(v) = x.k {
                    if let Some(c) = ctes.get(&v) {
                        *x = c.clone();
                    }
                }
            })
        });
        true
    }

    fn fundible(&self, f: &Func, v: V) -> bool {
        let x = &f.vars[v as usize];
        let c = self.cuentas[v as usize];
        x.clase == ClaseVar::Pila && !x.dir && c.defs == 1 && c.usos + c.dirs == 1
    }

    /// Intenta fundir la última sentencia `t = e` de `sal` en `sig`.
    fn fundir(&mut self, f: &mut Func, sal: &mut Vec<Sent>, sig: &mut Expr, es_term: bool) -> bool {
        let Some(Sent::Expr(Expr { k: K::Asig(l, r), .. })) = sal.last() else { return false };
        let K::Var(t) = l.k else { return false };
        let c = self.cuentas[t as usize];
        let clase = f.vars[t as usize].clase;
        let mut ok = self.fundible(f, t);
        let local1 = matches!(clase, ClaseVar::Local(_)) && c.defs == 1 && !f.vars[t as usize].ini && !f.vars[t as usize].fijada;
        if !ok && local1 && c.usos == 0 && c.dirs == 1 && es_rvalor(self.m, r) {
            ok = true; // Copia temporal para llamar a un método de una estructura.
        }
        if !ok && local1 && es_term && c.usos == 1 && c.dirs == 0 {
            ok = sig.es_var() == Some(t) || self.depuracion && (r.t == Tipo::Bool && matches!(&sig.k, K::No(x) if x.es_var() == Some(t)));
        }
        // Valor de una interpolación guardado antes de añadirlo.
        if !ok && local1 && c.usos == 1 && c.dirs == 0 {
            ok = matches!(&sig.k, K::Llamar { m, .. } if &*m.nombre == "AppendFormatted" && m.de("System.Runtime.CompilerServices", "DefaultInterpolatedStringHandler"));
        }
        if !ok || r.pasa_de(HONDURA_MAX) {
            return false;
        }
        let ef = efectos(r, &f.vars);
        let mut choca = false;
        if !matches!(buscar(sig, t, &ef, &f.vars, false, &mut choca), Busca::Hallado) {
            return false;
        }
        let tv = l.t.clone();
        let respaldo = c.dirs > 0;
        // Solo se copia si puede hacer falta volver atrás: con expresiones hondas la copia es lo que más cuesta.
        let mut e = match sal.last_mut() {
            Some(Sent::Expr(Expr { k: K::Asig(_, r), .. })) if !respaldo => r.tomar(),
            Some(Sent::Expr(Expr { k: K::Asig(_, r), .. })) => (**r).clone(),
            _ => return false,
        };
        // El temporal de pila puede tener un tipo más preciso que la expresión (literales de bool, enum...).
        if e.t != tv {
            e = crate::ajuste::adoptar(self.m, e, &tv);
        }
        if respaldo {
            let mut copia = sig.clone();
            if !sustituir(self.m, &mut copia, t, e) {
                return false;
            }
            *sig = copia;
        } else {
            sustituir(self.m, sig, t, e);
        }
        self.cuentas[t as usize] = Cuenta::default();
        sal.pop();
        true
    }

    /// `t = e; x = y; ...t...`: la copia puede ir delante, y `t` queda junto a su uso.
    fn adelantar_copia(&mut self, f: &Func, sal: &mut [Sent], sig: &Expr) -> bool {
        let [.., a, b] = sal else { return false };
        let (Sent::Expr(Expr { k: K::Asig(lt, e), .. }), Sent::Expr(Expr { k: K::Asig(lx, ry), .. })) = (&*a, &*b) else { return false };
        let (Some(t), Some(x), Some(y)) = (lt.es_var(), lx.es_var(), ry.es_var()) else { return false };
        let libre = |v: V| !f.vars[v as usize].dir;
        if t == x || t == y || !libre(x) || !libre(y) || !self.fundible(f, t) || !sig.usa(t) || matches!(e.k, K::Var(_)) {
            return false;
        }
        let ef = efectos(e, &f.vars);
        if ef.lanza || ef.escribe || !ef.escribe_v.is_empty() || ef.lee_v.contains(&x) {
            return false;
        }
        std::mem::swap(a, b);
        true
    }

    /// Reescribe parejas de sentencias consecutivas. Devuelve si cambió algo.
    fn mirilla(&mut self, f: &mut Func, sal: &mut Vec<Sent>, sig: Option<&Expr>) -> bool {
        let n = sal.len();
        if n == 0 {
            return false;
        }
        // lugar = lugar op v  →  lugar op= v
        if let Some(Sent::Expr(e)) = sal.last_mut() {
            if compuesta(self.m, e) {
                self.recontar_compuesta(e);
                return true;
            }
        }
        if n < 2 {
            return false;
        }
        let (p, q) = sal.split_at_mut(n - 1);
        let (Sent::Expr(a), Sent::Expr(z)) = (&mut p[n - 2], &mut q[0]) else { return false };
        let K::Asig(lt, orig) = &mut a.k else { return false };
        let K::Var(t) = lt.k else { return false };
        let c = self.cuentas[t as usize];
        let vt = &f.vars[t as usize];
        let temporal = matches!(vt.clase, ClaseVar::Pila | ClaseVar::Local(_));
        if !temporal || c.defs != 1 {
            return false;
        }
        // Inicializadores: t = new ...; t.X = e  →  t = new ... { X = e }
        // El manejador de interpolación puede vivir en una local del programa.
        if c.usos + c.dirs > 0 && crate::iniciales::acumular(self.m, orig, z, t, vt.clase == ClaseVar::Pila || self.ctor) {
            let c = &mut self.cuentas[t as usize];
            if c.dirs > 0 { c.dirs -= 1 } else { c.usos -= 1 }
            if matches!(orig.k, K::Interp(_)) {
                // El manejador de la interpolación solo se usa como receptor de sus propias llamadas.
                let v = &mut f.vars[t as usize];
                (v.clase, v.dir, v.ini) = (ClaseVar::Pila, false, false);
            }
            sal.pop();
            return true;
        }
        if c.dirs != 0 || vt.dir || (vt.ini && vt.clase != ClaseVar::Pila) {
            return false;
        }
        if let K::Asig(lv, v) = &mut z.k {
            // t = lv; lv = t ± 1  →  t = lv++
            if let Some(inc) = mas_uno(self.m, v, t, &lv.t) {
                if **lv == **orig && estable(lv, &f.vars) {
                    let chk = matches!(&sin_conv(v).k, K::Bin(_, _, _, true));
                    let tl = lv.t.clone();
                    let nuevo = Expr { k: K::IncDec(Box::new(lv.tomar()), inc, true, chk), t: tl };
                    if orig.es_var().is_none() {
                        restar(&mut self.cuentas, orig);
                    }
                    self.cuentas[t as usize].usos -= 1;
                    if self.cuentas[t as usize].usos == 1 {
                        f.vars[t as usize].clase = ClaseVar::Pila;
                    }
                    **orig = nuevo;
                    if self.cuentas[t as usize].usos == 0 {
                        let e = orig.tomar();
                        self.cuentas[t as usize] = Cuenta::default();
                        *a = e;
                    }
                    sal.pop();
                    return true;
                }
            }
            // t = e; lv = t; ...t...  →  t = (lv = e)
            if v.es_var() == Some(t) && c.usos == 2 && simple(lv, &f.vars) && (vt.clase == ClaseVar::Pila || (matches!(lv.k, K::Campo(..)) && !self.depuracion && lv.t == vt.t)) && lv.es_var() != Some(t) {
                let usa_sig = sig.is_some_and(|s| s.usa(t));
                if usa_sig && misma_repr(self.m, &vt.t, &lv.t) && !matches!(orig.k, K::Var(_)) && !orig.es_const() {
                    let tl = lv.t.clone();
                    let mut nuevo = Expr { k: K::Asig(Box::new(lv.tomar()), Box::new(orig.tomar())), t: tl.clone() };
                    if compuesta(self.m, &mut nuevo) {
                        self.recontar_compuesta(&nuevo);
                    }
                    self.cuentas[t as usize].usos = 1;
                    f.vars[t as usize].clase = ClaseVar::Pila;
                    f.vars[t as usize].t = tl.clone();
                    lt.t = tl.clone();
                    a.t = tl;
                    let K::Asig(_, orig) = &mut a.k else { unreachable!() };
                    **orig = nuevo;
                    sal.pop();
                    return true;
                }
            }
        }
        false
    }

    fn recontar_compuesta(&mut self, e: &Expr) {
        // El lugar aparecía dos veces y ahora una: se descuentan sus variables.
        if let K::AsigOp(_, l, ..) | K::IncDec(l, ..) = &e.k
            && l.es_var().is_none()
        {
            restar(&mut self.cuentas, l);
        }
    }

    /// Funde sentencias dentro de un bloque a partir de la posición `desde`.
    fn bloque(&mut self, f: &mut Func, b: N, desde: usize) -> bool {
        let mut sents = std::mem::take(&mut f.bloques[b as usize].sents);
        let mut term = std::mem::replace(&mut f.bloques[b as usize].term, Term::Nada);
        let resto = sents.split_off(desde.min(sents.len()));
        let mut sal = sents;
        let mut cambio = false;
        let total = resto.len();
        let mut it = resto.into_iter().peekable();
        let mut k = 0;
        while let Some(mut s) = it.next() {
            k += 1;
            if let Sent::Ceder(e) = &mut s {
                while self.fundir(f, &mut sal, e, true) {
                    cambio = true;
                }
            }
            if let Sent::Expr(e) = &mut s {
                while self.fundir(f, &mut sal, e, false) {
                    cambio = true;
                }
            }
            // En un filtro la prueba de tipo es la del propio `catch`.
            let en_filtro = matches!(f.regiones[f.bloques[b as usize].region as usize].clase, ClaseRegion::Filtro(..));
            if let (Sent::Expr(e), Some(p), false) = (&mut s, sal.last_mut(), en_filtro) {
                if let Some(v) = crate::patron_tipo::candidata(&f.vars, p) {
                    let c = self.cuentas[v as usize];
                    if c.defs == 1 && c.dirs == 0 && !f.vars[v as usize].ini && crate::patron_tipo::en_expresion(&f.vars, p, e, c.usos as usize) {
                        self.cuentas[v as usize].usos -= 1;
                        sal.pop();
                        cambio = true;
                    }
                }
            }
            // (v = E).X = e  →  v = E; v.X = e
            if let Sent::Expr(Expr { k: K::Asig(l, r), .. }) = &mut s {
                let o = match &mut l.k {
                    K::Prop { m, args, .. } if m.con_this() => args.first_mut(),
                    K::Campo(Some(o), _) => Some(&mut **o),
                    _ => None,
                };
                if let Some(o) = o {
                    if let Some(v) = (if let K::Asig(v, _) = &o.k { v.es_var() } else { None }).filter(|v| !r.usa(*v) && !f.vars[*v as usize].dir) {
                        let t = o.t.clone();
                        let a = std::mem::replace(o, Expr::var(v, t));
                        self.cuentas[v as usize].usos += 1;
                        sal.push(Sent::Expr(a));
                        cambio = true;
                    }
                }
            }
            if let Sent::Expr(e) = &mut s {
                if !matches!(e.k, K::Asig(..)) && efectos(e, &f.vars).puro() {
                    restar(&mut self.cuentas, e);
                    cambio = true;
                    continue;
                }
                // Temporal sin usos: queda solo su efecto.
                if let K::Asig(l, r) = &mut e.k {
                    if let K::Var(v) = l.k {
                        let c = self.cuentas[v as usize];
                        let cl = f.vars[v as usize].clase;
                        let ef = efectos(r, &f.vars);
                        if c.usos == 0 && c.dirs == 0 && !f.vars[v as usize].dir && (cl == ClaseVar::Pila || (cl == ClaseVar::Captada && ef.puro())) {
                            self.cuentas[v as usize].defs -= 1;
                            cambio = true;
                            if ef.puro() {
                                restar(&mut self.cuentas, r);
                                continue;
                            }
                            *e = r.tomar();
                        }
                    }
                }
            }
            sal.push(s);
            loop {
                let sig = match it.peek() {
                    Some(Sent::Expr(e) | Sent::Ceder(e)) => Some(e),
                    None => term.expr(),
                    _ => None,
                };
                if !self.mirilla(f, &mut sal, sig) {
                    break;
                }
                cambio = true;
            }
        }
        let _ = (k, total);
        if let Some(e) = term.expr_mut() {
            while self.fundir(f, &mut sal, e, true) || self.adelantar_copia(f, &mut sal, e) {
                cambio = true;
            }
        }
        match &mut term {
            Term::Si(e, x, y) => {
                if let K::Int(v) = e.k {
                    term = Term::Ir(if v != 0 { *x } else { *y });
                    cambio = true;
                } else if x == y {
                    let e = e.tomar();
                    if !efectos(&e, &f.vars).puro() {
                        sal.push(Sent::Expr(e));
                    } else {
                        restar(&mut self.cuentas, &e);
                    }
                    term = Term::Ir(*x);
                    cambio = true;
                } else if let K::No(_) = e.k {
                    let e = negar(e.tomar());
                    term = Term::Si(e, *y, *x);
                    cambio = true;
                }
            }
            Term::Cambio(e, v, d) => {
                // El desplazamiento `x - k` del switch se absorbe luego; aquí solo el caso constante.
                if let K::Int(n) = e.k {
                    let t = if n >= 0 { v.get(n as usize).copied().unwrap_or(*d) } else { *d };
                    term = Term::Ir(t);
                    cambio = true;
                }
            }
            _ => {}
        }
        let bl = &mut f.bloques[b as usize];
        bl.sents = sal;
        bl.term = term;
        cambio
    }

    /// Reduce el grafo hasta que no quede nada que fundir.
    pub fn reducir(&mut self, f: &mut Func) {
        f.podar();
        let m = self.m;
        f.cada_expr_mut(&mut |e| {
            e.recorrer_mut(&mut |x| {
                if matches!(x.k, K::Cmp(..)) {
                    simplificar_nodo(m, x)
                }
            })
        });
        self.propagar_copias(f);
        self.contar(f);
        self.defectos(f);
        self.contar(f);
        for b in 0..f.bloques.len() as N {
            if f.bloques[b as usize].vivo {
                self.bloque(f, b, 0);
            }
        }
        self.propagar_copias(f);
        for _ in 0..200 {
            for _ in 0..200 {
                self.contar(f);
                f.podar();
                let mut preds = f.preds();
                let mut es_entrada = vec![false; f.bloques.len()];
                f.regiones.iter().for_each(|r| es_entrada[r.entrada as usize] = true);
                let mut cambio = false;
                for b in (0..f.bloques.len() as N).rev() {
                    let mut n = 0;
                    while f.bloques[b as usize].vivo && self.patron(f, b, &mut preds, &es_entrada) {
                        cambio = true;
                        n += 1;
                        if n > 100_000 {
                            break;
                        }
                    }
                }
                if !cambio {
                    break;
                }
            }
            // Las copias que quedan al unir bloques permiten fundir más.
            f.podar();
            if !self.propagar_copias(f) {
                break;
            }
            self.contar(f);
            for b in 0..f.bloques.len() as N {
                if f.bloques[b as usize].vivo {
                    self.bloque(f, b, 0);
                }
            }
        }
        f.podar();
        // Valores que ya nadie lee: temporales y limpieza de campos alzados (`x = null` al acabar su ámbito).
        loop {
            self.contar(f);
            let (c, vars) = (&self.cuentas, &f.vars);
            let mut cambio = false;
            for b in f.bloques.iter_mut().filter(|b| b.vivo) {
                let n = b.sents.len();
                b.sents.retain(|s| {
                    let Sent::Expr(Expr { k: K::Asig(l, r), .. }) = s else { return true };
                    let Some(v) = l.es_var() else { return true };
                    let (x, c) = (&vars[v as usize], c[v as usize]);
                    let muerta = c.usos == 0 && c.dirs == 0 && !x.dir;
                    let quita = match x.clase {
                        ClaseVar::Pila => efectos(r, vars).puro(),
                        ClaseVar::Local(u32::MAX) => c.defs == 1 && matches!(r.k, K::Nulo | K::Defecto),
                        _ => false,
                    };
                    !(muerta && quita)
                });
                cambio |= b.sents.len() != n;
            }
            if !cambio {
                break;
            }
        }
    }

    fn patron(&mut self, f: &mut Func, b: N, preds: &mut [Vec<N>], es_entrada: &[bool]) -> bool {
        let reg = f.bloques[b as usize].region;
        let solo = |f: &Func, preds: &[Vec<N>], x: N| x != b && preds[x as usize].len() == 1 && f.bloques[x as usize].region == reg && !es_entrada[x as usize];
        // Bloques vacíos intermedios.
        let mut term = std::mem::replace(&mut f.bloques[b as usize].term, Term::Nada);
        let mut movido = false;
        term.cada_destino(&mut |d| {
            for _ in 0..100 {
                let x = &f.bloques[*d as usize];
                match x.term {
                    Term::Ir(y) if x.sents.is_empty() && !es_entrada[*d as usize] && y != *d && x.region == reg => {
                        let viejo = *d;
                        *d = y;
                        movido = true;
                        preds[viejo as usize].retain(|p| *p != b);
                        if !preds[y as usize].contains(&b) {
                            preds[y as usize].push(b);
                        }
                    }
                    _ => break,
                }
            }
        });
        f.bloques[b as usize].term = term;
        if movido {
            // Un destino repetido puede haber perdido su arista al redirigir solo una de las ramas.
            for s in f.bloques[b as usize].term.sucesores() {
                if !preds[s as usize].contains(&b) {
                    preds[s as usize].push(b);
                }
            }
            if let Term::Si(_, x, y) = f.bloques[b as usize].term {
                if x == y {
                    let n = f.bloques[b as usize].sents.len();
                    self.bloque(f, b, n);
                }
            }
            return true;
        }
        match f.bloques[b as usize].term {
            Term::Ir(x) if solo(f, preds, x) => {
                let c = &mut f.bloques[x as usize];
                let (s, t) = (std::mem::take(&mut c.sents), std::mem::replace(&mut c.term, Term::Nada));
                c.vivo = false;
                preds[x as usize].clear();
                for z in t.sucesores() {
                    for p in &mut preds[z as usize] {
                        if *p == x {
                            *p = b;
                        }
                    }
                    preds[z as usize].dedup();
                }
                let a = &mut f.bloques[b as usize];
                let n = a.sents.len();
                a.sents.extend(s);
                a.term = t;
                self.bloque(f, b, n);
                true
            }
            Term::Si(_, x, y) => {
                self.izar(f, b, x, y, preds, &solo) || self.corto_circuito(f, b, x, y, preds, &solo) || self.ternario(f, b, x, y, preds, &solo) || self.coalescencia(f, b, x, y, preds, &solo)
            }
            _ => false,
        }
    }

    /// Las ranuras de pila que atraviesan una rama se copian en cada lado: se deja una sola copia antes de bifurcar.
    fn izar(&mut self, f: &mut Func, b: N, x: N, y: N, preds: &[Vec<N>], solo: &dyn Fn(&Func, &[Vec<N>], N) -> bool) -> bool {
        // Copias simples `s = w` que podrían ejecutarse al entrar en el bloque.
        fn copias(f: &Func, c: N) -> Vec<(usize, V, Expr)> {
            let mut r = Vec::new();
            for (i, s) in f.bloques[c as usize].sents.iter().enumerate().take(64) {
                let Sent::Expr(Expr { k: K::Asig(l, e), .. }) = s else { continue };
                let Some(v) = l.es_var() else { continue };
                let pila = |v: V| f.vars[v as usize].clase == ClaseVar::Pila && !f.vars[v as usize].dir;
                let fija = |v: V| !f.vars[v as usize].dir;
                if !pila(v) || !(e.es_const() || e.es_var().is_some_and(fija)) {
                    continue;
                }
                let w = e.es_var();
                let previas = &f.bloques[c as usize].sents[..i];
                let toca = previas.iter().any(|s| {
                    let mut t = false;
                    cada_expr(s, &mut |e| {
                        t |= e.usa(v) || w.is_some_and(|w| e.alguna(&mut |z| matches!(&z.k, K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) if l.es_var() == Some(w)) || matches!(z.k, K::DirVar(q) if q == w)))
                    });
                    t
                });
                if !toca {
                    r.push((i, v, (**e).clone()));
                }
            }
            r
        }
        let (sx, sy) = (solo(f, preds, x), solo(f, preds, y));
        if sx && sy && x != y {
            let cy = copias(f, y);
            for (i, v, e) in copias(f, x) {
                let Some((j, ..)) = cy.iter().find(|c| c.1 == v && c.2.k == e.k) else { continue };
                if f.bloques[b as usize].term.expr().is_some_and(|t| t.usa(v)) {
                    continue;
                }
                let s = f.bloques[x as usize].sents.remove(i);
                f.bloques[y as usize].sents.remove(*j);
                self.cuentas[v as usize].defs -= 1;
                if let Some(w) = e.es_var() {
                    self.cuentas[w as usize].usos -= 1;
                }
                f.bloques[b as usize].sents.push(s);
                self.bloque(f, x, 0);
                self.bloque(f, y, 0);
                return true;
            }
        }
        for (q, s) in [(x, sx), (y, sy)] {
            if !s {
                continue;
            }
            for (i, v, e) in copias(f, q) {
                // ¿La hizo ya el bloque de arriba, sin cambios desde entonces?
                let sb = &f.bloques[b as usize].sents;
                let Some(k) = sb.iter().rposition(|s| matches!(s, Sent::Expr(Expr { k: K::Asig(l, r), .. }) if l.es_var() == Some(v) && r.k == e.k)) else { continue };
                let cambia = sb[k + 1..].iter().any(|s| {
                    let mut t = false;
                    cada_expr(s, &mut |z| {
                        t |= z.alguna(&mut |z| matches!(&z.k, K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) if l.es_var().is_some_and(|o| o == v || Some(o) == e.es_var())) || matches!(z.k, K::DirVar(q) if q == v || Some(q) == e.es_var()))
                    });
                    t
                });
                if cambia {
                    continue;
                }
                f.bloques[q as usize].sents.remove(i);
                self.cuentas[v as usize].defs -= 1;
                if let Some(w) = e.es_var() {
                    self.cuentas[w as usize].usos -= 1;
                }
                self.bloque(f, q, 0);
                return true;
            }
        }
        false
    }

    fn corto_circuito(&mut self, f: &mut Func, b: N, x: N, y: N, preds: &mut [Vec<N>], solo: &dyn Fn(&Func, &[Vec<N>], N) -> bool) -> bool {
        for (c, otro, c_es_si) in [(x, y, true), (y, x, false)] {
            if !solo(f, preds, c) || !f.bloques[c as usize].sents.is_empty() {
                continue;
            }
            let Term::Si(ref c2, p, q) = f.bloques[c as usize].term else { continue };
            if p == c || q == c || (p != otro && q != otro) || c2.pasa_de(HONDURA_MAX) || f.bloques[b as usize].term.expr().is_some_and(|e| e.pasa_de(HONDURA_MAX)) {
                continue;
            }
            let Term::Si(c2, ..) = std::mem::replace(&mut f.bloques[c as usize].term, Term::Nada) else { return false };
            f.bloques[c as usize].vivo = false;
            preds[c as usize].clear();
            let Term::Si(c1, ..) = std::mem::replace(&mut f.bloques[b as usize].term, Term::Nada) else { return false };
            let destino = if p == otro { q } else { p };
            // Condición con la que se llega a `destino` desde c.
            let c2 = if p == destino { c2 } else { negar(c2) };
            let c1 = if c_es_si { c1 } else { negar(c1) };
            // Se llega a `destino` si c1 && c2; en otro caso a `otro`. Se escribe con menos negaciones.
            let e = Expr { k: K::YLog(Box::new(c1), Box::new(c2)), t: Tipo::Bool };
            f.bloques[b as usize].term = if negaciones(&e) > 0 { Term::Si(negar(e), otro, destino) } else { Term::Si(e, destino, otro) };
            for z in [p, q] {
                preds[z as usize].retain(|w| *w != c && *w != b);
                preds[z as usize].push(b);
            }
            return true;
        }
        false
    }

    /// Dos ramas que solo dan valor a la misma variable de pila.
    fn ternario(&mut self, f: &mut Func, b: N, x: N, y: N, preds: &mut [Vec<N>], solo: &dyn Fn(&Func, &[Vec<N>], N) -> bool) -> bool {
        if !solo(f, preds, x) || !solo(f, preds, y) {
            return false;
        }
        let valor = |f: &Func, c: N| -> Option<(V, N)> {
            let bl = &f.bloques[c as usize];
            let Term::Ir(d) = bl.term else { return None };
            match bl.sents.as_slice() {
                [Sent::Expr(Expr { k: K::Asig(l, _), .. })] => match l.k {
                    K::Var(v) if f.vars[v as usize].clase == ClaseVar::Pila && !f.vars[v as usize].dir => Some((v, d)),
                    _ => None,
                },
                _ => None,
            }
        };
        // Una rama puede terminar en `throw`: `c ? a : throw e`.
        let (Some((v, d)), Some((w, d2))) = (valor(f, x), valor(f, y)) else { return false };
        if v != w || d != d2 || d == b {
            return false;
        }
        let mut sacar = |c: N| {
            let bl = &mut f.bloques[c as usize];
            bl.vivo = false;
            bl.term = Term::Nada;
            preds[c as usize].clear();
            match bl.sents.pop() {
                Some(Sent::Expr(Expr { k: K::Asig(_, r), .. })) => *r,
                _ => unreachable!(),
            }
        };
        let (e1, e2) = (sacar(x), sacar(y));
        preds[d as usize].retain(|p| *p != x && *p != y);
        preds[d as usize].push(b);
        let Term::Si(c, ..) = std::mem::replace(&mut f.bloques[b as usize].term, Term::Ir(d)) else { return false };
        self.cuentas[v as usize].defs -= 1;
        let tv = f.vars[v as usize].t.clone();
        let e = condicional(self.m, c, e1, e2, tv);
        let lv = f.e(v);
        let e = self.nulos(f, b, e);
        let bl = &mut f.bloques[b as usize];
        let n = bl.sents.len();
        bl.sents.push(Sent::Expr(Expr::asig(lv, e)));
        self.bloque(f, b, n.saturating_sub(0));
        true
    }

    /// `t = a; v = (t != null) ? t.M() : null`  →  `v = a?.M()`; y `t ?? b` cuando se repite el propio valor.
    fn nulos(&mut self, f: &mut Func, b: N, e: Expr) -> Expr {
        let K::Cond(c, x, y) = &e.k else { return e };
        let K::Cmp(op @ (Cmp::Igual | Cmp::Dist), t, z, _) = &c.k else { return e };
        let (K::Var(t), K::Nulo) = (&t.k, &z.k) else { return e };
        let t = *t;
        let (si, no) = if *op == Cmp::Dist { (x, y) } else { (y, x) };
        let cu = self.cuentas[t as usize];
        let kt = f.bloques[b as usize].sents.iter().rposition(|s| matches!(s, Sent::Expr(Expr { k: K::Asig(l, _), .. }) if l.es_var() == Some(t)));
        // Entre medias puede haber copias de otras ranuras de la pila.
        let previo = kt.is_some_and(|k| self.copias_tras(f, b, k, None));
        if !previo || cu.defs != 1 || cu.dirs != 0 || cu.usos != 2 || f.vars[t as usize].dir || f.vars[t as usize].clase != ClaseVar::Pila {
            return e;
        }
        let te = e.t.clone();
        let nuevo = if si.es_var() == Some(t) {
            K::Coalesce(Box::new(Expr::nulo()), no.clone())
        } else if vacio(self.m, no) && self.m.es_valor(&f.vars[t as usize].t) != Some(true) {
            let mut r = (**si).clone();
            // Un resultado por valor llega envuelto en Nullable<T>.
            if let K::Nuevo(m, args) = &mut r.k {
                if m.de("System", "Nullable`1") && args.len() == 1 {
                    r = args[0].tomar();
                }
            } else if self.m.es_valor(&r.t) != Some(false) {
                return e;
            }
            if !receptor_a_hueco(&mut r, t) || r.usa(t) {
                return e;
            }
            K::CondAcc(Box::new(Expr::nulo()), Box::new(r))
        } else {
            return e;
        };
        let Sent::Expr(Expr { k: K::Asig(_, a), .. }) = f.bloques[b as usize].sents.remove(kt.unwrap()) else { return e };
        self.cuentas[t as usize] = Cuenta::default();
        let mut nuevo = nuevo;
        if let K::Coalesce(p, _) | K::CondAcc(p, _) = &mut nuevo {
            *p = a;
        }
        Expr { k: nuevo, t: te }
    }

    /// Tras la sentencia `kt` solo hay copias de la pila que pueden adelantarse a ella (salvo la `salvo`).
    fn copias_tras(&self, f: &Func, b: N, kt: usize, salvo: Option<usize>) -> bool {
        let ss = &f.bloques[b as usize].sents;
        let Sent::Expr(Expr { k: K::Asig(t, ea), .. }) = &ss[kt] else { return false };
        let t = t.es_var();
        let ef = efectos(ea, &f.vars);
        ss.iter().enumerate().skip(kt + 1).all(|(i, s)| {
            if Some(i) == salvo {
                return true;
            }
            let Sent::Expr(Expr { k: K::Asig(l, r), .. }) = s else { return false };
            let pila = |v: V| f.vars[v as usize].clase == ClaseVar::Pila && !f.vars[v as usize].dir;
            let fija = |v: V| !f.vars[v as usize].dir && Some(v) != t;
            let (Some(w), true) = (l.es_var(), r.es_const() || r.es_var().is_some_and(fija)) else { return false };
            pila(w) && !ef.lee_v.contains(&w) && !r.es_var().is_some_and(|x| ef.escribe_v.contains(&x))
        })
    }

    /// `v = t; if (t == null) v = b;`  →  `v = t ?? b`, también con `throw`.
    fn coalescencia(&mut self, f: &mut Func, b: N, x: N, y: N, preds: &mut [Vec<N>], solo: &dyn Fn(&Func, &[Vec<N>], N) -> bool) -> bool {
        let Term::Si(c, ..) = &f.bloques[b as usize].term else { return false };
        let K::Cmp(op @ (Cmp::Igual | Cmp::Dist), t, z, _) = &c.k else { return false };
        // if ((v = p) == null) v = e  →  v = p ?? e
        if let (K::Asig(l, p), K::Nulo) = (&t.k, &z.k) {
            let (d, q) = if *op == Cmp::Dist { (x, y) } else { (y, x) };
            let Some(v) = l.es_var() else { return false };
            let qb = &f.bloques[q as usize];
            if !solo(f, preds, q) || f.vars[v as usize].dir || p.usa(v) || self.m.es_valor(&f.vars[v as usize].t) != Some(false) || !matches!(qb.term, Term::Ir(z) if z == d) {
                return false;
            }
            if !matches!(qb.sents.as_slice(), [Sent::Expr(Expr { k: K::Asig(l, r), .. })] if l.es_var() == Some(v) && !r.usa(v)) {
                return false;
            }
            let Some(Sent::Expr(Expr { k: K::Asig(_, e2), .. })) = f.bloques[q as usize].sents.pop() else { return false };
            f.bloques[q as usize].vivo = false;
            f.bloques[q as usize].term = Term::Nada;
            preds[q as usize].clear();
            preds[d as usize].retain(|p| *p != q);
            let bl = &mut f.bloques[b as usize];
            let Term::Si(Expr { k: K::Cmp(_, mut t, ..), .. }, ..) = std::mem::replace(&mut bl.term, Term::Ir(d)) else { return false };
            let K::Asig(l, p) = &mut t.k else { return false };
            let (l, p) = (l.tomar(), p.tomar());
            self.cuentas[v as usize].defs -= 1;
            let e = Expr { k: K::Coalesce(Box::new(p), e2), t: l.t.clone() };
            let n = bl.sents.len();
            bl.sents.push(Sent::Expr(Expr::asig(l, e)));
            self.bloque(f, b, n);
            return true;
        }
        let (K::Var(t), K::Nulo) = (&t.k, &z.k) else { return false };
        let t = *t;
        let (d, q) = if *op == Cmp::Dist { (x, y) } else { (y, x) };
        if f.vars[t as usize].clase != ClaseVar::Pila && !f.vars[t as usize].dir && solo(f, preds, q) {
            // v = p; if (p == null) v = e  →  v = p ?? e, con `p` una variable del programa.
            let qb = &f.bloques[q as usize];
            let Some(Sent::Expr(Expr { k: K::Asig(l, r), .. })) = f.bloques[b as usize].sents.last() else { return false };
            let (Some(v), true) = (l.es_var(), r.es_var() == Some(t)) else { return false };
            if v == t || f.vars[v as usize].clase != ClaseVar::Pila || f.vars[v as usize].dir || !matches!(qb.term, Term::Ir(z) if z == d) || self.m.es_valor(&f.vars[t as usize].t) != Some(false) {
                return false;
            }
            if !matches!(qb.sents.as_slice(), [Sent::Expr(Expr { k: K::Asig(l, r), .. })] if l.es_var() == Some(v) && !r.usa(v)) {
                return false;
            }
            let Some(Sent::Expr(Expr { k: K::Asig(_, e2), .. })) = f.bloques[q as usize].sents.pop() else { return false };
            f.bloques[q as usize].vivo = false;
            f.bloques[q as usize].term = Term::Nada;
            preds[q as usize].clear();
            preds[d as usize].retain(|p| *p != q);
            let (lv, lt) = (f.e(v), f.e(t));
            let bl = &mut f.bloques[b as usize];
            bl.sents.pop();
            bl.term = Term::Ir(d);
            self.cuentas[t as usize].usos -= 1;
            self.cuentas[v as usize].defs -= 1;
            let e = Expr { k: K::Coalesce(Box::new(lt), e2), t: lv.t.clone() };
            let n = bl.sents.len();
            bl.sents.push(Sent::Expr(Expr::asig(lv, e)));
            self.bloque(f, b, n);
            return true;
        }
        if !solo(f, preds, q) || f.vars[t as usize].dir || self.cuentas[t as usize].defs != 1 || self.cuentas[t as usize].dirs != 0 || f.vars[t as usize].clase != ClaseVar::Pila {
            return false;
        }
        let ns = f.bloques[b as usize].sents.len();
        let def_t = |s: &Sent| matches!(s, Sent::Expr(Expr { k: K::Asig(l, _), .. }) if l.es_var() == Some(t));
        let qb = &f.bloques[q as usize];
        // a ?? throw e
        if let Term::Lanzar(_) = qb.term {
            if qb.sents.is_empty() && ns >= 1 && def_t(&f.bloques[b as usize].sents[ns - 1]) && self.cuentas[t as usize].usos == 2 {
                let Term::Lanzar(e) = std::mem::replace(&mut f.bloques[q as usize].term, Term::Nada) else { return false };
                f.bloques[q as usize].vivo = false;
                preds[q as usize].clear();
                self.cuentas[t as usize].usos = 1;
                let bl = &mut f.bloques[b as usize];
                bl.term = Term::Ir(d);
                if let Some(Sent::Expr(Expr { k: K::Asig(_, a), t: ta })) = bl.sents.last_mut() {
                    let l = Expr { k: K::LanzarE(Box::new(e)), t: ta.clone() };
                    let v = a.tomar();
                    let tv = v.t.clone();
                    **a = Expr { k: K::Coalesce(Box::new(v), Box::new(l)), t: tv };
                }
                return true;
            }
            return false;
        }
        // v = t; if (t == null) v = e2.  Entre medias puede haber copias de otras ranuras.
        if ns < 2 || self.cuentas[t as usize].usos != 2 {
            return false;
        }
        let Some(kt) = f.bloques[b as usize].sents.iter().rposition(def_t) else { return false };
        let Some(kv) = f.bloques[b as usize].sents.iter().rposition(|s| matches!(s, Sent::Expr(Expr { k: K::Asig(_, r), .. }) if r.es_var() == Some(t))) else { return false };
        if kv <= kt {
            return false;
        }
        if !self.copias_tras(f, b, kt, Some(kv)) {
            return false;
        }
        if kv != ns - 1 {
            let s = f.bloques[b as usize].sents.remove(kv);
            f.bloques[b as usize].sents.push(s);
        }
        if kt != ns - 2 {
            let s = f.bloques[b as usize].sents.remove(kt);
            f.bloques[b as usize].sents.insert(ns - 2, s);
        }
        let v = match &f.bloques[b as usize].sents[ns - 1] {
            Sent::Expr(Expr { k: K::Asig(l, r), .. }) if r.es_var() == Some(t) => match l.es_var() {
                Some(v) => v,
                None => return false,
            },
            _ => return false,
        };
        let qb = &f.bloques[q as usize];
        if !matches!(qb.term, Term::Ir(z) if z == d) || f.vars[v as usize].clase != ClaseVar::Pila || f.vars[v as usize].dir {
            return false;
        }
        match qb.sents.as_slice() {
            [Sent::Expr(Expr { k: K::Asig(l, r), .. })] if l.es_var() == Some(v) && !r.usa(v) => {}
            _ => return false,
        }
        let Some(Sent::Expr(Expr { k: K::Asig(_, e2), .. })) = f.bloques[q as usize].sents.pop() else { return false };
        f.bloques[q as usize].vivo = false;
        f.bloques[q as usize].term = Term::Nada;
        preds[q as usize].clear();
        preds[d as usize].retain(|p| *p != q);
        let lv = f.e(v);
        let bl = &mut f.bloques[b as usize];
        bl.sents.pop();
        let Some(Sent::Expr(Expr { k: K::Asig(_, a), .. })) = bl.sents.pop() else { return false };
        bl.term = Term::Ir(d);
        self.cuentas[t as usize] = Cuenta::default();
        self.cuentas[v as usize].defs -= 1;
        let e = Expr { k: K::Coalesce(a, e2), t: lv.t.clone() };
        let n = bl.sents.len();
        bl.sents.push(Sent::Expr(Expr::asig(lv, e)));
        self.bloque(f, b, n);
        true
    }
}

fn fija_en(vars: &[Var], c: &[Cuenta], v: V) -> bool {
    let x = &vars[v as usize];
    !x.dir && !x.fijada && !x.ini && c[v as usize].dirs == 0 && c[v as usize].defs == 1
}

fn restar(c: &mut [Cuenta], e: &Expr) {
    let mut d = vec![];
    e.recorrer(&mut |x| match &x.k {
        K::Var(v) => d.push((*v, 0)),
        K::DirVar(v) => d.push((*v, 1)),
        K::Asig(l, _) => {
            if let K::Var(v) = l.k {
                d.push((v, 2))
            }
        }
        K::AsigOp(_, l, ..) | K::IncDec(l, ..) => {
            if let K::Var(v) = l.k {
                d.push((v, 3))
            }
        }
        _ => {}
    });
    for (v, k) in d {
        let x = &mut c[v as usize];
        match k {
            0 => x.usos = x.usos.wrapping_sub(1),
            1 => x.dirs = x.dirs.wrapping_sub(1),
            3 => x.defs = x.defs.wrapping_sub(1),
            _ => {
                x.defs = x.defs.wrapping_sub(1);
                x.usos = x.usos.wrapping_add(1);
            }
        }
    }
}

fn negaciones(e: &Expr) -> i32 {
    match &e.k {
        K::YLog(a, b) | K::OLog(a, b) => negaciones(a) + negaciones(b),
        K::No(_) => 1,
        K::Cmp(op, a, _, un) => {
            let f = a.t.es_flotante();
            if (f && *un && *op != Cmp::Dist) || (*op == Cmp::Dist && matches!(e.k, K::Cmp(_, _, _, _))) { 1 } else if *op == Cmp::Igual { -1 } else { 0 }
        }
        _ => -1,
    }
}

/// Valor nulo o `default`.
fn vacio(m: &Modulo, e: &Expr) -> bool {
    match e.k {
        K::Nulo => true,
        K::Defecto => e.t.es("System", "Nullable`1") || m.es_valor(&e.t) == Some(false),
        _ => false,
    }
}

/// Cambia el receptor `t` más interno de la cadena por `Hueco`.
pub fn receptor_a_hueco(e: &mut Expr, t: V) -> bool {
    let sig = match &mut e.k {
        K::Llamar { m, args, .. } | K::Prop { m, args, .. } if m.con_this() => args.first_mut(),
        K::Campo(Some(o), _) => Some(&mut **o),
        K::Elem(a, _) | K::Largo(a) | K::CondAcc(a, _) => Some(&mut **a),
        // `a?.B` seguido de conversión no es una cadena.
        _ => None,
    };
    let Some(o) = sig else { return false };
    let o = if let K::DirTemp(x) = &mut o.k { &mut **x } else { o };
    if o.es_var() == Some(t) {
        o.k = K::Hueco;
        return true;
    }
    receptor_a_hueco(o, t)
}

fn sin_conv(e: &Expr) -> &Expr {
    match &e.k {
        K::Conv(x, false, _) => x,
        _ => e,
    }
}

/// `t ± 1` (con la conversión de vuelta al tipo del lugar). Devuelve si incrementa.
fn mas_uno(m: &Modulo, e: &Expr, t: V, tl: &Tipo) -> Option<bool> {
    let s = m.subyacente(tl);
    if !s.es_numero() && !matches!(tl, Tipo::Ptr(_)) {
        return None;
    }
    let x = match &e.k {
        K::Conv(x, _, _) if m.subyacente(&e.t) == s => x,
        _ => e,
    };
    let K::Bin(op @ (Op::Mas | Op::Menos), a, b, _) = &x.k else { return None };
    let paso = match (&b.k, tl) {
        (K::Int(1), Tipo::Ptr(p)) => p.tam() == Some(1),
        (K::R4(v), _) => *v == 1.0,
        (K::R8(v), _) => *v == 1.0,
        (K::Int(1), _) => true,
        (K::Conv(c, ..), _) => matches!(c.k, K::Int(1)) && !matches!(tl, Tipo::Ptr(_)),
        (K::Int(n), Tipo::Ptr(p)) => p.tam() == Some(*n as u32),
        (K::TamDe(q), Tipo::Ptr(p)) => **p == *q,
        _ => false,
    };
    (paso && a.es_var() == Some(t)).then_some(*op == Op::Mas)
}

/// Un lugar que se puede evaluar una vez en vez de dos sin que se note.
fn estable(e: &Expr, vars: &[Var]) -> bool {
    let mut ok = true;
    e.recorrer(&mut |x| match &x.k {
        K::Var(v) => ok &= !vars[*v as usize].dir || std::ptr::eq(x, e),
        K::Campo(..) | K::Elem(..) | K::Deref(_) | K::Prop { .. } => ok &= std::ptr::eq(x, e) || matches!(x.k, K::Campo(..)),
        K::DirVar(_) | K::DirCampo(..) | K::Int(_) | K::Cad(_) | K::Nulo | K::DirElem(..) => {}
        _ => ok = false,
    });
    ok
}

/// Lugar cuya evaluación no tiene efectos ni depende del orden.
fn simple(e: &Expr, vars: &[Var]) -> bool {
    match &e.k {
        K::Var(v) => !vars[*v as usize].dir,
        K::Campo(None, _) => true,
        K::Campo(Some(o), _) => matches!(o.k, K::Var(v) if vars[v as usize].clase == ClaseVar::This || vars[v as usize].clase == ClaseVar::Pila),
        _ => false,
    }
}

/// ¿Se guarda el valor igual en ambos tipos, sin recorte ni conversión?
pub fn misma_repr(m: &Modulo, a: &Tipo, b: &Tipo) -> bool {
    if a == b {
        return true;
    }
    let (x, y) = (m.subyacente(a), m.subyacente(b));
    if x.es_entero() || y.es_entero() {
        return x == y;
    }
    m.es_valor(a) == Some(false) && m.es_valor(b) == Some(false)
}

/// Convierte `lv = lv op v` en asignación compuesta cuando es exactamente equivalente.
fn compuesta(m: &Modulo, e: &mut Expr) -> bool {
    let K::Asig(lv, v) = &mut e.k else { return false };
    if !matches!(lv.k, K::Var(_) | K::Campo(..) | K::Elem(..) | K::Deref(_) | K::Prop { .. }) {
        return false;
    }
    let s = m.subyacente(&lv.t);
    // Concatenación de cadenas.
    if let K::Llamar { m: mm, args, .. } = &mut v.k {
        if lv.t == Tipo::Cadena && mm.es("System", "String", "Concat") && args.len() == 2 && mm.params.iter().all(|p| *p == Tipo::Cadena) && args[0] == **lv && repetible(lv) {
            let x = args[1].tomar();
            let t = lv.t.clone();
            *e = Expr { k: K::AsigOp(Op::Mas, Box::new(lv.tomar()), Box::new(x), false), t };
            return true;
        }
    }
    let conv = matches!(v.k, K::Conv(..)) && m.subyacente(&v.t) == s && s.es_numero();
    let nucleo = match &mut v.k {
        K::Conv(x, _, _) if conv => &mut **x,
        _ => &mut **v,
    };
    let K::Bin(op, a, b, _) = &mut nucleo.k else { return false };
    if **a != **lv || !repetible(lv) {
        return false;
    }
    let ok = match (&s, op) {
        (Tipo::Ptr(_) | Tipo::Ref(_), _) => false,
        (_, Op::Izq | Op::Der) => m.subyacente(&b.t) == Tipo::I4 || b.es_int().is_some(),
        (_, Op::DerU) => false,
        _ => b.t == lv.t || (b.es_int().is_some() && s.es_entero() && crate::ajuste::cabe(b.es_int().unwrap(), &s)),
    } && (nucleo.t == lv.t || conv || m.subyacente(&nucleo.t) == s)
        && (s.es_numero() || s == Tipo::Bool);
    // En `div`/`rem`/`shr` el signo de la operación debe coincidir con el del lugar.
    let K::Bin(op, _, b, chk2) = &mut nucleo.k else { return false };
    let signo_ok = !matches!(op, Op::Div | Op::Resto | Op::Der) || s.es_flotante() || s.tam().is_some_and(|n| n < 4) || s.sin_signo() == nucleo.t.sin_signo();
    if !ok || !signo_ok {
        return false;
    }
    let (op, chk) = (*op, *chk2);
    let b = b.tomar();
    let t = lv.t.clone();
    let l = Box::new(lv.tomar());
    let uno = matches!(b.k, K::Int(1)) && matches!(op, Op::Mas | Op::Menos) && s != Tipo::Bool;
    e.k = if uno { K::IncDec(l, op == Op::Mas, false, chk) } else { K::AsigOp(op, l, Box::new(b), chk) };
    e.t = t;
    true
}

/// Evaluar el lugar una vez en lugar de dos no cambia nada.
fn repetible(e: &Expr) -> bool {
    let mut ok = true;
    let mut primero = true;
    e.recorrer(&mut |x| {
        let raiz = std::mem::replace(&mut primero, false);
        ok &= match &x.k {
            K::Var(_) | K::Int(_) | K::Cad(_) | K::Nulo | K::Campo(..) | K::DirVar(_) | K::DirCampo(..) | K::Largo(_) => true,
            K::Elem(..) | K::Deref(_) | K::Prop { .. } => raiz,
            K::Bin(_, _, _, false) | K::Conv(_, false, _) => true,
            _ => false,
        }
    });
    ok
}
