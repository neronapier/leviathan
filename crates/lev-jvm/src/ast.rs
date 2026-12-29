//! Árbol de expresiones y sentencias, con sus efectos.
use crate::ir::{KLl, OpBin, Rel};
use crate::modelo::*;
use crate::tipos::*;
use std::sync::Arc;

pub type Et = u32;

#[derive(Clone, Debug, PartialEq)]
pub enum E {
    Var(u32),
    Este,
    /// `Externa.this`
    EsteDe(Nom),
    Lit(Lit),
    Campo(Option<Box<E>>, Arc<RefC>),
    Llamar(KLl, Option<Box<E>>, Arc<RefM>, Vec<E>),
    Nuevo(Arc<RefM>, Vec<E>),
    /// Creación de una clase interna, local o anónima ya resuelta.
    Crear(Box<Crear>),
    NuevoArr(Tipo, Vec<E>),
    /// Arreglo con elementos: tipo, longitud total y valores en orden.
    ArrLit(Tipo, u32, Vec<E>),
    Ind(Box<E>, Box<E>),
    Longitud(Box<E>),
    Bin(OpBin, Tipo, Box<E>, Box<E>),
    /// El booleano indica comparación en coma flotante (no se puede negar invirtiendo).
    Rel(Rel, bool, Box<E>, Box<E>),
    Cmp(Tipo, i8, Box<E>, Box<E>),
    Y(Box<E>, Box<E>),
    O(Box<E>, Box<E>),
    No(Box<E>),
    Neg(Tipo, Box<E>),
    Conv(Tipo, Tipo, Box<E>),
    Cast(Tipo, Box<E>),
    Es(Box<E>, Patron),
    Cond(Box<E>, Box<E>, Box<E>),
    Asig(Box<E>, Box<E>),
    AsigOp(OpBin, Box<E>, Box<E>),
    /// `++x`, `x--`…: prefijo, suma, lugar.
    Inc(bool, bool, Box<E>),
    Concat(Vec<E>),
    Lambda(Box<Lambda>),
    Din(Arc<Dinamica>, Vec<E>),
    ConstDin(Arc<Dinamica>),
    ConstAsa(Constante),
    Excepcion,
    Switch(Box<SwitchE>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Crear {
    pub externo: Option<E>,
    pub m: Arc<RefM>,
    pub args: Vec<E>,
    /// Tipos de los argumentos que quedan.
    pub tipos: Vec<Tipo>,
    /// Variables capturadas: campo sintético y valor.
    pub capt: Vec<(Nom, E)>,
    /// Tipo de cada captura, en el mismo orden.
    pub tcapt: Vec<Tipo>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Patron {
    Tipo(Tipo),
    Var(Tipo, u32),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Lambda {
    pub interfaz: Tipo,
    pub metodo: Nom,
    pub impl_: Asa,
    /// Tipo instanciado del método funcional.
    pub inst: DescM,
    pub capturas: Vec<E>,
    /// Interfaces marcadoras (`Serializable`…).
    pub extra: Vec<Tipo>,
    pub params: Vec<u32>,
    /// Los parámetros se escriben con su tipo.
    pub explicito: bool,
    pub cuerpo: Option<Vec<S>>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Etiqueta {
    Int(i32),
    Char(u16),
    Cadena(Arc<[u16]>),
    /// Constante de enumeración: clase y nombre.
    Enum(Nom, Nom),
    Nulo,
    Defecto,
    Patron(Patron, Option<E>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Caso {
    pub etiquetas: Vec<Etiqueta>,
    pub cuerpo: Vec<S>,
    /// Continúa en el caso siguiente; si no, sale del `switch`.
    pub cae: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SwitchE {
    pub sel: E,
    pub casos: Vec<Caso>,
    pub tipo: Tipo,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Captura {
    pub tipos: Vec<Nom>,
    pub var: Option<u32>,
    pub cuerpo: Vec<S>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Recurso {
    pub var: u32,
    /// Sin valor: se usa la variable ya declarada.
    pub valor: Option<E>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum S {
    Expr(E),
    Decl(u32, Option<E>),
    Si(E, Vec<S>, Vec<S>),
    Bucle(Et, Vec<S>),
    Mientras(Et, E, Vec<S>),
    Hacer(Et, Vec<S>, E),
    Para(Et, Vec<S>, Option<E>, Vec<E>, Vec<S>),
    ParaCada(Et, u32, E, Vec<S>),
    Etiq(Et, Vec<S>),
    Break(Et),
    Continue(Et),
    Switch(Et, E, Vec<Caso>),
    Ret(Option<E>),
    Yield(E),
    Lanzar(E),
    Try(Vec<Recurso>, Vec<S>, Vec<Captura>, Option<Vec<S>>),
    Sync(E, Vec<S>),
    MonEnt(E),
    MonSal(E),
    Assert(E, Option<E>),
    /// Declaración de clase local.
    Clase(Nom),
    Nota(String),
}

pub fn b(e: E) -> Box<E> {
    Box::new(e)
}

impl E {
    pub fn int(v: i32) -> E {
        E::Lit(Lit::Int(v))
    }
    pub fn bool(v: bool) -> E {
        E::Lit(Lit::Bool(v))
    }
    /// Visita los hijos directos en orden de evaluación.
    pub fn hijos<'a>(&'a self, f: &mut dyn FnMut(&'a E)) {
        match self {
            E::Campo(Some(a), _) | E::Longitud(a) | E::No(a) | E::Neg(_, a) | E::Conv(_, _, a) | E::Cast(_, a) | E::Es(a, _) | E::Inc(_, _, a) => f(a),
            E::Llamar(_, o, _, v) => {
                if let Some(o) = o {
                    f(o);
                }
                v.iter().for_each(f);
            }
            E::Nuevo(_, v) | E::NuevoArr(_, v) | E::ArrLit(_, _, v) | E::Concat(v) | E::Din(_, v) => v.iter().for_each(f),
            E::Ind(x, y) | E::Bin(_, _, x, y) | E::Rel(_, _, x, y) | E::Cmp(_, _, x, y) | E::Y(x, y) | E::O(x, y) | E::Asig(x, y) | E::AsigOp(_, x, y) => {
                f(x);
                f(y);
            }
            E::Cond(x, y, z) => {
                f(x);
                f(y);
                f(z);
            }
            E::Lambda(l) => l.capturas.iter().for_each(f),
            E::Crear(c) => {
                c.externo.iter().for_each(&mut *f);
                c.args.iter().for_each(&mut *f);
                c.capt.iter().for_each(|x| f(&x.1));
            }
            E::Switch(s) => f(&s.sel),
            _ => {}
        }
    }
    pub fn hijos_mut(&mut self, f: &mut dyn FnMut(&mut E)) {
        match self {
            E::Campo(Some(a), _) | E::Longitud(a) | E::No(a) | E::Neg(_, a) | E::Conv(_, _, a) | E::Cast(_, a) | E::Es(a, _) | E::Inc(_, _, a) => f(a),
            E::Llamar(_, o, _, v) => {
                if let Some(o) = o {
                    f(o);
                }
                v.iter_mut().for_each(f);
            }
            E::Nuevo(_, v) | E::NuevoArr(_, v) | E::ArrLit(_, _, v) | E::Concat(v) | E::Din(_, v) => v.iter_mut().for_each(f),
            E::Ind(x, y) | E::Bin(_, _, x, y) | E::Rel(_, _, x, y) | E::Cmp(_, _, x, y) | E::Y(x, y) | E::O(x, y) | E::Asig(x, y) | E::AsigOp(_, x, y) => {
                f(x);
                f(y);
            }
            E::Cond(x, y, z) => {
                f(x);
                f(y);
                f(z);
            }
            E::Lambda(l) => l.capturas.iter_mut().for_each(f),
            E::Crear(c) => {
                c.externo.iter_mut().for_each(&mut *f);
                c.args.iter_mut().for_each(&mut *f);
                c.capt.iter_mut().for_each(|x| f(&mut x.1));
            }
            E::Switch(s) => f(&mut s.sel),
            _ => {}
        }
    }
    /// Cuerpos de sentencias contenidos en la propia expresión.
    pub fn cuerpos<'a>(&'a self, f: &mut dyn FnMut(&'a Vec<S>)) {
        match self {
            E::Lambda(l) => l.cuerpo.iter().for_each(f),
            E::Switch(s) => s.casos.iter().for_each(|c| f(&c.cuerpo)),
            _ => {}
        }
    }
    pub fn cuerpos_mut(&mut self, f: &mut dyn FnMut(&mut Vec<S>)) {
        match self {
            E::Lambda(l) => l.cuerpo.iter_mut().for_each(f),
            E::Switch(s) => s.casos.iter_mut().for_each(|c| f(&mut c.cuerpo)),
            _ => {}
        }
    }
    /// Recorre toda la expresión (también cuerpos de lambda y `switch`).
    pub fn todo<'a>(&'a self, f: &mut dyn FnMut(&'a E)) {
        crate::pasos::sumar(1);
        f(self);
        self.hijos(&mut |h| h.todo(f));
        self.cuerpos(&mut |c| c.iter().for_each(|s| s.todo_e(f)));
        if let E::Switch(s) = self {
            for c in &s.casos {
                guardas(c, &mut |e| e.todo(f));
            }
        }
    }
    pub fn todo_mut(&mut self, f: &mut dyn FnMut(&mut E)) {
        crate::pasos::sumar(1);
        self.hijos_mut(&mut |h| h.todo_mut(f));
        self.cuerpos_mut(&mut |c| c.iter_mut().for_each(|s| s.todo_e_mut(f)));
        if let E::Switch(s) = self {
            for c in &mut s.casos {
                guardas_mut(c, &mut |e| e.todo_mut(f));
            }
        }
        f(self);
    }
    pub fn cuenta(&self, v: u32) -> u32 {
        let mut n = 0;
        self.todo(&mut |e| n += (*e == E::Var(v)) as u32);
        n
    }
    pub fn profundidad(&self) -> u32 {
        let mut m = 0;
        self.hijos(&mut |h| m = m.max(h.profundidad()));
        m + 1
    }
    pub fn cambiar_var(&mut self, v: u32, por: &E) {
        self.todo_mut(&mut |e| {
            if *e == E::Var(v) {
                *e = por.clone();
            }
        });
    }
}

fn guardas<'a>(c: &'a Caso, f: &mut dyn FnMut(&'a E)) {
    for e in &c.etiquetas {
        if let Etiqueta::Patron(_, Some(g)) = e {
            f(g);
        }
    }
}
fn guardas_mut(c: &mut Caso, f: &mut dyn FnMut(&mut E)) {
    for e in &mut c.etiquetas {
        if let Etiqueta::Patron(_, Some(g)) = e {
            f(g);
        }
    }
}

impl S {
    /// Expresiones directas de la sentencia (no las de sus bloques).
    pub fn exprs<'a>(&'a self, f: &mut dyn FnMut(&'a E)) {
        match self {
            S::Expr(e) | S::Decl(_, Some(e)) | S::Si(e, _, _) | S::Mientras(_, e, _) | S::Hacer(_, _, e) | S::ParaCada(_, _, e, _) => f(e),
            S::Ret(Some(e)) | S::Yield(e) | S::Lanzar(e) | S::Sync(e, _) | S::MonEnt(e) | S::MonSal(e) => f(e),
            S::Para(_, _, c, a, _) => {
                c.iter().for_each(&mut *f);
                a.iter().for_each(f);
            }
            S::Switch(_, e, c) => {
                f(e);
                c.iter().for_each(|c| guardas(c, f));
            }
            S::Try(r, _, _, _) => r.iter().filter_map(|r| r.valor.as_ref()).for_each(f),
            S::Assert(a, m) => {
                f(a);
                m.iter().for_each(f);
            }
            _ => {}
        }
    }
    pub fn exprs_mut(&mut self, f: &mut dyn FnMut(&mut E)) {
        match self {
            S::Expr(e) | S::Decl(_, Some(e)) | S::Si(e, _, _) | S::Mientras(_, e, _) | S::Hacer(_, _, e) | S::ParaCada(_, _, e, _) => f(e),
            S::Ret(Some(e)) | S::Yield(e) | S::Lanzar(e) | S::Sync(e, _) | S::MonEnt(e) | S::MonSal(e) => f(e),
            S::Para(_, _, c, a, _) => {
                c.iter_mut().for_each(&mut *f);
                a.iter_mut().for_each(f);
            }
            S::Switch(_, e, c) => {
                f(e);
                c.iter_mut().for_each(|c| guardas_mut(c, f));
            }
            S::Try(r, _, _, _) => r.iter_mut().filter_map(|r| r.valor.as_mut()).for_each(f),
            S::Assert(a, m) => {
                f(a);
                m.iter_mut().for_each(f);
            }
            _ => {}
        }
    }
    pub fn bloques<'a>(&'a self, f: &mut dyn FnMut(&'a Vec<S>)) {
        match self {
            S::Si(_, a, b) => {
                f(a);
                f(b);
            }
            S::Bucle(_, c) | S::Mientras(_, _, c) | S::Hacer(_, c, _) | S::ParaCada(_, _, _, c) | S::Etiq(_, c) | S::Sync(_, c) => f(c),
            S::Para(_, i, _, _, c) => {
                f(i);
                f(c);
            }
            S::Switch(_, _, c) => c.iter().for_each(|c| f(&c.cuerpo)),
            S::Try(_, c, k, z) => {
                f(c);
                k.iter().for_each(|k| f(&k.cuerpo));
                z.iter().for_each(f);
            }
            _ => {}
        }
    }
    pub fn bloques_mut(&mut self, f: &mut dyn FnMut(&mut Vec<S>)) {
        match self {
            S::Si(_, a, b) => {
                f(a);
                f(b);
            }
            S::Bucle(_, c) | S::Mientras(_, _, c) | S::Hacer(_, c, _) | S::ParaCada(_, _, _, c) | S::Etiq(_, c) | S::Sync(_, c) => f(c),
            S::Para(_, i, _, _, c) => {
                f(i);
                f(c);
            }
            S::Switch(_, _, c) => c.iter_mut().for_each(|c| f(&mut c.cuerpo)),
            S::Try(_, c, k, z) => {
                f(c);
                k.iter_mut().for_each(|k| f(&mut k.cuerpo));
                z.iter_mut().for_each(f);
            }
            _ => {}
        }
    }
    pub fn todo_e<'a>(&'a self, f: &mut dyn FnMut(&'a E)) {
        self.exprs(&mut |e| e.todo(f));
        self.bloques(&mut |b| b.iter().for_each(|s| s.todo_e(f)));
    }
    pub fn todo_e_mut(&mut self, f: &mut dyn FnMut(&mut E)) {
        self.exprs_mut(&mut |e| e.todo_mut(f));
        self.bloques_mut(&mut |b| b.iter_mut().for_each(|s| s.todo_e_mut(f)));
    }
    /// Recorre las sentencias, incluidas las de lambdas y `switch` anidados.
    pub fn todo_s<'a>(&'a self, f: &mut dyn FnMut(&'a S)) {
        f(self);
        self.bloques(&mut |b| b.iter().for_each(|s| s.todo_s(f)));
        let mut c = vec![];
        self.exprs(&mut |e| e.todo_sin_cuerpos(&mut |x| x.cuerpos(&mut |b| c.push(b))));
        c.into_iter().flatten().for_each(|s| s.todo_s(f));
    }
}

impl E {
    fn todo_sin_cuerpos<'a>(&'a self, f: &mut dyn FnMut(&'a E)) {
        f(self);
        self.hijos(&mut |h| h.todo_sin_cuerpos(f));
    }
}

/// Efectos de evaluar una expresión.
#[derive(Clone, Debug, Default)]
pub struct Ef {
    pub lee: Vec<u32>,
    pub esc: Vec<u32>,
    pub mlee: bool,
    pub mesc: bool,
    pub lanza: bool,
}

impl Ef {
    pub fn pura(&self) -> bool {
        self.esc.is_empty() && !self.mesc && !self.lanza
    }
    pub fn sumar(&mut self, o: &Ef) {
        self.lee.extend(&o.lee);
        self.esc.extend(&o.esc);
        self.mlee |= o.mlee;
        self.mesc |= o.mesc;
        self.lanza |= o.lanza;
    }
}

/// ¿Se pueden intercambiar dos evaluaciones sin que se note?
pub fn conmutan(a: &Ef, b: &Ef, temp: &dyn Fn(u32) -> bool) -> bool {
    let choca = |x: &Ef, y: &Ef| {
        x.esc.iter().any(|v| y.lee.contains(v) || y.esc.contains(v))
            || x.mesc && (y.mlee || y.mesc || y.lanza)
            || x.lanza && (y.lanza || y.esc.iter().any(|v| !temp(*v)))
    };
    !choca(a, b) && !choca(b, a)
}

/// Efecto propio del nodo, sin contar sus hijos.
fn propio(e: &E, o: &mut Ef) {
    let mut escribir = |l: &E, lee: bool| match l {
        E::Var(v) => {
            o.esc.push(*v);
            if lee {
                o.lee.push(*v);
            }
        }
        _ => {
            o.mesc = true;
            o.lanza = true;
        }
    };
    match e {
        E::Var(v) => o.lee.push(*v),
        E::Asig(l, _) => escribir(l, false),
        E::AsigOp(_, l, _) => escribir(l, true),
        E::Inc(_, _, l) => escribir(l, true),
        E::Campo(Some(x), _) => {
            o.mlee = true;
            o.lanza |= **x != E::Este;
        }
        E::Campo(None, _) | E::Ind(..) | E::Longitud(_) => {
            o.mlee = true;
            o.lanza = true;
        }
        E::Llamar(..) | E::Nuevo(..) | E::Crear(_) | E::Din(..) | E::ConstDin(_) | E::Concat(_) | E::Switch(_) => {
            o.mesc = true;
            o.lanza = true;
        }
        E::Bin(OpBin::Div | OpBin::Mod, Tipo::Int | Tipo::Long, _, d) => {
            if !matches!(&**d, E::Lit(Lit::Int(x)) if *x != 0) && !matches!(&**d, E::Lit(Lit::Long(x)) if *x != 0) {
                o.lanza = true;
            }
        }
        E::NuevoArr(..) | E::Cast(..) => o.lanza = true,
        E::Lambda(_) => o.lanza = false,
        E::Excepcion => {
            o.mesc = true;
            o.mlee = true;
        }
        _ => {}
    }
}

pub fn efectos(e: &E) -> Ef {
    let mut o = Ef::default();
    fn rec(e: &E, o: &mut Ef) {
        match e {
            // El destino de una asignación no se lee.
            E::Asig(l, r) => {
                l.hijos(&mut |h| rec(h, o));
                rec(r, o);
            }
            E::AsigOp(_, l, r) => {
                l.hijos(&mut |h| rec(h, o));
                rec(r, o);
            }
            E::Inc(_, _, l) => l.hijos(&mut |h| rec(h, o)),
            _ => e.hijos(&mut |h| rec(h, o)),
        }
        propio(e, o);
    }
    rec(e, &mut o);
    o
}

/// Busca `Var(t)` en orden de evaluación y dice si `ef` puede retrasarse hasta ahí.
pub fn puede_llegar(e: &E, t: u32, ef: &Ef, acum: &mut Ef, cond: bool, temp: &dyn Fn(u32) -> bool) -> Option<bool> {
    if *e == E::Var(t) {
        return Some(conmutan(ef, acum, temp) && (!cond || ef.pura() && !ef.mlee));
    }
    match e {
        E::Asig(l, r) | E::AsigOp(_, l, r) => {
            let mut x = None;
            l.hijos(&mut |h| {
                if x.is_none() {
                    x = puede_llegar(h, t, ef, acum, cond, temp);
                }
            });
            if x.is_none() && matches!(e, E::AsigOp(..)) {
                if **l == E::Var(t) {
                    return Some(false);
                }
                propio(l, acum);
            }
            if x.is_none() {
                x = puede_llegar(r, t, ef, acum, cond, temp);
            }
            if x.is_some() {
                return x;
            }
        }
        E::Inc(_, _, l) => {
            if **l == E::Var(t) {
                return Some(false);
            }
            let mut x = None;
            l.hijos(&mut |h| {
                if x.is_none() {
                    x = puede_llegar(h, t, ef, acum, cond, temp);
                }
            });
            if x.is_some() {
                return x;
            }
        }
        E::Cond(..) | E::Y(..) | E::O(..) => {
            let (mut x, mut k) = (None, 0);
            e.hijos(&mut |h| {
                if x.is_none() {
                    x = puede_llegar(h, t, ef, acum, cond || k > 0, temp);
                }
                k += 1;
            });
            if x.is_some() {
                return x;
            }
        }
        _ => {
            let mut x = None;
            e.hijos(&mut |h| {
                if x.is_none() {
                    x = puede_llegar(h, t, ef, acum, cond, temp);
                }
            });
            if x.is_some() {
                return x;
            }
        }
    }
    propio(e, acum);
    None
}

/// `cmp(x, y) rel 0` → `x rel y`, con el tratamiento exacto de NaN.
pub fn normal_rel(e: &mut E) {
    if let E::Rel(r, _, x, y) = e {
        if let (E::Cmp(t, n, _, _), E::Lit(Lit::Int(0))) = (&**x, &**y) {
            let (r, n, fl) = (*r, *n, *t != Tipo::Long);
            let E::Cmp(_, _, p, q) = std::mem::replace(&mut **x, E::Este) else { return };
            // Con NaN la comparación vale n; si la relación se cumple, hay que negar la contraria.
            let con_nan = fl && r != Rel::No && r.vale((n as i32).cmp(&0));
            *e = if con_nan { E::No(b(E::Rel(r.negar(), true, p, q))) } else { E::Rel(r, fl, p, q) };
        } else if let (true, Rel::Ig | Rel::No, E::Lit(Lit::Int(0) | Lit::Bool(false))) = (es_bool(x), &*r, &**y) {
            let v = std::mem::replace(&mut **x, E::Este);
            *e = if *r == Rel::No { v } else { negar(v) };
        }
        return;
    }
    if matches!(e, E::Y(..) | E::O(..) | E::No(_) | E::Cond(..)) {
        e.hijos_mut(&mut normal_rel);
    }
}

/// Expresión booleana por su propia forma.
fn es_bool(e: &E) -> bool {
    match e {
        E::Es(..) | E::Rel(..) | E::Y(..) | E::O(..) | E::No(_) => true,
        E::Llamar(_, _, m, _) => m.tipo.ret == Tipo::Bool,
        E::Campo(_, c) => c.tipo == Tipo::Bool,
        _ => false,
    }
}

pub fn negar(e: E) -> E {
    match e {
        E::No(x) => *x,
        E::Rel(r, fl, x, y) if !fl || matches!(r, Rel::Ig | Rel::No) => E::Rel(r.negar(), fl, x, y),
        E::Y(x, y) => E::O(b(negar(*x)), b(negar(*y))),
        E::O(x, y) => E::Y(b(negar(*x)), b(negar(*y))),
        E::Lit(Lit::Bool(v)) => E::bool(!v),
        E::Cond(c, x, y) => E::Cond(c, b(negar(*x)), b(negar(*y))),
        e => E::No(b(e)),
    }
}

/// ¿Termina la lista sin poder continuar a la sentencia siguiente?
pub fn no_sigue(v: &[S]) -> bool {
    v.last().is_some_and(|s| match s {
        S::Break(_) | S::Continue(_) | S::Ret(_) | S::Lanzar(_) | S::Yield(_) => true,
        S::Si(_, a, b) => !b.is_empty() && no_sigue(a) && no_sigue(b),
        S::Bucle(e, c) => !usa_break(c, *e),
        S::Hacer(e, c, _) => no_sigue(c) && !usa_break(c, *e) && !usa_continue(c, *e),
        S::Etiq(e, c) => no_sigue(c) && !usa_break(c, *e),
        S::Try(_, c, k, f) => f.as_ref().is_some_and(|f| no_sigue(f)) || no_sigue(c) && k.iter().all(|k| no_sigue(&k.cuerpo)),
        S::Sync(_, c) => no_sigue(c),
        S::Switch(e, _, c) => {
            c.iter().any(|c| c.etiquetas.contains(&Etiqueta::Defecto)) && c.iter().all(|c| (c.cae || no_sigue(&c.cuerpo)) && !usa_break(&c.cuerpo, *e)) && c.last().is_some_and(|c| no_sigue(&c.cuerpo))
        }
        _ => false,
    })
}

pub fn busca_s(v: &[S], f: &dyn Fn(&S) -> bool) -> bool {
    v.iter().any(|s| {
        f(s) || {
            let mut r = false;
            s.bloques(&mut |b| r = r || busca_s(b, f));
            r
        }
    })
}
pub fn usa_break(v: &[S], e: Et) -> bool {
    busca_s(v, &|s| *s == S::Break(e))
}
pub fn usa_continue(v: &[S], e: Et) -> bool {
    busca_s(v, &|s| *s == S::Continue(e))
}
