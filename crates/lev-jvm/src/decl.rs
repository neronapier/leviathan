//! Declaración de variables en el ámbito más pequeño posible, asignación definida y nombres.
use crate::ast::*;
use crate::azucar::*;
use crate::ssa::Var;
use crate::tipos::*;
use std::collections::{HashMap, HashSet};

pub fn declarar(v: &mut Vec<S>, vars: &mut Vec<Var>, reservados: &HashSet<String>) {
    patrones_fuera(v);
    let mut pend = HashSet::new();
    aparecen(v, &mut pend);
    ligadas(v, &mut |x| {
        pend.remove(&x);
    });
    pend.retain(|x| vars[*x as usize].param.is_none());
    excepciones(v, vars, &mut pend);
    colocar(v, &pend);
    // Variables leídas sin asignación definida: se inicializan con su valor por defecto.
    let mut da = Da { sin: HashSet::new(), malas: HashSet::new(), saltos: HashMap::new() };
    let mut st = Some(HashSet::new());
    da.lista(v, &mut st);
    if !da.malas.is_empty() {
        iniciar(v, vars, &da.malas);
    }
    let mut n = Nombres { vars, reservados };
    let mut amb: HashMap<String, u32> = HashMap::new();
    let ps: Vec<u32> = (0..n.vars.len() as u32).filter(|x| n.vars[*x as usize].param.is_some_and(|p| p != u32::MAX)).collect();
    for p in ps {
        n.nombrar(p, &mut amb);
    }
    n.lista(v, &mut amb);
}

/// Variables que ya declara la propia construcción (lambda, for-each, recurso, patrón).
fn ligadas(v: &[S], f: &mut dyn FnMut(u32)) {
    let mut o = vec![];
    v.iter().for_each(|s| {
        s.todo_e(&mut |e| match e {
            E::Lambda(l) => o.extend(&l.params),
            E::Es(_, p) => patron_vars(p, &mut |x| o.push(x)),
            E::Switch(s) => casos_vars(&s.casos, &mut |x| o.push(x)),
            _ => {}
        });
        s.todo_s(&mut |s| match s {
            S::ParaCada(_, x, _, _) => o.push(*x),
            S::Try(r, _, _, _) => o.extend(r.iter().filter(|r| r.valor.is_some()).map(|r| r.var)),
            S::Switch(_, _, c) => casos_vars(c, &mut |x| o.push(x)),
            _ => {}
        });
    });
    o.into_iter().for_each(f);
}

fn casos_vars(c: &[Caso], f: &mut dyn FnMut(u32)) {
    for e in c.iter().flat_map(|c| &c.etiquetas) {
        if let Etiqueta::Patron(p, _) = e {
            patron_vars(p, f);
        }
    }
}

/// La variable de un `catch` se declara en él si no se usa fuera ni se reasigna desde otro sitio;
/// si no, se captura en una nueva y se copia.
fn excepciones(v: &mut [S], vars: &mut Vec<Var>, pend: &mut HashSet<u32>) {
    let mut total = HashMap::new();
    contar(v, &mut total);
    fn rec(v: &mut [S], vars: &mut Vec<Var>, pend: &mut HashSet<u32>, total: &HashMap<u32, u32>) {
        for s in v {
            if let S::Try(_, _, k, _) = s {
                for k in k {
                    let x = match k.var {
                        Some(x) => {
                            let mut m = HashMap::new();
                            contar(&k.cuerpo, &mut m);
                            if m.get(&x).copied().unwrap_or(0) + 1 == total.get(&x).copied().unwrap_or(0) {
                                pend.remove(&x);
                                continue;
                            }
                            Some(x)
                        }
                        None => None,
                    };
                    let t = if k.tipos.len() == 1 { Tipo::clase(&k.tipos[0]) } else { Tipo::clase("java/lang/Throwable") };
                    vars.push(Var { nombre: None, tipo: t, declarado: None, temp: false, param: None, este: false, inferida: false });
                    let n = vars.len() as u32 - 1;
                    if let Some(x) = x {
                        k.cuerpo.insert(0, S::Expr(E::Asig(b(E::Var(x)), b(E::Var(n)))));
                    }
                    k.var = Some(n);
                }
            }
            s.bloques_mut(&mut |b| rec(b, vars, pend, total));
            s.exprs_mut(&mut |e| e.todo_mut(&mut |e| e.cuerpos_mut(&mut |b| rec(b, vars, pend, total))));
        }
    }
    rec(v, vars, pend, &total);
}

/// Bloques y lambdas anidados en una sentencia, y lo que aparece en sus expresiones propias.
fn separar<'a>(s: &'a S, cuerpos: &mut Vec<&'a Vec<S>>, directas: &mut HashSet<u32>) {
    s.bloques(&mut |b| cuerpos.push(b));
    fn exp<'a>(e: &'a E, cuerpos: &mut Vec<&'a Vec<S>>, d: &mut HashSet<u32>) {
        match e {
            E::Var(x) => {
                d.insert(*x);
            }
            E::Es(_, p) => patron_vars(p, &mut |x| {
                d.insert(x);
            }),
            _ => {}
        }
        e.hijos(&mut |h| exp(h, cuerpos, d));
        e.cuerpos(&mut |b| cuerpos.push(b));
    }
    s.exprs(&mut |e| exp(e, cuerpos, directas));
    match s {
        S::Decl(x, _) | S::ParaCada(_, x, _, _) => {
            directas.insert(*x);
        }
        S::Try(r, _, k, _) => {
            directas.extend(r.iter().map(|r| r.var));
            directas.extend(k.iter().filter_map(|k| k.var));
        }
        S::Para(_, i, _, _, _) => i.iter().for_each(|s| s.exprs(&mut |e| exp(e, &mut vec![], directas))),
        _ => {}
    }
}

fn colocar(v: &mut Vec<S>, pend: &HashSet<u32>) {
    if pend.is_empty() {
        return;
    }
    // Para cada variable: sentencia donde aparece por primera vez y si basta con un bloque interior.
    let mut aqui: Vec<(usize, u32)> = vec![];
    let mut dentro: Vec<HashMap<usize, HashSet<u32>>> = vec![];
    let mut visto: HashMap<u32, (usize, Option<usize>)> = HashMap::new();
    let mut varias: HashSet<u32> = HashSet::new();
    for (i, s) in v.iter().enumerate() {
        let (mut cuerpos, mut directas) = (vec![], HashSet::new());
        separar(s, &mut cuerpos, &mut directas);
        for x in directas.intersection(pend) {
            if visto.insert(*x, (visto.get(x).map(|p| p.0).unwrap_or(i), None)).is_some() {
                varias.insert(*x);
            }
        }
        for (j, c) in cuerpos.iter().enumerate() {
            let mut o = HashSet::new();
            aparecen(c, &mut o);
            for x in o.intersection(pend) {
                match visto.get(x) {
                    Some(_) => {
                        varias.insert(*x);
                    }
                    None => {
                        visto.insert(*x, (i, Some(j)));
                    }
                }
            }
        }
        dentro.push(HashMap::new());
    }
    for (x, (i, j)) in &visto {
        match j {
            Some(j) if !varias.contains(x) => {
                dentro[*i].entry(*j).or_default().insert(*x);
            }
            _ => aqui.push((*i, *x)),
        }
    }
    // Baja a los bloques interiores.
    for (i, s) in v.iter_mut().enumerate() {
        if dentro[i].is_empty() {
            continue;
        }
        let mut j = 0;
        s.bloques_mut(&mut |b| {
            if let Some(p) = dentro[i].get(&j) {
                colocar(b, p);
            }
            j += 1;
        });
        fn exp(e: &mut E, j: &mut usize, d: &HashMap<usize, HashSet<u32>>) {
            e.hijos_mut(&mut |h| exp(h, j, d));
            e.cuerpos_mut(&mut |b| {
                if let Some(p) = d.get(j) {
                    colocar(b, p);
                }
                *j += 1;
            });
        }
        s.exprs_mut(&mut |e| exp(e, &mut j, &dentro[i]));
    }
    // Declara aquí, de atrás adelante para no mover índices.
    aqui.sort_unstable();
    for (i, x) in aqui.into_iter().rev() {
        let directa = |s: &S| matches!(s, S::Expr(E::Asig(l, r)) if **l == E::Var(x) && r.cuenta(x) == 0);
        if directa(&v[i]) {
            if let S::Expr(E::Asig(_, r)) = std::mem::replace(&mut v[i], S::Ret(None)) {
                v[i] = S::Decl(x, Some(*r));
            }
            continue;
        }
        if let S::Para(_, ini, _, _, _) = &mut v[i] {
            if let Some(k) = ini.iter().position(&directa) {
                // Todas las variables de la cabecera deben declararse ahí.
                let otras = usa(&v[i + 1..], x);
                let S::Para(_, ini, _, _, _) = &mut v[i] else { continue };
                if !otras && (0..k).all(|j| matches!(ini[j], S::Decl(..))) && ini[k + 1..].iter().all(|s| matches!(s, S::Decl(..))) || !otras && ini.len() == 1 {
                    if let S::Expr(E::Asig(_, r)) = std::mem::replace(&mut ini[k], S::Ret(None)) {
                        ini[k] = S::Decl(x, Some(*r));
                    }
                    continue;
                }
            }
        }
        v.insert(i, S::Decl(x, None));
    }
    // Una cabecera de for no puede mezclar declaraciones y asignaciones.
    let mut i = 0;
    while i < v.len() {
        if let S::Para(_, ini, _, _, _) = &mut v[i] {
            let decls = ini.iter().filter(|s| matches!(s, S::Decl(..))).count();
            if decls > 0 && decls < ini.len() {
                let f = std::mem::take(ini);
                let n = f.len();
                v.splice(i..i, f);
                i += n;
            }
        }
        i += 1;
    }
}

fn usa(v: &[S], x: u32) -> bool {
    let mut o = HashSet::new();
    aparecen(v, &mut o);
    o.contains(&x)
}

/// Variables de patrón y, de ellas, las usadas fuera de su alcance.
#[derive(Default)]
struct Malas {
    pats: HashSet<u32>,
    v: HashSet<u32>,
}

/// Una variable de patrón usada fuera de su alcance se declara aparte.
fn patrones_fuera(v: &mut Vec<S>) {
    let mut m = Malas::default();
    v.iter().for_each(|s| {
        s.todo_e(&mut |e| {
            if let E::Es(_, p) = e {
                patron_vars(p, &mut |x| {
                    m.pats.insert(x);
                })
            }
        })
    });
    if m.pats.is_empty() {
        return;
    }
    alcance(v, &mut HashSet::new(), &mut m);
    let malas = m.v;
    if malas.is_empty() {
        return;
    }
    v.iter_mut().for_each(|s| {
        s.todo_e_mut(&mut |e| {
            if let E::Es(x, p) = e {
                if let Patron::Var(t, y) = p {
                    if malas.contains(y) {
                        let (t, y) = (t.clone(), *y);
                        let asig = E::Asig(b(E::Var(y)), b(E::Cast(t.clone(), x.clone())));
                        *p = Patron::Tipo(t);
                        let es = e.clone();
                        *e = E::Y(b(es), b(E::Rel(crate::ir::Rel::No, false, b(asig), b(E::Lit(crate::modelo::Lit::Nulo)))));
                    }
                }
            }
        })
    });
}

/// Variables ligadas cuando la condición es cierta y cuando es falsa.
fn liga(e: &E, si: &mut Vec<u32>, no: &mut Vec<u32>) {
    match e {
        E::Es(_, p) => patron_vars(p, &mut |x| si.push(x)),
        E::No(x) => liga(x, no, si),
        E::Y(x, y) => {
            liga(x, si, &mut vec![]);
            liga(y, si, &mut vec![]);
        }
        E::O(x, y) => {
            liga(x, &mut vec![], no);
            liga(y, &mut vec![], no);
        }
        _ => {}
    }
}

fn alcance(v: &[S], am: &mut HashSet<u32>, malas: &mut Malas) {
    let mut puestas: Vec<u32> = vec![];
    fn con(am: &mut HashSet<u32>, v: &[u32], f: &mut dyn FnMut(&mut HashSet<u32>)) {
        let n: Vec<u32> = v.iter().copied().filter(|x| am.insert(*x)).collect();
        f(am);
        n.iter().for_each(|x| {
            am.remove(x);
        });
    }
    for s in v {
        s.exprs(&mut |e| alcance_e(e, am, malas));
        match s {
            S::Si(c, x, y) => {
                let (mut si, mut no) = (vec![], vec![]);
                liga(c, &mut si, &mut no);
                con(am, &si, &mut |am| alcance(x, am, malas));
                con(am, &no, &mut |am| alcance(y, am, malas));
                if y.is_empty() && no_sigue(x) {
                    puestas.extend(no.iter().filter(|x| am.insert(**x)));
                }
            }
            S::Mientras(e, c, d) => {
                let (mut si, mut no) = (vec![], vec![]);
                liga(c, &mut si, &mut no);
                con(am, &si, &mut |am| alcance(d, am, malas));
                if !usa_break(d, *e) {
                    puestas.extend(no.iter().filter(|x| am.insert(**x)));
                }
            }
            S::Para(_, i, c, a, d) => {
                alcance(i, am, malas);
                let mut si = vec![];
                if let Some(c) = c {
                    liga(c, &mut si, &mut vec![]);
                }
                con(am, &si, &mut |am| {
                    alcance(d, am, malas);
                    a.iter().for_each(|e| alcance_e(e, am, malas));
                });
            }
            S::Switch(_, _, cs) => {
                for c in cs {
                    let mut l = vec![];
                    casos_vars(std::slice::from_ref(c), &mut |x| l.push(x));
                    con(am, &l, &mut |am| alcance(&c.cuerpo, am, malas));
                }
            }
            s => s.bloques(&mut |b| alcance(b, am, malas)),
        }
    }
    // Un uso posterior a la lista, o en otra rama, queda fuera.
    puestas.iter().for_each(|x| {
        am.remove(x);
    });
}

fn alcance_e(e: &E, am: &mut HashSet<u32>, malas: &mut Malas) {
    match e {
        E::Var(x) => {
            if malas.pats.contains(x) && !am.contains(x) {
                malas.v.insert(*x);
            }
        }
        E::Y(x, y) | E::O(x, y) => {
            alcance_e(x, am, malas);
            let (mut si, mut no) = (vec![], vec![]);
            liga(x, &mut si, &mut no);
            let l = if matches!(e, E::Y(..)) { si } else { no };
            let n: Vec<u32> = l.into_iter().filter(|x| am.insert(*x)).collect();
            alcance_e(y, am, malas);
            n.iter().for_each(|x| {
                am.remove(x);
            });
        }
        E::Cond(c, x, y) => {
            alcance_e(c, am, malas);
            let (mut si, mut no) = (vec![], vec![]);
            liga(c, &mut si, &mut no);
            for (l, z) in [(si, x), (no, y)] {
                let n: Vec<u32> = l.into_iter().filter(|x| am.insert(*x)).collect();
                alcance_e(z, am, malas);
                n.iter().for_each(|x| {
                    am.remove(x);
                });
            }
        }
        e => {
            e.hijos(&mut |h| alcance_e(h, am, malas));
            e.cuerpos(&mut |c| alcance(c, am, malas));
        }
    }
}

// ------------------------------------------------------------------ asignación definida

type Asg = Option<HashSet<u32>>; // None: código inalcanzable (todo asignado)

fn cruce(a: Asg, b: Asg) -> Asg {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(a), Some(b)) => Some(a.intersection(&b).copied().collect()),
    }
}

struct Da {
    /// Variables declaradas sin valor.
    sin: HashSet<u32>,
    malas: HashSet<u32>,
    saltos: HashMap<Et, Asg>,
}

impl Da {
    fn lee(&mut self, x: u32, st: &Asg) {
        if self.sin.contains(&x) && st.as_ref().is_some_and(|s| !s.contains(&x)) {
            self.malas.insert(x);
        }
    }
    fn expr(&mut self, e: &E, st: &mut Asg) {
        match e {
            E::Var(x) => self.lee(*x, st),
            E::Asig(l, r) => {
                if let E::Var(x) = **l {
                    self.expr(r, st);
                    if let Some(s) = st {
                        s.insert(x);
                    }
                } else {
                    l.hijos(&mut |h| self.expr(h, st));
                    self.expr(r, st);
                }
            }
            E::Y(..) | E::O(..) | E::No(_) => {
                let (a, b) = self.cond(e, st.clone());
                *st = cruce(a, b);
            }
            E::Cond(c, x, y) => {
                let (mut a, mut b) = self.cond(c, st.clone());
                self.expr(x, &mut a);
                self.expr(y, &mut b);
                *st = cruce(a, b);
            }
            E::Lambda(l) => {
                if let Some(c) = &l.cuerpo {
                    let mut s = st.clone();
                    self.lista(c, &mut s);
                }
            }
            E::Switch(s) => {
                self.expr(&s.sel, st);
                let ini = st.clone();
                let mut fin: Asg = None;
                for c in &s.casos {
                    let mut x = ini.clone();
                    self.lista(&c.cuerpo, &mut x);
                    fin = cruce(fin, x);
                }
                // Los valores salen por yield: conservador.
                *st = cruce(ini, fin);
            }
            _ => e.hijos(&mut |h| self.expr(h, st)),
        }
    }
    fn cond(&mut self, e: &E, st: Asg) -> (Asg, Asg) {
        match e {
            E::Y(x, y) => {
                let (a, f1) = self.cond(x, st);
                let (a, f2) = self.cond(y, a);
                (a, cruce(f1, f2))
            }
            E::O(x, y) => {
                let (t1, a) = self.cond(x, st);
                let (t2, a) = self.cond(y, a);
                (cruce(t1, t2), a)
            }
            E::No(x) => {
                let (a, b) = self.cond(x, st);
                (b, a)
            }
            E::Lit(crate::modelo::Lit::Bool(true)) => (st, None),
            E::Lit(crate::modelo::Lit::Bool(false)) => (None, st),
            e => {
                let mut s = st;
                self.expr(e, &mut s);
                (s.clone(), s)
            }
        }
    }
    fn salto(&mut self, e: Et, st: &mut Asg) {
        let v = st.take();
        let a = self.saltos.remove(&e);
        self.saltos.insert(e, match a {
            Some(a) => cruce(a, v),
            None => v,
        });
    }
    fn sale(&mut self, e: Et, st: Asg) -> Asg {
        match self.saltos.remove(&e) {
            Some(a) => cruce(a, st),
            None => st,
        }
    }
    fn lista(&mut self, v: &[S], st: &mut Asg) {
        for s in v {
            self.sent(s, st);
        }
    }
    fn sent(&mut self, s: &S, st: &mut Asg) {
        match s {
            S::Decl(x, None) => {
                self.sin.insert(*x);
                if let Some(s) = st {
                    s.remove(x);
                }
            }
            S::Si(c, x, y) => {
                let (mut a, mut b) = self.cond(c, st.clone());
                self.lista(x, &mut a);
                self.lista(y, &mut b);
                *st = cruce(a, b);
            }
            S::Bucle(e, d) => {
                self.lista(d, st);
                *st = self.sale(*e, None);
            }
            S::Mientras(e, c, d) => {
                let (mut a, b) = self.cond(c, st.clone());
                self.lista(d, &mut a);
                *st = self.sale(*e, b);
            }
            S::Hacer(e, d, c) => {
                // `continue` entra con lo asignado al principio: conservador.
                let ini = st.clone();
                self.lista(d, st);
                if usa_continue(d, *e) {
                    *st = cruce(st.clone(), ini);
                }
                let (_, f) = self.cond(c, st.clone());
                *st = self.sale(*e, f);
            }
            S::Para(e, i, c, a, d) => {
                self.lista(i, st);
                let (mut x, f) = match c {
                    Some(c) => self.cond(c, st.clone()),
                    None => (st.clone(), None),
                };
                let ini = x.clone();
                self.lista(d, &mut x);
                if usa_continue(d, *e) {
                    x = cruce(x, ini);
                }
                a.iter().for_each(|e| self.expr(e, &mut x));
                *st = self.sale(*e, f);
            }
            S::ParaCada(e, _, c, d) => {
                self.expr(c, st);
                let mut x = st.clone();
                self.lista(d, &mut x);
                *st = self.sale(*e, st.clone());
            }
            S::Etiq(e, d) => {
                self.lista(d, st);
                *st = self.sale(*e, st.take());
            }
            S::Break(e) => self.salto(*e, st),
            S::Continue(_) => *st = None,
            S::Switch(e, x, cs) => {
                self.expr(x, st);
                let ini = st.clone();
                let mut cae: Asg = None;
                let mut fin: Asg = None;
                let mut defecto = false;
                for c in cs {
                    defecto |= c.etiquetas.contains(&Etiqueta::Defecto);
                    let mut a = if cae.is_some() { cruce(ini.clone(), cae.take()) } else { ini.clone() };
                    for g in &c.etiquetas {
                        if let Etiqueta::Patron(_, Some(g)) = g {
                            self.expr(g, &mut a);
                        }
                    }
                    self.lista(&c.cuerpo, &mut a);
                    if c.cae {
                        cae = a;
                    } else {
                        fin = cruce(fin, a);
                    }
                }
                if !defecto {
                    fin = cruce(fin, ini);
                }
                *st = self.sale(*e, fin);
            }
            S::Ret(e) => {
                if let Some(e) = e {
                    self.expr(e, st);
                }
                *st = None;
            }
            S::Yield(e) | S::Lanzar(e) => {
                self.expr(e, st);
                *st = None;
            }
            S::Try(r, d, k, f) => {
                r.iter().filter_map(|r| r.valor.as_ref()).for_each(|e| self.expr(e, st));
                let ini = st.clone();
                self.lista(d, st);
                let mut fin = st.clone();
                for k in k {
                    let mut x = ini.clone();
                    self.lista(&k.cuerpo, &mut x);
                    fin = cruce(fin, x);
                }
                if let Some(f) = f {
                    let mut x = ini;
                    self.lista(f, &mut x);
                    fin = match (fin, x) {
                        (_, None) | (None, _) => None,
                        (Some(a), Some(b)) => Some(a.union(&b).copied().collect()),
                    };
                }
                *st = fin;
            }
            S::Assert(e, m) => {
                let mut x = st.clone();
                self.expr(e, &mut x);
                m.iter().for_each(|m| self.expr(m, &mut x));
            }
            s => {
                s.exprs(&mut |e| self.expr(e, st));
                if let S::Decl(x, Some(_)) = s {
                    if let Some(s) = st {
                        s.insert(*x);
                    }
                }
                s.bloques(&mut |b| self.lista(b, st));
            }
        }
    }
}

fn iniciar(v: &mut [S], vars: &[Var], malas: &HashSet<u32>) {
    for s in v {
        if let S::Decl(x, e @ None) = s {
            if malas.contains(x) {
                *e = Some(crate::lineal::defecto(&vars[*x as usize].tipo));
            }
        }
        s.bloques_mut(&mut |b| iniciar(b, vars, malas));
        s.exprs_mut(&mut |e| e.todo_mut(&mut |e| e.cuerpos_mut(&mut |b| iniciar(b, vars, malas))));
    }
}

// ------------------------------------------------------------------ nombres

struct Nombres<'a> {
    vars: &'a mut Vec<Var>,
    reservados: &'a HashSet<String>,
}

pub const PALABRAS: &[&str] = &[
    "abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "do", "double", "else", "enum",
    "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native", "new",
    "package", "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws",
    "transient", "try", "void", "volatile", "while", "true", "false", "null", "_",
];

/// Identificador válido de Java; los que no lo son (código ofuscado, Kotlin) se escapan de forma estable.
pub fn ident(s: &str) -> String {
    let ini = |c: char| c.is_alphabetic() || c == '_' || c == '$';
    let ok = s.chars().enumerate().all(|(i, c)| if i == 0 { ini(c) } else { ini(c) || c.is_numeric() }) && !s.is_empty();
    if ok && !PALABRAS.contains(&s) {
        return s.to_string();
    }
    if ok {
        return format!("{s}_");
    }
    let mut o = String::from("_");
    for c in s.chars() {
        if ini(c) || c.is_numeric() {
            o.push(c);
        } else {
            o.push_str(&format!("u{:x}_", c as u32));
        }
    }
    o
}

fn nombre_de(t: &Tipo) -> String {
    let corto = |s: &str| -> String {
        let s = s.rsplit(['/', '$']).next().unwrap_or(s);
        let s = s.trim_start_matches(|c: char| c.is_ascii_digit());
        let mut cs: Vec<char> = s.chars().collect();
        // `URLParser` → `urlParser`
        for i in 0..cs.len() {
            if !cs[i].is_uppercase() || i > 0 && cs.get(i + 1).is_some_and(|c| c.is_lowercase()) {
                break;
            }
            cs[i] = cs[i].to_ascii_lowercase();
        }
        let r: String = cs.into_iter().collect();
        if r.is_empty() { "objeto".into() } else { r }
    };
    match t {
        Tipo::Bool => "flag".into(),
        Tipo::Byte => "b".into(),
        Tipo::Char => "c".into(),
        Tipo::Short => "s".into(),
        Tipo::Int => "i".into(),
        Tipo::Long => "l".into(),
        Tipo::Float => "f".into(),
        Tipo::Double => "d".into(),
        Tipo::Clase(c) => match &*c.nombre {
            "java/lang/String" => "str".into(),
            "java/lang/Object" => "obj".into(),
            "java/lang/Class" => "cls".into(),
            "java/lang/Throwable" => "t".into(),
            n if n.ends_with("Exception") => "ex".into(),
            n if n.ends_with("Error") => "err".into(),
            n => corto(n),
        },
        Tipo::Arreglo(e) => match &**e {
            e if e.es_prim() => format!("{}s", nombre_de(e)),
            e => format!("{}Arr", nombre_de(e)),
        },
        Tipo::Var(v) => v.to_lowercase(),
        _ => "v".into(),
    }
}

impl Nombres<'_> {
    fn nombrar(&mut self, x: u32, amb: &mut HashMap<String, u32>) {
        let v = &self.vars[x as usize];
        let base = ident(&match &v.nombre {
            // Kotlin añade `$iv` a las variables de las funciones integradas.
            Some(n) => n.trim_end_matches("$iv").to_string(),
            None => nombre_de(&v.tipo),
        });
        let numerable = v.nombre.is_none();
        let mut n = base.clone();
        let mut k = 1;
        while amb.contains_key(&n) || self.reservados.contains(&n) {
            k += 1;
            n = if numerable && base.len() == 1 && k <= 3 && base == "i" { ["j", "k"][k - 2].into() } else { format!("{base}{k}") };
        }
        amb.insert(n.clone(), x);
        self.vars[x as usize].nombre = Some(n.into());
    }
    fn lista(&mut self, v: &[S], amb: &mut HashMap<String, u32>) {
        let mut a = amb.clone();
        for s in v {
            self.sent(s, &mut a);
        }
    }
    fn expr(&mut self, e: &E, amb: &mut HashMap<String, u32>) {
        match e {
            E::Lambda(l) => {
                l.capturas.iter().for_each(|e| self.expr(e, amb));
                let mut a = amb.clone();
                l.params.iter().for_each(|p| self.nombrar(*p, &mut a));
                if let Some(c) = &l.cuerpo {
                    self.lista(c, &mut a);
                }
            }
            E::Es(x, p) => {
                self.expr(x, amb);
                patron_vars(p, &mut |x| self.nombrar(x, amb));
            }
            E::Switch(s) => {
                self.expr(&s.sel, amb);
                self.casos(&s.casos, amb);
            }
            e => {
                e.hijos(&mut |h| self.expr(h, amb));
            }
        }
    }
    fn casos(&mut self, cs: &[Caso], amb: &mut HashMap<String, u32>) {
        for c in cs {
            let mut a = amb.clone();
            for e in &c.etiquetas {
                if let Etiqueta::Patron(p, g) = e {
                    patron_vars(p, &mut |x| self.nombrar(x, &mut a));
                    if let Some(g) = g {
                        self.expr(g, &mut a);
                    }
                }
            }
            self.lista(&c.cuerpo, &mut a);
        }
    }
    fn sent(&mut self, s: &S, amb: &mut HashMap<String, u32>) {
        match s {
            S::Decl(x, e) => {
                // El nombre ya está en ámbito dentro del inicializador.
                self.nombrar(*x, amb);
                if let Some(e) = e {
                    self.expr(e, amb);
                }
            }
            S::Para(_, i, c, a, d) => {
                let mut m = amb.clone();
                i.iter().for_each(|s| self.sent(s, &mut m));
                c.iter().chain(a).for_each(|e| self.expr(e, &mut m));
                self.lista(d, &mut m);
            }
            S::ParaCada(_, x, e, d) => {
                self.expr(e, amb);
                let mut m = amb.clone();
                self.nombrar(*x, &mut m);
                self.lista(d, &mut m);
            }
            S::Try(r, d, k, f) => {
                let mut m = amb.clone();
                for r in r {
                    if let Some(e) = &r.valor {
                        self.nombrar(r.var, &mut m);
                        self.expr(e, &mut m);
                    }
                }
                self.lista(d, &mut m);
                for k in k {
                    let mut m = amb.clone();
                    if let Some(x) = k.var {
                        self.nombrar(x, &mut m);
                    }
                    self.lista(&k.cuerpo, &mut m);
                }
                if let Some(f) = f {
                    self.lista(f, amb);
                }
            }
            S::Switch(_, e, cs) => {
                self.expr(e, amb);
                self.casos(cs, amb);
            }
            s => {
                s.exprs(&mut |e| self.expr(e, amb));
                s.bloques(&mut |b| self.lista(b, amb));
            }
        }
    }
}
