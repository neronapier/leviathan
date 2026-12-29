//! Sentencias de C# reconocidas en el árbol: `foreach`, `using`, `lock` y `try` con esperas en `catch`/`finally`.
//! Cada regla comprueba que las variables auxiliares no se usen fuera del patrón.

use crate::ir::*;
use std::collections::HashSet;
use crate::modulo::{Modulo, RefMetodo};
use crate::tipos::Tipo;

pub struct Patrones<'x, 'm, 'a> {
    pub m: &'m Modulo<'a>,
    pub vars: &'x mut Vec<Var>,
    /// Menciones de cada variable en todo el método.
    pub total: Vec<u32>,
}

pub fn contar_todo(v: &[Sent], n: usize) -> Vec<u32> {
    let mut c = vec![0u32; n];
    recorrer_exprs(v, &mut |e| {
        if let K::Var(x) | K::DirVar(x) | K::Es(_, _, Some(x)) = e.k {
            c[x as usize] += 1;
        }
    });
    recorrer_sents(v, &mut |s| vars_propias(s, &mut |x| c[x as usize] += 1));
    c
}

fn asig(s: &Sent) -> Option<(V, &Expr)> {
    match s {
        Sent::Expr(Expr { k: K::Asig(l, e), .. }) => l.es_var().map(|v| (v, &**e)),
        _ => None,
    }
}
fn toma_asig(s: &mut Sent) -> Option<Expr> {
    match s {
        Sent::Expr(Expr { k: K::Asig(_, e), .. }) => Some(e.tomar()),
        _ => None,
    }
}
fn es_nulo(e: &Expr) -> bool {
    matches!(e.k, K::Nulo | K::Defecto)
}
/// Variable de `v` o `&v`.
fn sola(e: &Expr) -> Option<V> {
    match e.k {
        K::Var(v) | K::DirVar(v) => Some(v),
        _ => None,
    }
}
fn no_nula(e: &Expr) -> Option<V> {
    match &e.k {
        K::Cmp(Cmp::Dist, a, b, _) if es_nulo(b) => a.es_var(),
        _ => None,
    }
}
fn llamada<'e>(e: &'e Expr, n: &str) -> Option<(&'e RefMetodo, &'e [Expr])> {
    match &e.k {
        K::Llamar { m, args, .. } if &*m.nombre == n || m.nombre.strip_suffix(n).is_some_and(|x| x.ends_with('.')) => Some((m, args)),
        _ => None,
    }
}
fn cuenta(v: &[Sent], x: V) -> u32 {
    contar_en(v, x) as u32
}

impl Patrones<'_, '_, '_> {
    fn local(&self, v: V) -> bool {
        matches!(self.vars[v as usize].clase, ClaseVar::Local(_) | ClaseVar::Pila | ClaseVar::Captada)
    }

    /// Aplica `f` a cada lista de sentencias, de dentro afuera, también en lambdas y funciones locales.
    fn en_todos(&mut self, v: &mut Vec<Sent>, f: fn(&mut Self, &mut Vec<Sent>)) {
        for s in v.iter_mut() {
            cada_lista_mut(s, &mut |l| self.en_todos(l, f));
            cada_expr_mut(s, &mut |e| self.en_expr(e, f));
            if let Sent::FuncLocal(l) = s {
                self.en_todos(&mut l.lambda.cuerpo, f);
            }
        }
        f(self, v);
    }
    fn en_expr(&mut self, e: &mut Expr, f: fn(&mut Self, &mut Vec<Sent>)) {
        if let K::Lambda(l) = &mut e.k {
            self.en_todos(&mut l.cuerpo, f);
        }
        e.cada_hijo_mut(&mut |h| self.en_expr(h, f));
    }

    /// `fixed`: la variable fijada pasa a ser el puntero que declara la sentencia.
    pub fn fijaciones(&mut self, v: &mut Vec<Sent>) {
        if !self.vars.iter().any(|x| x.fijada) {
            return;
        }
        let mut saltos: std::collections::HashMap<N, usize> = Default::default();
        recorrer_sents(v, &mut |s| {
            if let Sent::Ir(n) = s {
                *saltos.entry(*n).or_default() += 1;
            }
        });
        self.fijar_en(v, &saltos);
    }
    fn fijar_en(&mut self, l: &mut Vec<Sent>, saltos: &std::collections::HashMap<N, usize>) {
        let mut i = 0;
        while i < l.len() {
            self.fijar(l, i, saltos);
            // Una rama interior puede dar la forma que espera la exterior.
            if matches!(l[i], Sent::Si(..)) {
                cada_lista_mut(&mut l[i], &mut |h| self.fijar_en(h, saltos));
                self.fijar(l, i, saltos);
            }
            cada_lista_mut(&mut l[i], &mut |h| self.fijar_en(h, saltos));
            cada_expr_mut(&mut l[i], &mut |e| self.fijar_lambdas(e, saltos));
            if let Sent::FuncLocal(f) = &mut l[i] {
                self.fijar_en(&mut f.lambda.cuerpo, saltos);
            }
            i += 1;
        }
    }
    fn fijar_lambdas(&mut self, e: &mut Expr, saltos: &std::collections::HashMap<N, usize>) {
        if let K::Lambda(l) = &mut e.k {
            self.fijar_en(&mut l.cuerpo, saltos);
        } else {
            e.cada_hijo_mut(&mut |h| self.fijar_lambdas(h, saltos));
        }
    }
    fn fijar(&mut self, l: &mut Vec<Sent>, i: usize, saltos: &std::collections::HashMap<N, usize>) {
        // if (c) r = a; else r = b;  →  r = c ? a : b;
        if let Sent::Si(c, a, b) = &l[i] {
            if let ([a], [b]) = (a.as_slice(), b.as_slice()) {
                if let (Some((x, p)), Some((y, q))) = (asig(a), asig(b)) {
                    if x == y && self.vars[x as usize].fijada {
                        let t = self.vars[x as usize].t.clone();
                        let e = Expr { k: K::Cond(Box::new(c.clone()), Box::new(p.clone()), Box::new(q.clone())), t: t.clone() };
                        l[i] = Sent::Expr(Expr::asig(Expr::var(x, t), e));
                    }
                }
            }
        }
        let cero = |e: &Expr| {
            let mut e = e;
            while let K::Conv(x, ..) | K::Cast(x) = &e.k {
                e = x;
            }
            matches!(e.k, K::Nulo | K::Int(0) | K::Defecto)
        };
        // if (c) p = null; else { r = &x; p = (T*)r; }  →  r = c ? null : &x; p = (T*)r;
        if let Sent::Si(c, a, b) = &l[i] {
            let nulo = |v: &[Sent], p: V, r: V| {
                let mut n = 0;
                v.iter().all(|s| asig(s).is_some_and(|(x, e)| (x == p || x == r) && cero(e) && { n += (x == p) as usize; true })) && n == 1
            };
            let fija = |v: &[Sent]| -> Option<(V, Expr, V, Expr)> {
                let [s, z] = v else { return None };
                let ((r, e), (p, x)) = (asig(s)?, asig(z)?);
                let mut d = x;
                while let K::Conv(x, ..) | K::Cast(x) = &d.k {
                    d = x;
                }
                (self.vars[r as usize].fijada && self.vars[r as usize].t.es_ref() && d.es_var() == Some(r)).then(|| (r, e.clone(), p, x.clone()))
            };
            let hallado = match (fija(a), fija(b)) {
                (None, Some(f)) if nulo(a, f.2, f.0) => Some((f, true)),
                (Some(f), None) if nulo(b, f.2, f.0) => Some((f, false)),
                _ => None,
            };
            if let Some(((r, e, p, x), nulo_si)) = hallado {
                let (t, tp) = (self.vars[r as usize].t.clone(), self.vars[p as usize].t.clone());
                let n = Expr { k: K::Nulo, t: t.clone() };
                let (y, z) = if nulo_si { (n, e) } else { (e, n) };
                let e = Expr { k: K::Cond(Box::new(c.clone()), Box::new(y), Box::new(z)), t: t.clone() };
                l[i] = Sent::Expr(Expr::asig(Expr::var(r, t), e));
                l.insert(i + 1, Sent::Expr(Expr::asig(Expr::var(p, tp), x)));
                self.total[p as usize] -= 1;
            }
        }
        // if ((a = x) == null || …)  →  a = x; if (a == null || …)
        if let Sent::Si(c, ..) = &mut l[i] {
            fn saca(e: &mut Expr, vars: &[Var]) -> Option<(V, Expr)> {
                if let K::OLog(a, _) | K::YLog(a, _) | K::Cmp(_, a, ..) = &mut e.k {
                    return saca(a, vars);
                }
                let K::Asig(l, _) = &e.k else { return None };
                let v = l.es_var().filter(|v| vars[*v as usize].fijada)?;
                let l = (**l).clone();
                Some((v, std::mem::replace(e, l)))
            }
            if let Some((v, s)) = saca(c, self.vars) {
                self.total[v as usize] += 1;
                l.insert(i, Sent::Expr(s));
            }
        }
        let Some((r, _)) = asig(&l[i]) else { return };
        if !self.vars[r as usize].fijada {
            return;
        }
        if asig(&l[i]).is_some_and(|x| cero(x.1)) {
            l[i] = Sent::Nota(String::new());
            return;
        }
        if matches!(self.vars[r as usize].t, Tipo::Mat(..)) && self.apartar_copias(l, i, r) {
            return;
        }
        let Some((_, e)) = asig(&l[i]) else { return };
        let fin = (i + 1..l.len()).find(|k| asig(&l[*k]).is_some_and(|x| x.0 == r));
        let hasta = fin.unwrap_or(l.len());
        // Nadie salta desde fuera al interior de la zona fijada.
        let mut dentro: std::collections::HashMap<N, usize> = Default::default();
        let mut etiquetas = Vec::new();
        recorrer_sents(&l[i + 1..hasta], &mut |s| match s {
            Sent::Ir(n) => *dentro.entry(*n).or_default() += 1,
            Sent::Etiqueta(n) => etiquetas.push(*n),
            _ => {}
        });
        if etiquetas.iter().any(|n| saltos.get(n) != dentro.get(n)) {
            return;
        }
        let t = self.vars[r as usize].t.clone();
        let (te, mut desde) = match &t {
            Tipo::Ref(x) => ((**x).clone(), i + 1),
            Tipo::Mat(x, _) => ((**x).clone(), i + 2),
            Tipo::Cadena => (Tipo::Char, i + 1),
            _ => return,
        };
        let q = self.vars.len() as V;
        let tq = Tipo::Ptr(std::sync::Arc::new(te));
        let puntero = Expr::var(q, tq.clone());
        let origen = e.clone();
        let mut cabeza = None;
        if let Tipo::Mat(..) = t {
            // p = a == null || a.Length == 0 ? null : &a[0]
            let Some(s) = l.get(i + 1).filter(|_| i + 1 < hasta) else { return };
            let (p, c, x, y) = match s {
                Sent::Si(c, a, b) => match (a.as_slice(), b.as_slice()) {
                    ([a], [b]) => match (asig(a), asig(b)) {
                        // Un puntero que nadie usa puede haberse partido en dos variables.
                        (Some((p, x)), Some((p2, y))) if p == p2 || (self.total[p as usize] == 1 && self.total[p2 as usize] == 1) => (p, c, x, y),
                        _ => return,
                    },
                    _ => return,
                },
                _ => match asig(s) {
                    Some((p, Expr { k: K::Cond(c, x, y), .. })) => (p, &**c, &**x, &**y),
                    _ => return,
                },
            };
            let es_a = |e: &Expr| e.es_var() == Some(r) || (e.es_var().is_some() && e.es_var() == origen.es_var());
            let largo = |e: &Expr| {
                let mut e = e;
                while let K::Conv(x, ..) = &e.k {
                    e = x;
                }
                match &e.k {
                    K::Largo(x) => es_a(x),
                    K::Prop { nombre, args, .. } => &**nombre == "Length" && args.first().is_some_and(es_a),
                    _ => false,
                }
            };
            let vacia = |c: &Expr, op: Cmp| matches!(&c.k, K::Cmp(o, a, b, _) if *o == op && (es_a(a) || largo(a)) && cero(b));
            let (nulo, elem) = match &c.k {
                K::OLog(a, b) if vacia(a, Cmp::Igual) && vacia(b, Cmp::Igual) => (x, y),
                K::YLog(a, b) if vacia(a, Cmp::Dist) && vacia(b, Cmp::Dist) => (y, x),
                _ => return,
            };
            let mut d = elem;
            while let K::Conv(x, ..) | K::Cast(x) = &d.k {
                d = x;
            }
            let primero = match &d.k {
                K::DirElem(a, i) => es_a(a) && i.iter().all(&cero),
                K::Llamar { m, args, .. } => &*m.nombre == "Address" && es_a(&args[0]) && args[1..].iter().all(&cero),
                _ => false,
            };
            if !cero(nulo) || !primero {
                return;
            }
            let tp = self.vars[p as usize].t.clone();
            let x = if tp == tq { puntero.clone() } else { Expr { k: K::Conv(Box::new(puntero.clone()), false, false), t: tp.clone() } };
            cabeza = Some(Sent::Expr(Expr::asig(Expr::var(p, tp), x)));
        } else if t == Tipo::Cadena {
            // p = (char*)s; if (p != null) p += RuntimeHelpers.OffsetToStringData;
            let (Some((p, x)), Some(Sent::Si(c, a, n))) = (l.get(i + 1).and_then(asig), l.get(i + 2)) else { return };
            let mut d = x;
            while let K::Conv(x, ..) | K::Cast(x) = &d.k {
                d = x;
            }
            let suma = matches!(a.as_slice(), [Sent::Expr(e)] if matches!(&e.k, K::AsigOp(Op::Mas, l, v, _) if l.es_var() == Some(p)
                && v.alguna(&mut |x| matches!(&x.k, K::Prop { nombre, .. } if &**nombre == "OffsetToStringData"))));
            if d.es_var() != Some(r) || !c.usa(p) || !n.is_empty() || !suma || i + 2 >= hasta {
                return;
            }
            let tp = self.vars[p as usize].t.clone();
            let x = if tp == tq { puntero.clone() } else { Expr { k: K::Conv(Box::new(puntero.clone()), false, false), t: tp.clone() } };
            cabeza = Some(Sent::Expr(Expr::asig(Expr::var(p, tp), x)));
            desde = i + 3;
        }
        let mut cuerpo: Vec<Sent> = l[desde..hasta].to_vec();
        if !matches!(t, Tipo::Ref(_)) && cuenta(&cuerpo, r) != 0 {
            return;
        }
        // `r = null` en una rama interior solo suelta antes: fijar hasta el final de la zona no cambia nada.
        fn sueltas(v: &mut Vec<Sent>, r: V, cero: &dyn Fn(&Expr) -> bool) {
            v.retain(|s| !asig(s).is_some_and(|(x, e)| x == r && cero(e)));
            v.iter_mut().for_each(|s| cada_lista_mut(s, &mut |l| sueltas(l, r, cero)));
        }
        sueltas(&mut cuerpo, r, &cero);
        // Una variable de `fixed` no se puede reasignar.
        let mut reasigna = false;
        recorrer_exprs(&cuerpo, &mut |e| reasigna |= matches!(&e.k, K::Asig(l, _) | K::AsigOp(_, l, ..) if l.es_var() == Some(r)) || matches!(e.k, K::DirVar(x) if x == r));
        if reasigna {
            return;
        }
        fn cambia(v: &mut [Sent], r: V, p: &Expr) {
            for s in v {
                cada_expr_mut(s, &mut |e| {
                    e.recorrer_mut(&mut |x| {
                        if x.es_var() == Some(r) {
                            *x = p.clone();
                        }
                    })
                });
                cada_lista_mut(s, &mut |l| cambia(l, r, p));
            }
        }
        cambia(&mut cuerpo, r, &puntero);
        if let Some(s) = cabeza {
            cuerpo.insert(0, s);
        }
        // Si la zona acaba solo porque acaba la lista, ningún puntero suyo puede seguir en uso fuera.
        if fin.is_none() {
            fn deriva(e: &Expr, d: &HashSet<V>) -> bool {
                match &e.k {
                    K::Var(v) => d.contains(v),
                    K::Conv(x, ..) | K::Cast(x) => deriva(x, d),
                    K::Bin(_, a, b, _) => deriva(a, d) || deriva(b, d),
                    K::Cond(_, a, b) => deriva(a, d) || deriva(b, d),
                    K::Asig(_, x) | K::AsigOp(_, _, x, _) => deriva(x, d),
                    K::DirElem(a, _) | K::Elem(a, _) => a.es_var().is_some_and(|v| d.contains(&v)),
                    K::DirCampo(Some(a), _) => deriva(a, d),
                    _ => false,
                }
            }
            let mut d: HashSet<V> = HashSet::from([q]);
            loop {
                let n = d.len();
                let mut nuevas = Vec::new();
                recorrer_exprs(&cuerpo, &mut |e| {
                    if let K::Asig(l, x) = &e.k {
                        if let (Some(v), true) = (l.es_var(), deriva(x, &d)) {
                            nuevas.push(v);
                        }
                    }
                });
                d.extend(nuevas);
                if d.len() == n {
                    break;
                }
            }
            let puede = |v: V| matches!(self.vars.get(v as usize).map(|x| &x.t), Some(Tipo::Ptr(_) | Tipo::Ref(_) | Tipo::IntPtr | Tipo::UIntPtr | Tipo::Func(_)));
            let escapa = d.iter().any(|v| *v != q && puede(*v) && self.total[*v as usize] > cuenta(&l[i..hasta], *v));
            if escapa {
                return;
            }
        }
        self.vars.push(Var::temporal(tq));
        self.total.push(0);
        let origen = self.origen_fijado(origen);
        // El `r = null` final solo suelta la fijación; otra asignación abre una zona nueva.
        let suelta = fin.is_some_and(|k| cero(asig(&l[k]).unwrap().1));
        l.drain(i + 1..hasta + suelta as usize);
        l[i] = Sent::Fijar(q, origen, cuerpo);
    }
    /// Valores que cruzan por la pila la fijación `l[i]` de la matriz `r`: su copia pasa delante y deja la forma limpia.
    fn apartar_copias(&mut self, l: &mut Vec<Sent>, i: usize, r: V) -> bool {
        let copia = |s: &Sent| asig(s).and_then(|(x, e)| e.es_var().map(|y| (x, y)));
        let libre = |x: V| x != r && !self.vars[x as usize].fijada && matches!(self.vars[x as usize].clase, ClaseVar::Local(_) | ClaseVar::Pila);
        if let Some((x, y)) = l.get(i + 1).and_then(copia) {
            if libre(x) && y != r && cuenta(&l[i..=i], x) == 0 {
                l.swap(i, i + 1);
                return true;
            }
        }
        let Some(Sent::Si(c, a, b)) = l.get(i + 1) else { return false };
        if a.len() != b.len() || a.len() < 2 || !a.iter().chain(b).all(|s| asig(s).is_some()) {
            return false;
        }
        // Copias seguidas justo antes: `y1 = y2` hace iguales a las dos.
        let raiz = |v: V| {
            let mut v = v;
            for s in l[..i].iter().rev() {
                match copia(s) {
                    Some((x, y)) if x == v => v = y,
                    Some((x, _)) if x != v => {}
                    _ => break,
                }
            }
            v
        };
        for j in 0..a.len() {
            let Some((x, y)) = copia(&a[j]) else { continue };
            let Some(k) = b.iter().position(|s| copia(s).is_some_and(|(z, w)| z == x && (w == y || raiz(w) == raiz(y)))) else { continue };
            let Some((_, w)) = copia(&b[k]) else { continue };
            // Ni la condición ni las ramas pueden tocar esas variables de otro modo.
            let cond_libre = [x].iter().all(|v| !c.usa(*v)) && cuenta(&l[i..=i], x) == 0 && cuenta(a, x) == 1 && cuenta(b, x) == 1;
            let fijas = [y, w].iter().all(|v| !a.iter().chain(b).any(|s| asig(s).is_some_and(|z| z.0 == *v)));
            if !libre(x) || y == r || w == r || !cond_libre || !fijas {
                continue;
            }
            let Some(Sent::Si(_, a, b)) = l.get_mut(i + 1) else { return false };
            let s = a.remove(j);
            b.remove(k);
            self.total[x as usize] -= 1;
            self.total[w as usize] -= 1;
            l.insert(i, s);
            return true;
        }
        false
    }
    /// `s == null ? null : ref s.GetPinnableReference()` es fijar la propia cadena.
    fn origen_fijado(&self, e: Expr) -> Expr {
        let fijable = |e: &Expr| match &e.k {
            K::Llamar { m, args, .. } if &*m.nombre == "GetPinnableReference" && args.len() == 1 => Some(args[0].clone()),
            _ => None,
        };
        if let K::Cond(c, a, b) = &e.k {
            if let K::Cmp(op @ (Cmp::Igual | Cmp::Dist), x, y, _) = &c.k {
                let otro = if *op == Cmp::Igual { b } else { a };
                if let (true, Some(s)) = (es_nulo(y), fijable(otro)) {
                    if s == **x && s.t == Tipo::Cadena {
                        return s;
                    }
                }
            }
        }
        if let Some(s) = fijable(&e) {
            if s.t.apuntado().unwrap_or(&s.t).nom().is_some_and(|n| n.es("System", "Span`1") || n.es("System", "ReadOnlySpan`1")) {
                return if s.t.es_ref() || matches!(s.k, K::DirVar(_) | K::DirCampo(..) | K::DirElem(..) | K::DirTemp(_)) { crate::importar::lugar(self.m, s, None) } else { s };
            }
        }
        e
    }

    /// Reglas previas a dar forma a los bucles: esperas en `catch` y `finally`.
    pub fn esperas(&mut self, v: &mut Vec<Sent>) {
        self.en_todos(v, |p, l| {
            let mut i = 0;
            while i < l.len() {
                if !p.finally_con_espera(l, i) {
                    p.catch_con_espera(l, i);
                }
                i += 1;
            }
        });
    }

    fn patron(&mut self, l: &mut Vec<Sent>, i: usize) -> bool {
        let Some(v) = crate::patron_tipo::candidata(self.vars, &l[i]) else { return false };
        let n = self.total[v as usize];
        // Ahora la variable se menciona una vez menos: la asignación y la comprobación son la misma.
        crate::patron_tipo::en_lista(self.vars, l, i, n) && {
            self.total[v as usize] = n - 1;
            true
        }
    }

    pub fn sentencias(&mut self, v: &mut Vec<Sent>) {
        self.en_todos(v, |p, l| {
            p.capturas(l);
            let mut i = 0;
            while i < l.len() {
                if p.bloqueo(l, i) || p.para_cada(l, i) || p.para_matriz(l, i) || p.usar(l, i) || p.patron(l, i) {
                    i = i.saturating_sub(2);
                    continue;
                }
                i += 1;
            }
        });
    }

    /// `catch (T x) { T e = x; ... }` → `catch (T e) { ... }`; sin variable si no se usa.
    fn capturas(&mut self, v: &mut [Sent]) {
        for s in v {
            let Sent::Intentar { capturas, .. } = s else { continue };
            for c in capturas {
                let Some(x) = c.var else { continue };
                if c.filtro.is_none() {
                    if let Some((y, r)) = c.cuerpo.first().and_then(asig) {
                        let r = if let K::Cast(r) = &r.k { r } else { r };
                        let vy = &self.vars[y as usize];
                        if r.es_var() == Some(x) && cuenta(&c.cuerpo, x) == 1 && cuenta(&c.cuerpo, y) == self.total[y as usize] && Some(&vy.t) == c.tipo.as_ref() && matches!(vy.clase, ClaseVar::Local(_) | ClaseVar::Pila) {
                            c.var = Some(y);
                            c.cuerpo.remove(0);
                        }
                    }
                }
                let x = c.var.unwrap_or(x);
                if cuenta(&c.cuerpo, x) == 0 && !c.filtro.as_ref().is_some_and(|e| e.usa(x)) {
                    c.var = None;
                }
            }
        }
    }

    // ---- lock ----

    fn bloqueo(&mut self, l: &mut Vec<Sent>, i: usize) -> bool {
        let Sent::Intentar { cuerpo, capturas, final_: Some(fin), .. } = &l[i] else { return false };
        if !capturas.is_empty() || i < 2 {
            return false;
        }
        let Some(Sent::Expr(e)) = cuerpo.first() else { return false };
        let Some((m, [a, b])) = llamada(e, "Enter") else { return false };
        let (true, Some(o), K::DirVar(fl)) = (m.de("System.Threading", "Monitor"), a.es_var(), &b.k) else { return false };
        let fl = *fl;
        let bien_fin = matches!(fin.as_slice(), [Sent::Si(c, s, n)] if n.is_empty() && c.es_var() == Some(fl)
            && matches!(s.as_slice(), [Sent::Expr(x)] if llamada(x, "Exit").is_some_and(|(m, a)| m.de("System.Threading", "Monitor") && a.len() == 1 && a[0].es_var() == Some(o))));
        if !bien_fin || self.total[fl as usize] != 3 || self.total[o as usize] != 3 {
            return false;
        }
        let es_fl = |s: &Sent| asig(s).is_some_and(|x| x.0 == fl && matches!(x.1.k, K::Int(0) | K::Defecto));
        let es_o = |s: &Sent| asig(s).is_some_and(|x| x.0 == o);
        let po = if es_fl(&l[i - 1]) && es_o(&l[i - 2]) { i - 2 } else if es_o(&l[i - 1]) && es_fl(&l[i - 2]) { i - 1 } else { return false };
        let x = toma_asig(&mut l[po]).unwrap();
        if x.t.nom().is_some_and(|n| n.es("System.Threading", "Lock")) {
            // `lock` sobre un `Lock` usa otro mecanismo; aquí el origen usó Monitor.
            if let Sent::Expr(Expr { k: K::Asig(_, e), .. }) = &mut l[po] {
                **e = x;
            }
            return false;
        }
        let Sent::Intentar { mut cuerpo, .. } = l.remove(i) else { unreachable!() };
        cuerpo.remove(0);
        l.drain(i - 2..i);
        l.insert(i - 2, Sent::Bloquear(x, cuerpo));
        true
    }

    // ---- using ----

    /// ¿`fin` libera `r` como lo haría `using`? Devuelve (asíncrono, por interfaz IDisposable).
    fn libera(&self, fin: &[Sent], r: V) -> Option<(bool, bool)> {
        let llama = |s: &Sent, v: V| -> Option<(bool, bool)> {
            let Sent::Expr(e) = s else { return None };
            let (e, a) = if let K::Espera(x) = &e.k { (&**x, true) } else { (e, false) };
            let (m, args) = llamada(e, if a { "DisposeAsync" } else { "Dispose" })?;
            (args.len() == 1 && sola(&args[0]) == Some(v) && m.con_this()).then(|| (a, m.de("System", if a { "IAsyncDisposable" } else { "IDisposable" })))
        };
        let valor = self.m.es_valor(&self.vars[r as usize].t) == Some(true);
        match fin {
            [s] if valor => llama(s, r),
            [Sent::Si(c, s, n)] if n.is_empty() && !valor && no_nula(c) == Some(r) => match s.as_slice() {
                [s] => llama(s, r),
                _ => None,
            },
            _ => None,
        }
    }
    /// Forma de `foreach` sobre enumeradores no genéricos: `if (en is IDisposable d) d.Dispose()`.
    fn libera_si_puede(&self, fin: &[Sent], en: V) -> bool {
        let [a, Sent::Si(c, s, n)] = fin else { return false };
        let Some((d, x)) = asig(a) else { return false };
        let es_d = matches!(&x.k, K::EsInst(y, t) if y.es_var() == Some(en) && t.es("System", "IDisposable"));
        let [Sent::Expr(e)] = s.as_slice() else { return false };
        es_d && n.is_empty() && no_nula(c) == Some(d) && self.total[d as usize] == 3 && llamada(e, "Dispose").is_some_and(|(_, a)| a.len() == 1 && sola(&a[0]) == Some(d))
    }

    /// La variable podría declararse de solo lectura dentro de `v` sin cambiar nada.
    fn inmutable(&self, v: &[Sent], x: V) -> bool {
        let t = &self.vars[x as usize].t;
        let valor = self.m.es_valor(t) != Some(false);
        let mut bien = true;
        let base = |mut e: &Expr| loop {
            match &e.k {
                K::Campo(Some(o), _) | K::DirCampo(Some(o), _) if matches!(o.k, K::DirVar(_) | K::DirCampo(..)) || self.m.es_valor(&o.t) == Some(true) => e = o,
                K::Var(v) | K::DirVar(v) => return Some(*v),
                _ => return None,
            }
        };
        let mut dirs = 0i64;
        recorrer_exprs(v, &mut |e| match &e.k {
            K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) => {
                if l.es_var() == Some(x) || valor && base(l) == Some(x) {
                    bien = false;
                }
            }
            K::Es(_, _, Some(y)) if *y == x => bien = false,
            K::DirVar(y) if *y == x => dirs += 1,
            K::DirCampo(Some(o), _) if valor && base(o) == Some(x) => bien = false,
            // Lecturas a través de la dirección: no modifican la variable.
            K::Campo(Some(o), _) if matches!(o.k, K::DirVar(y) if y == x) => dirs -= 1,
            K::Prop { args, .. } if matches!(args.first(), Some(Expr { k: K::DirVar(y), .. }) if *y == x) => dirs -= 1,
            K::Llamar { m, args, .. } if matches!(args.first(), Some(Expr { k: K::DirVar(y), .. }) if *y == x) && m.con_this() => {
                let sabido = matches!(&*m.nombre, "ToString" | "GetHashCode" | "Equals" | "CompareTo" | "GetType" | "GetValueOrDefault" | "Deconstruct" | "TryFormat");
                let primitivo = !matches!(t.limpio(), Tipo::N(..) | Tipo::Var(_) | Tipo::MVar(_)) || self.m.es_enum(t) == Some(true);
                if sabido || primitivo || !valor {
                    dirs -= 1;
                }
            }
            _ => {}
        });
        bien && dirs == 0
    }

    fn usar(&mut self, l: &mut Vec<Sent>, i: usize) -> bool {
        if i + 1 >= l.len() {
            return false;
        }
        let Some((r, _)) = asig(&l[i]) else { return false };
        let Sent::Intentar { cuerpo, capturas, final_: Some(fin), .. } = &l[i + 1] else { return false };
        if !capturas.is_empty() || !self.local(r) {
            return false;
        }
        let Some((asinc, interfaz)) = self.libera(fin, r) else { return false };
        let por_ref = self.m.info(&self.vars[r as usize].t).is_some_and(|t| t.por_ref);
        if !interfaz && !por_ref && !asinc {
            return false;
        }
        let n = cuenta(cuerpo, r);
        if self.total[r as usize] != 1 + n + cuenta(fin, r) || !self.inmutable(cuerpo, r) {
            return false;
        }
        let e = toma_asig(&mut l[i]).unwrap();
        // Sin variable, el tipo del recurso es el de la expresión: debe ser el mismo.
        let v = (n > 0 || e.t != self.vars[r as usize].t || matches!(e.k, K::Nulo | K::Defecto)).then_some(r);
        let Sent::Intentar { cuerpo, .. } = l.remove(i + 1) else { unreachable!() };
        l[i] = Sent::Usar(v, e, cuerpo, asinc);
        true
    }

    // ---- foreach ----

    /// Saca de la primera sentencia la lectura del elemento actual; devuelve la variable del bucle.
    fn elemento(&mut self, cuerpo: &mut Vec<Sent>, es: &dyn Fn(&Expr) -> bool) -> Option<V> {
        let quita = |e: &Expr| -> bool {
            match &e.k {
                K::Cast(x) | K::Desencajar(x) => es(x) && !matches!(e.t, Tipo::Desconocido),
                _ => es(e),
            }
        };
        let s = cuerpo.first()?;
        if let Some((it, e)) = asig(s) {
            if quita(e) && self.local(it) && self.vars[it as usize].t == e.t && !e.t.es_ref() {
                let resto = &cuerpo[1..];
                if cuenta(resto, it) + 1 == self.total[it as usize] && self.inmutable(resto, it) {
                    cuerpo.remove(0);
                    return Some(it);
                }
            }
        }
        // La lectura debe ser lo primero que se evalúa.
        let nueva = self.vars.len() as V;
        let mut tipo = None;
        let mut hechas = 0;
        let s = cuerpo.first_mut()?;
        if matches!(s, Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::Intentar { .. } | Sent::FuncLocal(_)) {
            return None;
        }
        let mut copia = s.clone();
        let mut propia = None;
        cada_expr_mut(&mut copia, &mut |e| {
            e.recorrer_mut(&mut |x| {
                if es(x) {
                    tipo = Some(x.t.clone());
                    *x = Expr::var(nueva, x.t.clone());
                    hechas += 1;
                }
            });
            propia = Some(e.clone());
        });
        if hechas != 1 {
            return None;
        }
        let t = tipo?.limpio();
        let t = t.apuntado().cloned().unwrap_or(t);
        if self.m.info(&t).is_some_and(|i| i.por_ref) {
            return None;
        }
        self.vars.push(Var::temporal(t));
        if !crate::reducir::primero(&propia?, nueva, self.vars) {
            self.vars.pop();
            return None;
        }
        *s = copia;
        self.total.push(1);
        // Si se modifica o se toma su dirección, hace falta una copia propia: no se convierte.
        if !self.inmutable(cuerpo, nueva) {
            let t = self.vars[nueva as usize].t.clone();
            let otra = self.vars.len() as V;
            self.vars.push(Var::temporal(t.clone()));
            self.total.push(2);
            cuerpo.insert(0, Sent::Expr(Expr::asig(Expr::var(nueva, t.clone()), Expr::var(otra, t))));
            return Some(otra);
        }
        Some(nueva)
    }

    fn para_cada(&mut self, l: &mut Vec<Sent>, i: usize) -> bool {
        if i + 1 >= l.len() {
            return false;
        }
        let Some((en, e0)) = asig(&l[i]) else { return false };
        if !self.local(en) {
            return false;
        }
        let asinc = match &e0.k {
            K::Llamar { m, .. } if &*m.nombre == "GetEnumerator" => false,
            K::Llamar { m, .. } if &*m.nombre == "GetAsyncEnumerator" => true,
            _ => return false,
        };
        let K::Llamar { m, args, .. } = &e0.k else { return false };
        let sin_args = args.len() == 1 || asinc && args.len() == 2 && matches!(args[1].k, K::Defecto);
        if !m.con_this() || !sin_args {
            return false;
        }
        let decl = m.decl.clone();
        let (bucle, fin): (&Sent, Option<&Vec<Sent>>) = match &l[i + 1] {
            Sent::Intentar { cuerpo, capturas, final_: Some(fin), .. } if capturas.is_empty() && cuerpo.len() == 1 => (&cuerpo[0], Some(fin)),
            s @ Sent::Mientras(..) => (s, None),
            _ => return false,
        };
        let Sent::Mientras(Some(c), cuerpo) = bucle else { return false };
        let c = if asinc { if let K::Espera(x) = &c.k { x } else { return false } } else { c };
        if !llamada(c, if asinc { "MoveNextAsync" } else { "MoveNext" }).is_some_and(|(_, a)| a.len() == 1 && sola(&a[0]) == Some(en)) {
            return false;
        }
        let te = self.vars[en as usize].t.clone();
        let nf = match fin {
            Some(f) => {
                if !self.libera(f, en).is_some_and(|x| x.0 == asinc) && (asinc || !self.libera_si_puede(f, en)) {
                    return false;
                }
                cuenta(f, en)
            }
            None => {
                // Sin `finally`, `foreach` no debe añadir una liberación que el origen no tenía.
                let Some(info) = self.m.info(&te) else { return false };
                let libera = info.metodos.contains_key("Dispose") && info.por_ref
                    || self.m.supertipos(&te).is_none_or(|v| v.iter().any(|t| t.es("System", "IDisposable") || t.es("System", "IAsyncDisposable")))
                    || (info.clase != crate::api::Clase::Estructura && !info.sellada);
                if libera {
                    return false;
                }
                0
            }
        };
        let es = |x: &Expr| {
            let p = if let K::Deref(p) = &x.k { p } else { x };
            matches!(&p.k, K::Prop { nombre, args, .. } if &**nombre == "Current" && args.len() == 1 && sola(&args[0]) == Some(en)) && !x.t.es_ref()
        };
        // Una local alzada de un iterador se vacía al terminar.
        let vacia = matches!(l.get(i + 2).and_then(asig), Some((v, e)) if v == en && matches!(e.k, K::Defecto | K::Nulo)) as u32;
        if self.total[en as usize] != 2 + nf + 1 + vacia || cuenta(cuerpo, en) != 1 {
            return false;
        }
        let mut cuerpo = cuerpo.clone();
        let Some(it) = self.elemento(&mut cuerpo, &es) else { return false };
        let Some(Expr { k: K::Llamar { mut args, .. }, .. }) = toma_asig(&mut l[i]) else { unreachable!() };
        let x = args.swap_remove(0);
        let x = self.coleccion(x, &decl);
        l.drain(i + 1..i + 2 + vacia as usize);
        l[i] = Sent::ParaCada(it, x, cuerpo, asinc);
        true
    }

    /// Expresión que se recorre, con el tipo cuyo `GetEnumerator` usa el origen.
    fn coleccion(&self, x: Expr, decl: &Tipo) -> Expr {
        let x = match x.k {
            K::DirVar(_) | K::DirCampo(..) | K::DirElem(..) | K::DirTemp(_) => crate::importar::lugar(self.m, x, None),
            _ if x.t.es_ref() => crate::importar::lugar(self.m, x, None),
            _ => x,
        };
        if x.t.limpio() == decl.limpio() || matches!(x.k, K::Cast(_)) && x.t == *decl { x } else { Expr { k: K::Cast(Box::new(x)), t: decl.clone() } }
    }

    /// `T[] a = X; for (int i = 0; i < a.Length; i++) { T e = a[i]; ... }`, también con cadenas.
    fn para_matriz(&mut self, l: &mut Vec<Sent>, i: usize) -> bool {
        if i + 1 >= l.len() {
            return false;
        }
        let Some((a, x)) = asig(&l[i]) else { return false };
        let ta = self.vars[a as usize].t.clone();
        if !self.local(a) || !(matches!(ta, Tipo::Mat(_, 0)) || ta == Tipo::Cadena) || x.t != ta && !es_nulo(x) || es_nulo(x) {
            return false;
        }
        let Sent::Para(ini, Some(c), paso, cuerpo) = &l[i + 1] else { return false };
        let [ini] = ini.as_slice() else { return false };
        let Some((ix, Expr { k: K::Int(0), .. })) = asig(ini) else { return false };
        fn pela(e: &Expr) -> &Expr {
            if let K::Conv(x, ..) = &e.k { pela(x) } else { e }
        }
        let K::Cmp(Cmp::Menor, p, q, false) = &c.k else { return false };
        let largo = match &pela(q).k {
            K::Largo(y) => y.es_var() == Some(a),
            K::Prop { nombre, args, .. } => &**nombre == "Length" && args.len() == 1 && args[0].es_var() == Some(a),
            _ => false,
        };
        let sube = matches!(paso.as_slice(), [Expr { k: K::IncDec(y, true, ..), .. }] if y.es_var() == Some(ix));
        if p.es_var() != Some(ix) || !largo || !sube || self.vars[ix as usize].t != Tipo::I4 || self.total[ix as usize] != 4 || self.total[a as usize] != 3 {
            return false;
        }
        let es = |e: &Expr| match &e.k {
            K::Elem(y, v) => y.es_var() == Some(a) && v.len() == 1 && pela(&v[0]).es_var() == Some(ix),
            K::Prop { nombre, args, .. } => ta == Tipo::Cadena && &**nombre == "Chars" && args.len() == 2 && args[0].es_var() == Some(a) && args[1].es_var() == Some(ix),
            _ => false,
        };
        let mut cuerpo = cuerpo.clone();
        let Some(it) = self.elemento(&mut cuerpo, &es) else { return false };
        let x = toma_asig(&mut l[i]).unwrap();
        l.remove(i + 1);
        l[i] = Sent::ParaCada(it, x, cuerpo, false);
        true
    }

    // ---- Esperas en catch y finally ----

    /// Relanzamiento de la excepción guardada en `o`: `if (o != null) ExceptionDispatchInfo.Capture(...).Throw()`.
    fn relanza(s: &Sent) -> Option<V> {
        let Sent::Si(c, a, n) = s else { return None };
        let o = no_nula(c)?;
        (n.is_empty() && Self::relanzado(a) == Some(o)).then_some(o)
    }
    /// Sentencias que relanzan el objeto `o`.
    fn relanzado(a: &[Sent]) -> Option<V> {
        let Some(Sent::Expr(e)) = a.last() else { return None };
        let (m, args) = llamada(e, "Throw")?;
        if !m.de("System.Runtime.ExceptionServices", "ExceptionDispatchInfo") {
            return None;
        }
        let (_, args) = llamada(args.first()?, "Capture")?;
        let es_ex = |e: &Expr| if let K::EsInst(x, t) = &e.k { if t.es("System", "Exception") { x.es_var() } else { None } } else { None };
        match (&args.first()?.k, &a[..a.len() - 1]) {
            (K::Coalesce(x, y), []) => {
                let o = es_ex(x)?;
                matches!(&y.k, K::LanzarE(z) if z.es_var() == Some(o)).then_some(o)
            }
            (K::Var(t), [s, Sent::Si(c, l, n)]) => {
                let (t2, x) = asig(s)?;
                let o = es_ex(x)?;
                let nulo = matches!(&c.k, K::Cmp(Cmp::Igual, p, q, _) if p.es_var() == Some(*t) && es_nulo(q));
                (t2 == *t && nulo && n.is_empty() && matches!(l.as_slice(), [Sent::Lanzar(Some(z))] if z.es_var() == Some(o))).then_some(o)
            }
            _ => None,
        }
    }

    fn finally_con_espera(&mut self, l: &mut Vec<Sent>, i: usize) -> bool {
        let Sent::Intentar { capturas, final_: None, .. } = &l[i] else { return false };
        let [Captura { tipo, var: Some(x), filtro: None, cuerpo: cap }] = capturas.as_slice() else { return false };
        if tipo.as_ref().is_some_and(|t| *t != Tipo::Objeto) {
            return false;
        }
        // `o = x`, quizá a través de una local.
        let (o, e) = match cap.as_slice() {
            [s] => match asig(s) {
                Some(x) => x,
                None => return false,
            },
            [a, s] => match (asig(a), asig(s)) {
                (Some((y, e)), Some((o, r))) if r.es_var() == Some(y) && self.total[y as usize] == 2 => (o, e),
                _ => return false,
            },
            _ => return false,
        };
        if e.es_var() != Some(*x) || !self.local(o) {
            return false;
        }
        // Comprobación final, con o sin copia previa.
        let mut j = None;
        for k in i + 1..l.len() {
            if let Some(y) = Self::relanza(&l[k]) {
                let copia = k > i + 1 && y != o && asig(&l[k - 1]).is_some_and(|(z, e)| z == y && e.es_var() == Some(o)) && self.total[y as usize] == cuenta(&l[k - 1..=k], y);
                if y == o || copia {
                    j = Some((k, copia));
                    break;
                }
            }
        }
        let Some((j, copia)) = j else { return false };
        let desde = if copia { j - 1 } else { j };
        let pone_nulo = |s: &Sent| asig(s).is_some_and(|(z, e)| z == o && es_nulo(e));
        let nulos: Vec<usize> = (0..l.len()).filter(|k| pone_nulo(&l[*k])).collect();
        if self.total[o as usize] != nulos.len() as u32 + 1 + cuenta(&l[desde..=j], o) || !nulos.iter().any(|k| *k < i) || nulos.iter().any(|k| *k > i && *k < j) {
            return false;
        }
        let mut fin = l[i + 1..desde].to_vec();
        // Etiqueta de salida del `try`: se conserva detrás.
        let mut etiquetas = Vec::new();
        while let Some(Sent::Etiqueta(n)) = fin.first() {
            etiquetas.push(*n);
            fin.remove(0);
        }
        if sale(&fin) || fin.iter().any(|s| matches!(s, Sent::Etiqueta(_))) {
            return false;
        }
        // Salidas numeradas: `n = 1` dentro del `try` y `if (n == 1) return ...` detrás.
        let mut quitar: Vec<usize> = nulos.clone();
        let Sent::Intentar { cuerpo, .. } = &l[i] else { unreachable!() };
        let mut cuerpo = cuerpo.clone();
        let mut k = j + 1;
        while nulos.contains(&k) {
            k += 1;
        }
        if let Some(q) = self.salidas(l, i, k, &mut cuerpo, &etiquetas) {
            quitar.extend(q);
        }
        quitar.extend(i + 1..=j);
        l[i] = Sent::Intentar { cuerpo, capturas: vec![], final_: Some(fin), fallo: false };
        quitar.sort_unstable();
        quitar.dedup();
        let mut antes = 0;
        for q in quitar.into_iter().rev() {
            antes += (q < i) as usize;
            l.remove(q);
        }
        for (d, n) in etiquetas.into_iter().enumerate() {
            l.insert(i - antes + 1 + d, Sent::Etiqueta(n));
        }
        true
    }

    /// Coloca en su sitio original las salidas (`return`, `break`...) que el compilador numeró.
    fn salidas(&mut self, l: &[Sent], i: usize, k: usize, cuerpo: &mut Vec<Sent>, etq: &[N]) -> Option<Vec<usize>> {
        let mut quitar = vec![];
        let mut p = k;
        // `n2 = n;`
        let mut alias = None;
        if let Some((a, e)) = l.get(p).and_then(asig) {
            if let Some(n) = e.es_var() {
                if self.total[a as usize] == 2 {
                    alias = Some((a, n));
                    quitar.push(p);
                    p += 1;
                }
            }
        }
        let Sent::Si(c, s, no) = l.get(p)? else { return None };
        let K::Cmp(Cmp::Igual, a, b, _) = &c.k else { return None };
        let (mut n, val) = (a.es_var()?, b.es_int()?);
        if let Some((a, r)) = alias {
            if a != n {
                return None;
            }
            n = r;
        }
        if !no.is_empty() || !matches!(s.as_slice(), [Sent::Volver(_) | Sent::CederFin | Sent::Ir(_)]) || !self.local(n) {
            return None;
        }
        quitar.push(p);
        let ini = (0..i).find(|q| asig(&l[*q]).is_some_and(|(v, e)| v == n && e.es_int().is_some_and(|x| x != val)))?;
        quitar.push(ini);
        let mut copia = cuerpo.clone();
        let hechas = reponer(&mut copia, true, false, n, val, etq, s);
        if hechas == 0 || self.total[n as usize] != hechas + 2 {
            return None;
        }
        *cuerpo = copia;
        if let [Sent::Volver(Some(e))] = s.as_slice() {
            if let Some(r) = e.es_var() {
                self.total[r as usize] += hechas - 1;
                if self.total[r as usize] == 2 {
                    unir_retorno(cuerpo, r);
                }
            }
        }
        Some(quitar)
    }

    /// `n = 0; try {...} catch (T e) { o = e; n = 1; } if (n == 1) { H }` → `catch (T e) { H }`
    fn catch_con_espera(&mut self, l: &mut Vec<Sent>, i: usize) -> bool {
        let Sent::Intentar { cuerpo, capturas, final_: None, .. } = &l[i] else { return false };
        // Variable que numera el manejador: la última asignación constante del `catch`.
        let Some((n, _)) = capturas.iter().find_map(|c| c.cuerpo.last().and_then(asig).filter(|(v, e)| self.local(*v) && self.vars[*v as usize].t == Tipo::I4 && e.es_int().is_some_and(|x| x > 0))) else { return false };
        let mut j = i + 1;
        let mut n2 = n;
        if let Some((a, e)) = l.get(j).and_then(asig) {
            if e.es_var() == Some(n) && self.total[a as usize] == 2 {
                n2 = a;
                j += 1;
            }
        }
        let casos: Vec<(i64, Vec<Sent>)> = match l.get(j) {
            Some(Sent::Si(Expr { k: K::Cmp(Cmp::Igual, a, b, _), .. }, s, no)) if a.es_var() == Some(n2) && no.is_empty() => match b.es_int() {
                Some(k) => vec![(k, s.clone())],
                None => return false,
            },
            Some(Sent::Cambio(e, c)) if e.es_var() == Some(n2) => {
                let mut r = vec![];
                for (et, s) in c {
                    match et.as_slice() {
                        [Etq::Valor(x)] if x.es_int().is_some() => {
                            let mut s = s.clone();
                            if let Some(Sent::Romper) = s.last() {
                                s.pop();
                            }
                            // Un `break` interior saldría del `switch`, que desaparece.
                            if rompe_directo(&s) {
                                return false;
                            }
                            r.push((x.es_int().unwrap(), s));
                        }
                        _ => return false,
                    }
                }
                r
            }
            _ => return false,
        };
        let Some(ini) = (0..i).rev().find(|q| asig(&l[*q]).is_some_and(|(v, e)| v == n && e.es_int() == Some(0))) else { return false };
        let con: Vec<usize> = (0..capturas.len()).filter(|c| capturas[*c].cuerpo.last().and_then(asig).is_some_and(|x| x.0 == n)).collect();
        if self.total[n as usize] != 1 + con.len() as u32 + 1 || cuenta(cuerpo, n) != 0 || con.len() != casos.len() || casos.iter().any(|c| c.1.iter().any(|s| matches!(s, Sent::Etiqueta(_)))) {
            return false;
        }
        // Cada `catch` toma el cuerpo de su número.
        let mut nuevas = capturas.clone();
        let mut nulos: Vec<V> = Vec::new();
        for c in con {
            let c = &mut nuevas[c];
            let k = asig(c.cuerpo.last().unwrap()).unwrap().1.es_int().unwrap();
            let Some(h) = casos.iter().find(|x| x.0 == k) else { return false };
            c.cuerpo.pop();
            let mut h = h.1.clone();
            // El objeto guardado vuelve a ser la variable del `catch`.
            if let (Some(x), Some((o, e))) = (c.var, c.cuerpo.last().and_then(asig)) {
                let en_nulos = (0..l.len()).filter(|k| asig(&l[*k]).is_some_and(|(z, e)| z == o && es_nulo(e))).count() as u32;
                if e.es_var() == Some(x) && self.local(o) && self.total[o as usize] == 1 + en_nulos + cuenta(&h, o) {
                    let t = c.tipo.clone().unwrap_or(Tipo::Objeto);
                    c.cuerpo.pop();
                    nulos.push(o);
                    self.volver_a_captura(&mut h, o, x, &t);
                }
            }
            c.cuerpo.append(&mut h);
        }
        let Sent::Intentar { capturas, .. } = &mut l[i] else { unreachable!() };
        *capturas = nuevas;
        l.drain(i + 1..=j);
        l.remove(ini);
        l.retain(|s| !asig(s).is_some_and(|(z, e)| nulos.contains(&z) && es_nulo(e)));
        // Los recuentos cambiaron: los de las variables quitadas ya no importan.
        true
    }

    /// Sustituye el objeto guardado por la variable del `catch`, y su relanzamiento por `throw;`.
    fn volver_a_captura(&mut self, h: &mut Vec<Sent>, o: V, x: V, t: &Tipo) {
        fn lista(v: &mut Vec<Sent>, o: V, dentro: bool) {
            if !dentro {
                // `o2 = o` previo al relanzamiento.
                if Patrones::relanzado(v) == Some(o) {
                    v.clear();
                    v.push(Sent::Lanzar(None));
                    return;
                }
                for n in 1..v.len() {
                    if Patrones::relanzado(&v[n..]) == Some(o) {
                        v.truncate(n);
                        v.push(Sent::Lanzar(None));
                        break;
                    }
                }
            }
            for s in v {
                let d = dentro || matches!(s, Sent::Intentar { .. });
                cada_lista_mut(s, &mut |l| lista(l, o, d));
            }
        }
        lista(h, o, false);
        let ti = t.clone();
        for s in h {
            fn en(s: &mut Sent, o: V, x: V, ti: &Tipo) {
                cada_expr_mut(s, &mut |e| {
                    e.recorrer_mut(&mut |y| {
                        if let K::Cast(z) = &y.k {
                            if z.es_var() == Some(o) && y.t == *ti {
                                *y = Expr::var(x, ti.clone());
                                return;
                            }
                        }
                        if y.es_var() == Some(o) {
                            *y = Expr::var(x, ti.clone());
                        }
                    })
                });
                cada_lista_mut(s, &mut |l| l.iter_mut().for_each(|s| en(s, o, x, ti)));
            }
            en(s, o, x, &ti);
        }
        self.total[x as usize] = u32::MAX;
    }
}

/// ¿Alguna sentencia abandona la lista (no permitido en `finally`)?
fn sale(v: &[Sent]) -> bool {
    fn ir(v: &[Sent], bucle: bool, cambio: bool) -> bool {
        v.iter().any(|s| match s {
            Sent::Volver(_) | Sent::Ceder(_) | Sent::CederFin | Sent::Ir(_) => true,
            Sent::Romper => !bucle && !cambio,
            Sent::Continuar => !bucle,
            _ => {
                let b = bucle || matches!(s, Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..));
                let c = cambio || matches!(s, Sent::Cambio(..));
                let mut r = false;
                cada_lista(s, &mut |l| r = r || ir(l, b, c));
                r
            }
        })
    }
    ir(v, false, false)
}
fn rompe_directo(v: &[Sent]) -> bool {
    v.iter().any(|s| match s {
        Sent::Romper => true,
        Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..) | Sent::Cambio(..) => false,
        _ => {
            let mut r = false;
            cada_lista(s, &mut |l| r = r || rompe_directo(l));
            r
        }
    })
}

/// Cambia `n = k` seguido de la salida del `try` por `s`. Devuelve cuántas cambió.
fn reponer(v: &mut Vec<Sent>, cola: bool, romper: bool, n: V, k: i64, etq: &[N], s: &[Sent]) -> u32 {
    let mut c = 0;
    let mut i = 0;
    while i < v.len() {
        if asig(&v[i]).is_some_and(|(x, e)| x == n && e.es_int() == Some(k)) {
            let sigue = match v.get(i + 1) {
                None => cola,
                Some(Sent::Ir(l)) => etq.contains(l),
                Some(Sent::Romper) => romper,
                _ => false,
            };
            if sigue {
                v.truncate(i);
                v.extend_from_slice(s);
                return c + 1;
            }
        }
        // Tras esta sentencia se sale si es la última o la sigue el salto de salida.
        let sig = match v.get(i + 1) {
            None => cola,
            Some(Sent::Ir(l)) => etq.contains(l),
            Some(Sent::Romper) => romper && i + 2 == v.len(),
            _ => false,
        };
        let bucle = matches!(v[i], Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..));
        let cambio = matches!(v[i], Sent::Cambio(..));
        let (a, b) = if bucle { (false, sig) } else if cambio { (sig, sig) } else { (sig, romper) };
        cada_lista_mut(&mut v[i], &mut |l| c += reponer(l, a, b, n, k, etq, s));
        i += 1;
    }
    c
}

/// `r = e; return r;` → `return e;`
fn unir_retorno(v: &mut Vec<Sent>, r: V) {
    for i in 1..v.len() {
        if matches!(&v[i], Sent::Volver(Some(e)) if e.es_var() == Some(r)) && asig(&v[i - 1]).is_some_and(|x| x.0 == r) {
            let e = toma_asig(&mut v[i - 1]);
            v[i] = Sent::Volver(e);
            v.remove(i - 1);
            return;
        }
    }
    for s in v {
        cada_lista_mut(s, &mut |l| unir_retorno(l, r));
    }
}
