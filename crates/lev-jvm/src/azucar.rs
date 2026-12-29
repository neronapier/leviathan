//! Recupera construcciones de alto nivel sobre el árbol: lambdas, concatenación, for-each, `switch` de cadenas,
//! enumeraciones y patrones, `assert` y accesores sintéticos.
use crate::ast::*;
use crate::ir::{KLl, Op, OpBin, Rel};
use crate::limpieza::usos;
use crate::lineal::{compuesta, sin_no_nulo};
use crate::metodo::Ctx;
use crate::modelo::*;
use crate::ssa::Var;
use crate::tipos::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub struct Az<'a, 'b> {
    pub cx: &'a Ctx<'b>,
    pub c: &'a Clase,
    pub vars: &'a mut Vec<Var>,
    pub prof: u32,
    pub error: Option<String>,
}

fn nueva_var(vars: &mut Vec<Var>, t: Tipo, nombre: Option<Nom>) -> u32 {
    vars.push(Var { nombre, tipo: t, declarado: None, temp: false, param: None, este: false, inferida: false });
    vars.len() as u32 - 1
}

/// Cuenta de definiciones de cada variable.
pub fn definiciones(v: &[S]) -> HashMap<u32, u32> {
    let mut n: HashMap<u32, u32> = HashMap::new();
    v.iter().for_each(|s| {
        s.todo_e(&mut |e| match e {
            E::Asig(l, _) | E::AsigOp(_, l, _) | E::Inc(_, _, l) => {
                if let E::Var(x) = **l {
                    *n.entry(x).or_default() += 1;
                }
            }
            E::Es(_, p) => patron_vars(p, &mut |x| *n.entry(x).or_default() += 1),
            _ => {}
        });
        s.todo_s(&mut |s| match s {
            S::Decl(x, Some(_)) | S::ParaCada(_, x, _, _) => *n.entry(*x).or_default() += 1,
            S::Try(r, _, k, _) => {
                r.iter().filter(|r| r.valor.is_some()).for_each(|r| *n.entry(r.var).or_default() += 1);
                k.iter().filter_map(|k| k.var).for_each(|x| *n.entry(x).or_default() += 1);
            }
            _ => {}
        });
    });
    n
}

pub fn patron_vars(p: &Patron, f: &mut dyn FnMut(u32)) {
    match p {
        Patron::Var(_, x) => f(*x),
        _ => {}
    }
}

impl Az<'_, '_> {
    pub fn aplicar(&mut self, v: &mut Vec<S>) -> Result<(), String> {
        // De dentro afuera, por expresiones.
        v.iter_mut().for_each(|s| s.todo_e_mut(&mut |e| self.expr(e)));
        if let Some(e) = self.error.take() {
            return Err(e);
        }
        self.marcas(v);
        self.sentencias(v);
        for _ in 0..3 {
            crate::limpieza::limpiar(v);
            self.sentencias(v);
        }
        Ok(())
    }

    /// Kotlin señala cada función integrada con una variable `$i$f$…` o `$i$a$…` que solo sirve al depurador.
    fn marcas(&self, v: &mut Vec<S>) {
        let marca = |x: u32| self.vars[x as usize].nombre.as_ref().is_some_and(|n| n.starts_with("$i$f$") || n.starts_with("$i$a$"));
        if !self.c.kotlin || !(0..self.vars.len() as u32).any(marca) {
            return;
        }
        // Total de apariciones y las que son `x = literal`.
        let mut n: HashMap<u32, u32> = HashMap::new();
        contar(v, &mut n);
        let suelta = |s: &S| match s {
            S::Expr(E::Asig(l, r)) => match (&**l, &**r) {
                (E::Var(x), E::Lit(_)) if marca(*x) => Some(*x),
                _ => None,
            },
            _ => None,
        };
        fn recorre(v: &mut Vec<S>, f: &mut dyn FnMut(&mut Vec<S>)) {
            f(v);
            v.iter_mut().for_each(|s| s.bloques_mut(&mut |b| recorre(b, f)));
        }
        let mut k: HashMap<u32, u32> = HashMap::new();
        recorre(v, &mut |b| b.iter().filter_map(&suelta).for_each(|x| *k.entry(x).or_default() += 1));
        recorre(v, &mut |b| b.retain(|s| suelta(s).is_none_or(|x| n.get(&x) != k.get(&x))));
    }

    fn expr(&mut self, e: &mut E) {
        match e {
            E::Din(d, a) => {
                let (d, a) = (d.clone(), std::mem::take(a));
                *e = self.dinamica(&d, a);
            }
            E::ConstDin(d) => {
                let d = d.clone();
                if let Some(x) = const_dinamica(&d) {
                    *e = x;
                } else if self.error.is_none() {
                    self.error = Some(format!("constante dinámica no representable: {}", d.nombre));
                }
            }
            E::ConstAsa(c) => {
                if self.error.is_none() {
                    self.error = Some(format!("constante sin sintaxis en Java: {c:?}"));
                }
            }
            // Sonda de depuración de Kotlin: devuelve su último argumento.
            E::Llamar(KLl::Estatica, None, m, a) if &*m.nombre == "wrapContinuation" && m.clase.es_clase("kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt") => {
                let mut inerte = true;
                let n = a.len().max(1) - 1;
                a[..n].iter().for_each(|e| {
                    e.todo(&mut |e| match e {
                        E::Llamar(_, _, m, _) => inerte &= &*m.nombre == "valueOf" && m.clase.desencajar().is_some(),
                        E::Asig(..) | E::Inc(..) | E::AsigOp(..) | E::Nuevo(..) | E::Crear(_) | E::Din(..) => inerte = false,
                        _ => {}
                    })
                });
                if let Some(x) = if inerte { a.pop() } else { None } {
                    *e = x;
                    self.cx.nota("corrutinas de Kotlin: se omite la sonda de depuración wrapContinuation, que solo devuelve su último argumento".into());
                }
            }
            E::Llamar(KLl::Estatica, None, m, a) if m.nombre.starts_with("access$") => {
                if let Some(x) = self.accesor(m, a) {
                    *e = x;
                }
            }
            E::Llamar(KLl::Virtual, Some(o), m, a) if &*m.nombre == "toString" && a.is_empty() && m.clase.es_clase("java/lang/StringBuilder") => {
                let mut partes = vec![];
                if cadena_sb(o, &mut partes) && partes.len() >= 2 {
                    partes.reverse();
                    *e = E::Concat(partes);
                }
            }
            E::Nuevo(m, a) => {
                if let Some(x) = self.cx.crear(self.c, m, a) {
                    match x {
                        Ok(c) => *e = E::Crear(Box::new(c)),
                        Err(s) => self.error = self.error.take().or(Some(s)),
                    }
                }
            }
            E::Llamar(KLl::Especial, Some(o), m, a) if &*m.nombre == "<init>" => {
                // super(…)/this(…) de clases internas: sin los parámetros sintéticos.
                match self.cx.crear(self.c, m, a) {
                    Some(Ok(c)) => {
                        if let Some(x) = c.externo.filter(|x| !matches!(x, E::Este | E::EsteDe(_))) {
                            **o = x;
                        }
                        *a = c.args;
                        let mut n = (**m).clone();
                        n.tipo.args = c.tipos;
                        *m = Arc::new(n);
                    }
                    Some(Err(s)) => self.error = self.error.take().or(Some(s)),
                    None => {}
                }
            }
            E::Asig(l, r) => {
                let t = self.tipo_lugar(l);
                if let Some((op, x)) = compuesta(l, r, &t) {
                    if matches!(**l, E::Var(_) | E::Campo(None, _)) || matches!(&**l, E::Campo(Some(o), _) if **o == E::Este || matches!(**o, E::Var(_))) || matches!(&**l, E::Ind(a, i) if matches!(**a, E::Var(_)) && matches!(**i, E::Var(_) | E::Lit(_))) {
                        *e = E::AsigOp(op, l.clone(), b(x));
                        self.expr(e);
                    }
                }
            }
            E::AsigOp(op @ (OpBin::Sum | OpBin::Res), l, x) => {
                let t = self.tipo_lugar(l);
                if t.es_num() {
                    let uno = matches!(**x, E::Lit(Lit::Int(1)) | E::Lit(Lit::Long(1)) | E::Lit(Lit::Int(-1)) | E::Lit(Lit::Long(-1)));
                    if uno {
                        let neg = matches!(**x, E::Lit(Lit::Int(-1)) | E::Lit(Lit::Long(-1)));
                        *e = E::Inc(true, (*op == OpBin::Sum) != neg, l.clone());
                    } else if let (E::Lit(Lit::Int(n)), OpBin::Sum) = (&mut **x, &op) {
                        if *n < 0 && *n != i32::MIN {
                            *n = -*n;
                            *op = OpBin::Res;
                        }
                    }
                }
            }
            E::Bin(op @ OpBin::Sum, _, _, y) => {
                if let E::Lit(Lit::Int(n)) = &mut **y {
                    if *n < 0 && *n != i32::MIN {
                        *n = -*n;
                        *op = OpBin::Res;
                    }
                }
            }
            _ => {}
        }
    }

    fn tipo_lugar(&self, e: &E) -> Tipo {
        match e {
            E::Var(v) => self.vars[*v as usize].tipo.clone(),
            E::Campo(_, c) => c.tipo.clone(),
            E::Ind(a, _) => match &**a {
                E::Llamar(_, _, m, _) => m.tipo.ret.elem().cloned().unwrap_or(Tipo::Desc),
                E::Cast(t, _) => t.elem().cloned().unwrap_or(Tipo::Desc),
                a => self.tipo_lugar(a).elem().cloned().unwrap_or(Tipo::Desc),
            },
            _ => Tipo::Desc,
        }
    }

    fn dinamica(&mut self, d: &Arc<Dinamica>, mut a: Vec<E>) -> E {
        let Asa::Metodo(_, bsm) = &d.arranque else { return self.no_din(d, a) };
        let clase = bsm.clase.nombre_clase().map(|s| s.to_string()).unwrap_or_default();
        let Some(t) = metodo_desc(&d.desc) else { return self.no_din(d, a) };
        match (&clase[..], &*bsm.nombre) {
            ("java/lang/invoke/StringConcatFactory", n) => {
                let fijar = |(e, t): (E, &Tipo)| con_tipo(e, t);
                if n == "makeConcat" {
                    return E::Concat(a.into_iter().zip(&t.args).map(fijar).collect());
                }
                let Some(Constante::Lit(Lit::Cadena(rec))) = d.args.first() else { return self.no_din(d, a) };
                let mut din = a.clone().into_iter().zip(&t.args).map(fijar);
                let mut cte = d.args.iter().skip(1);
                let mut partes = vec![];
                let mut txt: Vec<u16> = vec![];
                for u in rec.iter() {
                    let x = match u {
                        1 => din.next(),
                        2 => cte.next().and_then(|c| match c {
                            Constante::Lit(l) => Some(E::Lit(l.clone())),
                            Constante::Dinamica(d) => const_dinamica(d),
                            _ => None,
                        }),
                        _ => {
                            txt.push(*u);
                            continue;
                        }
                    };
                    let Some(x) = x else { return self.no_din(d, a) };
                    if !txt.is_empty() {
                        partes.push(E::Lit(Lit::Cadena(std::mem::take(&mut txt).into())));
                    }
                    partes.push(x);
                }
                if !txt.is_empty() || partes.is_empty() {
                    partes.push(E::Lit(Lit::Cadena(txt.into())));
                }
                E::Concat(partes)
            }
            ("java/lang/invoke/LambdaMetafactory", n) => {
                let (Some(Constante::TipoMetodo(_)), Some(Constante::Asa(imp)), Some(Constante::TipoMetodo(inst))) = (d.args.first(), d.args.get(1), d.args.get(2)) else {
                    return self.no_din(d, a);
                };
                let Some(inst) = metodo_desc(inst) else { return self.no_din(d, a) };
                let mut extra = vec![];
                if n == "altMetafactory" {
                    if let Some(Constante::Lit(Lit::Int(f))) = d.args.get(3) {
                        if f & 1 != 0 {
                            extra.push(Tipo::clase("java/io/Serializable"));
                        }
                        if f & 2 != 0 {
                            for c in d.args.iter().skip(5) {
                                if let Constante::Lit(Lit::Clase(t)) = c {
                                    extra.push(t.clone());
                                }
                            }
                        }
                    }
                }
                let l = Lambda { interfaz: t.ret.clone(), metodo: d.nombre.clone(), impl_: imp.clone(), inst, capturas: std::mem::take(&mut a), extra, params: vec![], explicito: false, cuerpo: None };
                self.lambda(l)
            }
            ("java/lang/runtime/SwitchBootstraps", _) if a.len() == 2 => {
                // Se resuelve al reconocer el switch; si no, se expande.
                E::Din(d.clone(), a)
            }
            _ => self.no_din(d, a),
        }
    }

    fn no_din(&mut self, d: &Arc<Dinamica>, a: Vec<E>) -> E {
        if self.error.is_none() {
            let q = if let Asa::Metodo(_, m) = &d.arranque { format!("{}.{}", m.clase.nombre_clase().map(|s| s.to_string()).unwrap_or_default(), m.nombre) } else { String::new() };
            self.error = Some(format!("invokedynamic no representable en Java: {} con {q}", d.nombre));
        }
        E::Din(d.clone(), a)
    }

    fn lambda(&mut self, mut l: Lambda) -> E {
        let Asa::Metodo(k, m) = l.impl_.clone() else { return E::Lambda(Box::new(l)) };
        let propia = m.clase.nombre_clase() == Some(&self.c.nombre.0);
        if propia && self.prof < 12 {
            if let Some(mm) = self.c.metodo(&m.nombre, &m.desc).filter(|x| x.es(acc::SYNTHETIC)) {
                match self.cx.cuerpo(self.c, mm, self.prof + 1) {
                    Ok((mut cuerpo, vars)) => {
                        let off = self.vars.len() as u32;
                        desplazar(&mut cuerpo, off);
                        let mut params: HashMap<u32, u32> = HashMap::new();
                        for (i, v) in vars.into_iter().enumerate() {
                            if let Some(p) = v.param {
                                params.insert(p, off + i as u32);
                            }
                            self.vars.push(v);
                        }
                        let est = mm.es(acc::STATIC);
                        let mut capt = std::mem::take(&mut l.capturas);
                        if !est && !capt.is_empty() {
                            // `this` del cuerpo es el objeto capturado.
                            if capt.remove(0) != E::Este {
                                self.error = Some("lambda con receptor inesperado".into());
                            }
                        }
                        let nc = capt.len();
                        let defs = definiciones(&cuerpo);
                        for (i, e) in capt.into_iter().enumerate() {
                            let Some(p) = params.get(&(i as u32)).copied() else { continue };
                            if defs.contains_key(&p) {
                                self.error = Some("lambda que modifica una captura".into());
                            }
                            // Se sustituye después, cuando se sabe si la variable es efectivamente final.
                            self.vars[p as usize].param = None;
                            l.capturas.push(E::Asig(b(E::Var(p)), b(e)));
                        }
                        for i in nc..mm.tipo.args.len() {
                            let v = match params.get(&(i as u32)) {
                                Some(v) => *v,
                                None => nueva_var(self.vars, mm.tipo.args[i].clone(), None),
                            };
                            self.vars[v as usize].param = Some(u32::MAX);
                            l.params.push(v);
                        }
                        l.cuerpo = Some(cuerpo);
                        self.cx.usar(&self.c.nombre, &m.nombre, &m.desc);
                        return E::Lambda(Box::new(l));
                    }
                    Err(_) => {
                        // El método sintético se conserva y se llama desde la lambda.
                    }
                }
            }
        }
        let sintetico = propia && self.c.metodo(&m.nombre, &m.desc).is_some_and(|x| x.es(acc::SYNTHETIC));
        // Referencia a método, o llamada explícita si no hay sintaxis directa.
        let n_capt = l.capturas.len();
        let recep = !matches!(k, 6 | 8);
        let directa = match k {
            6 | 8 => n_capt == 0,
            _ => n_capt == 0 || n_capt == 1,
        };
        if directa && !(sintetico && n_capt > 0) {
            if let Some(o) = l.capturas.first_mut() {
                sin_no_nulo(o);
            }
            return E::Lambda(Box::new(l));
        }
        // (a, b) -> impl(capturas, a, b)
        let mut params = vec![];
        let mut args: Vec<E> = vec![];
        let mut capt = vec![];
        for e in std::mem::take(&mut l.capturas) {
            let t = if recep && args.is_empty() { m.clase.clone() } else { m.tipo.args.get(args.len() - recep as usize).cloned().unwrap_or(Tipo::objeto()) };
            if e == E::Este {
                args.push(e);
                continue;
            }
            let v = nueva_var(self.vars, t, None);
            capt.push(E::Asig(b(E::Var(v)), b(e)));
            args.push(E::Var(v));
        }
        for t in &l.inst.args {
            let v = nueva_var(self.vars, t.clone(), None);
            self.vars[v as usize].param = Some(u32::MAX);
            params.push(v);
            args.push(E::Var(v));
        }
        let llamada = match k {
            6 => E::Llamar(KLl::Estatica, None, m.clone(), args),
            8 => E::Nuevo(m.clone(), args),
            _ => {
                let o = args.remove(0);
                E::Llamar(if k == 7 { KLl::Especial } else { KLl::Virtual }, Some(b(o)), m.clone(), args)
            }
        };
        l.capturas = capt;
        l.params = params;
        l.cuerpo = Some(vec![if l.inst.ret == Tipo::Void { S::Expr(llamada) } else { S::Ret(Some(llamada)) }]);
        E::Lambda(Box::new(l))
    }

    /// Sustituye `Externa.access$NNN(…)` por su cuerpo si es una sola expresión.
    fn accesor(&mut self, m: &RefM, a: &[E]) -> Option<E> {
        if self.prof > 6 {
            return None;
        }
        let c = self.cx.clases.get(m.clase.nombre_clase()?)?;
        let mm = c.metodo(&m.nombre, &m.desc).filter(|m| m.es(acc::SYNTHETIC) && m.es(acc::STATIC))?;
        let (cuerpo, vars) = self.cx.cuerpo(c, mm, self.prof + 1).ok()?;
        let mut e = match &cuerpo[..] {
            [S::Ret(Some(e))] | [S::Expr(e)] => e.clone(),
            _ => return None,
        };
        // `super.m()` solo tiene sentido en su propia clase.
        let mut raro = false;
        let mut orden = vec![];
        e.todo(&mut |x| match x {
            E::Llamar(KLl::Especial, ..) | E::Lambda(_) | E::Switch(_) | E::Este | E::Crear(_) | E::Cond(..) | E::Y(..) | E::O(..) => raro = true,
            E::Var(v) => orden.push(*v),
            _ => {}
        });
        if raro {
            return None;
        }
        let ps: Vec<u32> = orden.iter().map(|v| vars.get(*v as usize).and_then(|v| v.param).unwrap_or(u32::MAX)).collect();
        let simples = a.iter().all(|e| matches!(e, E::Var(_) | E::Este | E::Lit(_)));
        let en_orden = ps.len() == a.len() && ps.iter().enumerate().all(|(i, p)| *p == i as u32);
        if !(en_orden || simples && ps.iter().all(|p| (*p as usize) < a.len())) {
            return None;
        }
        // Marca temporal para no confundir índices de las dos tablas de variables.
        e.todo_mut(&mut |x| {
            if let E::Var(v) = x {
                *v += 1 << 30;
            }
        });
        for (v, p) in orden.iter().zip(&ps) {
            let por = a[*p as usize].clone();
            e.cambiar_var(v + (1 << 30), &por);
        }
        self.cx.usar(&c.nombre, &m.nombre, &m.desc);
        Some(e)
    }

    // ---------------------------------------------------------------- sentencias

    fn sentencias(&mut self, v: &mut Vec<S>) {
        let raiz: *const Vec<S> = v;
        let _ = raiz;
        // Los usos se cuentan sobre el método completo.
        let mut n: HashMap<u32, u32> = HashMap::new();
        contar(v, &mut n);
        self.lista(v, &mut n);
    }

    fn lista(&mut self, v: &mut Vec<S>, n: &mut HashMap<u32, u32>) {
        for s in v.iter_mut() {
            s.bloques_mut(&mut |b| self.lista(b, n));
            s.exprs_mut(&mut |e| e.todo_mut(&mut |e| e.cuerpos_mut(&mut |b| self.lista(b, n))));
        }
        let mut i = 0;
        while i < v.len() {
            self.una(v, &mut i, n);
            i += 1;
        }
    }

    fn una(&mut self, v: &mut Vec<S>, i: &mut usize, n: &mut HashMap<u32, u32>) {
        let k = *i;
        // `i = 0; while (c) { …; i++ }` → for
        if let S::Mientras(_, _, d) | S::Para(_, _, _, _, d) = &v[k] {
            if k > 0 {
                if let S::Expr(E::Asig(l, _)) = &v[k - 1] {
                    if let E::Var(x) = **l {
                        let dentro = usos(&v[k..=k], x);
                        let total = n.get(&x).copied().unwrap_or(0);
                        let act = match &v[k] {
                            S::Para(_, ini, _, a, _) => (ini.is_empty() || ini.iter().all(|s| matches!(s, S::Expr(E::Asig(l, _)) if matches!(**l, E::Var(y) if self.vars[y as usize].tipo == self.vars[x as usize].tipo)))) && a.iter().any(|a| modifica(a, x)),
                            S::Mientras(e, c, _) => matches!(d.last(), Some(S::Expr(a)) if modifica(a, x)) && !usa_continue(d, *e) && c.cuenta(x) > 0 && d.len() > 1,
                            _ => false,
                        };
                        if act && total == dentro + 1 {
                            if let S::Mientras(e, c, d) = &mut v[k] {
                                let Some(S::Expr(a)) = d.pop() else { return };
                                v[k] = S::Para(*e, vec![], Some(std::mem::replace(c, E::Este)), vec![a], std::mem::take(d));
                            }
                            let ini = v.remove(k - 1);
                            if let S::Para(_, w, _, _, _) = &mut v[k - 1] {
                                w.insert(0, ini);
                            }
                            *i -= 1;
                            return self.una(v, i, n);
                        }
                    }
                }
            }
        }
        self.para_cada(v, i, n);
        let k = *i;
        match &mut v[k] {
            S::Si(c, a, d) if d.is_empty() && a.len() == 1 => {
                // assert
                let es = |e: &E| matches!(e, E::No(x) if matches!(&**x, E::Campo(None, f) if &*f.nombre == "$assertionsDisabled"));
                let cond = match &*c {
                    E::Y(x, y) if es(x) => Some(negar((**y).clone())),
                    c if es(c) => Some(E::bool(false)),
                    _ => None,
                };
                if let (Some(cond), S::Lanzar(E::Nuevo(m, args))) = (cond, &a[0]) {
                    if m.clase.es_clase("java/lang/AssertionError") && args.len() < 2 {
                        let msg = args.first().map(|e| con_tipo(e.clone(), &m.tipo.args[0]));
                        v[k] = S::Assert(cond, msg);
                    }
                } else if let (E::Y(x, y), true) = (&mut *c, true) {
                    // La condición puede estar asociada a la izquierda.
                    if let E::Y(x1, x2) = &mut **x {
                        if es(x1) {
                            let resto = E::Y(x2.clone(), y.clone());
                            *c = E::Y(x1.clone(), b(resto));
                            return self.una(v, i, n);
                        }
                    }
                }
            }
            S::Switch(..) => {
                self.switch_enum(&mut v[k]);
                if let Some(j) = self.switch_cadena(v, k, n) {
                    *i = j;
                }
            }
            S::Bucle(..) => {}
            _ => {}
        }
        let k = *i;
        self.switch_patron(v, k, n);
        self.switch_expr(v, k, n);
    }

    fn para_cada(&mut self, v: &mut Vec<S>, i: &mut usize, n: &mut HashMap<u32, u32>) {
        let k = *i;
        let total = |x: u32| n.get(&x).copied().unwrap_or(0);
        // Iterador
        let it = match &v[k] {
            S::Mientras(_, c, d) => (c, d),
            _ => {
                return self.para_arreglo(v, i, n);
            }
        };
        let (E::Llamar(KLl::Virtual, Some(o), hn, _), Some(S::Expr(E::Asig(l, r)))) = (it.0, it.1.first()) else { return };
        let (E::Var(x), E::Var(el)) = (&**o, &**l) else { return };
        let (x, el) = (*x, *el);
        if &*hn.nombre != "hasNext" || !hn.clase.es_clase("java/util/Iterator") || k == 0 || total(x) != 3 || x == el {
            return;
        }
        // next(), con conversión o desencajado encima.
        let mut nx = &**r;
        loop {
            nx = match nx {
                E::Cast(_, y) => y,
                E::Llamar(KLl::Virtual, Some(y), m, a) if a.is_empty() && m.clase.desencajar().is_some_and(|t| t == m.tipo.ret) && m.nombre.ends_with("Value") => y,
                _ => break,
            };
        }
        let es_next = matches!(nx, E::Llamar(KLl::Virtual, Some(y), m, _) if **y == E::Var(x) && &*m.nombre == "next" && m.clase.es_clase("java/util/Iterator"));
        if !es_next || usos(&it.1[..], el) != total(el) {
            return;
        }
        let S::Expr(E::Asig(l2, r2)) = &v[k - 1] else { return };
        let E::Llamar(KLl::Virtual, Some(col), m, _) = &**r2 else { return };
        if **l2 != E::Var(x) || &*m.nombre != "iterator" || &*m.desc != "()Ljava/util/Iterator;" {
            return;
        }
        let Some(cl) = m.clase.nombre_clase() else { return };
        if self.cx.mundo.subclase(cl, "java/lang/Iterable") != Some(true) {
            return;
        }
        let col = con_tipo((**col).clone(), &m.clase);
        self.cambiar_foreach(v, k, el, col);
        v.remove(k - 1);
        *i -= 1;
    }

    fn cambiar_foreach(&mut self, v: &mut [S], k: usize, el: u32, col: E) {
        let s = std::mem::replace(&mut v[k], S::Ret(None));
        let (e, mut d) = match s {
            S::Mientras(e, _, d) | S::Para(e, _, _, _, d) => (e, d),
            s => {
                v[k] = s;
                return;
            }
        };
        d.remove(0);
        self.vars[el as usize].temp = false;
        v[k] = S::ParaCada(e, el, col, d);
    }

    /// `for (T[] a = X, n = a.length, i = 0; i < n; i++) { v = a[i]; … }`
    fn para_arreglo(&mut self, v: &mut Vec<S>, i: &mut usize, n: &mut HashMap<u32, u32>) {
        let k = *i;
        let total = |x: u32| n.get(&x).copied().unwrap_or(0);
        let S::Para(_, ini, Some(E::Rel(Rel::Me, _, ci, cn)), act, d) = &v[k] else { return };
        let (E::Var(ix), [E::Inc(_, true, inc)]) = (&**ci, &act[..]) else { return };
        let Some(S::Expr(E::Asig(l, r))) = d.first() else { return };
        let E::Var(el) = **l else { return };
        let mut r = &**r;
        if let E::Conv(de, a, x) = r {
            if ensancha(de, a) {
                r = x;
            }
        }
        let E::Ind(ar, id) = r else { return };
        let E::Var(ar) = **ar else { return };
        if **id != E::Var(*ix) || **inc != E::Var(*ix) || total(*ix) != 4 || usos(d, el) != total(el) {
            return;
        }
        // Las definiciones pueden estar en la cabecera del for o delante.
        let mut defs: Vec<(usize, bool, &E, &E)> = vec![];
        for (j, s) in ini.iter().enumerate() {
            if let S::Expr(E::Asig(l, r)) = s {
                defs.push((j, true, l, r));
            }
        }
        for j in k.saturating_sub(2)..k {
            if let S::Expr(E::Asig(l, r)) = &v[j] {
                defs.push((j, false, l, r));
            }
        }
        let busca = |x: u32| defs.iter().find(|d| *d.2 == E::Var(x));
        let Some(di) = busca(*ix) else { return };
        if *di.3 != E::int(0) {
            return;
        }
        let Some(da) = busca(ar) else { return };
        let mut quita: Vec<(usize, bool)> = vec![(di.0, di.1), (da.0, da.1)];
        match &**cn {
            E::Var(ln) => {
                let Some(dn) = busca(*ln) else { return };
                if *dn.3 != E::Longitud(b(E::Var(ar))) || total(*ln) != 2 || total(ar) != 3 {
                    return;
                }
                quita.push((dn.0, dn.1));
            }
            E::Longitud(x) if **x == E::Var(ar) && total(ar) == 3 => {}
            _ => return,
        }
        // Todo lo que hay delante del for debe ser precisamente eso, y contiguo.
        let fuera: Vec<usize> = quita.iter().filter(|q| !q.1).map(|q| q.0).collect();
        if ini.len() != quita.iter().filter(|q| q.1).count() || (0..fuera.len()).any(|j| !fuera.contains(&(k - 1 - j))) {
            return;
        }
        let col = da.3.clone();
        self.cambiar_foreach(v, k, el, col);
        for _ in 0..fuera.len() {
            v.remove(k - fuera.len());
        }
        *i = k - fuera.len();
    }

    fn switch_enum(&mut self, s: &mut S) {
        let S::Switch(_, sel, cs) = s else { return };
        let E::Ind(t, o) = &*sel else { return };
        let (E::Campo(None, f), E::Llamar(_, Some(x), m, _)) = (&**t, &**o) else { return };
        if !(f.nombre.starts_with("$SwitchMap$") || f.nombre.starts_with("$EnumSwitchMapping$")) || &*m.nombre != "ordinal" {
            return;
        }
        let Some(mapa) = self.cx.mapa_enum(&f.clase, &f.nombre) else { return };
        let mut nuevas = vec![];
        for c in cs.iter() {
            let mut v = vec![];
            for e in &c.etiquetas {
                v.push(match e {
                    Etiqueta::Int(k) => match mapa.get(k) {
                        Some((c, n)) => Etiqueta::Enum(c.clone(), n.clone()),
                        None => return,
                    },
                    e => e.clone(),
                });
            }
            nuevas.push(v);
        }
        for (c, e) in cs.iter_mut().zip(nuevas) {
            c.etiquetas = e;
        }
        self.cx.usar(&f.clase, "", "");
        let x = (**x).clone();
        *sel = x;
    }

    /// Switch de cadenas: dos etapas, por `hashCode` y por índice.
    fn switch_cadena(&mut self, v: &mut Vec<S>, k: usize, n: &HashMap<u32, u32>) -> Option<usize> {
        let S::Switch(_, E::Llamar(_, Some(o), m, _), cs) = &v[k] else { return None };
        let E::Var(sv) = **o else { return None };
        if &*m.nombre != "hashCode" || !m.clase.es_cadena() || k + 1 >= v.len() || k < 2 {
            return None;
        }
        let S::Switch(_, E::Var(iv), cs2) = &v[k + 1] else { return None };
        let iv = *iv;
        let (S::Expr(E::Asig(l1, x)), S::Expr(E::Asig(l2, m1))) = (&v[k - 2], &v[k - 1]) else { return None };
        if **l1 != E::Var(sv) || **l2 != E::Var(iv) || **m1 != E::int(-1) {
            return None;
        }
        let mut mapa: HashMap<i32, Arc<[u16]>> = HashMap::new();
        fn leer(v: &[S], sv: u32, iv: u32, m: &mut HashMap<i32, Arc<[u16]>>) -> bool {
            for s in v {
                let S::Si(c, a, d) = s else { return false };
                let (neg, c) = if let E::No(c) = c { (true, &**c) } else { (false, c) };
                let E::Llamar(_, Some(o), me, args) = c else { return false };
                let (true, true, [E::Lit(Lit::Cadena(t))]) = (**o == E::Var(sv), &*me.nombre == "equals", &args[..]) else { return false };
                let (si, no) = if neg { (d, a) } else { (a, d) };
                let [S::Expr(E::Asig(l, k))] = &si[..] else { return false };
                let E::Lit(Lit::Int(k)) = **k else { return false };
                if **l != E::Var(iv) || m.insert(k, t.clone()).is_some() || !leer(no, sv, iv, m) {
                    return false;
                }
            }
            true
        }
        for c in cs {
            if c.cae || !leer(&c.cuerpo, sv, iv, &mut mapa) {
                return None;
            }
        }
        let cuenta = 1 + 1 + mapa.len() as u32;
        if n.get(&sv).copied() != Some(cuenta) || n.get(&iv).copied() != Some(cuenta) {
            return None;
        }
        if cs2.iter().flat_map(|c| &c.etiquetas).any(|e| matches!(e, Etiqueta::Int(k) if !mapa.contains_key(k))) {
            return None;
        }
        let x = (**x).clone();
        let S::Switch(_, sel, cs2) = &mut v[k + 1] else { return None };
        *sel = x;
        for e in cs2.iter_mut().flat_map(|c| &mut c.etiquetas) {
            if let Etiqueta::Int(k) = e {
                *e = Etiqueta::Cadena(mapa[k].clone());
            }
        }
        v.drain(k - 2..=k);
        Some(k - 2)
    }

    /// `switch` con patrones: `typeSwitch(sel, reinicio)`, en bucle si hay guardas.
    fn switch_patron(&mut self, v: &mut Vec<S>, k: usize, n: &HashMap<u32, u32>) {
        if k >= v.len() {
            return;
        }
        let (bucle, s) = match &v[k] {
            S::Bucle(h, d) if d.len() == 1 && matches!(d[0], S::Switch(..)) => (Some(*h), &d[0]),
            s @ S::Switch(..) => (None, s),
            _ => return,
        };
        let S::Switch(et, E::Din(d, a), cs) = s else { return };
        let r = self.patrones(v, k, bucle, *et, d, a, cs, n);
        if let Some((sel, casos, quitar)) = r {
            let mut casos = casos;
            if let Some(h) = bucle {
                for c in &mut casos {
                    cambiar(&mut c.cuerpo, &S::Break(h), &S::Break(*et));
                }
            }
            v[k] = S::Switch(*et, sel, casos);
            v.drain(k - quitar..k);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn patrones(&self, v: &[S], k: usize, bucle: Option<Et>, _et: Et, d: &Dinamica, a: &[E], cs: &[Caso], n: &HashMap<u32, u32>) -> Option<(E, Vec<Caso>, usize)> {
        let [sel, reinicio] = a else { return None };
        // sel$ = X; reinicio$ = 0; delante del switch.
        let mut quitar = 0;
        let (mut origen, mut rv) = (sel.clone(), None);
        if let E::Var(r) = reinicio {
            let S::Expr(E::Asig(l, z)) = v.get(k.checked_sub(1)?)? else { return None };
            if **l != E::Var(*r) || **z != E::int(0) {
                return None;
            }
            rv = Some(*r);
            quitar = 1;
        } else if *reinicio != E::int(0) {
            return None;
        }
        let mut sv = None;
        if let E::Var(s) = sel {
            sv = Some(*s);
            if let Some(S::Expr(E::Asig(l, x))) = k.checked_sub(1 + quitar).and_then(|j| v.get(j)) {
                if **l == E::Var(*s) {
                    origen = (**x).clone();
                    quitar += 1;
                }
            }
        }
        let externo = quitar > (rv.is_some() as usize);
        let mut con_nulo = false;
        let mut casos = vec![];
        let (mut usos_s, mut usos_r) = (0, 0);
        for c in cs {
            let mut cuerpo = c.cuerpo.clone();
            let mut etiquetas = vec![];
            let indices: Vec<i32> = c.etiquetas.iter().filter_map(|e| if let Etiqueta::Int(i) = e { Some(*i) } else { None }).collect();
            for e in &c.etiquetas {
                match e {
                    Etiqueta::Defecto => etiquetas.push(Etiqueta::Defecto),
                    Etiqueta::Int(-1) => {
                        con_nulo = true;
                        etiquetas.insert(0, Etiqueta::Nulo);
                    }
                    Etiqueta::Int(i) => {
                        let l = d.args.get(usize::try_from(*i).ok()?)?;
                        match l {
                            Constante::Lit(Lit::Clase(t)) => {
                                let t = t.clone();
                                let mut p = Patron::Tipo(t.clone());
                                let mut guarda = None;
                                if indices.len() == 1 && !c.cae {
                                    if let (Some(S::Expr(E::Asig(l, r))), Some(s)) = (cuerpo.first(), sv) {
                                        let r = if let E::Cast(t2, x) = &**r { if *t2 == t { &**x } else { return None } } else { &**r };
                                        if let (E::Var(b), true) = (&**l, *r == E::Var(s)) {
                                            if self.vars[*b as usize].declarado.as_ref().is_some_and(|x| *x != t && x.borrado() == t) {
                                                return None;
                                            }
                                            p = Patron::Var(t.clone(), *b);
                                            usos_s += 1;
                                            cuerpo.remove(0);
                                        }
                                    }
                                    if let (Some(r), Some(h)) = (rv, bucle) {
                                        let es_re = |x: &[S]| match x {
                                            [S::Expr(E::Asig(l, z))] => **l == E::Var(r) && **z == E::int(i + 1),
                                            [S::Expr(E::Asig(l, z)), S::Continue(c)] => **l == E::Var(r) && **z == E::int(i + 1) && *c == h,
                                            _ => false,
                                        };
                                        if let Some(S::Si(g, x, y)) = cuerpo.first() {
                                            let resto = &cuerpo[1..];
                                            if es_re(x) && y.is_empty() {
                                                guarda = Some(negar(g.clone()));
                                                cuerpo = resto.to_vec();
                                                usos_r += 1;
                                            } else if es_re(x) && resto.is_empty() {
                                                guarda = Some(negar(g.clone()));
                                                cuerpo = y.clone();
                                                usos_r += 1;
                                            } else if es_re(y) && resto.is_empty() || y.is_empty() && es_re(resto) {
                                                guarda = Some(g.clone());
                                                cuerpo = x.clone();
                                                usos_r += 1;
                                            }
                                        }
                                    }
                                }
                                etiquetas.push(Etiqueta::Patron(p, guarda));
                            }
                            Constante::Lit(Lit::Cadena(t)) => etiquetas.push(match enum_de(d) {
                                Some(c) => Etiqueta::Enum(c, String::from_utf16_lossy(t).into()),
                                None => Etiqueta::Cadena(t.clone()),
                            }),
                            Constante::Lit(Lit::Int(x)) => etiquetas.push(Etiqueta::Int(*x)),
                            _ => return None,
                        }
                    }
                    _ => return None,
                }
            }
            // Los nombres de patrón no pueden compartir caso con otros.
            if etiquetas.len() > 1 && etiquetas.iter().any(|e| matches!(e, Etiqueta::Patron(Patron::Var(..), _))) {
                return None;
            }
            if let Some(h) = bucle {
                if usa_continue(&cuerpo, h) || !no_sigue(&cuerpo) {
                    return None;
                }
            }
            casos.push(Caso { etiquetas, cuerpo, cae: c.cae });
        }
        // Las variables auxiliares no deben tener más usos.
        if let Some(r) = rv {
            if n.get(&r).copied().unwrap_or(0) != 2 + usos_r {
                return None;
            }
        }
        if let (Some(s), true) = (sv, externo) {
            if n.get(&s).copied().unwrap_or(0) != 2 + usos_s {
                return None;
            }
        }
        // Las etiquetas de tipo sin variable necesitan una: `case T _`.
        if !con_nulo {
            sin_no_nulo(&mut origen);
        }
        // Sin defecto, el switch original cubría todos los casos.
        for c in &mut casos {
            if c.etiquetas.contains(&Etiqueta::Defecto) && es_match_exception(&c.cuerpo) {
                c.etiquetas.retain(|e| *e != Etiqueta::Defecto);
            }
        }
        casos.retain(|c| !c.etiquetas.is_empty());
        // `case null, default`.
        for c in &mut casos {
            if c.etiquetas.contains(&Etiqueta::Defecto) {
                c.etiquetas.retain(|e| matches!(e, Etiqueta::Defecto | Etiqueta::Nulo));
            }
        }
        Some((origen, casos, quitar))
    }

    /// `switch` cuyos casos solo dan valor a un temporal: expresión `switch`.
    fn switch_expr(&mut self, v: &mut Vec<S>, k: usize, n: &mut HashMap<u32, u32>) {
        if k + 1 >= v.len() {
            return;
        }
        let S::Switch(et, _, cs) = &v[k] else { return };
        let et = *et;
        // Todos los caminos asignan la misma variable y salen, o lanzan.
        let mut var = None;
        fn finales(v: &[S], et: Et, var: &mut Option<u32>, n: &mut u32) -> bool {
            let Some(u) = v.last() else { return false };
            let (u, corte) = if *u == S::Break(et) && v.len() > 1 { (&v[v.len() - 2], v.len() - 2) } else { (u, v.len() - 1) };
            let _ = corte;
            match u {
                S::Expr(E::Asig(l, _)) => match **l {
                    E::Var(x) if var.is_none_or(|y| y == x) => {
                        *var = Some(x);
                        *n += 1;
                        true
                    }
                    _ => false,
                },
                S::Lanzar(_) => true,
                S::Si(_, a, b) => finales(a, et, var, n) && finales(b, et, var, n),
                _ => false,
            }
        }
        let mut asigna = 0;
        if !cs.iter().any(|c| c.etiquetas.contains(&Etiqueta::Defecto)) || cs.iter().any(|c| c.cae || !finales(&c.cuerpo, et, &mut var, &mut asigna)) {
            return;
        }
        let Some(x) = var else { return };
        let vx = &self.vars[x as usize];
        // Solo temporales de pila: así se sabe que el original era una expresión.
        if !vx.temp || n.get(&x).copied().unwrap_or(0) != asigna + 1 || usos(&v[k + 1..k + 2], x) != 1 {
            return;
        }
        // Un `break` intermedio al switch impediría la forma de expresión.
        let mut breaks = 0;
        cs.iter().for_each(|c| c.cuerpo.iter().for_each(|s| s.todo_s(&mut |s| breaks += (*s == S::Break(et)) as u32)));
        let mut saltos = false;
        cs.iter().for_each(|c| saltos |= busca_s(&c.cuerpo, &|s| matches!(s, S::Ret(_) | S::Continue(_)) || matches!(s, S::Break(e) if *e != et)));
        if saltos {
            return;
        }
        let tipo = vx.tipo.clone();
        // ¿La sentencia siguiente evalúa el temporal antes que nada?
        let mut primera = false;
        let mut hallada = false;
        v[k + 1].exprs(&mut |e| {
            if !hallada {
                let r = puede_llegar(e, x, &Ef { mesc: true, lanza: true, ..Default::default() }, &mut Ef::default(), false, &|_| false);
                if let Some(r) = r {
                    primera = r;
                    hallada = true;
                }
            }
        });
        if !primera || matches!(v[k + 1], S::Mientras(..) | S::Hacer(..) | S::Para(..)) {
            return;
        }
        let S::Switch(_, sel, mut cs) = v.remove(k) else { return };
        fn ceder(v: &mut Vec<S>, et: Et) {
            if v.last() == Some(&S::Break(et)) {
                v.pop();
            }
            match v.last_mut() {
                Some(S::Si(_, a, b)) => {
                    ceder(a, et);
                    ceder(b, et);
                }
                Some(s @ S::Expr(E::Asig(..))) => {
                    if let S::Expr(E::Asig(_, r)) = std::mem::replace(s, S::Ret(None)) {
                        *s = S::Yield(*r);
                    }
                }
                _ => {}
            }
        }
        cs.iter_mut().for_each(|c| ceder(&mut c.cuerpo, et));
        let e = E::Switch(Box::new(SwitchE { sel, casos: cs, tipo }));
        v[k].exprs_mut(&mut |y| y.cambiar_var(x, &e));
    }
}

fn cambiar(v: &mut [S], de: &S, a: &S) {
    for s in v {
        if s == de {
            *s = a.clone();
        } else {
            s.bloques_mut(&mut |b| cambiar(b, de, a));
        }
    }
}

pub fn es_match_exception(v: &[S]) -> bool {
    matches!(v, [S::Lanzar(E::Nuevo(m, a))] if (m.clase.es_clase("java/lang/MatchException") && a.iter().all(|e| *e == E::Lit(Lit::Nulo))) || m.clase.es_clase("java/lang/IncompatibleClassChangeError") && a.is_empty())
}

fn enum_de(d: &Dinamica) -> Option<Nom> {
    let Asa::Metodo(_, m) = &d.arranque else { return None };
    if &*m.nombre != "enumSwitch" {
        return None;
    }
    metodo_desc(&d.desc)?.args.first()?.nombre_clase().cloned()
}

/// Expande un `typeSwitch` que no se reconoció como `switch` con patrones.
pub fn expandir_type_switch(v: &mut [S], vars: &mut Vec<Var>) -> Result<(), String> {
    let mut err = None;
    v.iter_mut().for_each(|s| {
        s.todo_e_mut(&mut |e| {
            let E::Din(d, a) = e else { return };
            let [sel, r] = &a[..] else { return };
            if !matches!(r, E::Var(_) | E::Lit(_)) {
                err = Some("typeSwitch con índice complejo".to_string());
                return;
            }
            // El selector se evalúa una sola vez: si no es una variable, se guarda en su primera lectura.
            let (primera, s) = if matches!(sel, E::Var(_) | E::Este) {
                (sel.clone(), sel.clone())
            } else {
                let t = metodo_desc(&d.desc).and_then(|m| m.args.first().cloned()).unwrap_or_else(Tipo::objeto);
                let t = E::Var(nueva_var(vars, t, None));
                (E::Asig(b(t.clone()), b(sel.clone())), t)
            };
            let mut x = E::int(d.args.len() as i32);
            for (i, l) in d.args.iter().enumerate().rev() {
                let prueba = match l {
                    Constante::Lit(Lit::Clase(t)) => E::Es(b(s.clone()), Patron::Tipo(t.clone())),
                    Constante::Lit(Lit::Cadena(t)) => match enum_de(d) {
                        Some(c) => E::Rel(Rel::Ig, false, b(s.clone()), b(E::Campo(None, Arc::new(RefC { clase: c.clone(), nombre: String::from_utf16_lossy(t).into(), tipo: Tipo::clase(&c) })))),
                        None => {
                            let m = RefM { clase: Tipo::cadena(), nombre: "equals".into(), desc: "(Ljava/lang/Object;)Z".into(), tipo: DescM { args: vec![Tipo::objeto()], ret: Tipo::Bool }, interfaz: false };
                            E::Llamar(KLl::Virtual, Some(b(E::Lit(Lit::Cadena(t.clone())))), Arc::new(m), vec![s.clone()])
                        }
                    },
                    _ => {
                        err = Some("etiqueta de typeSwitch no representable".to_string());
                        return;
                    }
                };
                let prueba = if *r == E::int(0) { prueba } else { E::Y(b(E::Rel(Rel::MeI, false, b(r.clone()), b(E::int(i as i32)))), b(prueba)) };
                x = E::Cond(b(prueba), b(E::int(i as i32)), b(x));
            }
            *e = E::Cond(b(E::Rel(Rel::Ig, false, b(primera), b(E::Lit(Lit::Nulo)))), b(E::int(-1)), b(x));
        })
    });
    err.map_or(Ok(()), Err)
}

fn const_dinamica(d: &Dinamica) -> Option<E> {
    let Asa::Metodo(_, m) = &d.arranque else { return None };
    let clase = m.clase.nombre_clase()?;
    if &**clase != "java/lang/invoke/ConstantBootstraps" {
        return None;
    }
    let t = tipo_desc(&d.desc)?;
    match &*m.nombre {
        "nullConstant" => Some(E::Lit(Lit::Nulo)),
        "primitiveClass" => Some(E::Lit(Lit::Clase(tipo_desc(&d.nombre)?))),
        "enumConstant" => Some(E::Campo(None, Arc::new(RefC { clase: t.nombre_clase()?.clone(), nombre: d.nombre.clone(), tipo: t }))),
        "getStaticFinal" if d.args.is_empty() => Some(E::Campo(None, Arc::new(RefC { clase: t.nombre_clase()?.clone(), nombre: d.nombre.clone(), tipo: t }))),
        "invoke" => {
            // javac: `Boolean.TRUE`/`FALSE` y similares.
            let Some(Constante::Asa(Asa::Metodo(6, m))) = d.args.first() else { return None };
            let mut a = vec![];
            for c in &d.args[1..] {
                a.push(match c {
                    Constante::Lit(l) => E::Lit(l.clone()),
                    Constante::Dinamica(d) => const_dinamica(d)?,
                    _ => return None,
                });
            }
            Some(E::Llamar(KLl::Estatica, None, m.clone(), a))
        }
        _ => None,
    }
}

/// Exige que el tipo estático de `e` sea `t` (se resuelve al comprobar tipos).
pub fn con_tipo(e: E, t: &Tipo) -> E {
    match (&e, t) {
        (E::Lit(Lit::Int(v)), Tipo::Char) => E::Lit(Lit::Char(*v as u16)),
        (E::Lit(Lit::Int(v)), Tipo::Bool) => E::bool(*v != 0),
        (E::Lit(Lit::Cadena(_)), _) => e,
        _ => E::Conv(t.clone(), t.clone(), b(e)),
    }
}

pub fn ensancha(de: &Tipo, a: &Tipo) -> bool {
    let n = |t: &Tipo| match t {
        Tipo::Byte => 1,
        Tipo::Short => 2,
        Tipo::Char => 2,
        Tipo::Int => 3,
        Tipo::Long => 4,
        Tipo::Float => 5,
        Tipo::Double => 6,
        _ => 0,
    };
    let (x, y) = (n(de), n(a));
    x > 0 && y > x && *a != Tipo::Char
}

fn modifica(e: &E, x: u32) -> bool {
    matches!(e, E::Asig(l, _) | E::AsigOp(_, l, _) | E::Inc(_, _, l) if **l == E::Var(x))
}

/// `new StringBuilder().append(a).append(b)` → partes en orden inverso.
fn cadena_sb(e: &E, partes: &mut Vec<E>) -> bool {
    let mut e = e;
    for _ in 0..5000 {
        match e {
            E::Llamar(KLl::Virtual, Some(o), m, a) if &*m.nombre == "append" && a.len() == 1 && m.clase.es_clase("java/lang/StringBuilder") => {
                let t = &m.tipo.args[0];
                if matches!(t, Tipo::Arreglo(_)) || t.es_clase("java/lang/CharSequence") || t.es_clase("java/lang/StringBuffer") {
                    return false;
                }
                partes.push(con_tipo(a[0].clone(), t));
                e = o;
            }
            E::Nuevo(m, a) if m.clase.es_clase("java/lang/StringBuilder") => return a.is_empty(),
            _ => return false,
        }
    }
    false
}

pub fn contar(v: &[S], n: &mut HashMap<u32, u32>) {
    v.iter().for_each(|s| {
        s.todo_e(&mut |e| if let E::Var(x) = e { *n.entry(*x).or_default() += 1 });
        s.todo_s(&mut |s| match s {
            S::Decl(x, _) | S::ParaCada(_, x, _, _) => *n.entry(*x).or_default() += 1,
            S::Try(r, _, k, _) => {
                r.iter().for_each(|r| *n.entry(r.var).or_default() += 1);
                k.iter().filter_map(|k| k.var).for_each(|x| *n.entry(x).or_default() += 1);
            }
            _ => {}
        });
    });
}

pub fn desplazar(v: &mut [S], off: u32) {
    fn pat(p: &mut Patron, off: u32) {
        match p {
            Patron::Var(_, x) => *x += off,
            _ => {}
        }
    }
    fn sent(v: &mut [S], off: u32) {
        for s in v {
            match s {
                S::Decl(x, _) | S::ParaCada(_, x, _, _) => *x += off,
                S::Try(r, _, k, _) => {
                    r.iter_mut().for_each(|r| r.var += off);
                    k.iter_mut().filter_map(|k| k.var.as_mut()).for_each(|x| *x += off);
                }
                S::Switch(_, _, cs) => {
                    for e in cs.iter_mut().flat_map(|c| &mut c.etiquetas) {
                        if let Etiqueta::Patron(p, _) = e {
                            pat(p, off);
                        }
                    }
                }
                _ => {}
            }
            s.bloques_mut(&mut |b| sent(b, off));
        }
    }
    sent(v, off);
    for s in v {
        s.todo_e_mut(&mut |e| match e {
            E::Var(x) => *x += off,
            E::Es(_, p) => pat(p, off),
            E::Lambda(l) => {
                l.params.iter_mut().for_each(|x| *x += off);
                if let Some(c) = &mut l.cuerpo {
                    sent(c, off);
                }
            }
            E::Switch(s) => {
                for c in &mut s.casos {
                    for e in &mut c.etiquetas {
                        if let Etiqueta::Patron(p, _) = e {
                            pat(p, off);
                        }
                    }
                    sent(&mut c.cuerpo, off);
                }
            }
            _ => {}
        });
    }
}

/// Sustituye las capturas de lambdas y clases locales por la variable externa si es efectivamente final;
/// si no, crea una copia `final` delante de la sentencia.
pub fn capturas(v: &mut Vec<S>, vars: &mut Vec<Var>) -> Result<(), String> {
    let mut mal = false;
    // Un número fijo de pasadas basta para capturas en cadena (lambda dentro de lambda).
    for _ in 0..12 {
        let defs = definiciones(v);
        let ef = |x: u32, vars: &[Var]| defs.get(&x).copied().unwrap_or(0) + (vars[x as usize].param.is_some()) as u32 <= 1;
        let mut cambios: Vec<(u32, E)> = vec![];
        let mut copias = false;
        captura_lista(v, vars, &ef, &mut cambios, &mut copias, &mut mal);
        if mal {
            return Err("captura de una variable que cambia en la misma sentencia".into());
        }
        if cambios.is_empty() && !copias {
            break;
        }
        // Resuelve cadenas p → q → r.
        let mapa: HashMap<u32, E> = cambios.into_iter().collect();
        let fin = |x: u32| {
            let mut e = mapa.get(&x).cloned();
            for _ in 0..20 {
                match &e {
                    Some(E::Var(y)) if mapa.contains_key(y) => e = mapa.get(y).cloned(),
                    _ => break,
                }
            }
            e
        };
        v.iter_mut().for_each(|s| {
            s.todo_e_mut(&mut |e| {
                if let E::Var(x) = e {
                    if let Some(n) = fin(*x) {
                        *e = n;
                    }
                }
            })
        });
    }
    Ok(())
}

/// ¿Lo que la sentencia evalúa antes de la lambda ni tiene efectos ni depende de ellos? Entonces lo capturado
/// se puede calcular delante.
fn adelantable(s: &S) -> bool {
    // `None`: sin lambda, y no se puede cruzar; `Some(false)`: inerte; `Some(true)`: ha llegado a la lambda.
    fn mira(e: &E) -> Option<bool> {
        match e {
            E::Lambda(_) => Some(true),
            E::Este | E::EsteDe(_) | E::Lit(_) | E::Var(_) => Some(false),
            // Sus capturas van delante; el resto de argumentos, después.
            E::Crear(k) if k.externo.is_none() && k.args.iter().all(|a| mira(a) == Some(false)) => Some(true),
            E::Llamar(..) | E::Nuevo(..) | E::Asig(..) | E::Cast(..) => {
                let mut r = Some(false);
                e.hijos(&mut |h| {
                    if r == Some(false) {
                        r = mira(h);
                    }
                });
                // La operación en sí ocurre después de sus operandos.
                if r == Some(true) { r } else if matches!(e, E::Cast(..)) { r } else { None }
            }
            _ => None,
        }
    }
    match s {
        S::Expr(e) | S::Ret(Some(e)) | S::Lanzar(e) => mira(e) == Some(true),
        _ => false,
    }
}

fn captura_lista(v: &mut Vec<S>, vars: &mut Vec<Var>, ef: &dyn Fn(u32, &[Var]) -> bool, cambios: &mut Vec<(u32, E)>, copias: &mut bool, mal: &mut bool) {
    let mut i = 0;
    while i < v.len() {
        let mut previas: Vec<S> = vec![];
        v[i].bloques_mut(&mut |b| captura_lista(b, vars, ef, cambios, copias, mal));
        // Los cuerpos anidados primero: sus copias van dentro de ellos, no delante de esta sentencia.
        v[i].exprs_mut(&mut |e| e.todo_mut(&mut |e| e.cuerpos_mut(&mut |c| captura_lista(c, vars, ef, cambios, copias, mal))));
        v[i].exprs_mut(&mut |e| {
            e.todo_mut(&mut |e| {
                match e {
                    E::Lambda(l) => {
                        l.capturas.retain_mut(|c| {
                            let E::Asig(p, x) = c else { return true };
                            let E::Var(p) = **p else { return true };
                            match &**x {
                                E::Var(y) if ef(*y, vars) => {
                                    if vars[*y as usize].nombre.is_none() {
                                        vars[*y as usize].nombre = vars[p as usize].nombre.clone();
                                    }
                                    cambios.push((p, E::Var(*y)));
                                }
                                E::Este | E::Lit(_) => cambios.push((p, (**x).clone())),
                                _ => {
                                    *copias = true;
                                    vars[p as usize].param = None;
                                    previas.push(S::Expr(E::Asig(b(E::Var(p)), x.clone())));
                                }
                            }
                            false
                        });
                    }
                    E::Crear(c) => {
                        for ((n, x), tc) in c.capt.iter_mut().zip(&c.tcapt) {
                            let t = match x {
                                E::Var(y) if ef(*y, vars) => {
                                    if vars[*y as usize].nombre.is_none() {
                                        vars[*y as usize].nombre = n.strip_prefix("val$").map(|s| s.into());
                                    }
                                    continue;
                                }
                                E::Este | E::Lit(_) | E::Campo(..) => continue,
                                E::Var(y) => vars[*y as usize].tipo.clone(),
                                _ => tc.clone(),
                            };
                            *copias = true;
                            let p = nueva_var(vars, t, n.strip_prefix("val$").map(|s| s.into()));
                            let viejo = std::mem::replace(x, E::Var(p));
                            previas.push(S::Expr(E::Asig(b(E::Var(p)), b(viejo))));
                        }
                    }
                    _ => {}
                }
            })
        });
        let n = previas.len();
        if n > 0 {
            // La copia se hace antes de la sentencia: no debe repetirse ni cambiar dentro de ella.
            *mal |= matches!(v[i], S::Mientras(..) | S::Hacer(..) | S::Para(..));
            // Si la copia tiene efectos, no puede adelantarse a lo que la sentencia evalúa antes.
            let directa = match &v[i] {
                S::Ret(Some(E::Lambda(_))) | S::Expr(E::Lambda(_)) => true,
                S::Expr(E::Asig(l, r)) => matches!((&**l, &**r), (E::Var(_), E::Lambda(_))),
                _ => false,
            };
            let asigna = previas.iter().any(|p| {
                let mut n = 0;
                p.todo_e(&mut |e| n += matches!(e, E::Asig(l, _) if matches!(**l, E::Var(_))) as u32 + matches!(e, E::Inc(..) | E::AsigOp(..)) as u32);
                n > 1
            });
            let directa = directa || !asigna && adelantable(&v[i]);
            *mal |= !directa && previas.iter().any(|p| matches!(p, S::Expr(E::Asig(_, r)) if !efectos(r).pura()));
            let d = definiciones(&v[i..=i]);
            *mal |= previas.iter().any(|p| matches!(p, S::Expr(E::Asig(_, r)) if matches!(**r, E::Var(y) if d.contains_key(&y))));
        }
        v.splice(i..i, previas);
        i += n + 1;
    }
}

/// Tabla `$SwitchMap$…` de una clase sintética: índice → constante.
pub fn mapa_enum(c: &Clase, campo: &str) -> Option<HashMap<i32, (Nom, Nom)>> {
    let m = c.metodo("<clinit>", "()V")?;
    let ir = crate::metodo::a_ir(m).ok()?;
    let mut mapa = HashMap::new();
    let (mut cte, mut tabla, mut enu) = (None, None, None);
    let mut dst: HashMap<u32, Nom> = HashMap::new();
    // Kotlin llena la tabla antes de guardarla en su campo.
    let mut sueltas: Vec<(i32, (Nom, Nom))> = vec![];
    let mut orden: Vec<usize> = (0..ir.bloques.len()).collect();
    orden.sort_by_key(|b| ir.bloques[*b].pos);
    for b in orden {
        for i in &ir.bloques[b].insts {
            match &i.op {
                Op::CampoLee(f, true) => {
                    if matches!(f.tipo, Tipo::Arreglo(_)) {
                        tabla = Some(f.nombre.clone());
                        if let Some(d) = i.dst {
                            dst.insert(d, f.nombre.clone());
                        }
                    } else {
                        enu = Some((f.clase.clone(), f.nombre.clone()));
                    }
                }
                Op::CampoEsc(f, true) => {
                    let v = std::mem::take(&mut sueltas);
                    if &*f.nombre == campo {
                        mapa.extend(v);
                    }
                    if let Some(a) = i.args.first().filter(|_| c.dex) {
                        dst.insert(*a, f.nombre.clone());
                    }
                }
                Op::NuevoArr(_) => {
                    if let Some(d) = i.dst {
                        dst.remove(&d);
                    }
                }
                Op::Const(Lit::Int(v)) => cte = Some(*v),
                Op::ConstAmb(v, false) => cte = Some(*v as i32),
                Op::ArrEsc(_) => {
                    let t = if c.dex { i.args.first().and_then(|a| dst.get(a)).cloned().or(tabla.clone()) } else { tabla.clone() };
                    if let (Some(k), Some(e)) = (cte, enu.clone()) {
                        match t.as_deref() {
                            Some(t) if t == campo => {
                                mapa.insert(k, e);
                            }
                            Some(_) => {}
                            None => sueltas.push((k, e)),
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if mapa.is_empty() { None } else { Some(mapa) }
}

/// Conjunto de variables que aparecen en `v` (incluidas lambdas).
pub fn aparecen(v: &[S], o: &mut HashSet<u32>) {
    let mut n = HashMap::new();
    contar(v, &mut n);
    o.extend(n.into_keys());
}
