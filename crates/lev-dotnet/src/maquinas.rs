//! Reconstrucción de iteradores y métodos asíncronos a partir de sus máquinas de estados.

use crate::ir::*;
use crate::importar::Ctx;
use crate::meta::t;
use crate::metodo::Global;
use crate::modulo::{Modulo, RefMetodo};
use crate::tipos::*;
use std::collections::HashMap;
use std::sync::Arc;

/// Un bloque `return v` al que solo se llega con `v` recién asignada se repite en cada origen.
pub fn duplicar_retornos(f: &mut Func) {
    let n = f.bloques.len();
    for r in 0..n {
        let b = &f.bloques[r];
        if !b.vivo {
            continue;
        }
        // Forma tras importar: `t = v; ret t` o `ret` a secas.
        let propia = |v: V| matches!(f.vars[v as usize].clase, ClaseVar::Local(_) | ClaseVar::Pila) && v as usize >= f.n_params;
        let v = match (&b.term, b.sents.as_slice()) {
            (Term::Ret(Some(e)), []) => match e.es_var() {
                Some(v) if propia(v) => v,
                _ => continue,
            },
            (Term::Ret(Some(e)), [Sent::Expr(Expr { k: K::Asig(l, x), .. })]) if e.es_var().is_some() && e.es_var() == l.es_var() => match x.es_var() {
                Some(v) if propia(v) => v,
                _ => continue,
            },
            _ => continue,
        };
        // Solo si `v` se lee únicamente aquí.
        let mut usos = 0;
        f.cada_expr(&mut |e| {
            e.recorrer(&mut |x| match &x.k {
                K::Var(w) if *w == v => usos += 1,
                K::DirVar(w) if *w == v => usos += 1000,
                K::Asig(l, _) if l.es_var() == Some(v) => usos -= 1,
                _ => {}
            })
        });
        if usos != 1 {
            continue;
        }
        let (sents, term, rr) = (b.sents.clone(), b.term.clone(), b.region);
        for p in 0..n {
            if p == r || !f.bloques[p].vivo || !matches!(f.bloques[p].term, Term::Ir(d) if d as usize == r) {
                continue;
            }
            // El valor debe asignarse al final del propio bloque; si se cruza un `finally`, este no puede tocarlo
            // porque la variable solo se lee en el retorno.
            let asigna = matches!(f.bloques[p].sents.last(), Some(Sent::Expr(Expr { k: K::Asig(l, _), .. })) if l.es_var() == Some(v));
            let define_fin = f.bloques.iter().any(|b| b.vivo && b.region != rr && dentro_finally(f, b.region) && b.sents.iter().any(|s| matches!(s, Sent::Expr(Expr { k: K::Asig(l, _), .. }) if l.es_var() == Some(v))));
            if !asigna || define_fin {
                continue;
            }
            let mut s = sents.clone();
            let mut tm = term.clone();
            if s.is_empty() {
                f.bloques[p].term = tm;
                continue;
            }
            let t = f.nueva_var(ClaseVar::Pila, f.ret.clone());
            if let Sent::Expr(Expr { k: K::Asig(l, _), .. }) = &mut s[0] {
                l.k = K::Var(t);
            }
            if let Term::Ret(Some(e)) = &mut tm {
                e.k = K::Var(t);
            }
            f.bloques[p].sents.extend(s);
            f.bloques[p].term = tm;
        }
    }
    f.podar();
}

fn dentro_finally(f: &Func, mut r: u32) -> bool {
    while r != 0 {
        if let ClaseRegion::Man(i, j) = f.regiones[r as usize].clase {
            if f.intentos[i as usize].mans[j as usize].clase != ClaseMan::Captura {
                return true;
            }
        }
        r = f.regiones[r as usize].padre;
    }
    false
}

type Hecha = (Func, Vec<Sent>, bool, bool);

#[derive(Clone, Copy, PartialEq, Debug)]
enum Clase {
    Iterador,
    Asinc,
    AsincIter,
}

fn clase(m: &Modulo, fila: u32) -> Option<Clase> {
    let a = |n| m.tiene_attr(t::METHOD, fila, n);
    if a("AsyncStateMachineAttribute") {
        Some(Clase::Asinc)
    } else if a("IteratorStateMachineAttribute") {
        Some(Clase::Iterador)
    } else if a("AsyncIteratorStateMachineAttribute") {
        Some(Clase::AsincIter)
    } else {
        None
    }
}

/// Si el método arranca una máquina de estados, su cuerpo original.
pub fn reconstruir(g: &Global, c: &Ctx, fila: u32) -> Option<Result<Hecha, String>> {
    let k = clase(g.m, fila)?;
    Some(rehacer(g, c, fila, k))
}

type R<T> = Result<T, String>;

fn asignada(s: &Sent) -> Option<(V, &Expr)> {
    match s {
        Sent::Expr(Expr { k: K::Asig(l, e), .. }) => l.es_var().map(|v| (v, &**e)),
        _ => None,
    }
}
/// Llamada al constructor de la tarea (`AsyncTaskMethodBuilder` y similares) o a sus esperas.
fn de_constructor(m: &RefMetodo) -> bool {
    m.decl.nom().is_some_and(|n| n.nombre.contains("MethodBuilder") || n.nombre.starts_with("ManualResetValueTaskSourceCore"))
}
fn llamada<'e>(s: &'e Sent, nombres: &[&str]) -> Option<(&'e RefMetodo, &'e [Expr])> {
    let e = match s {
        Sent::Expr(Expr { k: K::Asig(_, e), .. }) => e,
        Sent::Expr(e) => e,
        _ => return None,
    };
    match &e.k {
        K::Llamar { m, args, .. } if nombres.contains(&&*m.nombre) => Some((m, args)),
        _ => None,
    }
}

struct Maq<'g, 'x, 'a> {
    g: &'g Global<'x, 'a>,
    f: Func,
    /// Variable que representa a la propia máquina.
    sm: V,
    d: u32,
    campos: HashMap<u32, V>,
    estado: V,
    clase: Clase,
}

fn rehacer(g: &Global, c: &Ctx, fila: u32, clase: Clase) -> R<Hecha> {
    let m = g.m;
    let mut arranque = crate::importar::importar(c, fila, &crate::metodo::cuerpo_il(m, fila)?)?;
    arranque.desenredar();
    // Tipo de la máquina, con la instanciación que usa el arranque.
    let mut tsm: Option<Tipo> = None;
    let es_sm = |x: &Tipo| x.nom().is_some_and(|n| n.def != 0 && (n.nombre.contains(">d") || n.nombre.starts_with("VB$StateMachine")) && m.metodos_de(n.def).any(|f| m.meta.texto(t::METHOD, f, 3).ends_with("MoveNext")));
    for v in &arranque.vars {
        if es_sm(&v.t) {
            tsm.get_or_insert_with(|| v.t.clone());
        }
    }
    arranque.cada_expr(&mut |e| {
        e.recorrer(&mut |x| {
            if es_sm(&x.t) {
                tsm.get_or_insert_with(|| x.t.clone());
            }
        })
    });
    let tsm = tsm.ok_or("no se halla el tipo de la máquina")?;
    let d = tsm.nom().unwrap().def;
    let mover = m
        .metodos_de(d)
        .find(|f| {
            let n = m.meta.texto(t::METHOD, *f, 3);
            m.meta.celda(t::METHOD, *f, 0) != 0 && (n == "MoveNext" || n.ends_with(".MoveNext"))
        })
        .ok_or("la máquina no tiene MoveNext")?;
    let campo = |n: &str| m.campos_de(d).find(|f| m.meta.texto(t::FIELD, *f, 1) == n);
    // Campos que el arranque rellena con parámetros.
    let mut de_param: HashMap<u32, V> = HashMap::new();
    for b in arranque.bloques.iter().filter(|b| b.vivo) {
        for s in &b.sents {
            let Sent::Expr(Expr { k: K::Asig(l, e), .. }) = s else { continue };
            let K::Campo(Some(_), f) = &l.k else { continue };
            if f.def == 0 || m.duenio_campo[f.def as usize] != d {
                continue;
            }
            let v = match &e.k {
                K::Var(v) => *v,
                K::Deref(x) => match x.k {
                    K::Var(v) if arranque.vars[v as usize].clase == ClaseVar::This => v,
                    _ => continue,
                },
                _ => continue,
            };
            if v as usize >= arranque.n_params {
                continue;
            }
            de_param.insert(f.def, v);
            if let Some(n) = f.nombre.strip_prefix("$P_") {
                // Lo mismo en VB.
                if let Some(x) = m.campos_de(d).find(|x| m.meta.texto(t::FIELD, *x, 1).strip_prefix("$VB$Local_") == Some(n)) {
                    de_param.insert(x, v);
                }
            }
            if let Some(n) = f.nombre.strip_prefix("<>3__") {
                // `<>3__x` guarda el argumento; el cuerpo trabaja con `x`.
                let n2 = if n.starts_with('<') { campo(n) } else { campo(n) };
                if let Some(x) = n2 {
                    de_param.insert(x, v);
                }
            }
        }
    }
    let cm = Ctx { m, targs: tsm.args().to_vec(), margs: vec![] };
    let mut f = crate::importar::importar(&cm, mover, &crate::metodo::cuerpo_il(m, mover)?)?;
    let opacas = f.desenredar();
    f.propagar_fijos();
    f.cada_expr_mut(&mut |e| e.recorrer_mut(&mut |x| crate::iniciales::sobre_datos(m, x)));
    // Variables: las del método original y detrás las de MoveNext.
    let np = arranque.n_params as V;
    let mut vars: Vec<Var> = arranque.vars.into_iter().take(np as usize).collect();
    vars.append(&mut f.vars);
    f.vars = vars;
    f.n_params = np as usize;
    f.ret = arranque.ret;
    let sm = np;
    f.vars[sm as usize].clase = ClaseVar::Pila;
    for b in &mut f.bloques {
        cada_var_mut(&mut b.sents, &mut |v| *v += np);
        if let Some(e) = b.term.expr_mut() {
            e.recorrer_mut(&mut |x| {
                if let K::Var(v) | K::DirVar(v) = &mut x.k {
                    *v += np
                }
            });
        }
    }
    for i in &mut f.intentos {
        for h in &mut i.mans {
            if let Some(v) = &mut h.var {
                *v += np
            }
        }
    }
    let estado_f = m.campos_de(d).find(|f| matches!(m.meta.texto(t::FIELD, *f, 1), "<>1__state" | "$State")).ok_or("la máquina no tiene campo de estado")?;
    let estado = f.nueva_var(ClaseVar::Pila, Tipo::I4);
    let mut campos: HashMap<u32, V> = HashMap::new();
    campos.insert(estado_f, estado);
    let mut q = Maq { g, f, sm, d, campos, estado, clase };
    q.escalar(&de_param)?;
    q.disolver_guardia()?;
    q.suspensiones()?;
    q.finales()?;
    q.f.podar();
    q.podar_estados()?;
    if clase == Clase::Iterador {
        q.finallys()?;
    }
    q.limpiar()?;
    let Maq { mut f, .. } = q;
    f.opacas = opacas;
    if clase == Clase::Asinc {
        duplicar_retornos(&mut f);
    }
    crate::metodo::preparar(g, &mut f, false)?;
    let v = crate::estructura::estructurar(&mut f)?;
    Ok((f, v, clase != Clase::Iterador, clase != Clase::Asinc))
}

impl Maq<'_, '_, '_> {
    /// ¿La llamada entrega el resultado de esta máquina, y no el de otro objeto del programa?
    fn es_entrega(&self, x: (&RefMetodo, &[Expr])) -> bool {
        let campo = |v: V| self.campos.iter().any(|c| *c.1 == v && matches!(self.nombre_campo(*c.0), "<>t__builder" | "<>v__promiseOfValueOrEnd" | "$Builder"));
        let Some(r) = x.1.first() else { return false };
        match &r.k {
            K::DirVar(v) => campo(*v),
            K::Var(v) => self.f.bloques.iter().filter(|b| b.vivo).flat_map(|b| &b.sents).filter_map(asignada).any(|(w, e)| w == *v && matches!(e.k, K::DirVar(x) if campo(x))),
            _ => false,
        }
    }

    fn nombre_campo(&self, f: u32) -> &str {
        self.g.m.meta.texto(t::FIELD, f, 1)
    }

    /// Los campos de la máquina pasan a ser variables.
    fn escalar(&mut self, de_param: &HashMap<u32, V>) -> R<()> {
        let m = self.g.m;
        let mut faltan: Vec<(u32, Tipo)> = Vec::new();
        let sm = self.sm;
        let mut ajeno = false;
        self.f.cada_expr(&mut |e| {
            e.recorrer(&mut |x| {
                if let K::Campo(Some(o), f) | K::DirCampo(Some(o), f) = &x.k {
                    if o.es_var() == Some(sm) && f.def == 0 {
                        ajeno = true;
                    } else if o.es_var() == Some(sm) && !faltan.iter().any(|y| y.0 == f.def) {
                        faltan.push((f.def, f.tipo.limpio()));
                    }
                }
            })
        });
        if ajeno {
            return Err("campo desconocido en la máquina".into());
        }
        faltan.sort_by_key(|x| x.0);
        for (f, ti) in faltan {
            if m.duenio_campo[f as usize] != self.d {
                return Err("campo ajeno en la máquina".into());
            }
            if self.campos.contains_key(&f) {
                continue;
            }
            if let Some(p) = de_param.get(&f) {
                self.campos.insert(f, *p);
                continue;
            }
            let n = self.nombre_campo(f).to_string();
            let nombre = crate::clausuras::nombre_alzado(&n);
            let v = self.f.nueva_var(if nombre.is_some() { ClaseVar::Local(u32::MAX) } else { ClaseVar::Pila }, ti);
            self.f.vars[v as usize].nombre = nombre;
            self.f.vars[v as usize].ini = true;
            self.campos.insert(f, v);
        }
        let campos = &self.campos;
        let this_ref: Vec<bool> = self.f.vars.iter().map(|v| v.clase == ClaseVar::This && v.t.es_ref()).collect();
        self.f.cada_expr_mut(&mut |e| {
            e.recorrer_mut(&mut |x| {
                let nuevo = match &x.k {
                    K::Campo(Some(o), f) if o.es_var() == Some(sm) => {
                        let v = campos[&f.def];
                        // `this` de una estructura: su valor es lo apuntado.
                        if this_ref[v as usize] { K::Deref(Box::new(Expr::var(v, Tipo::Ref(Arc::new(x.t.clone()))))) } else { K::Var(v) }
                    }
                    K::DirCampo(Some(o), f) if o.es_var() == Some(sm) => {
                        let v = campos[&f.def];
                        if this_ref[v as usize] { K::Var(v) } else { K::DirVar(v) }
                    }
                    _ => return,
                };
                x.k = nuevo;
            })
        });
        Ok(())
    }

    /// Quita el `try` que envuelve todo el cuerpo (entrega de la excepción o limpieza del iterador).
    fn disolver_guardia(&mut self) -> R<()> {
        let asinc = self.clase != Clase::Iterador;
        let quiere: &[&str] = if self.clase == Clase::Iterador { &["System.IDisposable.Dispose", "Dispose"] } else { &["SetException"] };
        let mut hallado = None;
        for (i, it) in self.f.intentos.iter().enumerate() {
            let r = &self.f.regiones[it.region as usize];
            if r.padre != 0 || it.mans.len() != 1 {
                continue;
            }
            if self.clase == Clase::Iterador && it.mans[0].clase != ClaseMan::Fallo {
                continue;
            }
            let man = it.mans[0].region;
            if self.f.bloques.iter().any(|b| b.region == man && b.sents.iter().any(|s| llamada(s, quiere).is_some_and(|x| !asinc || self.es_entrega(x)))) {
                hallado = Some(i);
            }
        }
        let Some(i) = hallado else {
            return if self.clase == Clase::Iterador { Ok(()) } else { Err("sin el bloque de entrega de excepciones".into()) };
        };
        let r = self.f.intentos[i].region;
        for x in &mut self.f.regiones {
            if x.padre == r {
                x.padre = 0;
            }
        }
        for b in &mut self.f.bloques {
            if b.region == r {
                b.region = 0;
            }
        }
        Ok(())
    }

    /// Valor constante de una expresión con lo que se sabe de cada variable.
    fn eval(e: &Expr, env: &HashMap<V, i64>) -> Option<i64> {
        let n = |x: &Expr| Self::eval(x, env);
        Some(match &e.k {
            K::Int(v) => *v,
            K::Nulo => 0,
            K::Var(v) => *env.get(v)?,
            K::No(x) => (n(x)? == 0) as i64,
            K::Conv(x, false, _) if e.t.es_entero32() || e.t == Tipo::Bool => n(x)?,
            K::Bin(Op::Mas, a, b, _) => (n(a)? as i32).wrapping_add(n(b)? as i32) as i64,
            K::Bin(Op::Menos, a, b, _) => (n(a)? as i32).wrapping_sub(n(b)? as i32) as i64,
            K::YLog(a, b) => (n(a)? != 0 && n(b)? != 0) as i64,
            K::OLog(a, b) => (n(a)? != 0 || n(b)? != 0) as i64,
            K::Cmp(op, a, b, un) => {
                let (a, b) = (n(a)? as i32, n(b)? as i32);
                let o = if *un && !matches!(op, Cmp::Igual | Cmp::Dist) { (a as u32).cmp(&(b as u32)) } else { a.cmp(&b) };
                (match op {
                    Cmp::Igual => o.is_eq(),
                    Cmp::Dist => o.is_ne(),
                    Cmp::Menor => o.is_lt(),
                    Cmp::MenorI => o.is_le(),
                    Cmp::Mayor => o.is_gt(),
                    Cmp::MayorI => o.is_ge(),
                }) as i64
            }
            _ => return None,
        })
    }

    fn destino_cambio(v: i64, d: &[N], def: N) -> N {
        if v >= 0 { d.get(v as usize).copied().unwrap_or(def) } else { def }
    }

    /// Bloque donde se reanuda con el estado `k`: se sigue el despacho desde la entrada.
    fn reanuda(&self, k: i64) -> R<N> {
        let mut env: HashMap<V, i64> = HashMap::new();
        env.insert(self.estado, k);
        // Copias de `this` hechas al empezar.
        let mut propias: Vec<V> = Vec::new();
        let mut b = 0u32;
        for _ in 0..100_000 {
            let bl = &self.f.bloques[b as usize];
            for s in &bl.sents {
                let Some((v, e)) = asignada(s) else { return Ok(b) };
                if v == self.estado {
                    return Ok(b);
                }
                let deriva = env.keys().any(|x| e.usa(*x));
                if deriva {
                    if let Some(x) = Self::eval(e, &env) {
                        env.insert(v, x);
                        continue;
                    }
                }
                // Copia de `this` al empezar.
                let x = if let K::Deref(x) = &e.k { x } else { e };
                if x.es_var().is_some_and(|x| self.f.vars[x as usize].clase == ClaseVar::This || x == self.sm || propias.contains(&x)) {
                    propias.push(v);
                    continue;
                }
                return Ok(b);
            }
            b = match &bl.term {
                Term::Ir(d) => *d,
                Term::Si(c, p, q) => match Self::eval(c, &env) {
                    Some(v) => if v != 0 { *p } else { *q },
                    None => return Ok(b),
                },
                Term::Cambio(e, v, d) => match Self::eval(e, &env) {
                    Some(x) => Self::destino_cambio(x, v, *d),
                    None => return Ok(b),
                },
                _ => return Ok(b),
            };
        }
        Err("despacho de estados sin fin".into())
    }

    /// Último valor constante que el bloque asigna al estado.
    fn estado_puesto(&self, b: usize) -> Option<i64> {
        let mut env: HashMap<V, i64> = HashMap::new();
        for s in &self.f.bloques[b].sents {
            if let Some((v, e)) = asignada(s) {
                match Self::eval(e, &env) {
                    Some(x) => env.insert(v, x),
                    None => env.remove(&v),
                };
            }
        }
        env.get(&self.estado).copied()
    }

    /// Sigue saltos por bloques vacíos.
    fn sin_vacios(&self, mut b: N) -> N {
        for _ in 0..1000 {
            match &self.f.bloques[b as usize] {
                Bloque { sents, term: Term::Ir(d), .. } if sents.is_empty() => b = *d,
                _ => break,
            }
        }
        b
    }

    fn suspensiones(&mut self) -> R<()> {
        self.f.podar();
        match self.clase {
            Clase::Iterador => {
                duplicar_retornos(&mut self.f);
                self.finales_explicitos();
                self.cesiones()?;
            }
            Clase::Asinc => self.esperas()?,
            Clase::AsincIter => {
                self.esperas()?;
                self.cesiones()?;
            }
        }
        Ok(())
    }

    /// `r = false; goto fin` dentro de un `try` es un `yield break` escrito ahí.
    fn finales_explicitos(&mut self) {
        let n = self.f.bloques.len();
        let mut cambios = Vec::new();
        for b in 0..n {
            let bl = &self.f.bloques[b];
            let (true, Term::Ir(d)) = (bl.vivo, &bl.term) else { continue };
            let Some((r, e)) = bl.sents.last().and_then(asignada) else { continue };
            if e.es_int() != Some(0) || r == self.estado {
                continue;
            }
            // Hasta el retorno solo puede haber llamadas a los `finally`.
            let mut d = *d;
            let mut v = r;
            let mut fin = false;
            for _ in 0..n {
                let x = &self.f.bloques[d as usize];
                let mut bien = true;
                for s in &x.sents {
                    match asignada(s) {
                        Some((w, e)) if e.es_var() == Some(v) => v = w,
                        _ => bien &= llamada_finally(s).is_some(),
                    }
                }
                if !bien {
                    break;
                }
                match &x.term {
                    Term::Ir(y) => d = *y,
                    Term::Ret(Some(e)) => {
                        fin = e.es_var() == Some(v);
                        break;
                    }
                    _ => break,
                }
            }
            if fin {
                cambios.push(b);
            }
        }
        for b in cambios {
            self.f.bloques[b].term = Term::CederFin;
        }
        self.f.podar();
    }

    /// Constante con la que `v` llega siempre a la entrada de `b`.
    fn valor_entrante(&self, b: usize, v: V) -> Option<i64> {
        let mut preds: Vec<Vec<usize>> = vec![vec![]; self.f.bloques.len()];
        for (i, b) in self.f.bloques.iter().enumerate().filter(|b| b.1.vivo) {
            b.term.sucesores().iter().for_each(|d| preds[*d as usize].push(i));
        }
        let mut visto = vec![false; self.f.bloques.len()];
        let mut cola = vec![b];
        let mut valor = None;
        while let Some(b) = cola.pop() {
            if b == 0 || preds[b].is_empty() {
                return None;
            }
            for p in &preds[b] {
                if std::mem::replace(&mut visto[*p], true) {
                    continue;
                }
                match self.f.bloques[*p].sents.iter().rev().filter_map(asignada).find(|x| x.0 == v) {
                    Some((_, e)) => {
                        let x = e.es_int()?;
                        if valor.is_some_and(|y| y != x) {
                            return None;
                        }
                        valor = Some(x);
                    }
                    None => cola.push(*p),
                }
            }
        }
        valor
    }

    fn campo_llamado(&self, n: &str) -> Option<V> {
        self.campos.iter().find(|x| self.nombre_campo(*x.0) == n).map(|x| *x.1)
    }

    /// `current = x; state = k; return true` → `yield return x`.
    fn cesiones(&mut self) -> R<()> {
        let actual = self.campo_llamado("<>2__current").or_else(|| self.campo_llamado("$Current"));
        for b in 0..self.f.bloques.len() {
            if !self.f.bloques[b].vivo {
                continue;
            }
            if self.clase == Clase::Iterador {
                // Valor devuelto, siguiendo las copias del bloque.
                let Term::Ret(Some(e)) = &self.f.bloques[b].term else { continue };
                let mut env = HashMap::new();
                for s in &self.f.bloques[b].sents {
                    if let Some((v, e)) = asignada(s) {
                        match Self::eval(e, &env) {
                            Some(x) => env.insert(v, x),
                            None => env.remove(&v),
                        };
                    }
                }
                let valor = Self::eval(e, &env).or_else(|| {
                    // Copias dentro del bloque hasta la variable que llega de fuera.
                    let mut v = e.es_var()?;
                    for s in self.f.bloques[b].sents.iter().rev() {
                        if let Some((w, x)) = asignada(s) {
                            if w == v {
                                v = x.es_var()?;
                            }
                        }
                    }
                    self.valor_entrante(b, v)
                });
                match valor {
                    Some(0) => {
                        self.f.bloques[b].term = Term::CederFin;
                        continue;
                    }
                    Some(1) => {}
                    _ => return Err("valor devuelto por MoveNext desconocido".into()),
                }
            }
            let Some(actual) = actual else {
                if self.clase == Clase::Iterador {
                    return Err("sin campo del elemento actual".into());
                }
                continue;
            };
            let Some(i) = self.f.bloques[b].sents.iter().rposition(|s| asignada(s).is_some_and(|x| x.0 == actual)) else {
                if self.clase == Clase::Iterador {
                    if self.campo_llamado("$State").is_some() {
                        // VB: `return true` sin elemento, al que solo se llega desde `Dispose` para ejecutar los `finally`.
                        self.f.bloques[b].term = Term::CederFin;
                        continue;
                    }
                    return Err("cesión sin valor".into());
                }
                continue;
            };
            let Some(k) = self.estado_puesto(b) else {
                if self.clase == Clase::Iterador {
                    return Err("cesión sin estado".into());
                }
                continue;
            };
            if self.clase == Clase::AsincIter && k > -4 {
                continue; // `current = default` al terminar.
            }
            let r = self.reanuda(k)?;
            if self.f.bloques[r as usize].region != self.f.bloques[b].region {
                return Err("la reanudación cae en otra región".into());
            }
            let Sent::Expr(Expr { k: K::Asig(_, e), .. }) = &mut self.f.bloques[b].sents[i] else { unreachable!() };
            let e = e.tomar();
            // Tras el valor solo puede haber asignaciones de estado y del resultado.
            if self.f.bloques[b].sents[i + 1..].iter().any(|s| asignada(s).is_none_or(|x| x.1.es_const().then_some(()).is_none() && x.1.es_var().is_none())) {
                return Err("cesión con más sentencias".into());
            }
            self.f.bloques[b].sents[i] = Sent::Ceder(e);
            self.f.bloques[b].term = Term::Ir(r);
        }
        Ok(())
    }

    /// Une cada `GetAwaiter` con su `GetResult`.
    fn esperas(&mut self) -> R<()> {
        let mut temporales: HashMap<V, u32> = HashMap::new();
        const ESPERA: &[&str] = &["AwaitUnsafeOnCompleted", "AwaitOnCompleted"];
        for s in 0..self.f.bloques.len() {
            if !self.f.bloques[s].vivo {
                continue;
            }
            let Some(aw) = self.f.bloques[s].sents.iter().find_map(|x| llamada(x, ESPERA).filter(|x| de_constructor(x.0)).map(|x| x.1.get(1).cloned())) else { continue };
            let aw = match aw.map(|e| e.k) {
                Some(K::DirVar(v)) => v,
                _ => return Err("espera con un «awaiter» no local".into()),
            };
            let k = self.estado_puesto(s).ok_or("suspensión sin estado")?;
            // Nada más que guardar el estado puede ocurrir en la suspensión.
            for x in &self.f.bloques[s].sents {
                let ok = match x {
                    Sent::Expr(Expr { k: K::Asig(l, _), .. }) => l.es_var().is_some(),
                    _ => llamada(x, ESPERA).is_some(),
                };
                if !ok {
                    return Err("suspensión con sentencias inesperadas".into());
                }
            }
            let preds: Vec<usize> = (0..self.f.bloques.len()).filter(|p| self.f.bloques[*p].vivo && self.f.bloques[*p].term.sucesores().contains(&(s as N))).collect();
            let [a] = preds[..] else { return Err("suspensión con varias entradas".into()) };
            let Term::Si(_, p, q) = self.f.bloques[a].term else { return Err("suspensión sin comprobación".into()) };
            let c = if p as usize == s { q } else { p };
            let r = self.reanuda(k)?;
            let Term::Ir(c2) = self.f.bloques[r as usize].term else { return Err("reanudación inesperada".into()) };
            let (c, c2) = (self.sin_vacios(c), self.sin_vacios(c2));
            if c != c2 {
                return Err("la reanudación no vuelve a la espera".into());
            }
            for x in &self.f.bloques[r as usize].sents {
                // `awaiter = default` puede hacerse a través de su dirección.
                let limpia = matches!(x, Sent::Expr(Expr { k: K::Asig(l, e), .. }) if matches!(&l.k, K::Deref(p) if p.es_var().is_some()) && matches!(e.k, K::Defecto | K::Nulo));
                if asignada(x).is_none() && !limpia {
                    return Err("reanudación con sentencias inesperadas".into());
                }
            }
            // aw = E.GetAwaiter()
            let sa = &self.f.bloques[a].sents;
            let i = sa.iter().rposition(|x| asignada(x).is_some_and(|x| x.0 == aw)).ok_or("sin asignación del «awaiter»")?;
            let mut j = i;
            let e = asignada(&sa[i]).unwrap().1;
            if let Some(t) = e.es_var() {
                j = sa.iter().rposition(|x| asignada(x).is_some_and(|x| x.0 == t)).ok_or("sin origen del «awaiter»")?;
            }
            let Some((mm, args)) = llamada(&sa[j], &["GetAwaiter"]) else { return Err("«awaiter» de origen desconocido".into()) };
            let o = args.first().ok_or("GetAwaiter sin receptor")?.clone();
            let o = if o.t.es_ref() { crate::importar::lugar(self.g.m, o, None) } else { o };
            let _ = mm;
            // Entre medias solo la comprobación de IsCompleted.
            let resto_ok = sa[j + 1..].iter().enumerate().all(|(x, s)| {
                x + j + 1 == i
                    || match s {
                        Sent::Expr(Expr { k: K::Asig(_, e), .. }) => matches!(&e.k, K::Prop { nombre, .. } if &**nombre == "IsCompleted") || matches!(&e.k, K::No(_) | K::Var(_) | K::Cmp(..)),
                        _ => false,
                    }
            });
            if !resto_ok {
                return Err("comprobación de espera inesperada".into());
            }
            // Primer uso: GetResult.
            let Some((gm, _)) = self.f.bloques[c as usize].sents.first().and_then(|x| llamada(x, &["GetResult"])) else { return Err("espera sin GetResult".into()) };
            let tr = gm.ret.limpio();
            let ultimo = self.f.bloques[c as usize].sents[0].clone();
            let temporal = o.es_var().filter(|v| {
                let x = &self.f.vars[*v as usize];
                *v as usize >= self.f.n_params && x.nombre.is_none() && matches!(x.clase, ClaseVar::Local(_))
            });
            let espera = Expr { k: K::Espera(Box::new(o)), t: tr.clone() };
            let bl = &mut self.f.bloques[a];
            bl.sents.truncate(j);
            bl.term = Term::Ir(c);
            if let Sent::Expr(Expr { k: K::Asig(l, _), t: tl }) = ultimo {
                // `r = await e;` con `r` sin nombre propio y usada una sola vez.
                if let Some(r) = l.es_var().filter(|r| self.f.vars[*r as usize].nombre.is_none() && matches!(self.f.vars[*r as usize].clase, ClaseVar::Local(_) | ClaseVar::Pila)) {
                    *temporales.entry(r).or_insert(0) += 2;
                }
                let x = self.f.nueva_var(ClaseVar::Pila, tr.clone());
                self.f.bloques[a].sents.push(Sent::Expr(Expr::asig(Expr::var(x, tr.clone()), espera)));
                self.f.bloques[c as usize].sents[0] = Sent::Expr(Expr { k: K::Asig(l, Box::new(Expr::var(x, tr))), t: tl });
            } else {
                self.f.bloques[a].sents.push(Sent::Expr(espera));
                self.f.bloques[c as usize].sents.remove(0);
            }
            if let Some(v) = temporal {
                *temporales.entry(v).or_insert(0) += 2;
            }
        }
        // Locales que solo guardaban lo esperado para tomar su dirección, o su resultado para usarlo una vez.
        let mut usos = vec![0u32; self.f.vars.len()];
        self.f.cada_expr(&mut |e| {
            e.recorrer(&mut |x| {
                if let K::Var(v) | K::DirVar(v) = x.k {
                    usos[v as usize] += 1;
                }
            })
        });
        for (v, n) in temporales {
            if usos[v as usize] == n {
                let x = &mut self.f.vars[v as usize];
                (x.clase, x.dir, x.ini) = (ClaseVar::Pila, false, false);
            }
        }
        Ok(())
    }

    /// `builder.SetResult(x)` → `return x`; en iteradores asíncronos, fin de la secuencia.
    fn finales(&mut self) -> R<()> {
        if self.clase == Clase::Iterador {
            return Ok(());
        }
        let mut resultados: Vec<V> = Vec::new();
        for b in 0..self.f.bloques.len() {
            let Some(i) = self.f.bloques[b].sents.iter().position(|s| llamada(s, &["SetResult"]).is_some_and(|x| self.es_entrega(x))) else { continue };
            let args = llamada(&self.f.bloques[b].sents[i], &["SetResult"]).unwrap().1.to_vec();
            let term = if self.clase == Clase::AsincIter { Term::CederFin } else { Term::Ret(args.get(1).cloned()) };
            let bl = &mut self.f.bloques[b];
            bl.sents.truncate(i);
            if let Some(v) = term.expr().and_then(|e| e.es_var()) {
                resultados.push(v);
            }
            // Limpieza de campos antes de terminar: valores que nadie volverá a leer.
            let res = term.expr().and_then(|e| e.es_var());
            bl.sents.retain(|s| !(asignada(s).is_some_and(|(v, e)| Some(v) != res && matches!(e.k, K::Nulo | K::Defecto | K::Int(_))) || llamada(s, &["Complete"]).is_some_and(|x| de_constructor(x.0))));
            bl.term = term;
        }
        // La variable del resultado es del compilador: `return x` se escribe con su expresión.
        for v in resultados {
            let mut orig = v;
            for _ in 0..4 {
                let x = &mut self.f.vars[orig as usize];
                if x.nombre.is_none() && matches!(x.clase, ClaseVar::Local(_)) {
                    x.clase = ClaseVar::Pila;
                }
                match self.f.bloques.iter().filter(|b| b.vivo).flat_map(|b| &b.sents).filter_map(asignada).find(|x| x.0 == orig).and_then(|x| x.1.es_var()) {
                    Some(o) if o as usize >= self.f.n_params => orig = o,
                    _ => break,
                }
            }
        }
        Ok(())
    }

    /// Propaga los estados constantes y elimina el despacho.
    fn podar_estados(&mut self) -> R<()> {
        let n = self.f.vars.len();
        // Candidatas: variables que solo reciben constantes u otras candidatas.
        let mut cand = vec![false; n];
        for (i, v) in self.f.vars.iter().enumerate() {
            cand[i] = i as V == self.estado || (i >= self.f.n_params && v.t.es_entero32() || v.t == Tipo::Bool) && matches!(v.clase, ClaseVar::Pila);
        }
        // Locales con copia, directa o no, del estado.
        let mut deriva = vec![false; n];
        deriva[self.estado as usize] = true;
        for n in ["<>w__disposeMode", "<>x__combinedTokens"] {
            if let Some(v) = self.campo_llamado(n) {
                (deriva[v as usize], cand[v as usize]) = (true, true);
            }
        }
        loop {
            let mut cambio = false;
            for s in self.f.bloques.iter().filter(|b| b.vivo).flat_map(|b| &b.sents) {
                if let Some((v, e)) = asignada(s) {
                    if e.es_var().is_some_and(|x| deriva[x as usize]) && !std::mem::replace(&mut deriva[v as usize], true) {
                        cand[v as usize] = true;
                        cambio = true;
                    }
                }
            }
            if !cambio {
                break;
            }
        }
        // `if (estado < 0)` en un `finally`: evita ejecutarlo al suspender; en el origen siempre se ejecuta.
        for b in 0..self.f.bloques.len() {
            if !self.f.bloques[b].vivo || !dentro_finally(&self.f, self.f.bloques[b].region) {
                continue;
            }
            let Term::Si(c, p, q) = &self.f.bloques[b].term else { continue };
            let mut env: HashMap<V, i64> = (0..n as V).filter(|v| deriva[*v as usize] && self.f.vars[*v as usize].t == Tipo::I4).map(|v| (v, -1)).collect();
            let mut de_estado = false;
            for s in &self.f.bloques[b].sents {
                if let Some((v, e)) = asignada(s) {
                    if let Some(x) = Self::eval(e, &env) {
                        env.insert(v, x);
                    }
                }
            }
            c.recorrer(&mut |x| de_estado |= x.es_var().is_some_and(|v| env.contains_key(&v)));
            if let (true, Some(v)) = (de_estado, Self::eval(c, &env)) {
                let d = if v != 0 { *p } else { *q };
                self.f.bloques[b].term = Term::Ir(d);
            }
        }
        let fijos: Vec<V> = ["<>x__combinedTokens"].iter().filter_map(|n| self.campo_llamado(n)).collect();
        for v in &fijos {
            cand[*v as usize] = true;
        }
        // Lo que un `finally` modifica no se ve al seguir un `leave`.
        for b in self.f.bloques.iter().filter(|b| b.vivo && dentro_finally(&self.f, b.region)) {
            for (v, _) in b.sents.iter().filter_map(asignada) {
                cand[v as usize] = false;
            }
        }
        loop {
            let mut cambio = false;
            self.f.cada_expr(&mut |e| {
                e.recorrer(&mut |x| match &x.k {
                    // Lo que no es constante se olvida en el recorrido; solo se excluye lo que tiene dirección.
                    K::DirVar(v) | K::Es(_, _, Some(v)) if cand[*v as usize] && !fijos.contains(v) => {
                        cand[*v as usize] = false;
                        cambio = true;
                    }
                    K::AsigOp(_, l, ..) | K::IncDec(l, ..) => {
                        if let Some(v) = l.es_var() {
                            cambio |= std::mem::replace(&mut cand[v as usize], false);
                        }
                    }
                    _ => {}
                })
            });
            if !cambio {
                break;
            }
        }
        if !cand[self.estado as usize] {
            return Err("el estado recibe valores no constantes".into());
        }
        let nb = self.f.bloques.len();
        let mut entra: Vec<Option<HashMap<V, i64>>> = vec![None; nb];
        let mut ini = HashMap::new();
        ini.insert(self.estado, match self.clase {
            Clase::Iterador => 0,
            Clase::Asinc => -1,
            Clase::AsincIter => -3,
        });
        for v in fijos.iter().copied().chain(self.campo_llamado("<>w__disposeMode")) {
            ini.insert(v, 0);
        }
        fn mezcla(d: &mut Option<HashMap<V, i64>>, e: &HashMap<V, i64>) -> bool {
            match d {
                None => {
                    *d = Some(e.clone());
                    true
                }
                Some(d) => {
                    let n = d.len();
                    d.retain(|k, v| e.get(k) == Some(v));
                    d.len() != n
                }
            }
        }
        entra[0] = Some(ini);
        let mut cola = vec![0u32];
        let mans: Vec<Vec<N>> = (0..self.f.regiones.len() as u32).map(|r| self.f.manejadores_de(r)).collect();
        let mut pasos = 0usize;
        let mut salidas: Vec<Option<Vec<N>>> = vec![None; nb];
        while let Some(b) = cola.pop() {
            pasos += 1;
            if pasos > 2_000_000 {
                return Err("análisis de estados demasiado largo".into());
            }
            let mut env = entra[b as usize].clone().unwrap();
            let bl = &self.f.bloques[b as usize];
            for h in &mans[bl.region as usize] {
                if mezcla(&mut entra[*h as usize], &env) {
                    cola.push(*h);
                }
            }
            for s in &bl.sents {
                if let Some((v, e)) = asignada(s) {
                    if cand[v as usize] && !fijos.contains(&v) {
                        match Self::eval(e, &env) {
                            Some(x) => env.insert(v, x),
                            None => env.remove(&v),
                        };
                        for h in &mans[bl.region as usize] {
                            if mezcla(&mut entra[*h as usize], &env) {
                                cola.push(*h);
                            }
                        }
                    }
                } else if let Some((mm, _)) = llamada_finally(s) {
                    // `<>m__FinallyN` deja el estado del `try` que lo contiene.
                    match estado_tras(self.g.m, mm) {
                        Some(x) => env.insert(self.estado, x),
                        None => env.remove(&self.estado),
                    };
                }
            }
            let dest = match &bl.term {
                Term::Si(c, p, q) => match Self::eval(c, &env) {
                    Some(v) => vec![if v != 0 { *p } else { *q }],
                    None => vec![*p, *q],
                },
                Term::Cambio(e, v, d) => match Self::eval(e, &env) {
                    Some(x) => vec![Self::destino_cambio(x, v, *d)],
                    None => bl.term.sucesores(),
                },
                x => x.sucesores(),
            };
            for d in &dest {
                if mezcla(&mut entra[*d as usize], &env) {
                    cola.push(*d);
                }
            }
            salidas[b as usize] = Some(dest);
        }
        for b in 0..nb {
            if let Some(d) = &salidas[b] {
                if d.len() == 1 && matches!(self.f.bloques[b].term, Term::Si(..) | Term::Cambio(..)) {
                    self.f.bloques[b].term = Term::Ir(d[0]);
                }
            }
        }
        // Constantes conocidas en los usos restantes de las candidatas.
        for b in 0..nb {
            let Some(mut env) = entra[b].take() else { continue };
            env.retain(|v, _| cand[*v as usize]);
            let bl = &mut self.f.bloques[b];
            let pone = |e: &mut Expr, env: &HashMap<V, i64>| {
                e.recorrer_mut(&mut |x| {
                    if let K::Var(v) = x.k {
                        if let Some(c) = env.get(&v).filter(|_| cand[v as usize]) {
                            x.k = if fijos.contains(&v) && !x.t.es_entero32() && x.t != Tipo::Bool { K::Nulo } else { K::Int(*c) };
                        }
                    }
                })
            };
            for s in &mut bl.sents {
                if let Sent::Expr(Expr { k: K::Asig(l, e), .. }) = s {
                    if let Some(v) = l.es_var() {
                        pone(e, &env);
                        if cand[v as usize] && !fijos.contains(&v) {
                            match Self::eval(e, &env) {
                                Some(x) => env.insert(v, x),
                                None => env.remove(&v),
                            };
                        }
                        continue;
                    }
                }
                if llamada_finally(s).is_some() {
                    env.remove(&self.estado);
                    continue;
                }
                cada_expr_mut(s, &mut |e| pone(e, &env));
            }
            if let Some(e) = bl.term.expr_mut() {
                pone(e, &env);
            }
        }
        self.f.podar();
        Ok(())
    }

    /// Rehace los `try/finally` con cesiones dentro, que el compilador convierte en métodos `<>m__FinallyN`.
    fn finallys(&mut self) -> R<()> {
        let m = self.g.m;
        // Métodos usados y estado que cada uno restaura.
        let mut metodos: Vec<(u32, Arc<RefMetodo>)> = Vec::new();
        for b in self.f.bloques.iter().filter(|b| b.vivo) {
            for s in &b.sents {
                if let Some((_, r)) = llamada_finally(s) {
                    if !metodos.iter().any(|x| x.0 == r.def) {
                        metodos.push((r.def, r.clone()));
                    }
                }
            }
        }
        // También pueden no llamarse nunca (bucle infinito): los delata Dispose.
        for f in m.metodos_de(self.d) {
            let n = m.meta.texto(t::METHOD, f, 3);
            if n.starts_with("<>m__Finally") && !metodos.iter().any(|x| x.0 == f) {
                let decl = metodos.first().map(|x| x.1.decl.clone()).unwrap_or_else(|| m.tipo_propio(self.d));
                metodos.push((f, Arc::new(m.ref_metodo_def(f, decl, vec![]).ok_or("finally ilegible")?)));
            }
        }
        if metodos.is_empty() {
            return Ok(());
        }
        metodos.sort_by_key(|x| x.0);
        // Estado propio de cada `try`: se deduce de Dispose; C# los numera -3, -4, ... en el orden de los métodos.
        let estado_de: HashMap<u32, i64> = metodos.iter().enumerate().map(|(i, x)| (x.0, -3 - i as i64)).collect();
        let metodo_de: HashMap<i64, u32> = estado_de.iter().map(|x| (*x.1, *x.0)).collect();
        let padre: HashMap<u32, i64> = metodos.iter().map(|x| (x.0, estado_tras(m, &x.1).unwrap_or(-1))).collect();

        // Cada bloque se parte donde cambia el estado.
        let mut b = 0;
        while b < self.f.bloques.len() {
            if self.f.bloques[b].vivo {
                let corte = self.f.bloques[b].sents.iter().enumerate().find_map(|(i, s)| {
                    let cambia = asignada(s).is_some_and(|x| x.0 == self.estado);
                    if cambia && i > 0 {
                        Some(i)
                    } else if (llamada_finally(s).is_some() || cambia) && i + 1 < self.f.bloques[b].sents.len() {
                        Some(i + 1)
                    } else {
                        None
                    }
                });
                let corte = corte.or_else(|| {
                    let s = self.f.bloques[b].sents.last()?;
                    ((llamada_finally(s).is_some() || asignada(s).is_some_and(|x| x.0 == self.estado)) && !matches!(self.f.bloques[b].term, Term::Ir(_))).then_some(self.f.bloques[b].sents.len())
                });
                if let Some(i) = corte {
                    let n = self.f.bloques.len() as N;
                    let bl = &mut self.f.bloques[b];
                    let resto = bl.sents.split_off(i);
                    let term = std::mem::replace(&mut bl.term, Term::Ir(n));
                    let (pos, region) = (bl.pos, bl.region);
                    self.f.bloques.push(Bloque { pos, region, sents: resto, term, vivo: true });
                }
            }
            b += 1;
        }
        // Estado al entrar en cada bloque.
        let nb = self.f.bloques.len();
        let mut est: Vec<Option<i64>> = vec![None; nb];
        let mut cola = vec![(0u32, 0i64)];
        let mut previo: Vec<Option<i64>> = vec![None; nb];
        while let Some((b, e)) = cola.pop() {
            let bl = &self.f.bloques[b as usize];
            // Una asignación de estado abre el bloque: su estado es el nuevo.
            let mut den = e;
            let mut fin = e;
            if let Some(s) = bl.sents.first() {
                if let Some((v, x)) = asignada(s) {
                    if v == self.estado {
                        let x = x.es_int().ok_or("estado no constante")?;
                        if x < 0 {
                            den = x;
                        }
                        fin = den;
                    }
                }
                if let Some((mm, _)) = llamada_finally(s) {
                    fin = estado_tras(self.g.m, mm).unwrap_or(-1);
                }
            }
            if let Some(x) = est[b as usize] {
                if x != den {
                    return Err("un bloque pertenece a dos «try»".into());
                }
                continue;
            }
            est[b as usize] = Some(den);
            previo[b as usize] = Some(e);
            for d in bl.term.sucesores() {
                cola.push((d, fin));
            }
            for h in self.f.manejadores_de(bl.region) {
                cola.push((h, den));
            }
        }
        // Regiones nuevas, de fuera adentro.
        let mut region_de: HashMap<i64, u32> = HashMap::new();
        let mut orden: Vec<(usize, u32)> = Vec::new();
        for (f, _) in &metodos {
            let mut p = 0;
            let mut x = padre[f];
            while let Some(q) = metodo_de.get(&x) {
                p += 1;
                x = padre[q];
                if p > 1000 {
                    return Err("anidamiento circular de «finally»".into());
                }
            }
            orden.push((p, *f));
        }
        orden.sort_unstable();
        for (_, f) in orden {
            let e = estado_de[&f];
            let bloques: Vec<usize> = (0..nb).filter(|b| est[*b] == Some(e) && self.f.bloques[*b].vivo).collect();
            if bloques.is_empty() {
                continue;
            }
            let pr = region_de.get(&padre[&f]).copied().unwrap_or(0);
            // Entrada única: el bloque que pone el estado viniendo de fuera.
            let entradas: Vec<usize> = bloques.iter().copied().filter(|b| self.f.bloques[*b].region == 0 && previo[*b] != Some(e) && previo[*b].is_some_and(|p| p < 0) && self.f.bloques[*b].sents.first().and_then(asignada).is_some_and(|x| x.0 == self.estado)).collect();
            let [ent] = entradas[..] else { return Err("«try» con cesiones de entrada dudosa".into()) };
            let i = self.f.intentos.len() as u32;
            let rt = self.f.regiones.len() as u32;
            self.f.regiones.push(Region { clase: ClaseRegion::Try(i), padre: pr, entrada: ent as N });
            let rm = rt + 1;
            self.f.regiones.push(Region { clase: ClaseRegion::Man(i, 0), padre: pr, entrada: 0 });
            region_de.insert(e, rt);
            let mm = metodos.iter().find(|x| x.0 == f).unwrap().1.clone();
            let entrada = self.incorporar_finally(&mm, rm)?;
            self.f.regiones[rm as usize].entrada = entrada;
            self.f.intentos.push(Intento { region: rt, mans: vec![Man { clase: ClaseMan::Finally, tipo: None, region: rm, filtro: None, var: None }], vivo: true });
        }
        // Reparto de bloques y de regiones existentes.
        for b in 0..nb {
            let Some(r) = est[b].and_then(|e| region_de.get(&e)) else { continue };
            if self.f.bloques[b].region == 0 {
                self.f.bloques[b].region = *r;
            }
        }
        let nuevas: Vec<u32> = region_de.values().copied().collect();
        let primera = nuevas.iter().min().copied().unwrap_or(u32::MAX);
        for x in 1..self.f.regiones.len() as u32 {
            if x >= primera || self.f.regiones[x as usize].padre != 0 {
                continue;
            }
            let ent = self.f.regiones[x as usize].entrada as usize;
            if let Some(r) = est[ent].and_then(|e| region_de.get(&e)) {
                if self.f.bloques[ent].vivo {
                    self.f.regiones[x as usize].padre = *r;
                }
            }
        }
        for b in &mut self.f.bloques {
            b.sents.retain(|s| llamada_finally(s).is_none());
        }
        // Un manejador vacío de contenido sigue siendo un `finally` válido.
        self.f.podar();
        Ok(())
    }

    /// Copia el cuerpo de `<>m__FinallyN` como región de manejador y devuelve su entrada.
    fn incorporar_finally(&mut self, mm: &RefMetodo, rm: u32) -> R<N> {
        let m = self.g.m;
        let c = Ctx { m, targs: mm.decl.args().to_vec(), margs: vec![] };
        let g = crate::importar::importar(&c, mm.def, &crate::metodo::cuerpo_il(m, mm.def)?)?;
        let bv = self.f.vars.len() as V;
        let bb = self.f.bloques.len() as N;
        let br = self.f.regiones.len() as u32;
        let bi = self.f.intentos.len() as u32 + 1;
        if g.intentos.iter().any(|_| true) {
            return Err("«finally» con manejadores propios".into());
        }
        let _ = (br, bi);
        self.f.vars.extend(g.vars);
        for mut b in g.bloques {
            b.region = rm;
            b.term.cada_destino(&mut |d| *d += bb);
            if let Term::Ret(_) = b.term {
                b.term = Term::FinFinally;
            }
            cada_var_mut(&mut b.sents, &mut |v| *v += bv);
            if let Some(e) = b.term.expr_mut() {
                e.recorrer_mut(&mut |x| {
                    if let K::Var(v) | K::DirVar(v) = &mut x.k {
                        *v += bv
                    }
                });
            }
            self.f.bloques.push(b);
        }
        let ya = std::mem::replace(&mut self.sm, bv);
        let de_param: HashMap<u32, V> = HashMap::new();
        self.escalar(&de_param)?;
        self.sm = ya;
        Ok(bb)
    }

    /// Quita las asignaciones de estado; si queda algún uso de la máquina, no se pudo reconstruir.
    fn limpiar(&mut self) -> R<()> {
        let (sm, estado) = (self.sm, self.estado);
        for b in &mut self.f.bloques {
            b.sents.retain(|s| !asignada(s).is_some_and(|(v, _)| v == estado));
        }
        loop {
            let mut usos = vec![0u32; self.f.vars.len()];
            self.f.cada_expr(&mut |e| {
                e.recorrer(&mut |x| match &x.k {
                    K::Var(v) | K::DirVar(v) => usos[*v as usize] = usos[*v as usize].wrapping_add(1),
                    K::Asig(l, _) => {
                        if let Some(v) = l.es_var() {
                            usos[v as usize] = usos[v as usize].wrapping_sub(1)
                        }
                    }
                    _ => {}
                })
            });
            // Valores que nadie lee: restos del estado y de los «awaiter».
            let vars = &self.f.vars;
            let mut cambio = false;
            for b in self.f.bloques.iter_mut().filter(|b| b.vivo) {
                let n = b.sents.len();
                b.sents.retain(|s| {
                    !asignada(s).is_some_and(|(v, e)| {
                        let hondo = matches!(vars[v as usize].clase, ClaseVar::Local(u32::MAX));
                        usos[v as usize] == 0 && !hondo && (e.es_const() || matches!(e.k, K::Defecto | K::Var(_) | K::DirVar(_)))
                    })
                });
                cambio |= b.sents.len() != n;
            }
            if !cambio {
                break;
            }
        }
        let mut mal = None;
        let m = self.g.m;
        let vars = &self.f.vars;
        let d = self.d;
        self.f.cada_expr(&mut |e| {
            e.recorrer(&mut |x| {
                if let K::Var(v) | K::DirVar(v) = x.k {
                    if v == estado {
                        mal = Some("el estado se usa en el cuerpo");
                    } else if v == sm || vars[v as usize].t.apuntado().unwrap_or(&vars[v as usize].t).nom().is_some_and(|n| n.def == d) {
                        mal = Some("el cuerpo usa la propia máquina");
                    }
                }
            })
        });
        let _ = m;
        // Copia sobrante de la máquina en modo depuración: `sm2 = this`.
        match mal {
            Some(s) => Err(s.into()),
            None => Ok(()),
        }
    }
}

fn llamada_finally(s: &Sent) -> Option<(&Arc<RefMetodo>, &Arc<RefMetodo>)> {
    match s {
        Sent::Expr(Expr { k: K::Llamar { m, .. }, .. }) if m.def != 0 && m.nombre.starts_with("<>m__Finally") => Some((m, m)),
        _ => None,
    }
}

/// Estado que deja puesto un método `<>m__FinallyN` (la primera constante que guarda).
fn estado_tras(m: &Modulo, mm: &RefMetodo) -> Option<i64> {
    let c = crate::metodo::cuerpo_il(m, mm.def).ok()?;
    let mut ultimo = None;
    for i in c.instrs.iter().take(8) {
        match (i.op, i.arg) {
            (0x15, _) => ultimo = Some(-1),
            (0x16..=0x1E, _) => ultimo = Some(i.op as i64 - 0x16),
            (0x1F | 0x20, crate::il::Oper::Int(n)) => ultimo = Some(n),
            (0x7D, _) => return ultimo,
            _ => {}
        }
    }
    None
}

/// Tipo de lo que devuelve `return` en un método asíncrono que declara `t`.
pub fn ret_asinc(_m: &Modulo, t: &Tipo) -> Tipo {
    t.args().first().cloned().unwrap_or(Tipo::Void)
}
