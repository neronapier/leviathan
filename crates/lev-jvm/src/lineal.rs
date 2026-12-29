//! De instrucciones sueltas a expresiones: integra temporales, `dup`, asignaciones compuestas,
//! y reduce en el grafo los operadores condicionales y las condiciones en cortocircuito.
use crate::ast::*;
use crate::ir::*;
use crate::modelo::*;
use crate::ssa::Var;
use crate::tipos::*;
use std::collections::HashMap;

const MAX_PROF: u32 = 200;

#[derive(Clone, Debug, PartialEq)]
pub enum T {
    Ir(usize),
    Si(E, usize, usize),
    Switch(E, Vec<(i32, usize)>, usize),
    Ret(Option<E>),
    Lanzar(E),
    FinFinally,
}

impl T {
    pub fn suc(&self) -> Vec<usize> {
        match self {
            T::Ir(b) => vec![*b],
            T::Si(_, a, b) => vec![*a, *b],
            T::Switch(_, c, d) => {
                let mut v: Vec<usize> = c.iter().map(|x| x.1).chain([*d]).collect();
                v.sort_unstable();
                v.dedup();
                v
            }
            _ => vec![],
        }
    }
    fn expr(&mut self) -> Option<&mut E> {
        match self {
            T::Si(e, _, _) | T::Switch(e, _, _) | T::Ret(Some(e)) | T::Lanzar(e) => Some(e),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Bl {
    pub st: Vec<S>,
    pub term: T,
    pub pos: u32,
    pub fin: u32,
    pub cubre: Vec<usize>,
    pub vivo: bool,
}

pub struct Zona {
    pub tipos: Vec<Nom>,
    pub manejador: usize,
    pub clase: ClaseZona,
}

pub struct Cuerpo2<'a> {
    pub bl: Vec<Bl>,
    pub zonas: Vec<Zona>,
    pub vars: &'a mut Vec<Var>,
    pub usos: Vec<u32>,
    pub defs: Vec<u32>,
    dex: bool,
}

fn lit_amb(v: i64, ancho: bool, t: &Tipo) -> E {
    E::Lit(match t {
        Tipo::Float => Lit::Float(v as u32),
        Tipo::Double => Lit::Double(v as u64),
        Tipo::Long => Lit::Long(v),
        Tipo::Bool if v == 0 || v == 1 => Lit::Bool(v == 1),
        t if t.es_ref() && v == 0 => Lit::Nulo,
        _ if ancho => Lit::Long(v),
        _ => Lit::Int(v as i32),
    })
}

/// Un temporal cuyas definiciones copian todas la misma variable, escrita una sola vez, es esa variable.
fn propagar(ir: &mut Ir, vars: &[Var], fijas: &[u32]) {
    let n = vars.len();
    for _ in 0..8 {
        let mut defs = vec![0u32; n];
        let mut de: Vec<Option<u32>> = vec![None; n];
        let mut mala = vec![false; n];
        for i in ir.bloques.iter().flat_map(|b| &b.insts) {
            let Some(d) = i.dst.map(|d| d as usize) else { continue };
            if i.op == Op::Mover && i.args[0] as usize == d {
                continue;
            }
            defs[d] += 1;
            if i.op != Op::Mover || de[d].is_some_and(|x| x != i.args[0]) {
                mala[d] = true;
            }
            de[d] = Some(i.args[0..].first().copied().unwrap_or(0));
        }
        let mut mapa: Vec<u32> = (0..n as u32).collect();
        let mut hay = false;
        for d in 0..n {
            let v = &vars[d];
            if mala[d] || defs[d] == 0 || !v.temp || v.param.is_some() || fijas.contains(&(d as u32)) {
                continue;
            }
            let Some(s) = de[d] else { continue };
            let (vs, vd) = (&vars[s as usize].tipo, &v.tipo);
            if defs[s as usize] == 1 && (vs == vd || vs.es_ref() && vd.es_ref() || vd.es_int() && *vs == Tipo::Bool) {
                mapa[d] = s;
                hay = true;
            }
        }
        if !hay {
            break;
        }
        let fin = |mut x: u32| {
            for _ in 0..n {
                if mapa[x as usize] == x {
                    break;
                }
                x = mapa[x as usize];
            }
            x
        };
        for b in &mut ir.bloques {
            b.insts.retain(|i| !(i.op == Op::Mover && i.dst.is_some_and(|d| mapa[d as usize] != d || i.args[0] == d)));
            b.insts.iter_mut().for_each(|i| i.args.iter_mut().for_each(|a| *a = fin(*a)));
            b.term.cambiar_regs(&fin);
        }
    }
}

/// Traduce el cuerpo ya convertido a variables. `zv` da la variable de cada recurso.
pub fn construir<'a>(ir: &mut Ir, vars: &'a mut Vec<Var>, zv: &[Option<u32>]) -> Result<Cuerpo2<'a>, String> {
    propagar(ir, vars, &zv.iter().flatten().copied().collect::<Vec<_>>());
    let ir = &*ir;
    let n = vars.len();
    let (mut usos, mut defs) = (vec![0u32; n], vec![0u32; n]);
    for bl in &ir.bloques {
        for i in &bl.insts {
            i.args.iter().for_each(|a| usos[*a as usize] += 1);
            if let Some(d) = i.dst {
                defs[d as usize] += 1;
            }
        }
        bl.term.regs().iter().for_each(|a| usos[*a as usize] += 1);
    }
    let mut zonas = vec![];
    for (i, z) in ir.zonas.iter().enumerate() {
        let clase = match &z.clase {
            ClaseZona::Recurso(_) => match zv.get(i).copied().flatten() {
                Some(v) => {
                    usos[v as usize] += 1;
                    vars[v as usize].temp = false;
                    ClaseZona::Recurso(v)
                }
                None if ir.bloques.iter().any(|b| b.cubre.contains(&i)) => return Err("recurso sin variable".into()),
                None => ClaseZona::Captura,
            },
            c => c.clone(),
        };
        zonas.push(Zona { tipos: z.tipos.clone(), manejador: z.manejador, clase });
    }
    let mut c = Cuerpo2 { bl: vec![], zonas, vars, usos, defs, dex: ir.dex };
    // Constantes y `this` con una sola definición se copian en cada uso.
    let mut cte: Vec<Option<E>> = vec![None; n];
    for i in ir.bloques.iter().flat_map(|b| &b.insts) {
        let Some(d) = i.dst else { continue };
        let v = &c.vars[d as usize];
        if c.defs[d as usize] != 1 {
            continue;
        }
        cte[d as usize] = match &i.op {
            Op::Este => Some(E::Este),
            Op::Const(l) if v.temp && !matches!(l, Lit::Clase(_)) => Some(E::Lit(l.clone())),
            Op::ConstAmb(x, a) if v.temp => Some(lit_amb(*x, *a, &v.tipo)),
            _ => None,
        };
    }
    // Copias de `this` que cruzan bloques en la pila.
    let mut copias: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut otras: Vec<u32> = vec![];
    for i in ir.bloques.iter().flat_map(|b| &b.insts) {
        match (i.dst, &i.op) {
            (Some(d), Op::Mover) => copias.entry(d).or_default().push(i.args[0]),
            (Some(d), Op::Este) => {
                copias.entry(d).or_default();
            }
            (Some(d), _) => otras.push(d),
            _ => {}
        }
    }
    otras.iter().for_each(|d| {
        copias.remove(d);
    });
    // Se supone que todas lo son y se descartan las que copian otra cosa.
    loop {
        let malas: Vec<u32> = copias.iter().filter(|(_, v)| v.iter().any(|a| !copias.contains_key(a))).map(|x| *x.0).collect();
        if malas.is_empty() {
            break;
        }
        malas.iter().for_each(|d| {
            copias.remove(d);
        });
    }
    copias.keys().for_each(|d| cte[*d as usize] = Some(E::Este));
    let vivos = ir.alcanzables();
    let var = |r: u32| cte[r as usize].clone().unwrap_or(E::Var(r));
    for (bi, bl) in ir.bloques.iter().enumerate() {
        let mut out: Vec<S> = Vec::with_capacity(bl.insts.len() / 3);
        for i in &bl.insts {
            if i.dst.is_some_and(|d| cte[d as usize].is_some()) {
                continue;
            }
            let e = expr(i, &var, c.vars, ir.dex);
            let s = match &i.op {
                Op::MonEnt => S::MonEnt(e),
                Op::MonSal => S::MonSal(e),
                _ => match i.dst {
                    Some(d) if c.usos[d as usize] == 0 => match &i.op {
                        // Valor descartado: solo interesa el efecto.
                        Op::Mover | Op::Const(_) | Op::ConstAmb(..) | Op::Neg(_) | Op::Conv(..) | Op::Cmp(..) | Op::Param(_) | Op::Es(_) if c.vars[d as usize].temp || c.vars[d as usize].param.is_some() => {
                            quitar(&mut c.usos, &e);
                            continue;
                        }
                        Op::Llamar(..) | Op::NuevoObj(_) if c.vars[d as usize].temp => S::Expr(e),
                        Op::Param(_) => continue,
                        _ => S::Expr(E::Asig(b(E::Var(d)), b(e))),
                    },
                    Some(_) if matches!(i.op, Op::Param(_)) => continue,
                    Some(d) => S::Expr(E::Asig(b(E::Var(d)), b(e))),
                    None => S::Expr(e),
                },
            };
            c.empujar(&mut out, s);
        }
        let mut term = match &bl.term {
            Term::Ir(x) => T::Ir(*x),
            Term::Ret(r) => T::Ret(r.map(var)),
            Term::Lanzar(r) => T::Lanzar(var(*r)),
            Term::FinFinally(_) => T::FinFinally,
            Term::Switch(r, a, d) => T::Switch(var(*r), a.clone(), *d),
            Term::Si(rel, x, y, s, no) => {
                let ex = var(*x);
                let ey = match y {
                    Some(y) => var(*y),
                    None if c.vars[*x as usize].tipo.es_ref() => E::Lit(Lit::Nulo),
                    None => E::int(0),
                };
                T::Si(E::Rel(*rel, false, b(ex), b(ey)), *s, *no)
            }
        };
        if let Some(e) = term.expr() {
            c.absorber(&mut out, e);
            normal_rel(e);
        }
        c.bl.push(Bl { st: out, term, pos: bl.pos, fin: bl.pos, cubre: bl.cubre.clone(), vivo: vivos[bi] });
    }
    c.reducir();
    Ok(c)
}

fn quitar(usos: &mut [u32], e: &E) {
    e.todo(&mut |x| {
        if let E::Var(v) = x {
            usos[*v as usize] = usos[*v as usize].saturating_sub(1);
        }
    });
}

fn expr(i: &Inst, var: &dyn Fn(u32) -> E, vars: &[Var], dex: bool) -> E {
    let _ = dex;
    let a = |k: usize| b(var(i.args[k]));
    let todos = || i.args.iter().map(|r| var(*r)).collect::<Vec<_>>();
    match &i.op {
        Op::Const(l) => E::Lit(l.clone()),
        Op::ConstAmb(v, w) => lit_amb(*v, *w, i.dst.map(|d| &vars[d as usize].tipo).unwrap_or(&Tipo::Int)),
        Op::Este => E::Este,
        Op::Param(_) | Op::Excepcion | Op::Indef => E::Excepcion,
        Op::Mover => var(i.args[0]),
        Op::Bin(o, t) => E::Bin(*o, t.clone(), a(0), a(1)),
        Op::Neg(t) => E::Neg(t.clone(), a(0)),
        Op::Conv(x, y) => E::Conv(x.clone(), y.clone(), a(0)),
        Op::Cmp(t, n) => E::Cmp(t.clone(), *n, a(0), a(1)),
        Op::ArrLee(_) => E::Ind(a(0), a(1)),
        Op::ArrEsc(_) => E::Asig(b(E::Ind(a(0), a(1))), a(2)),
        Op::Longitud => E::Longitud(a(0)),
        Op::CampoLee(c, true) => E::Campo(None, c.clone()),
        Op::CampoLee(c, false) => E::Campo(Some(a(0)), c.clone()),
        Op::CampoEsc(c, true) => E::Asig(b(E::Campo(None, c.clone())), a(0)),
        Op::CampoEsc(c, false) => E::Asig(b(E::Campo(Some(a(0)), c.clone())), a(1)),
        Op::Llamar(KLl::Estatica, m) => E::Llamar(KLl::Estatica, None, m.clone(), todos()),
        Op::Llamar(k, m) => {
            let mut v = todos();
            let o = if v.is_empty() { E::Este } else { v.remove(0) };
            E::Llamar(*k, Some(b(o)), m.clone(), v)
        }
        Op::NuevoObj(m) => E::Nuevo(m.clone(), todos()),
        Op::Din(d) => E::Din(d.clone(), todos()),
        Op::ConstDin(d) => E::ConstDin(d.clone()),
        Op::ConstAsa(c) => E::ConstAsa(c.clone()),
        Op::NuevoArr(t) => E::NuevoArr(t.clone(), todos()),
        Op::ArrLit(t) => E::ArrLit(t.clone(), i.args.len() as u32, todos()),
        Op::ArrDatos(d) => {
            // Se escribe elemento a elemento si no se puede integrar en la creación.
            let t = match &vars[i.args[0] as usize].tipo {
                t @ Tipo::Arreglo(_) => t.clone(),
                _ => Tipo::Int.arreglo(),
            };
            let el = t.elem().cloned().unwrap_or(Tipo::Int);
            let dato = |l: &Lit| match l {
                Lit::Int(v) => lit_amb(*v as i64, false, &el),
                Lit::Long(v) => lit_amb(*v, true, &el),
                l => E::Lit(l.clone()),
            };
            E::Asig(a(0), b(E::ArrLit(t, d.len() as u32, d.iter().map(dato).collect())))
        }
        Op::Cast(t) => E::Cast(t.clone(), a(0)),
        Op::Es(t) => E::Es(a(0), Patron::Tipo(t.clone())),
        Op::MonEnt | Op::MonSal => var(i.args[0]),
    }
}

/// Lugar que se puede evaluar dos veces sin efectos.
fn simple(e: &E) -> bool {
    matches!(e, E::Var(_) | E::Este | E::Lit(_))
}

fn lugar_simple(e: &E) -> bool {
    match e {
        E::Var(_) => true,
        E::Campo(None, _) => true,
        E::Campo(Some(o), _) => simple(o),
        E::Ind(a, i) => simple(a) && simple(i),
        _ => false,
    }
}

impl Cuerpo2<'_> {
    fn temp(&self, v: u32) -> bool {
        self.vars[v as usize].temp
    }
    fn tipo_lugar(&self, e: &E) -> Tipo {
        match e {
            E::Var(v) => self.vars[*v as usize].tipo.clone(),
            E::Campo(_, c) => c.tipo.clone(),
            E::Ind(a, _) => self.tipo_lugar(a).elem().cloned().unwrap_or(Tipo::Desc),
            E::Cast(t, _) => t.clone(),
            E::Llamar(_, _, m, _) => m.tipo.ret.clone(),
            E::Este => Tipo::Desc,
            _ => Tipo::Desc,
        }
    }

    fn empujar(&mut self, out: &mut Vec<S>, mut s: S) {
        if self.nulo_implicito(out, &s) {
            return;
        }
        let mut consumida = false;
        if let S::Expr(e) | S::MonEnt(e) | S::MonSal(e) = &mut s {
            consumida = self.absorber(out, e);
        }
        if !consumida {
            // Una asignación a un temporal que ya nadie lee.
            let muerta = matches!(&s, S::Expr(E::Asig(l, _)) if matches!(**l, E::Var(t) if self.temp(t) && self.usos[t as usize] == 0 && self.defs[t as usize] == 1));
            if muerta {
                let S::Expr(E::Asig(l, r)) = s else { return };
                s = match *r {
                    r if efectos(&r).pura() => {
                        quitar(&mut self.usos, &r);
                        return;
                    }
                    r @ (E::Asig(..) | E::AsigOp(..) | E::Inc(..) | E::Llamar(..) | E::Nuevo(..)) => S::Expr(r),
                    r => S::Expr(E::Asig(l, b(r))),
                };
            }
            out.push(s);
        }
    }

    /// `t = X; Objects.requireNonNull(t); usa(t)` → `t = Objects.requireNonNull(X)`; también con `t.getClass()`.
    /// javac lo genera en `x::m`, `x.new I()` y los switch con patrones.
    fn nulo_implicito(&mut self, out: &mut [S], s: &S) -> bool {
        let S::Expr(E::Llamar(_, o, m, a)) = s else { return false };
        let t = match (o.as_deref(), &a[..]) {
            (None, [E::Var(t)]) if &*m.nombre == "requireNonNull" && m.clase.es_clase("java/util/Objects") => *t,
            (Some(E::Var(t)), []) if &*m.nombre == "getClass" && &*m.desc == "()Ljava/lang/Class;" => *t,
            _ => return false,
        };
        if !self.temp(t) || self.defs[t as usize] != 1 || self.usos[t as usize] < 2 {
            return false;
        }
        let Some(S::Expr(E::Asig(l, r))) = out.last_mut() else { return false };
        if **l != E::Var(t) {
            return false;
        }
        let x = std::mem::replace(&mut **r, E::Este);
        **r = no_nulo(x);
        self.usos[t as usize] -= 1;
        true
    }

    /// Integra en `s` las definiciones anteriores que solo existen para ella.
    /// Devuelve `true` si `s` quedó absorbida en una sentencia previa.
    fn absorber(&mut self, out: &mut Vec<S>, s: &mut E) -> bool {
        'otra: loop {
            let mut acum = Ef::default();
            let n = out.len();
            for k in (n.saturating_sub(24)..n).rev() {
                let ultimo = k + 1 == n;
                let S::Expr(E::Asig(l, r)) = &out[k] else {
                    match &out[k] {
                        S::Expr(e) => acum.sumar(&efectos(e)),
                        _ => break,
                    }
                    continue;
                };
                let E::Var(t) = **l else {
                    if let S::Expr(e) = &out[k] {
                        acum.sumar(&efectos(e));
                    }
                    continue;
                };
                let ti = t as usize;
                let unica = self.temp(t) && self.defs[ti] == 1;
                if unica && self.usos[ti] == 1 && s.cuenta(t) == 1 {
                    let ef = efectos(r);
                    let temp = |v: u32| self.vars[v as usize].temp;
                    let mut a2 = acum.clone();
                    if conmutan(&ef, &acum, &temp) && puede_llegar(s, t, &ef, &mut a2, false, &temp) == Some(true) && **r != E::Excepcion && r.profundidad() < MAX_PROF {
                        let S::Expr(E::Asig(_, r)) = out.remove(k) else { return false };
                        self.usos[ti] = 0;
                        s.cambiar_var(t, &r);
                        continue 'otra;
                    }
                }
                // Copia simple de otra variable con varios usos.
                if unica && self.usos[ti] > 1 {
                    if let E::Var(x) = **r {
                        let nn = s.cuenta(t);
                        let escribe_dentro = {
                            let mut w = false;
                            let raiz: *const E = &*s;
                            s.todo(&mut |e| if let E::Asig(l, _) | E::AsigOp(_, l, _) | E::Inc(_, _, l) = e {
                                w |= **l == E::Var(x) && !std::ptr::eq(e, raiz);
                            });
                            w
                        };
                        // `t = x; x = t + 1; usa(t)` es un posincremento.
                        if ultimo && self.posfijo(&E::Var(x), t, s) {
                            let S::Expr(E::Asig(_, r)) = &mut out[k] else { return false };
                            let E::Asig(_, v) = s else { return false };
                            let suma = suma_uno(v).unwrap_or(true);
                            **r = E::Inc(false, suma, b(E::Var(x)));
                            self.usos[ti] -= nn;
                            let veces = s.cuenta(x) - 1;
                            self.usos[x as usize] = self.usos[x as usize].saturating_sub(veces);
                            return true;
                        }
                        if nn > 0 && !acum.esc.contains(&x) && !escribe_dentro {
                            s.cambiar_var(t, &E::Var(x));
                            self.usos[ti] -= nn;
                            self.usos[x as usize] += nn;
                            if self.usos[ti] == 0 {
                                out.remove(k);
                                self.usos[x as usize] -= 1;
                            }
                            continue 'otra;
                        }
                    }
                }
                if ultimo && unica && self.usos[ti] > 1 {
                    // `t = L; L = t + 1; usa(t)` con campo o elemento.
                    if lugar_simple(r) && self.posfijo(&r.clone(), t, s) {
                        let S::Expr(E::Asig(_, r)) = &mut out[k] else { return false };
                        let E::Asig(l2, v) = s else { return false };
                        let suma = suma_uno(v).unwrap_or(true);
                        let lugar = (**r).clone();
                        **r = E::Inc(false, suma, b(lugar));
                        quitar(&mut self.usos, l2);
                        quitar(&mut self.usos, v);
                        let mut fila = vec![out.pop().unwrap_or(S::Ret(None))];
                        if let Some(S::Expr(e)) = fila.last_mut() {
                            if !self.absorber(out, e) {
                                out.append(&mut fila);
                            }
                        }
                        return true;
                    }
                    // Elementos de un arreglo recién creado.
                    if self.elemento(out, k, t, s) {
                        return true;
                    }
                    let S::Expr(E::Asig(_, r)) = &out[k] else { return false };
                    // `t = R; L = t; usa(t)` → `t = (L = R)`.
                    if let E::Asig(l2, v) = s {
                        let temp = |v: u32| self.vars[v as usize].temp;
                        if **v == E::Var(t) && l2.cuenta(t) == 0 && **r != E::Excepcion && r.profundidad() < MAX_PROF {
                            let mut el = Ef::default();
                            l2.hijos(&mut |h| el.sumar(&efectos(h)));
                            let tl = self.tipo_lugar(l2);
                            let estrecho = matches!(tl, Tipo::Bool | Tipo::Byte | Tipo::Char | Tipo::Short) && !matches!(&**r, E::Conv(_, a, _) if *a == tl) && !matches!(&**r, E::Lit(_)) && self.vars[ti].tipo != tl;
                            if conmutan(&el, &efectos(r), &temp) && !estrecho {
                                let S::Expr(E::Asig(_, r)) = &mut out[k] else { return false };
                                let mut nuevo = E::Asig(l2.clone(), std::mem::replace(r, b(E::Este)));
                                self.compuesta(&mut nuevo);
                                **r = nuevo;
                                self.usos[ti] -= 1;
                                let Some(S::Expr(mut e)) = out.pop() else { return false };
                                if !self.absorber(out, &mut e) {
                                    out.push(S::Expr(e));
                                }
                                return true;
                            }
                        }
                    }
                }
                if let S::Expr(E::Asig(_, r)) = &out[k] {
                    acum.sumar(&efectos(r));
                }
                acum.esc.push(t);
            }
            if self.compuesta(s) {
                continue;
            }
            return false;
        }
    }

    /// ¿`s` es `L = t ± 1` (o `L = L ± 1`)?
    fn posfijo(&self, l: &E, t: u32, s: &E) -> bool {
        let E::Asig(l2, v) = s else { return false };
        if **l2 != *l || suma_uno(v).is_none() {
            return false;
        }
        let tl = self.tipo_lugar(l);
        let v = match &**v {
            E::Conv(_, a, x) if *a == tl => x,
            _ if matches!(tl, Tipo::Byte | Tipo::Char | Tipo::Short) => return false,
            _ => v,
        };
        match &**v {
            E::Bin(_, ty, a, _) => {
                let mut a = &**a;
                if let E::Conv(_, y, x) = a {
                    if y == ty {
                        a = x;
                    }
                }
                *a == E::Var(t) || matches!(l, E::Var(_)) && a == l
            }
            _ => false,
        }
    }

    /// `L = L op X` → `L op= X`. Solo cuando reduce temporales duplicados; lo demás es cosmético y se hace al final.
    fn compuesta(&mut self, s: &mut E) -> bool {
        let E::Asig(l, r) = s else { return false };
        if !lugar_simple(l) || matches!(**l, E::Var(_)) {
            return false;
        }
        let mut dup = false;
        l.hijos(&mut |h| dup |= matches!(h, E::Var(v) if self.vars[*v as usize].temp && self.usos[*v as usize] > 1));
        if !dup {
            return false;
        }
        match compuesta(l, r, &self.tipo_lugar(l)) {
            Some((op, x)) => {
                quitar(&mut self.usos, l);
                *s = E::AsigOp(op, l.clone(), b(x));
                true
            }
            None => false,
        }
    }

    /// `t[k] = v` con `t = new T[n]` justo antes.
    fn elemento(&mut self, out: &mut [S], k: usize, t: u32, s: &E) -> bool {
        let S::Expr(E::Asig(_, r)) = &mut out[k] else { return false };
        let usos = self.usos[t as usize];
        let E::Asig(l, v) = s else { return false };
        if **l == E::Var(t) {
            // Datos en bloque de Dalvik.
            if let (E::NuevoArr(ta, d), E::ArrLit(_, m, _)) = (&**r, &**v) {
                if matches!(d[..], [E::Lit(Lit::Int(n))] if n as u32 == *m) {
                    let ta = ta.clone();
                    if let E::ArrLit(_, m, vs) = &**v {
                        **r = E::ArrLit(ta, *m, vs.clone());
                    }
                    self.usos[t as usize] -= 1;
                    return true;
                }
            }
            return false;
        }
        let E::Ind(a, i) = &**l else { return false };
        let (E::Var(x), E::Lit(Lit::Int(i))) = (&**a, &**i) else { return false };
        if *x != t || v.cuenta(t) != 0 || *i < 0 {
            return false;
        }
        if let E::NuevoArr(ta, d) = &**r {
            let [E::Lit(Lit::Int(n))] = d[..] else { return false };
            // Hacen falta suficientes escrituras para que la lista tenga sentido.
            if n <= 0 || (n as u64) > (usos as u64) * 4 + 4 || *i >= n {
                return false;
            }
            **r = E::ArrLit(ta.clone(), n as u32, vec![]);
        }
        let E::ArrLit(ta, n, vs) = &mut **r else { return false };
        let i = *i as usize;
        if i < vs.len() || i >= *n as usize {
            return false;
        }
        let e = ta.elem().cloned().unwrap_or(Tipo::Int);
        while vs.len() < i {
            vs.push(defecto(&e));
        }
        vs.push((**v).clone());
        self.usos[t as usize] -= 1;
        true
    }

    fn predecesores(&self) -> Vec<u32> {
        let mut p = vec![0u32; self.bl.len()];
        if let Some(x) = p.first_mut() {
            *x = 1;
        }
        for b in self.bl.iter().filter(|b| b.vivo) {
            for s in b.term.suc() {
                p[s] += 1;
            }
        }
        for z in &self.zonas {
            if let Some(x) = p.get_mut(z.manejador) {
                *x += 1000;
            }
        }
        p
    }

    fn lanza(&self, b: usize) -> bool {
        let bl = &self.bl[b];
        let ef = |e: &E| {
            let x = efectos(e);
            x.lanza
        };
        bl.st.iter().any(|s| match s {
            S::Expr(e) => ef(e),
            _ => true,
        }) || match &bl.term {
            T::Lanzar(_) => true,
            T::Si(e, _, _) | T::Switch(e, _, _) | T::Ret(Some(e)) => ef(e),
            _ => false,
        }
    }

    /// Zonas cuya salida ejecuta código: `finally`, `synchronized` y recursos.
    fn ambito(&self, b: usize) -> Vec<usize> {
        self.bl[b].cubre.iter().copied().filter(|z| self.zonas[*z].clase != ClaseZona::Captura).collect()
    }

    /// ¿Se puede ir de `a` a `y` sin pasar por el bloque vacío `x`? No, si `x` entra o sale de un `finally`.
    fn saltable(&self, a: usize, x: usize, y: usize) -> bool {
        let f = self.ambito(x);
        f == self.ambito(a) || f == self.ambito(y)
    }

    /// Simplifica el grafo hasta que no haya cambios.
    fn reducir(&mut self) {
        let mut pred = self.predecesores();
        let n = self.bl.len();
        let mut lanza: Vec<bool> = (0..n).map(|b| self.lanza(b)).collect();
        let mut cambio = true;
        let mut vueltas = 0;
        while cambio && vueltas < 200 {
            cambio = false;
            vueltas += 1;
            crate::pasos::sumar(n);
            for a in (0..n).rev() {
                let mut dentro = 0;
                while self.bl[a].vivo && dentro < 10_000 && self.paso(a, &mut pred, &mut lanza) {
                    cambio = true;
                    dentro += 1;
                    crate::pasos::sumar(n / 16);
                }
            }
        }
    }

    fn paso(&mut self, a: usize, pred: &mut [u32], lanza: &mut [bool]) -> bool {
        match self.bl[a].term.clone() {
            T::Ir(x) => {
                // Bloque vacío que solo salta.
                if x != a && self.bl[x].st.is_empty() {
                    if let T::Ir(y) = self.bl[x].term {
                        if y != x && pred[x] < 1000 && self.saltable(a, x, y) {
                            self.bl[a].term = T::Ir(y);
                            pred[x] -= 1;
                            pred[y] += 1;
                            if pred[x] == 0 {
                                self.bl[x].vivo = false;
                                pred[y] -= 1;
                            }
                            return true;
                        }
                    }
                }
                if x == a || x == 0 || pred[x] != 1 {
                    // Un `return` compartido se copia en cada camino.
                    if x != a && pred[x] > 1 && pred[x] < 1000 && self.dex && self.ambito(a) == self.ambito(x) && self.bl[x].st.is_empty() {
                        if let T::Ret(r) = &self.bl[x].term {
                            if r.as_ref().is_none_or(simple) {
                                let r = r.clone();
                                if let Some(E::Var(v)) = r {
                                    self.usos[v as usize] += 1;
                                }
                                self.bl[a].term = T::Ret(r);
                                pred[x] -= 1;
                                self.reabsorber(a);
                                return true;
                            }
                        }
                    }
                    return false;
                }
                let (ca, cx) = (&self.bl[a].cubre, &self.bl[x].cubre);
                if ca != cx && self.ambito(a) != self.ambito(x) {
                    return false;
                }
                if ca != cx {
                    // Lo que no lanza puede cambiar de zona sin que se note.
                    let excepcion = |s: &S| matches!(s, S::Expr(E::Asig(_, r)) if **r == E::Excepcion);
                    if !lanza[x] && matches!(self.bl[x].term, T::Ret(_) | T::FinFinally) {
                    } else if !lanza[a] && self.bl[a].st.iter().all(excepcion) {
                        self.bl[a].cubre = cx.clone();
                    } else {
                        return false;
                    }
                }
                let bx = std::mem::replace(&mut self.bl[x], Bl { st: vec![], term: T::Ret(None), pos: 0, fin: 0, cubre: vec![], vivo: false });
                let mut out = std::mem::take(&mut self.bl[a].st);
                for s in bx.st {
                    self.empujar(&mut out, s);
                }
                let mut t = bx.term;
                if let Some(e) = t.expr() {
                    self.absorber(&mut out, e);
                    normal_rel(e);
                }
                let bl = &mut self.bl[a];
                bl.st = out;
                bl.term = t;
                bl.fin = bl.fin.max(bx.fin);
                lanza[a] = self.lanza(a);
                true
            }
            T::Si(c, x, y) if x == y => {
                let mut out = std::mem::take(&mut self.bl[a].st);
                if !efectos(&c).pura() && !matches!(if let E::No(x) = &c { &**x } else { &c }, E::Campo(None, f) if &*f.nombre == "$assertionsDisabled") {
                    // Se conserva la evaluación.
                    let t = self.vars.len() as u32;
                    self.vars.push(Var { nombre: None, tipo: Tipo::Bool, declarado: None, temp: false, param: None, este: false, inferida: false });
                    self.usos.push(0);
                    self.defs.push(1);
                    out.push(S::Expr(E::Asig(b(E::Var(t)), b(c))));
                } else {
                    quitar(&mut self.usos, &c);
                }
                self.bl[a].st = out;
                self.bl[a].term = T::Ir(x);
                pred[x] -= 1;
                true
            }
            T::Si(c, x, y) => {
                // `x instanceof T v`
                for (z, si) in [(x, true), (y, false)] {
                    if pred[z] != 1 || z == a || self.ambito(a) != self.ambito(z) {
                        continue;
                    }
                    let Some(S::Expr(E::Asig(l, r))) = self.bl[z].st.first() else { continue };
                    let (E::Var(v), E::Cast(t, w)) = (&**l, &**r) else { continue };
                    let (v, t, w) = (*v, t.clone(), (**w).clone());
                    let var = &self.vars[v as usize];
                    // Con genéricos la conversión es más precisa que el patrón.
                    if self.defs[v as usize] != 1 || var.tipo != t || var.declarado.as_ref().is_some_and(|d| *d != t) || !matches!(w, E::Var(_)) {
                        continue;
                    }
                    let mut c2 = if si { c.clone() } else { negar(c.clone()) };
                    if !patron(&mut c2, &w, &t, v) {
                        continue;
                    }
                    self.vars[v as usize].temp = false;
                    self.bl[z].st.remove(0);
                    lanza[z] = self.lanza(z);
                    let mut out = std::mem::take(&mut self.bl[a].st);
                    if let E::Var(w) = w {
                        self.usos[w as usize] -= 1;
                        // `Object tmp = expr; if (tmp instanceof T t)`
                        if self.usos[w as usize] == 1 && self.defs[w as usize] == 1 && self.vars[w as usize].nombre.is_none() && self.vars[w as usize].param.is_none() {
                            self.vars[w as usize].temp = true;
                        }
                    }
                    let mut c2 = if si { c2 } else { negar(c2) };
                    self.absorber(&mut out, &mut c2);
                    self.bl[a].st = out;
                    self.bl[a].term = T::Si(c2, x, y);
                    return true;
                }
                // Saltos a bloques vacíos.
                for z in [x, y] {
                    if self.bl[z].st.is_empty() && pred[z] < 1000 && z != 0 {
                        if let T::Ir(w) = self.bl[z].term {
                            if w != z && self.saltable(a, z, w) {
                                let T::Si(_, p, q) = &mut self.bl[a].term else { return false };
                                if *p == z {
                                    *p = w;
                                } else {
                                    *q = w;
                                }
                                pred[z] -= 1;
                                pred[w] += 1;
                                if pred[z] == 0 {
                                    self.bl[z].vivo = false;
                                    pred[w] -= 1;
                                }
                                return true;
                            }
                        }
                    }
                }
                let igual = |s: &Self, z: usize| s.bl[a].cubre == s.bl[z].cubre || !lanza[z] && s.ambito(a) == s.ambito(z);
                // Operador condicional: ambos lados solo dan valor al mismo temporal.
                if pred[x] == 1 && pred[y] == 1 && x != y && x != a && y != a && igual(self, x) && igual(self, y) {
                    let val = |s: &Self, z: usize| match (&s.bl[z].st[..], &s.bl[z].term) {
                        ([S::Expr(E::Asig(l, r))], T::Ir(d)) => match &**l {
                            E::Var(t) if s.temp(*t) => Some((*t, (**r).clone(), *d)),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let (Some((t, ex, d)), Some((u, ey, e))) = (val(self, x), val(self, y)) {
                        if t == u && d == e && ex != E::Excepcion && ey != E::Excepcion && ex.profundidad().max(ey.profundidad()).max(c.profundidad()) < MAX_PROF {
                            let es_bool = self.vars[t as usize].tipo == Tipo::Bool;
                            let v = condicional(c, ex, ey, es_bool);
                            let mut out = std::mem::take(&mut self.bl[a].st);
                            self.defs[t as usize] -= 1;
                            self.empujar(&mut out, S::Expr(E::Asig(b(E::Var(t)), b(v))));
                            self.bl[a].st = out;
                            self.bl[a].term = T::Ir(d);
                            self.bl[x].vivo = false;
                            self.bl[y].vivo = false;
                            pred[d] -= 1;
                            lanza[a] = self.lanza(a);
                            return true;
                        }
                    }
                }
                // Cortocircuito.
                let solo = |s: &Self, z: usize| -> Option<(E, usize, usize)> {
                    match &s.bl[z].term {
                        T::Si(c2, p, q) if s.bl[z].st.is_empty() && pred[z] == 1 && z != a && igual(s, z) && c2.profundidad() < MAX_PROF => Some((c2.clone(), *p, *q)),
                        _ => None,
                    }
                };
                if c.profundidad() > MAX_PROF {
                    return false;
                }
                let (nuevo, muerto, perdidos) = if let (Some((c1, p, q)), Some((c2, r, s))) = (solo(self, x), solo(self, y)) {
                    if (p, q) == (r, s) {
                        (T::Si(E::Cond(b(c), b(c1), b(c2)), p, q), vec![x, y], vec![p, q])
                    } else if (p, q) == (s, r) {
                        (T::Si(E::Cond(b(c), b(c1), b(negar(c2))), p, q), vec![x, y], vec![p, q])
                    } else if let Some(r) = corto(&c, x, y, solo(self, x), solo(self, y)) {
                        r
                    } else {
                        return false;
                    }
                } else if let Some(r) = corto(&c, x, y, solo(self, x), solo(self, y)) {
                    r
                } else {
                    return false;
                };
                let ini = self.bl[a].pos;
                for m in muerto {
                    self.bl[m].vivo = false;
                    let f = self.bl[m].fin;
                    self.bl[a].fin = self.bl[a].fin.max(f).max(ini);
                }
                for p in perdidos {
                    pred[p] -= 1;
                }
                self.bl[a].term = nuevo;
                lanza[a] = self.lanza(a);
                true
            }
            T::Switch(e, casos, d) => {
                let salta = |s: &Self, z: usize| match s.bl[z].term {
                    T::Ir(w) if s.bl[z].st.is_empty() && pred[z] < 1000 && w != z && s.saltable(a, z, w) => w,
                    _ => z,
                };
                let c2: Vec<(i32, usize)> = casos.iter().map(|(v, z)| (*v, salta(self, *z))).collect();
                let d2 = salta(self, d);
                if c2 == casos && d2 == d {
                    return false;
                }
                self.bl[a].term = T::Switch(e, c2, d2);
                // Los bloques vacíos sin entradas dejan de contar.
                loop {
                    pred.copy_from_slice(&self.predecesores());
                    let muertos: Vec<usize> = (1..self.bl.len()).filter(|z| self.bl[*z].vivo && pred[*z] == 0).collect();
                    if muertos.is_empty() {
                        break;
                    }
                    muertos.into_iter().for_each(|z| self.bl[z].vivo = false);
                }
                true
            }
            _ => false,
        }
    }

    fn reabsorber(&mut self, a: usize) {
        let mut out = std::mem::take(&mut self.bl[a].st);
        let mut t = std::mem::replace(&mut self.bl[a].term, T::Ret(None));
        if let Some(e) = t.expr() {
            // `v = E; return v` con v escrita en varios caminos.
            if let (E::Var(v), Some(S::Expr(E::Asig(l, _)))) = (&*e, out.last()) {
                let v = *v;
                if **l == E::Var(v) && self.temp(v) {
                    if let Some(S::Expr(E::Asig(_, r))) = out.pop() {
                        *e = *r;
                        self.usos[v as usize] -= 1;
                        self.defs[v as usize] -= 1;
                    }
                }
            }
            self.absorber(&mut out, e);
        }
        self.bl[a].st = out;
        self.bl[a].term = t;
    }
}

type Corto = (T, Vec<usize>, Vec<usize>);

/// Une `c` con la condición del bloque `y` (rama falsa) o `x` (rama verdadera).
fn corto(c: &E, x: usize, y: usize, sx: Option<(E, usize, usize)>, sy: Option<(E, usize, usize)>) -> Option<Corto> {
    if let Some((c2, p, q)) = sy {
        if p == x {
            return Some((T::Si(E::O(b(c.clone()), b(c2)), x, q), vec![y], vec![x]));
        }
        if q == x {
            return Some((T::Si(E::O(b(c.clone()), b(negar(c2))), x, p), vec![y], vec![x]));
        }
    }
    if let Some((c2, p, q)) = sx {
        if q == y {
            return Some((T::Si(E::Y(b(c.clone()), b(c2)), p, y), vec![x], vec![y]));
        }
        if p == y {
            return Some((T::Si(E::Y(b(c.clone()), b(negar(c2))), q, y), vec![x], vec![y]));
        }
    }
    None
}

pub fn condicional(c: E, x: E, y: E, es_bool: bool) -> E {
    if es_bool {
        let v = |e: &E| match e {
            E::Lit(Lit::Int(n)) if *n == 0 || *n == 1 => Some(*n == 1),
            E::Lit(Lit::Bool(v)) => Some(*v),
            _ => None,
        };
        match (v(&x), v(&y)) {
            (Some(true), Some(false)) => return c,
            (Some(false), Some(true)) => return negar(c),
            _ => {}
        }
    }
    E::Cond(b(c), b(x), b(y))
}

/// Valor inicial de un elemento de ese tipo.
pub fn defecto(t: &Tipo) -> E {
    E::Lit(match t {
        Tipo::Bool => Lit::Bool(false),
        Tipo::Char => Lit::Char(0),
        Tipo::Long => Lit::Long(0),
        Tipo::Float => Lit::Float(0),
        Tipo::Double => Lit::Double(0),
        t if t.es_prim() => Lit::Int(0),
        _ => Lit::Nulo,
    })
}

/// `x + 1` → `Some(true)`, `x - 1` → `Some(false)`.
fn suma_uno(e: &E) -> Option<bool> {
    let e = if let E::Conv(_, _, x) = e { x } else { e };
    let E::Bin(op @ (OpBin::Sum | OpBin::Res), _, _, u) = e else { return None };
    let u = match **u {
        E::Lit(Lit::Int(1)) | E::Lit(Lit::Long(1)) => true,
        E::Lit(Lit::Int(-1)) | E::Lit(Lit::Long(-1)) => false,
        E::Lit(Lit::Float(f)) if f == 1f32.to_bits() => true,
        E::Lit(Lit::Double(f)) if f == 1f64.to_bits() => true,
        _ => return None,
    };
    Some(u == (*op == OpBin::Sum))
}

/// Si `r` es `(T)(l op x)`, da `(op, x)`.
pub fn compuesta(l: &E, r: &E, tl: &Tipo) -> Option<(OpBin, E)> {
    let sub = matches!(tl, Tipo::Byte | Tipo::Char | Tipo::Short);
    let mut conv = false;
    let mut r = r;
    while let E::Conv(_, a, x) = r {
        // long → int → byte también es una conversión de la asignación compuesta.
        if !(a == tl || *a == Tipo::Int && sub && conv) {
            break;
        }
        conv = true;
        r = x;
    }
    if let E::Concat(v) = r {
        if tl.es_cadena() && v.len() >= 2 && v[0] == *l {
            let x = if v.len() == 2 { v[1].clone() } else { E::Concat(v[1..].to_vec()) };
            return Some((OpBin::Sum, x));
        }
        return None;
    }
    let E::Bin(op, ty, a, x) = r else { return None };
    if ty != tl && !conv && !(*tl == Tipo::Bool && *ty == Tipo::Int) {
        return None;
    }
    let a = match &**a {
        E::Conv(de, a, y) if a == ty && (de == tl || *de == Tipo::Int && tl.es_int()) => &**y,
        a => a,
    };
    if a != l {
        return None;
    }
    // El operando derecho no debe modificar el lugar.
    Some((*op, (**x).clone()))
}

fn no_nulo(x: E) -> E {
    let desc = "(Ljava/lang/Object;)Ljava/lang/Object;";
    let m = RefM {
        clase: Tipo::clase("java/util/Objects"),
        nombre: "requireNonNull".into(),
        desc: desc.into(),
        tipo: DescM { args: vec![Tipo::objeto()], ret: Tipo::objeto() },
        interfaz: false,
    };
    E::Llamar(KLl::Estatica, None, std::sync::Arc::new(m), vec![x])
}

/// Quita la comprobación añadida por `no_nulo` cuando la construcción ya la hace.
pub fn sin_no_nulo(e: &mut E) {
    if let E::Llamar(KLl::Estatica, None, m, a) = e {
        if &*m.nombre == "requireNonNull" && m.clase.es_clase("java/util/Objects") && a.len() == 1 {
            if let Some(x) = a.pop() {
                *e = x;
            }
        }
    }
}

/// `if (x instanceof T)` seguido de `v = (T) x`: patrón con variable.
fn patron(c: &mut E, x: &E, t: &Tipo, v: u32) -> bool {
    match c {
        E::Es(y, p @ Patron::Tipo(_)) if **y == *x && *p == Patron::Tipo(t.clone()) => {
            *p = Patron::Var(t.clone(), v);
            true
        }
        E::Y(a, b) => patron(b, x, t, v) || patron(a, x, t, v),
        _ => false,
    }
}
