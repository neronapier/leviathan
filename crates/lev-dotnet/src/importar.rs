//! IL → representación intermedia: simula la pila y produce temporales de una sola definición.

use crate::il::{ClaseManejador, Cuerpo, Instr, Oper};
use crate::ir::*;
use crate::meta::t;
use crate::modulo::{Modulo, RefCampo, RefMetodo, tipo_ext, tipo_system};
use crate::tipos::*;
use std::sync::Arc;

/// Módulo más la instanciación genérica desde la que se lee un cuerpo.
pub struct Ctx<'m, 'a> {
    pub m: &'m Modulo<'a>,
    pub targs: Vec<Tipo>,
    pub margs: Vec<Tipo>,
}

impl Ctx<'_, '_> {
    pub fn sub(&self, ti: Tipo) -> Tipo {
        if self.targs.is_empty() && self.margs.is_empty() { ti } else { ti.sustituir(&self.targs, &self.margs) }
    }
    pub fn tipo(&self, tok: u32) -> Tipo {
        self.sub(self.m.token_tipo(tok)).limpio()
    }
    pub fn metodo(&self, tok: u32) -> Result<Arc<RefMetodo>, String> {
        let mut r = self.m.metodo(tok).ok_or_else(|| format!("referencia a método ilegible 0x{tok:08x}"))?;
        r.decl = self.sub(r.decl);
        r.gen_args = r.gen_args.into_iter().map(|x| self.sub(x)).collect();
        r.ret = self.sub(r.ret);
        r.params = r.params.into_iter().map(|x| self.sub(x)).collect();
        Ok(Arc::new(r))
    }
    pub fn campo(&self, tok: u32) -> Result<Arc<RefCampo>, String> {
        let mut r = self.m.campo(tok).ok_or_else(|| format!("referencia a campo ilegible 0x{tok:08x}"))?;
        r.decl = self.sub(r.decl);
        r.tipo = self.sub(r.tipo);
        Ok(Arc::new(r))
    }
}

struct Imp<'c, 'm, 'a> {
    c: &'c Ctx<'m, 'a>,
    f: Func,
    pila: Vec<Expr>,
    sents: Vec<Sent>,
    base_locales: V,
    param_fijo: Vec<bool>,
}

type R<T> = Result<T, String>;

fn b(e: Expr) -> Box<Expr> {
    Box::new(e)
}

/// Quita la dirección de una expresión y da el lugar al que apunta, visto como `ti` si se indica.
pub fn lugar(m: &Modulo, dir: Expr, ti: Option<Tipo>) -> Expr {
    let apunta = dir.t.apuntado().cloned().unwrap_or(Tipo::Desconocido);
    let ti = ti.unwrap_or_else(|| apunta.clone());
    if apunta != ti && apunta != Tipo::Desconocido {
        let (x, y) = (m.subyacente(&apunta), m.subyacente(&ti));
        let mismo = (x.tam().is_some() && x.tam() == y.tam() && x.es_entero() == y.es_entero())
            || (x.nom().is_some_and(|n| n.valor == Some(true)) && y.es_entero() && m.info(&x).is_none())
            || (m.es_valor(&apunta) == Some(false) && m.es_valor(&ti) == Some(false))
            || matches!((&x, &y), (Tipo::IntPtr | Tipo::UIntPtr | Tipo::Ptr(_) | Tipo::Func(_), Tipo::IntPtr | Tipo::UIntPtr | Tipo::Ptr(_) | Tipo::Func(_)));
        if !mismo {
            // Reinterpretación: se conserva la dirección con el tipo pedido.
            let es_ref = dir.t.es_ref();
            let nt = if es_ref { Tipo::Ref(Arc::new(ti.clone())) } else { Tipo::Ptr(Arc::new(ti.clone())) };
            return Expr { k: K::Deref(b(Expr { k: K::Conv(b(dir), false, false), t: nt })), t: ti };
        }
    } else if apunta == Tipo::Desconocido && !matches!(dir.t, Tipo::Ref(_)) {
        let nt = Tipo::Ptr(Arc::new(ti.clone()));
        return Expr { k: K::Deref(b(Expr { k: K::Conv(b(dir), false, false), t: nt })), t: ti };
    }
    let k = match dir.k {
        K::DirVar(v) => K::Var(v),
        K::DirCampo(o, f) => K::Campo(o, f),
        K::DirElem(a, i) => K::Elem(a, i),
        K::DirTemp(e) => return *e,
        _ => K::Deref(b(dir)),
    };
    Expr { k, t: if apunta == Tipo::Desconocido { ti } else { apunta } }
}

/// Tipo del resultado de una operación aritmética entre dos operandos.
fn tipo_bin(m: &Modulo, op: Op, x: &Expr, y: &Expr, sin_signo: Option<bool>) -> Tipo {
    let logica = matches!(op, Op::Y | Op::O | Op::Xor);
    if logica {
        let uno = |e: &Expr| matches!(e.k, K::Int(0 | 1));
        if (x.t == Tipo::Bool && (y.t == Tipo::Bool || uno(y))) || (y.t == Tipo::Bool && uno(x)) {
            return Tipo::Bool;
        }
        if x.t == y.t && m.es_enum(&x.t) == Some(true) {
            return x.t.clone();
        }
        if y.es_int().is_some() && m.es_enum(&x.t) == Some(true) {
            return x.t.clone();
        }
        if x.es_int().is_some() && m.es_enum(&y.t) == Some(true) {
            return y.t.clone();
        }
    }
    let (a, c) = (m.subyacente(&x.t), m.subyacente(&y.t));
    if a.es_flotante() || c.es_flotante() {
        return if a == Tipo::R4 && c == Tipo::R4 { Tipo::R4 } else { Tipo::R8 };
    }
    match (&a, &c) {
        (Tipo::Ptr(_) | Tipo::Ref(_), Tipo::Ptr(_) | Tipo::Ref(_)) if op == Op::Menos => return Tipo::IntPtr,
        (Tipo::Ptr(_) | Tipo::Ref(_), _) => return a,
        (_, Tipo::Ptr(_) | Tipo::Ref(_)) => return c,
        _ => {}
    }
    let despl = matches!(op, Op::Izq | Op::Der | Op::DerU);
    let ancho = |z: &Tipo| match z {
        Tipo::I8 | Tipo::U8 => 3,
        Tipo::IntPtr | Tipo::UIntPtr | Tipo::Func(_) => 2,
        _ => 1,
    };
    let w = if despl { ancho(&a) } else { ancho(&a).max(ancho(&c)) };
    let us = match sin_signo {
        Some(s) => s,
        None if despl => matches!(a, Tipo::U4 | Tipo::U8 | Tipo::UIntPtr),
        None => {
            let grande = |z: &Tipo| matches!(z, Tipo::U4 | Tipo::U8 | Tipo::UIntPtr);
            let admite = |z: &Tipo, e: &Expr| grande(z) || matches!(z, Tipo::U1 | Tipo::U2 | Tipo::Char) || e.es_int().is_some();
            (grande(&a) && admite(&c, y)) || (grande(&c) && admite(&a, x))
        }
    };
    match (w, us) {
        (1, false) => Tipo::I4,
        (1, true) => Tipo::U4,
        (2, false) => Tipo::IntPtr,
        (2, true) => Tipo::UIntPtr,
        (_, false) => Tipo::I8,
        (_, true) => Tipo::U8,
    }
}

/// Tipo común de dos valores que se funden en una misma variable de pila.
pub fn unir(m: &Modulo, a: &Tipo, ea: Option<&Expr>, c: &Tipo, ec: Option<&Expr>) -> Tipo {
    if a == c {
        return a.clone();
    }
    let lit = |e: Option<&Expr>| e.and_then(|e| e.es_int());
    match (a, c) {
        (Tipo::Nulo | Tipo::Desconocido, x) | (x, Tipo::Nulo | Tipo::Desconocido) => return x.clone(),
        _ => {}
    }
    let (sa, sc) = (m.subyacente(a), m.subyacente(c));
    if sa.es_entero32() && sc.es_entero32() {
        let cabe = |v: i64, t: &Tipo| match t {
            Tipo::Bool => v == 0 || v == 1,
            _ => crate::ajuste::cabe(v, t),
        };
        if *a == Tipo::I4 && lit(ea).is_some_and(|v| cabe(v, &sc)) {
            return c.clone();
        }
        if *c == Tipo::I4 && lit(ec).is_some_and(|v| cabe(v, &sa)) {
            return a.clone();
        }
        return if sa == Tipo::U4 && sc == Tipo::U4 { Tipo::U4 } else { Tipo::I4 };
    }
    if sa.es_numero() && sc.es_numero() {
        return if sa.es_flotante() { Tipo::R8 } else if matches!(sa, Tipo::I8 | Tipo::U8) { sa } else { sc };
    }
    if matches!(a, Tipo::Ptr(_) | Tipo::Ref(_)) || matches!(c, Tipo::Ptr(_) | Tipo::Ref(_)) {
        return if matches!(a, Tipo::Ptr(_) | Tipo::Ref(_)) { a.clone() } else { c.clone() };
    }
    if m.es_subtipo(a, c) == Some(true) {
        return c.clone();
    }
    if m.es_subtipo(c, a) == Some(true) {
        return a.clone();
    }
    // Antepasado común más cercano.
    let mut x = a.clone();
    for _ in 0..50 {
        let Some(base) = m.info(&x).and_then(|i| i.base.clone()) else { break };
        x = base.sustituir(x.args(), &[]);
        if m.es_subtipo(c, &x) == Some(true) {
            return x;
        }
    }
    Tipo::Objeto
}

struct Rango {
    ini: u32,
    fin: u32,
    clase: ClaseRegion,
}

pub fn importar(c: &Ctx, fila: u32, cuerpo: &Cuerpo) -> R<Func> {
    if let Some(e) = &cuerpo.error {
        return Err(e.clone());
    }
    let m = c.m;
    let ins = &cuerpo.instrs;
    if ins.is_empty() {
        return Err("cuerpo IL vacío".into());
    }
    let firma = m.firma_metodo(fila).ok_or("firma de método ilegible")?;
    let d = m.duenio_metodo.get(fila as usize).copied().unwrap_or(0);
    let mut f = Func {
        vars: vec![],
        bloques: vec![],
        regiones: vec![Region { clase: ClaseRegion::Raiz, padre: 0, entrada: 0 }],
        intentos: vec![],
        ret: c.sub(firma.ret.clone()).limpio(),
        n_params: 0,
        plano: false,
        notas: vec![],
        opacas: 0,
        colas: 0,
    };
    if firma.con_this() {
        let mut ti = c.sub(m.tipo_propio(d));
        if m.es_valor(&ti) == Some(true) {
            ti = Tipo::Ref(Arc::new(ti));
        }
        f.nueva_var(ClaseVar::This, ti);
    }
    for (i, p) in firma.params.iter().enumerate() {
        f.nueva_var(ClaseVar::Param(i as u32), c.sub(p.clone()).limpio());
    }
    f.n_params = f.vars.len();
    let base_locales = f.vars.len() as V;
    for (i, (ti, fijado)) in m.locales(cuerpo.firma_locales).into_iter().enumerate() {
        let v = f.nueva_var(ClaseVar::Local(i as u32), c.sub(ti).limpio());
        f.vars[v as usize].fijada = fijado;
        f.vars[v as usize].ini = true;
    }
    let mut param_fijo = vec![true; f.n_params];
    for i in ins {
        if let (0x0F | 0x10 | 0xFE0A | 0xFE0B, Oper::Int(n)) = (i.op, i.arg) {
            if let Some(x) = param_fijo.get_mut(n as usize) {
                *x = false;
            }
        }
    }

    // Líderes de bloque.
    let fin_il = ins.last().unwrap().sig;
    let idx = |pos: u32| ins.binary_search_by_key(&pos, |i| i.pos).map_err(|_| format!("salto a mitad de instrucción IL_{pos:04x}"));
    let mut lider = vec![false; ins.len()];
    lider[0] = true;
    for (k, i) in ins.iter().enumerate() {
        let mut corta = matches!(i.op, 0x2A | 0x7A | 0xDC | 0xFE11 | 0xFE1A | 0x27);
        match i.arg {
            Oper::Salto(p) => {
                lider[idx(p)?] = true;
                corta = true;
            }
            Oper::Tabla(n) => {
                for p in &cuerpo.tablas[n as usize] {
                    lider[idx(*p)?] = true;
                }
                corta = true;
            }
            _ => {}
        }
        if corta && k + 1 < ins.len() {
            lider[k + 1] = true;
        }
    }

    // Regiones de excepción.
    if cuerpo.manejadores.len() > 2000 {
        return Err("demasiadas cláusulas de excepción".into());
    }
    let mut rangos: Vec<Rango> = Vec::new();
    // Cláusulas de captura sobre el mismo tramo son hermanas aunque haya otras entre medias.
    let mut previos: std::collections::HashMap<(u32, u32), u32> = Default::default();
    for h in &cuerpo.manejadores {
        let captura = matches!(h.clase, ClaseManejador::Captura(_) | ClaseManejador::Filtro(_));
        if h.ini >= h.fin || h.man_ini >= h.man_fin || h.fin > fin_il || h.man_fin > fin_il {
            return Err("cláusula de excepción fuera de rango".into());
        }
        let hermano = if captura { previos.get(&(h.ini, h.fin)).copied() } else { None };
        if hermano.is_none() {
            f.intentos.push(Intento { region: rangos.len() as u32 + 1, mans: vec![], vivo: true });
            rangos.push(Rango { ini: h.ini, fin: h.fin, clase: ClaseRegion::Try(f.intentos.len() as u32 - 1) });
        }
        let i = hermano.unwrap_or(f.intentos.len() as u32 - 1);
        if captura {
            previos.insert((h.ini, h.fin), i);
        }
        let j = f.intentos[i as usize].mans.len() as u32;
        let mut man = Man { clase: ClaseMan::Captura, tipo: None, region: 0, filtro: None, var: None };
        match h.clase {
            ClaseManejador::Captura(tok) => {
                let ti = c.tipo(tok);
                man.var = Some(f.nueva_var(ClaseVar::Excep, ti.clone()));
                man.tipo = Some(ti);
            }
            ClaseManejador::Filtro(p) => {
                if p >= h.man_ini {
                    return Err("filtro de excepción fuera de rango".into());
                }
                man.var = Some(f.nueva_var(ClaseVar::Excep, Tipo::Objeto));
                rangos.push(Rango { ini: p, fin: h.man_ini, clase: ClaseRegion::Filtro(i, j) });
                man.filtro = Some(rangos.len() as u32);
            }
            ClaseManejador::Finally => man.clase = ClaseMan::Finally,
            ClaseManejador::Fallo => man.clase = ClaseMan::Fallo,
        }
        rangos.push(Rango { ini: h.man_ini, fin: h.man_fin, clase: ClaseRegion::Man(i, j) });
        man.region = rangos.len() as u32;
        f.intentos[i as usize].mans.push(man);
    }
    for (i, r) in rangos.iter().enumerate() {
        lider[idx(r.ini)?] = true;
        if r.fin < fin_il {
            lider[idx(r.fin)?] = true;
        }
        let mut mejor: Option<(u32, usize)> = None;
        for (j, q) in rangos.iter().enumerate() {
            if i == j {
                continue;
            }
            let dentro = q.ini <= r.ini && r.fin <= q.fin;
            let fuera = r.fin <= q.ini || q.fin <= r.ini || (r.ini <= q.ini && q.fin <= r.fin);
            if !dentro && !fuera {
                return Err("regiones de excepción entrelazadas".into());
            }
            let tam = q.fin - q.ini;
            if dentro && (tam > r.fin - r.ini || j > i) && mejor.is_none_or(|(t, _)| tam < t) {
                mejor = Some((tam, j));
            }
        }
        f.regiones.push(Region { clase: r.clase, padre: mejor.map_or(0, |x| x.1 as u32 + 1), entrada: 0 });
    }

    // Bloques.
    let mut bloque_de = vec![0u32; ins.len()];
    let mut limites: Vec<(usize, usize)> = Vec::new();
    for k in 0..ins.len() {
        if lider[k] {
            limites.push((k, k + 1));
        } else {
            limites.last_mut().unwrap().1 = k + 1;
        }
        bloque_de[k] = limites.len() as u32 - 1;
    }
    // Región más interna de cada bloque: se recorren las regiones de mayor a menor.
    let mut region_bloque = vec![0u32; limites.len()];
    let mut orden: Vec<usize> = (0..rangos.len()).collect();
    orden.sort_by_key(|i| (std::cmp::Reverse(rangos[*i].fin - rangos[*i].ini), std::cmp::Reverse(*i)));
    if rangos.len().saturating_mul(limites.len()) > 50_000_000 {
        return Err("demasiadas regiones de excepción".into());
    }
    for i in orden {
        let (a, z) = (rangos[i].ini, rangos[i].fin);
        for (n, l) in limites.iter().enumerate() {
            if ins[l.0].pos >= a && ins[l.0].pos < z {
                region_bloque[n] = i as u32 + 1;
            }
        }
    }
    for (i, r) in rangos.iter().enumerate() {
        f.regiones[i + 1].entrada = bloque_de[idx(r.ini)?];
    }
    for (n, l) in limites.iter().enumerate() {
        f.bloques.push(Bloque { pos: ins[l.0].pos, region: region_bloque[n], sents: vec![], term: Term::Nada, vivo: true });
    }

    // Destinos de cada bloque.
    let nb = limites.len();
    let destino = |pos: u32| -> R<N> { Ok(bloque_de[idx(pos)?]) };
    let mut sucs: Vec<Vec<N>> = Vec::with_capacity(nb);
    for (n, l) in limites.iter().enumerate() {
        let u = &ins[l.1 - 1];
        let mut v = Vec::new();
        match (u.op, u.arg) {
            (_, Oper::Salto(p)) => v.push(destino(p)?),
            (_, Oper::Tabla(k)) => {
                for p in &cuerpo.tablas[k as usize] {
                    v.push(destino(*p)?);
                }
            }
            _ => {}
        }
        let termina = matches!(u.op, 0x2A | 0x7A | 0xDC | 0xFE11 | 0xFE1A | 0x27 | 0x2B | 0x38 | 0xDD | 0xDE);
        if !termina && n + 1 < nb {
            v.push(n as N + 1);
        }
        sucs.push(v);
    }
    let mut n_pred = vec![0u32; nb];
    for v in &sucs {
        let mut w = v.clone();
        w.sort_unstable();
        w.dedup();
        w.iter().for_each(|s| n_pred[*s as usize] += 1);
    }

    // Recorrido en postorden inverso desde la entrada y los manejadores.
    let mut raices: Vec<(N, Option<V>)> = vec![(0, None)];
    for i in &f.intentos {
        for h in &i.mans {
            raices.push((f.regiones[h.region as usize].entrada, h.var));
            if let Some(x) = h.filtro {
                raices.push((f.regiones[x as usize].entrada, h.var));
            }
        }
    }
    let mut visto = vec![false; nb];
    let mut post = Vec::new();
    for (r, _) in raices.iter().rev() {
        if std::mem::replace(&mut visto[*r as usize], true) {
            continue;
        }
        let mut pila = vec![(*r, 0usize)];
        while let Some((x, i)) = pila.last_mut() {
            if let Some(s) = sucs[*x as usize].get(*i) {
                *i += 1;
                if !std::mem::replace(&mut visto[*s as usize], true) {
                    pila.push((*s, 0));
                }
            } else {
                post.push(*x);
                pila.pop();
            }
        }
    }
    post.reverse();

    // Ranuras de pila compartidas: grupos de bloques con un predecesor común.
    let mut grupo: Vec<u32> = (0..nb as u32).collect();
    fn raiz(g: &mut [u32], mut x: u32) -> u32 {
        while g[x as usize] != x {
            g[x as usize] = g[g[x as usize] as usize];
            x = g[x as usize];
        }
        x
    }
    for v in &sucs {
        let mut ant = None;
        for s in v.iter().filter(|s| n_pred[**s as usize] > 1) {
            if let Some(a) = ant {
                let (p, q) = (raiz(&mut grupo, a), raiz(&mut grupo, *s));
                grupo[p as usize] = q;
            }
            ant = Some(*s);
        }
    }
    let mut ranuras: std::collections::HashMap<(u32, usize), V> = Default::default();
    let mut entrada: Vec<Option<Vec<Expr>>> = vec![None; nb];
    entrada[0] = Some(vec![]);
    for (r, v) in &raices[1..] {
        entrada[*r as usize] = Some(v.iter().map(|v| f.e(*v)).collect());
    }

    let mut imp = Imp { c, f, pila: vec![], sents: vec![], base_locales, param_fijo };
    for &n in &post {
        let (a, z) = limites[n as usize];
        imp.pila = entrada[n as usize].take().unwrap_or_default();
        // Las ranuras se leen con el tipo ya unificado.
        for e in &mut imp.pila {
            if let K::Var(v) = e.k {
                e.t = imp.f.vars[v as usize].t.clone();
            }
        }
        imp.sents = Vec::new();
        let mut pref: Option<Tipo> = None;
        let mut term = Term::Nada;
        let mut hecho = false;
        for i in &ins[a..z] {
            match imp.instr(i, &mut pref, cuerpo).map_err(|e| format!("IL_{:04x}: {e}", i.pos))? {
                Paso::Sigue => {}
                Paso::Fin(t) => {
                    term = t;
                    hecho = true;
                }
            }
        }
        let s = &sucs[n as usize];
        if !hecho {
            term = match s.first() {
                Some(x) => Term::Ir(*x),
                None => return Err("el flujo llega al final del método sin «ret»".into()),
            };
        }
        // Los destinos vienen como marcadores; aquí se ponen los bloques reales.
        match &mut term {
            Term::Ir(x) => *x = s[0],
            Term::Si(_, x, y) => {
                if s.len() < 2 {
                    return Err("salto condicional al final del método".into());
                }
                *x = s[0];
                *y = s[1];
            }
            Term::Cambio(_, v, d) => {
                *d = *s.last().unwrap();
                *v = s[..s.len() - 1].to_vec();
            }
            _ => {}
        }
        if !imp.pila.is_empty() && !s.is_empty() {
            let mut hechas: Vec<V> = Vec::new();
            for &x in s {
                if n_pred[x as usize] == 1 {
                    entrada[x as usize] = Some(imp.pila.clone());
                    continue;
                }
                let g = raiz(&mut grupo, x);
                let mut v = Vec::new();
                for d in 0..imp.pila.len() {
                    let e = imp.pila[d].clone();
                    let var = match ranuras.get(&(g, d)) {
                        Some(v) => *v,
                        None => {
                            let v = imp.f.nueva_var(ClaseVar::Pila, Tipo::Desconocido);
                            ranuras.insert((g, d), v);
                            v
                        }
                    };
                    if !hechas.contains(&var) {
                        hechas.push(var);
                        let tv = imp.f.vars[var as usize].t.clone();
                        let nt = if tv == Tipo::Desconocido { e.t.clone() } else { unir(m, &tv, None, &e.t, Some(&e)) };
                        // Un literal 0/1 previo se reinterpreta al conocer que el otro lado es bool.
                        imp.f.vars[var as usize].t = nt;
                        if e.es_var() != Some(var) {
                            imp.sents.push(Sent::Expr(Expr::asig(imp.f.e(var), e)));
                        }
                    }
                    v.push(imp.f.e(var));
                }
                match &entrada[x as usize] {
                    Some(w) if w.len() != v.len() => return Err("la pila no cuadra en un punto de unión".into()),
                    _ => entrada[x as usize] = Some(v),
                }
            }
        } else if imp.pila.is_empty() && s.iter().any(|x| entrada[*x as usize].as_ref().is_some_and(|w| !w.is_empty())) {
            return Err("la pila no cuadra en un punto de unión".into());
        }
        let bl = &mut imp.f.bloques[n as usize];
        bl.sents = std::mem::take(&mut imp.sents);
        bl.term = term;
    }
    let mut f = imp.f;
    retipar_ranuras(m, &mut f);
    f.podar();
    Ok(f)
}

/// Ajusta el tipo de las ranuras de pila cuando todas sus fuentes son literales o de un mismo tipo.
fn retipar_ranuras(m: &Modulo, f: &mut Func) {
    let mut fuentes: std::collections::HashMap<V, Vec<(Tipo, Option<i64>)>> = Default::default();
    for bl in &f.bloques {
        for s in &bl.sents {
            if let Sent::Expr(Expr { k: K::Asig(l, r), .. }) = s {
                if let K::Var(v) = l.k {
                    if f.vars[v as usize].clase == ClaseVar::Pila {
                        fuentes.entry(v).or_default().push((r.t.clone(), r.es_int()));
                    }
                }
            }
        }
    }
    let mut cambio = false;
    for (v, fs) in fuentes {
        if fs.len() < 2 {
            continue;
        }
        let tipado: Vec<&Tipo> = fs.iter().filter(|x| x.1.is_none() || x.0 != Tipo::I4).map(|x| &x.0).filter(|t| **t != Tipo::Nulo).collect();
        let Some(p) = tipado.first() else { continue };
        if tipado.iter().all(|x| x == p) && f.vars[v as usize].t != **p {
            let s = m.subyacente(p);
            let ok = fs.iter().all(|x| match x.1 {
                Some(n) if s == Tipo::Bool => n == 0 || n == 1,
                Some(n) if s.es_entero32() => crate::ajuste::cabe(n, &s),
                _ => true,
            });
            if ok {
                f.vars[v as usize].t = (*p).clone();
                cambio = true;
            }
        }
    }
    if cambio {
        let ts: Vec<Tipo> = f.vars.iter().map(|v| v.t.clone()).collect();
        f.cada_expr_mut(&mut |e| {
            e.recorrer_mut(&mut |x| {
                if let K::Var(v) = x.k {
                    x.t = ts[v as usize].clone();
                }
            })
        });
    }
}

/// Si `x` es un accesor de propiedad o indizador, su nombre y si es de lectura.
fn propiedad_de(m: &Modulo, x: &RefMetodo, n_args: usize) -> Option<(Arc<str>, bool)> {
    let extra = n_args - x.con_this() as usize;
    if x.firma.n_gen != 0 {
        return None;
    }
    if x.def != 0 {
        if let Some((ac, n)) = m.sueltos().get(&x.def) {
            let lee = *ac == crate::modulo::Accesor::Get;
            let fuera = x.nombre.contains('.') || extra > !lee as usize && !x.con_this();
            return (!fuera && matches!(ac, crate::modulo::Accesor::Get | crate::modulo::Accesor::Set)).then(|| (n.as_str().into(), lee));
        }
        let (ac, tb, fila) = *m.accesores.get(&x.def)?;
        let lee = match ac {
            crate::modulo::Accesor::Get => true,
            crate::modulo::Accesor::Set => false,
            _ => return None,
        };
        if tb != t::PROPERTY {
            return None;
        }
        let nombre = m.meta.texto(t::PROPERTY, fila, 1);
        let indice = extra > !lee as usize;
        // Los accesores explícitos de interfaz no se pueden nombrar; los indizadores deben ser el predeterminado.
        if nombre.contains('.') || (indice && (!x.con_this() || Some(nombre) != indizador(m, &x.decl).as_deref())) {
            return None;
        }
        return Some((nombre.into(), lee));
    }
    let (lee, nombre) = match x.nombre.strip_prefix("get_") {
        Some(n) => (true, n),
        None => (false, x.nombre.strip_prefix("set_")?),
    };
    if nombre.is_empty() || nombre.contains('.') || (*x.ret.pelado() == Tipo::Void) == lee || (!lee && extra == 0) {
        return None;
    }
    if m.info_metodo(x).is_some_and(|i| !i.especial) {
        return None;
    }
    if extra > !lee as usize && !(x.con_this() && (nombre == "Item" || (nombre == "Chars" && (x.decl == Tipo::Cadena || x.decl.es("System.Text", "StringBuilder"))) || nombre == "ItemOf")) {
        return None;
    }
    Some((nombre.into(), lee))
}

/// Nombre del indizador de un tipo del módulo.
pub fn indizador(m: &Modulo, ti: &Tipo) -> Option<String> {
    let d = ti.nom().map(|n| n.def).filter(|d| *d != 0)?;
    match m.attr(t::TYPEDEF, d, "DefaultMemberAttribute")?.fijos.first()? {
        crate::modulo::ValorAttr::Cadena(s) => s.clone(),
        _ => None,
    }
}

enum Paso {
    Sigue,
    Fin(Term),
}

impl Imp<'_, '_, '_> {
    fn pop(&mut self) -> R<Expr> {
        self.pila.pop().ok_or_else(|| "pila de evaluación vacía".into())
    }

    fn push(&mut self, e: Expr) {
        let puro = match &e.k {
            K::Nulo | K::Int(_) | K::R4(_) | K::R8(_) | K::Cad(_) | K::DirVar(_) | K::TokTipo(_) | K::TokCampo(_)
            | K::TokMetodo(_) | K::TipoDe(_) | K::TamDe(_) | K::DirFunc(_, None) => true,
            K::Var(v) => {
                let x = &self.f.vars[*v as usize];
                x.clase == ClaseVar::Pila || x.clase == ClaseVar::Excep || self.param_fijo.get(*v as usize) == Some(&true)
            }
            _ => false,
        };
        if puro {
            self.pila.push(e);
        } else {
            let v = self.f.nueva_var(ClaseVar::Pila, e.t.clone());
            let lv = self.f.e(v);
            self.sents.push(Sent::Expr(Expr::asig(lv.clone(), e)));
            self.pila.push(lv);
        }
    }
    fn poner(&mut self, k: K, t: Tipo) {
        self.push(Expr { k, t })
    }
    fn hacer(&mut self, e: Expr) {
        self.sents.push(Sent::Expr(e));
    }

    fn arg(&self, n: i64) -> R<V> {
        if (n as usize) < self.f.n_params { Ok(n as V) } else { Err("parámetro inexistente".into()) }
    }
    fn local(&self, n: i64) -> R<V> {
        let v = self.base_locales as usize + n as usize;
        match self.f.vars.get(v) {
            Some(x) if x.clase == ClaseVar::Local(n as u32) => Ok(v as V),
            _ => Err("variable local inexistente".into()),
        }
    }

    fn binaria(&mut self, op: Op, chk: bool, us: Option<bool>) -> R<()> {
        let y = self.pop()?;
        let x = self.pop()?;
        let t = tipo_bin(self.c.m, op, &x, &y, us);
        self.poner(K::Bin(op, b(x), b(y), chk), t);
        Ok(())
    }

    fn comparar(&mut self, op: Cmp, un: bool) -> R<Expr> {
        let y = self.pop()?;
        let x = self.pop()?;
        Ok(self.comparacion(op, x, y, un))
    }

    fn comparacion(&self, op: Cmp, x: Expr, y: Expr, un: bool) -> Expr {
        let m = self.c.m;
        let cero = |e: &Expr| matches!(e.k, K::Nulo | K::Int(0));
        let no_num = |t: &Tipo| !m.subyacente(t).es_numero();
        // `x > null` sin signo es la forma en que el IL dice `x != null`.
        let (op, un) = match op {
            Cmp::Mayor if un && cero(&y) && !m.subyacente(&x.t).es_flotante() => (Cmp::Dist, true),
            Cmp::Menor if un && cero(&x) && !m.subyacente(&y.t).es_flotante() => (Cmp::Dist, true),
            Cmp::Dist => (op, true),
            Cmp::Igual => (op, false),
            _ => (op, un),
        };
        let es_nulo = |e: &Expr| matches!(e.k, K::Nulo);
        if es_nulo(&y) || es_nulo(&x) || no_num(&x.t) {
            return Expr { k: K::Cmp(op, b(x), b(y), un), t: Tipo::Bool };
        }
        // bool contra 0/1.
        if matches!(op, Cmp::Igual | Cmp::Dist) && x.t == Tipo::Bool {
            if let K::Int(v @ (0 | 1)) = y.k {
                return if (v == 1) == (op == Cmp::Igual) { x } else { negar(x) };
            }
        }
        Expr { k: K::Cmp(op, b(x), b(y), un), t: Tipo::Bool }
    }

    fn conv(&mut self, t: Tipo, chk: bool, un: bool) -> R<()> {
        let e = self.pop()?;
        // Una dirección convertida a nativa pasa a ser puntero.
        if matches!(t, Tipo::IntPtr | Tipo::UIntPtr) {
            match &e.t {
                Tipo::Ref(x) => {
                    let p = Tipo::Ptr(x.clone());
                    self.poner(K::Conv(b(e), false, false), p);
                    return Ok(());
                }
                Tipo::Ptr(_) | Tipo::Func(_) => {
                    self.push(e);
                    return Ok(());
                }
                _ => {}
            }
        }
        self.poner(K::Conv(b(e), chk, un), t);
        Ok(())
    }

    fn cargar_dir(&mut self, t: Option<Tipo>) -> R<()> {
        let d = self.pop()?;
        let e = lugar(self.c.m, d, t.clone());
        // Con el mismo tamaño y distinto signo, el IL lee con el signo pedido.
        if let Some(t) = t {
            let s = self.c.m.subyacente(&e.t);
            // Estructura ajena leída como entero: es un enumerado de una dependencia que no está.
            if s.nom().is_some_and(|n| n.valor == Some(true)) && t.es_entero() && self.c.m.info(&s).is_none() {
                let k = K::Conv(b(e), false, false);
                self.poner(k, t);
                return Ok(());
            }
            if s != t && s.tam().is_some_and(|n| n < 4) && t.tam() == s.tam() && s.sin_signo() != t.sin_signo() {
                let k = K::Conv(b(e), false, false);
                self.poner(k, t);
                return Ok(());
            }
        }
        self.push(e);
        Ok(())
    }
    fn guardar_dir(&mut self, t: Option<Tipo>) -> R<()> {
        let v = self.pop()?;
        let d = self.pop()?;
        let lv = lugar(self.c.m, d, t);
        self.hacer(Expr::asig(lv, v));
        Ok(())
    }
    fn elem(&mut self, t: Option<Tipo>) -> R<()> {
        let i = self.pop()?;
        let a = self.pop()?;
        let te = match &a.t {
            Tipo::Mat(e, 0) => (**e).clone(),
            _ => t.unwrap_or(Tipo::Desconocido),
        };
        self.poner(K::Elem(b(a), vec![i]), te);
        Ok(())
    }
    fn guardar_elem(&mut self, t: Option<Tipo>) -> R<()> {
        let v = self.pop()?;
        let i = self.pop()?;
        let a = self.pop()?;
        let te = match &a.t {
            Tipo::Mat(e, 0) => (**e).clone(),
            _ => t.unwrap_or(Tipo::Desconocido),
        };
        self.hacer(Expr::asig(Expr { k: K::Elem(b(a), vec![i]), t: te }, v));
        Ok(())
    }
    /// Objeto o dirección sobre el que se accede a un campo.
    fn objeto_campo(&mut self) -> R<Box<Expr>> {
        Ok(b(self.pop()?))
    }

    fn bif(&mut self, i: &Instr) -> R<Paso> {
        let corto = |x: u16| if x >= 0x38 { x - 0x38 } else { x - 0x2B };
        let e = match corto(i.op) {
            0 => return Ok(Paso::Fin(Term::Ir(0))),
            n @ (1 | 2) => {
                let e = self.pop()?;
                let c = self.verdad(e);
                if n == 1 { negar(c) } else { c }
            }
            3 => self.comparar(Cmp::Igual, false)?,
            4 => self.comparar(Cmp::MayorI, false)?,
            5 => self.comparar(Cmp::Mayor, false)?,
            6 => self.comparar(Cmp::MenorI, false)?,
            7 => self.comparar(Cmp::Menor, false)?,
            8 => self.comparar(Cmp::Dist, true)?,
            9 => self.comparar(Cmp::MayorI, true)?,
            10 => self.comparar(Cmp::Mayor, true)?,
            11 => self.comparar(Cmp::MenorI, true)?,
            _ => self.comparar(Cmp::Menor, true)?,
        };
        Ok(Paso::Fin(Term::Si(e, 0, 0)))
    }

    /// Valor de pila visto como condición.
    fn verdad(&self, e: Expr) -> Expr {
        verdad(self.c.m, e)
    }

    fn llamar(&mut self, tok: u32, virt: bool, constr: Option<Tipo>) -> R<()> {
        let m = self.c.metodo(tok)?;
        let mut args = self.sacar(m.params.len())?;
        if m.con_this() {
            let o = self.pop()?;
            args.insert(0, o);
        }
        if let Tipo::Mat(e, _) = &m.decl {
            // Accesores especiales de matrices multidimensionales.
            let mut it = args.into_iter();
            let a = it.next().ok_or("matriz sin receptor")?;
            let mut idx: Vec<Expr> = it.collect();
            let te = (**e).clone();
            match &*m.nombre {
                "Get" => self.poner(K::Elem(b(a), idx), te),
                "Set" => {
                    let v = idx.pop().ok_or("matriz sin valor")?;
                    self.hacer(Expr::asig(Expr { k: K::Elem(b(a), idx), t: te }, v));
                }
                "Address" => self.poner(K::DirElem(b(a), idx), Tipo::Ref(Arc::new(te))),
                _ => return Err(format!("método de matriz desconocido «{}»", m.nombre)),
            }
            return Ok(());
        }
        if m.es("System", "Type", "GetTypeFromHandle") && args.len() == 1 {
            if let K::TokTipo(ti) = &args[0].k {
                let k = K::TipoDe(ti.clone());
                self.poner(k, tipo_system("Type"));
                return Ok(());
            }
        }
        let t = m.ret.limpio();
        if let Some((nombre, lee)) = propiedad_de(self.c.m, &m, args.len()) {
            let mut args = args;
            if lee {
                self.poner(K::Prop { nombre, m, virt, constr, args }, t);
            } else {
                let v = args.pop().ok_or("propiedad sin valor")?;
                if args.len() < m.con_this() as usize {
                    return Err("propiedad sin receptor".into());
                }
                let tv = m.params.last().map_or(Tipo::Desconocido, |p| p.limpio());
                self.hacer(Expr::asig(Expr { k: K::Prop { nombre, m, virt, constr, args }, t: tv }, v));
            }
            return Ok(());
        }
        // `call S::.ctor` sobre la dirección de una estructura: lugar = new S(...).
        if &*m.nombre == ".ctor" && args.first().is_some_and(|a| a.t.es_ref()) && args[0].es_var().is_none_or(|v| self.f.vars[v as usize].clase != ClaseVar::This) && args.len() == m.params.len() + 1 && !m.de("System", "Decimal") {
            let mut args = args;
            let d = args.remove(0);
            if d.t.apuntado() == Some(&m.decl) {
                let lv = lugar(self.c.m, d, None);
                let e = Expr { k: K::Nuevo(m.clone(), args), t: m.decl.clone() };
                self.hacer(Expr::asig(lv, e));
                return Ok(());
            }
            args.insert(0, d);
            self.hacer(Expr { k: K::Llamar { m, virt, constr, args, forma: 0 }, t });
            return Ok(());
        }
        let e = Expr { k: K::Llamar { m, virt, constr, args, forma: 0 }, t: t.clone() };
        if t == Tipo::Void {
            self.hacer(e);
        } else {
            self.push(e);
        }
        Ok(())
    }
    fn sacar(&mut self, n: usize) -> R<Vec<Expr>> {
        if self.pila.len() < n {
            return Err("pila de evaluación vacía".into());
        }
        Ok(self.pila.split_off(self.pila.len() - n))
    }

    /// Llamada a un método de `Unsafe` con el mismo significado que la instrucción.
    fn unsafe_(&mut self, nombre: &str, params: Vec<Tipo>, args: Vec<Expr>) {
        let m = RefMetodo {
            decl: tipo_ext("System.Runtime.CompilerServices", "Unsafe"),
            nombre: nombre.into(),
            firma: Firma { conv: 0, n_gen: 0, ret: Tipo::Void, params: params.clone(), centinela: None },
            gen_args: vec![],
            ret: Tipo::Void,
            params,
            def: 0,
        };
        self.hacer(Expr { k: K::Llamar { m: Arc::new(m), virt: false, constr: None, args, forma: 0 }, t: Tipo::Void });
    }

    fn instr(&mut self, i: &Instr, pref: &mut Option<Tipo>, cuerpo: &Cuerpo) -> R<Paso> {
        let n = if let Oper::Int(n) = i.arg { n } else { 0 };
        let tok = if let Oper::Token(x) = i.arg { x } else { 0 };
        let constr = if i.op == 0xFE16 { None } else { pref.take() };
        let vp = || Tipo::Ptr(Arc::new(Tipo::Void));
        match i.op {
            0xFE14 => self.f.colas += 1,
            0x00 | 0x01 | 0xFE12 | 0xFE13 | 0xFE19 | 0xFE1E => {}
            0x02..=0x05 => {
                let v = self.arg(i.op as i64 - 2)?;
                self.push(self.f.e(v));
            }
            0x0E | 0xFE09 => {
                let v = self.arg(n)?;
                self.push(self.f.e(v));
            }
            0x0F | 0xFE0A => {
                let v = self.arg(n)?;
                let t = Tipo::Ref(Arc::new(self.f.vars[v as usize].t.clone()));
                self.poner(K::DirVar(v), t);
            }
            0x10 | 0xFE0B => {
                let v = self.arg(n)?;
                let e = self.pop()?;
                self.hacer(Expr::asig(self.f.e(v), e));
            }
            0x06..=0x09 => {
                let v = self.local(i.op as i64 - 6)?;
                self.push(self.f.e(v));
            }
            0x11 | 0xFE0C => {
                let v = self.local(n)?;
                self.push(self.f.e(v));
            }
            0x12 | 0xFE0D => {
                let v = self.local(n)?;
                let t = Tipo::Ref(Arc::new(self.f.vars[v as usize].t.clone()));
                self.poner(K::DirVar(v), t);
            }
            0x0A..=0x0D | 0x13 | 0xFE0E => {
                let v = self.local(if i.op <= 0x0D { i.op as i64 - 10 } else { n })?;
                let e = self.pop()?;
                self.hacer(Expr::asig(self.f.e(v), e));
            }
            0x14 => self.push(Expr::nulo()),
            0x15..=0x1E => self.push(Expr::int(i.op as i64 - 0x16)),
            0x1F | 0x20 => self.push(Expr::int(n)),
            0x21 => self.poner(K::Int(n), Tipo::I8),
            0x22 => {
                if let Oper::R4(x) = i.arg {
                    self.poner(K::R4(x), Tipo::R4)
                }
            }
            0x23 => {
                if let Oper::R8(x) = i.arg {
                    self.poner(K::R8(x), Tipo::R8)
                }
            }
            0x25 => {
                let e = self.pop()?;
                self.push(e);
                let e = self.pila.last().unwrap().clone();
                self.pila.push(e);
            }
            0x26 => {
                let e = self.pop()?;
                self.hacer(e);
            }
            0x27 => return Err("la instrucción «jmp» no tiene equivalente en C#".into()),
            0x28 => self.llamar(tok, false, constr)?,
            0x6F => self.llamar(tok, true, constr)?,
            0x29 => {
                let f = self.c.m.firma_suelta(tok).ok_or("firma de «calli» ilegible")?;
                let f = f.sustituir(&self.c.targs, &self.c.margs);
                let p = self.pop()?;
                let args = self.sacar(f.params.len() + f.con_this() as usize)?;
                let t = f.ret.limpio();
                let e = Expr { k: K::LlamarPtr(Arc::new(f), b(p), args), t: t.clone() };
                if t == Tipo::Void { self.hacer(e) } else { self.push(e) }
            }
            0x2A => {
                let e = if self.f.ret == Tipo::Void { None } else { Some(self.pop()?) };
                return Ok(Paso::Fin(Term::Ret(e)));
            }
            0x2B..=0x44 => return self.bif(i),
            0x45 => {
                let e = self.pop()?;
                let v = if let Oper::Tabla(k) = i.arg { vec![0; cuerpo.tablas[k as usize].len()] } else { vec![] };
                return Ok(Paso::Fin(Term::Cambio(e, v, 0)));
            }
            0x46..=0x4F => {
                let t = [Tipo::I1, Tipo::U1, Tipo::I2, Tipo::U2, Tipo::I4, Tipo::U4, Tipo::I8, Tipo::IntPtr, Tipo::R4, Tipo::R8][i.op as usize - 0x46].clone();
                self.cargar_dir(Some(t))?;
            }
            0x50 => {
                let t = self.pila.last().and_then(|e| e.t.apuntado()).is_none().then_some(Tipo::Objeto);
                self.cargar_dir(t)?;
            }
            0x51 => {
                let n = self.pila.len();
                let t = self.pila.get(n.wrapping_sub(2)).and_then(|e| e.t.apuntado()).is_none().then_some(Tipo::Objeto);
                self.guardar_dir(t)?;
            }
            0x52..=0x57 | 0xDF => {
                let t = if i.op == 0xDF { Tipo::IntPtr } else { [Tipo::I1, Tipo::I2, Tipo::I4, Tipo::I8, Tipo::R4, Tipo::R8][i.op as usize - 0x52].clone() };
                self.guardar_dir(Some(t))?;
            }
            0x58 => self.binaria(Op::Mas, false, None)?,
            0x59 => self.binaria(Op::Menos, false, None)?,
            0x5A => self.binaria(Op::Por, false, None)?,
            0x5B => self.binaria(Op::Div, false, Some(false))?,
            0x5C => self.binaria(Op::Div, false, Some(true))?,
            0x5D => self.binaria(Op::Resto, false, Some(false))?,
            0x5E => self.binaria(Op::Resto, false, Some(true))?,
            0x5F => self.binaria(Op::Y, false, None)?,
            0x60 => self.binaria(Op::O, false, None)?,
            0x61 => self.binaria(Op::Xor, false, None)?,
            0x62 => self.binaria(Op::Izq, false, None)?,
            0x63 => self.binaria(Op::Der, false, Some(false))?,
            0x64 => self.binaria(Op::DerU, false, Some(true))?,
            0xD6 => self.binaria(Op::Mas, true, Some(false))?,
            0xD7 => self.binaria(Op::Mas, true, Some(true))?,
            0xD8 => self.binaria(Op::Por, true, Some(false))?,
            0xD9 => self.binaria(Op::Por, true, Some(true))?,
            0xDA => self.binaria(Op::Menos, true, Some(false))?,
            0xDB => self.binaria(Op::Menos, true, Some(true))?,
            0x65 | 0x66 => {
                let e = self.pop()?;
                let s = self.c.m.subyacente(&e.t);
                let t = match &s {
                    _ if i.op == 0x66 && self.c.m.es_enum(&e.t) == Some(true) => e.t.clone(),
                    Tipo::I8 | Tipo::IntPtr | Tipo::R4 | Tipo::R8 => s,
                    Tipo::U8 if i.op == 0x65 => Tipo::I8,
                    Tipo::UIntPtr if i.op == 0x65 => Tipo::IntPtr,
                    Tipo::U8 | Tipo::UIntPtr => s,
                    Tipo::U4 if i.op == 0x66 => s,
                    _ => Tipo::I4,
                };
                self.poner(if i.op == 0x65 { K::Neg(b(e), false) } else { K::Compl(b(e)) }, t);
            }
            0x67 => self.conv(Tipo::I1, false, false)?,
            0x68 => self.conv(Tipo::I2, false, false)?,
            0x69 => self.conv(Tipo::I4, false, false)?,
            0x6A => self.conv(Tipo::I8, false, false)?,
            0x6B => self.conv(Tipo::R4, false, false)?,
            0x6C => self.conv(Tipo::R8, false, false)?,
            0x6D => self.conv(Tipo::U4, false, false)?,
            0x6E => self.conv(Tipo::U8, false, true)?,
            0x76 => self.conv(Tipo::R8, false, true)?,
            0xD1 => self.conv(Tipo::U2, false, false)?,
            0xD2 => self.conv(Tipo::U1, false, false)?,
            0xD3 => self.conv(Tipo::IntPtr, false, false)?,
            0xE0 => self.conv(Tipo::UIntPtr, false, true)?,
            0x82..=0x8B => {
                let t = [Tipo::I1, Tipo::I2, Tipo::I4, Tipo::I8, Tipo::U1, Tipo::U2, Tipo::U4, Tipo::U8, Tipo::IntPtr, Tipo::UIntPtr][i.op as usize - 0x82].clone();
                self.conv(t, true, true)?;
            }
            0xB3..=0xBA => {
                let t = [Tipo::I1, Tipo::U1, Tipo::I2, Tipo::U2, Tipo::I4, Tipo::U4, Tipo::I8, Tipo::U8][i.op as usize - 0xB3].clone();
                self.conv(t, true, false)?;
            }
            0xD4 => self.conv(Tipo::IntPtr, true, false)?,
            0xD5 => self.conv(Tipo::UIntPtr, true, false)?,
            0x70 => {
                let t = self.c.tipo(tok);
                let s = self.pop()?;
                let v = lugar(self.c.m, s, Some(t.clone()));
                self.push(v);
                self.guardar_dir(Some(t))?;
            }
            0x71 => {
                let t = self.c.tipo(tok);
                self.cargar_dir(Some(t))?;
            }
            0x81 => {
                let t = self.c.tipo(tok);
                self.guardar_dir(Some(t))?;
            }
            0x72 => {
                let s = self.c.m.meta.cadena_usuario(tok & 0xffffff);
                self.poner(K::Cad(s.into()), Tipo::Cadena);
            }
            0x73 => {
                let m = self.c.metodo(tok)?;
                let args = self.sacar(m.params.len())?;
                let t = m.decl.clone();
                if let Tipo::Mat(_, r) = &t {
                    if args.len() != *r as usize {
                        return Err("matriz con límites inferiores".into());
                    }
                    self.poner(K::NuevaMat(args), t);
                } else {
                    self.poner(K::Nuevo(m, args), t);
                }
            }
            0x74 => {
                let e = self.pop()?;
                let t = self.c.tipo(tok);
                self.poner(K::Cast(b(e)), t);
            }
            0x75 => {
                let e = self.pop()?;
                let t = self.c.tipo(tok);
                let r = if self.c.m.es_valor(&t) == Some(false) { t.clone() } else { Tipo::Objeto };
                self.poner(K::EsInst(b(e), t), r);
            }
            0x79 => {
                let e = self.pop()?;
                let t = self.c.tipo(tok);
                self.poner(K::Desencajar(b(e)), Tipo::Ref(Arc::new(t)));
            }
            0xA5 => {
                let e = self.pop()?;
                let t = self.c.tipo(tok);
                self.poner(K::Cast(b(e)), t);
            }
            0x8C => {
                let mut e = self.pop()?;
                let t = self.c.tipo(tok);
                if self.c.m.es_valor(&t) == Some(false) {
                    self.push(e);
                } else {
                    if e.t != t {
                        e = Expr { k: K::Conv(b(e), false, false), t };
                    }
                    self.poner(K::Caja(b(e)), Tipo::Objeto);
                }
            }
            0x7A => {
                let e = self.pop()?;
                self.pila.clear();
                return Ok(Paso::Fin(Term::Lanzar(e)));
            }
            0x7B => {
                let f = self.c.campo(tok)?;
                let o = self.objeto_campo()?;
                let t = f.tipo.limpio();
                let est = f.def != 0 && self.c.m.meta.celda(t::FIELD, f.def, 0) & 0x10 != 0;
                self.poner(K::Campo((!est).then_some(o), f), t);
            }
            0x7C => {
                let f = self.c.campo(tok)?;
                let o = self.objeto_campo()?;
                let t = Tipo::Ref(Arc::new(f.tipo.limpio()));
                let est = f.def != 0 && self.c.m.meta.celda(t::FIELD, f.def, 0) & 0x10 != 0;
                self.poner(K::DirCampo((!est).then_some(o), f), t);
            }
            0x7D => {
                let f = self.c.campo(tok)?;
                let v = self.pop()?;
                let o = self.objeto_campo()?;
                let t = f.tipo.limpio();
                let est = f.def != 0 && self.c.m.meta.celda(t::FIELD, f.def, 0) & 0x10 != 0;
                self.hacer(Expr::asig(Expr { k: K::Campo((!est).then_some(o), f), t }, v));
            }
            0x7E => {
                let f = self.c.campo(tok)?;
                let t = f.tipo.limpio();
                self.poner(K::Campo(None, f), t);
            }
            0x7F => {
                let f = self.c.campo(tok)?;
                let t = Tipo::Ref(Arc::new(f.tipo.limpio()));
                self.poner(K::DirCampo(None, f), t);
            }
            0x80 => {
                let f = self.c.campo(tok)?;
                let v = self.pop()?;
                let t = f.tipo.limpio();
                self.hacer(Expr::asig(Expr { k: K::Campo(None, f), t }, v));
            }
            0x8D => {
                let e = self.pop()?;
                let t = self.c.tipo(tok);
                self.poner(K::NuevaMat(vec![e]), Tipo::Mat(Arc::new(t), 0));
            }
            0x8E => {
                let e = self.pop()?;
                self.poner(K::Largo(b(e)), Tipo::UIntPtr);
            }
            0x8F => {
                let ix = self.pop()?;
                let a = self.pop()?;
                let t = self.c.tipo(tok);
                self.poner(K::DirElem(b(a), vec![ix]), Tipo::Ref(Arc::new(t)));
            }
            0x90..=0x99 => {
                let t = [Tipo::I1, Tipo::U1, Tipo::I2, Tipo::U2, Tipo::I4, Tipo::U4, Tipo::I8, Tipo::IntPtr, Tipo::R4, Tipo::R8][i.op as usize - 0x90].clone();
                self.elem(Some(t))?;
            }
            0x9A => self.elem(Some(Tipo::Objeto))?,
            0xA3 => {
                let t = self.c.tipo(tok);
                self.elem(Some(t))?;
            }
            0x9B..=0xA1 => {
                let t = [Tipo::IntPtr, Tipo::I1, Tipo::I2, Tipo::I4, Tipo::I8, Tipo::R4, Tipo::R8][i.op as usize - 0x9B].clone();
                self.guardar_elem(Some(t))?;
            }
            0xA2 => self.guardar_elem(Some(Tipo::Objeto))?,
            0xA4 => {
                let t = self.c.tipo(tok);
                self.guardar_elem(Some(t))?;
            }
            0xD0 => {
                let (k, n) = match tok >> 24 {
                    0x01 | 0x02 | 0x1b => (K::TokTipo(self.c.tipo(tok)), "RuntimeTypeHandle"),
                    0x04 => (K::TokCampo(self.c.campo(tok)?), "RuntimeFieldHandle"),
                    0x06 | 0x2b => (K::TokMetodo(self.c.metodo(tok)?), "RuntimeMethodHandle"),
                    _ => {
                        let b = self.c.m.meta.blob_de(t::MEMBERREF, tok & 0xffffff, 2);
                        if b.first() == Some(&6) {
                            (K::TokCampo(self.c.campo(tok)?), "RuntimeFieldHandle")
                        } else {
                            (K::TokMetodo(self.c.metodo(tok)?), "RuntimeMethodHandle")
                        }
                    }
                };
                self.poner(k, tipo_system(n));
            }
            0xDC => return Ok(Paso::Fin(Term::FinFinally)),
            0xDD | 0xDE => {
                self.pila.clear();
                return Ok(Paso::Fin(Term::Ir(0)));
            }
            0xC2 => {
                let e = self.pop()?;
                let t = self.c.tipo(tok);
                self.poner(K::ValorRef(b(e), t.clone()), Tipo::Ref(Arc::new(t)));
            }
            0xC6 => {
                let e = self.pop()?;
                self.poner(K::HacerRef(b(e)), Tipo::RefTipada);
            }
            0xFE00 => self.poner(K::ArgLista, tipo_system("RuntimeArgumentHandle")),
            0xFE01 => {
                let e = self.comparar(Cmp::Igual, false)?;
                self.push(e);
            }
            0xFE02 | 0xFE03 => {
                let e = self.comparar(Cmp::Mayor, i.op == 0xFE03)?;
                self.push(e);
            }
            0xFE04 | 0xFE05 => {
                let e = self.comparar(Cmp::Menor, i.op == 0xFE05)?;
                self.push(e);
            }
            0xFE06 => {
                let m = self.c.metodo(tok)?;
                self.poner(K::DirFunc(m, None), Tipo::IntPtr);
            }
            0xFE07 => {
                let m = self.c.metodo(tok)?;
                let o = self.pop()?;
                self.poner(K::DirFunc(m, Some(b(o))), Tipo::IntPtr);
            }
            0xFE0F => {
                let e = self.pop()?;
                self.poner(K::StackAlloc(b(e)), Tipo::Ptr(Arc::new(Tipo::U1)));
            }
            0xFE11 => {
                let e = self.pop()?;
                return Ok(Paso::Fin(Term::FinFiltro(self.verdad(e))));
            }
            0xFE15 => {
                let t = self.c.tipo(tok);
                let d = self.pop()?;
                let lv = lugar(self.c.m, d, Some(t.clone()));
                self.hacer(Expr::asig(lv, Expr { k: K::Defecto, t }));
            }
            0xFE16 => *pref = Some(self.c.tipo(tok)),
            0xFE17 | 0xFE18 => {
                let a = self.sacar(3)?;
                let (nombre, ps) = if i.op == 0xFE17 { ("CopyBlock", vec![vp(), vp(), Tipo::U4]) } else { ("InitBlock", vec![vp(), Tipo::U1, Tipo::U4]) };
                self.unsafe_(nombre, ps, a);
            }
            0xFE1A => {
                self.pila.clear();
                return Ok(Paso::Fin(Term::Relanzar));
            }
            0xFE1C => {
                let t = self.c.tipo(tok);
                self.poner(K::TamDe(t), Tipo::I4);
            }
            0xFE1D => {
                let e = self.pop()?;
                self.poner(K::TipoRef(b(e)), tipo_system("RuntimeTypeHandle"));
            }
            x => return Err(format!("instrucción «{}» no admitida", crate::il::mnemonico(x))),
        }
        Ok(Paso::Sigue)
    }
}

/// Un valor cualquiera como condición booleana.
pub fn verdad(m: &Modulo, e: Expr) -> Expr {
    if e.t == Tipo::Bool {
        return e;
    }
    if let K::Int(v) = e.k {
        return Expr::bool(v != 0);
    }
    let s = m.subyacente(&e.t);
    let cero = if s.es_entero() { Expr { k: K::Int(0), t: e.t.clone() } } else { Expr::nulo() };
    Expr { k: K::Cmp(Cmp::Dist, b(e), b(cero), true), t: Tipo::Bool }
}

/// Negación lógica exacta (en flotantes conserva el caso sin orden).
pub fn negar(e: Expr) -> Expr {
    let t = Tipo::Bool;
    let k = match e.k {
        K::No(x) => return *x,
        K::Int(v) => K::Int((v == 0) as i64),
        K::Cmp(op, a, c, un) => {
            let flot = a.t.es_flotante() || c.t.es_flotante();
            K::Cmp(op.negado(), a, c, if flot || matches!(op, Cmp::Igual | Cmp::Dist) { !un } else { un })
        }
        K::YLog(a, c) => K::OLog(b(negar(*a)), b(negar(*c))),
        K::OLog(a, c) => K::YLog(b(negar(*a)), b(negar(*c))),
        k => K::No(b(Expr { k, t: Tipo::Bool })),
    };
    Expr { k, t }
}
