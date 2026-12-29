//! Representación intermedia: bloques con operaciones sobre registros, y su conversión a variables.
use super::ast::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Pon(Var, Ex),
    Haz(Ex),
    /// Nace un ámbito de cierres, con su padre.
    Ambito(u32, Ex),
    Depura,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Fin {
    Salta(u32),
    Si(Ex, u32, u32),
    Elige(Ex, Vec<(Ex, u32)>, u32),
    Ret(Ex),
    Lanza(Ex),
    /// Tras un `yield` (última operación del bloque): por dónde sigue `next()` y por dónde `return()`.
    Cede(u32, u32),
    /// Sale de la zona protegida por ese `finally`, que se ejecuta de camino.
    Sale(u32, u32),
    /// Termina ese `finally`.
    FinFinal(u32),
    /// Final inalcanzable.
    Nada,
}

#[derive(Clone, Debug)]
pub struct Bloque {
    pub ops: Vec<Op>,
    pub fin: Fin,
    /// Manejadores que lo cubren, del interior al exterior.
    pub man: Vec<u32>,
    pub pos: u32,
}

impl Fin {
    pub fn sig(&self, f: &mut dyn FnMut(u32)) {
        match self {
            Fin::Salta(a) | Fin::Sale(_, a) => f(*a),
            Fin::Si(_, a, b) | Fin::Cede(a, b) => { f(*a); f(*b) }
            Fin::Elige(_, v, d) => { v.iter().for_each(|x| f(x.1)); f(*d) }
            _ => {}
        }
    }
    pub fn sig_mut(&mut self, f: &mut dyn FnMut(&mut u32)) {
        match self {
            Fin::Salta(a) | Fin::Sale(_, a) => f(a),
            Fin::Si(_, a, b) | Fin::Cede(a, b) => { f(a); f(b) }
            Fin::Elige(_, v, d) => { v.iter_mut().for_each(|x| f(&mut x.1)); f(d) }
            _ => {}
        }
    }
    pub fn ex(&self) -> Option<&Ex> { match self { Fin::Si(e, ..) | Fin::Elige(e, ..) | Fin::Ret(e) | Fin::Lanza(e) => Some(e), _ => None } }
    pub fn ex_mut(&mut self) -> Option<&mut Ex> { match self { Fin::Si(e, ..) | Fin::Elige(e, ..) | Fin::Ret(e) | Fin::Lanza(e) => Some(e), _ => None } }
}

impl Bloque {
    pub fn cada<'a>(&'a self, f: &mut dyn FnMut(&'a Ex)) {
        for o in &self.ops { if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { e.cada(f) } }
        if let Some(e) = self.fin.ex() { e.cada(f) }
    }
    pub fn cambia(&mut self, f: &mut dyn FnMut(&mut Ex)) {
        for o in &mut self.ops { if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { e.cambia(f) } }
        if let Some(e) = self.fin.ex_mut() { e.cambia(f) }
    }
}

/// ¿Puede evaluarse sin efectos, sin leer nada mutable y sin fallar?
pub fn puro(e: &Ex) -> bool {
    match e {
        Ex::Var(_) | Ex::Func(..) | Ex::Regex(..) | Ex::Capturada | Ex::Resto(_) | Ex::Casilla(..) => true,
        Ex::Un(Uni::No | Uni::Typeof | Uni::Void, a) => puro(a),
        Ex::Bin(Bin::IgE | Bin::NoIgE, a, b) | Ex::Log(_, a, b) => puro(a) && puro(b),
        Ex::Cond(a, b, c) => puro(a) && puro(b) && puro(c),
        Ex::Matriz(v) => v.iter().all(|e| !matches!(e, Ex::Expande(_)) && puro(e)),
        Ex::Objeto(v) => v.iter().all(|m| matches!(m, Miembro::Valor(k, v) if k.constante() && puro(v))),
        Ex::Ayuda(Ay::Vivo | Ay::CreaThis | Ay::Prototipo | Ay::Elige | Ay::Padre, v) => v.iter().all(puro),
        e => e.constante() || primitiva(e),
    }
}

/// Cuenta entre valores primitivos conocidos: ni falla ni tiene efectos.
fn primitiva(e: &Ex) -> bool {
    match e {
        Ex::Num(_) | Ex::Str(_) | Ex::Bool(_) | Ex::Nulo | Ex::Indef => true,
        Ex::Un(o, a) => *o != Uni::Delete && primitiva(a),
        Ex::Bin(o, a, b) => !matches!(o, Bin::En | Bin::InstanceOf) && primitiva(a) && primitiva(b),
        _ => false,
    }
}

pub struct Cuerpo {
    pub bloques: Vec<Bloque>,
    /// Padre de cada ámbito local.
    pub ambitos: Vec<Ex>,
    pub nvars: u32,
}

/// Solo el primer manejador de cada bloque decide: los demás se rehacen con los que cubren a ese manejador.
pub fn manejadores_propios(b: &mut [Bloque]) {
    let pr: Vec<Option<u32>> = b.iter().map(|x| x.man.first().copied()).collect();
    for x in b.iter_mut() {
        let mut v: Vec<u32> = vec![];
        let mut h = x.man.first().copied();
        while let Some(k) = h && !v.contains(&k) { v.push(k); h = pr.get(k as usize).copied().flatten() }
        x.man = v;
    }
}

/// Quita los bloques a los que no se llega y renumera.
pub fn poda(b: &mut Vec<Bloque>) {
    let mut m = vec![u32::MAX; b.len()];
    let mut orden = vec![];
    let mut pila = vec![0u32];
    while let Some(x) = pila.pop() {
        if m[x as usize] != u32::MAX { continue }
        m[x as usize] = 0;
        orden.push(x);
        b[x as usize].fin.sig(&mut |s| pila.push(s));
        // Un `finally` se ejecuta aunque nada de su zona pueda lanzar.
        if let Fin::Sale(h, _) | Fin::FinFinal(h) = b[x as usize].fin { pila.push(h) }
        if let Some(&h) = b[x as usize].man.first() { pila.push(h) }
    }
    if orden.len() == b.len() { return }
    orden.sort_unstable();
    for (i, &x) in orden.iter().enumerate() { m[x as usize] = i as u32 }
    let mut n = Vec::with_capacity(orden.len());
    for &x in &orden {
        let mut q = std::mem::replace(&mut b[x as usize], Bloque { ops: vec![], fin: Fin::Nada, man: vec![], pos: 0 });
        q.fin.sig_mut(&mut |s| *s = m[*s as usize]);
        if let Fin::Sale(h, _) | Fin::FinFinal(h) = &mut q.fin { *h = m[*h as usize] }
        q.man.retain(|h| m[*h as usize] != u32::MAX);
        q.man.iter_mut().for_each(|h| *h = m[*h as usize]);
        n.push(q);
    }
    *b = n;
}

/// Lleva cada constante a los sitios a los que llega sola, aunque su variable reciba otros valores en otra parte.
pub fn constantes(c: &mut Cuerpo) {
    // Interesan las variables con alguna definición constante y alguna otra que no lo es, o distinta.
    let mut def: FxHashMap<Var, (Option<&Ex>, bool)> = FxHashMap::default();
    for x in &c.bloques { for o in &x.ops { if let Op::Pon(v, e) = o {
        let k = matches!(e, Ex::Num(_) | Ex::Bool(_) | Ex::Indef | Ex::Nulo).then_some(e);
        let d = def.entry(*v).or_insert((k, false));
        if d.0 != k { d.1 = true; d.0 = d.0.or(k) }
    } } }
    let vs: FxHashSet<Var> = def.into_iter().filter(|(_, d)| d.0.is_some() && d.1).map(|d| d.0).collect();
    if vs.is_empty() || vs.len().saturating_mul(c.bloques.len()) > 4_000_000 { return }
    // `None`: aún no se ha llegado. En el mapa, lo que se conoce; lo que falta no es constante.
    type Est = FxHashMap<Var, Ex>;
    let mut en: Vec<Option<Est>> = vec![None; c.bloques.len()];
    fn junta(d: &mut Option<Est>, s: &Est) -> bool {
        match d { None => { *d = Some(s.clone()); true } Some(d) => { let n = d.len(); d.retain(|k, v| s.get(k) == Some(v)); d.len() != n } }
    }
    let pon = |o: &Op, s: &mut Est| if let Op::Pon(v, e) = o && vs.contains(v) {
        let e = if let Ex::Var(w) = e { s.get(w).cloned() } else { matches!(e, Ex::Num(_) | Ex::Bool(_) | Ex::Indef | Ex::Nulo).then(|| e.clone()) };
        match e { Some(e) => { s.insert(*v, e); } None => { s.remove(v); } }
    };
    if en.is_empty() { return }
    en[0] = Some(Est::default());
    let mut pila = vec![0u32];
    while let Some(i) = pila.pop() {
        let x = &c.bloques[i as usize];
        let Some(mut s) = en[i as usize].clone() else { continue };
        let man = x.man.first().copied();
        if let Some(h) = man && junta(&mut en[h as usize], &s) { pila.push(h) }
        for o in &x.ops {
            pon(o, &mut s);
            if let Some(h) = man && matches!(o, Op::Pon(..)) && junta(&mut en[h as usize], &s) { pila.push(h) }
        }
        x.fin.sig(&mut |t| if junta(&mut en[t as usize], &s) { pila.push(t) });
    }
    for (x, s) in c.bloques.iter_mut().zip(en) {
        let Some(mut s) = s else { continue };
        let cambia = |e: &mut Ex, s: &Est| e.cambia(&mut |e| if let Ex::Var(v) = e && let Some(k) = s.get(v) { *e = k.clone() });
        for o in &mut x.ops {
            if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { cambia(e, &s) }
            pon(o, &mut s);
        }
        if let Some(e) = x.fin.ex_mut() { cambia(e, &s) }
    }
}

pub fn preds(b: &[Bloque]) -> Vec<Vec<u32>> {
    let mut p = vec![vec![]; b.len()];
    for (i, x) in b.iter().enumerate() { x.fin.sig(&mut |s| if p[s as usize].last() != Some(&(i as u32)) { p[s as usize].push(i as u32) }) }
    p
}

struct Union(Vec<u32>);
impl Union {
    fn raiz(&mut self, mut x: u32) -> u32 {
        while self.0[x as usize] != x { let y = self.0[x as usize]; self.0[x as usize] = self.0[y as usize]; x = y; }
        x
    }
    fn une(&mut self, a: u32, b: u32) { let (a, b) = (self.raiz(a), self.raiz(b)); if a != b { self.0[a.max(b) as usize] = a.min(b) } }
}

/// Separa cada registro en variables independientes: las definiciones que llegan a un mismo uso van juntas.
pub fn separar(c: &mut Cuerpo) {
    let b = &mut c.bloques;
    let pr = preds(b);
    // Bloques cubiertos por cada manejador.
    let mut cub: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for (i, x) in b.iter().enumerate() { if let Some(&h) = x.man.first() { cub.entry(h).or_default().push(i as u32) } }
    // Definiciones de cada bloque por registro.
    let mut defs: Vec<FxHashMap<Var, Vec<u32>>> = vec![FxHashMap::default(); b.len()];
    let mut n = 0u32;
    for (i, x) in b.iter().enumerate() {
        for o in &x.ops { if let Op::Pon(r, _) = o { defs[i].entry(*r).or_default().push(n); n += 1 } }
    }
    let mut u = Union((0..n).collect());
    let mut entra: FxHashMap<(u32, Var), u32> = FxHashMap::default();
    let mut pend: Vec<(u32, Var)> = vec![];
    fn nodo(u: &mut Union, entra: &mut FxHashMap<(u32, Var), u32>, pend: &mut Vec<(u32, Var)>, b: u32, r: Var) -> u32 {
        *entra.entry((b, r)).or_insert_with(|| { let k = u.0.len() as u32; u.0.push(k); pend.push((b, r)); k })
    }
    let mut sig_def = 0u32;
    let mut plan: Vec<Vec<u32>> = Vec::with_capacity(b.len());
    for (i, x) in b.iter().enumerate() {
        let mut act: FxHashMap<Var, u32> = FxHashMap::default();
        let mut p = vec![];
        let mut lee = |e: &Ex, act: &FxHashMap<Var, u32>, p: &mut Vec<u32>| e.cada(&mut |e| if let Ex::Var(r) = e {
            p.push(match act.get(r) { Some(&d) => d, None => nodo(&mut u, &mut entra, &mut pend, i as u32, *r) });
        });
        for o in &x.ops {
            if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { lee(e, &act, &mut p) }
            if let Op::Pon(r, _) = o { act.insert(*r, sig_def); sig_def += 1 }
        }
        if let Some(e) = x.fin.ex() { lee(e, &act, &mut p) }
        plan.push(p);
    }
    // Nodos que incluyen «sin definir» (se llega a la entrada de la función).
    let mut vacios = vec![];
    while let Some((q, r)) = pend.pop() {
        let k = entra[&(q, r)];
        if q == 0 { vacios.push(k) }
        for &a in &pr[q as usize] {
            let o = match defs[a as usize].get(&r) { Some(d) => d[d.len() - 1], None => nodo(&mut u, &mut entra, &mut pend, a, r) };
            u.une(k, o);
        }
        for &a in cub.get(&q).map(|v| &v[..]).unwrap_or(&[]) {
            let o = nodo(&mut u, &mut entra, &mut pend, a, r);
            u.une(k, o);
            if let Some(d) = defs[a as usize].get(&r) { for &d in d { u.une(k, d) } }
        }
    }
    let mut nombre: FxHashMap<u32, Var> = FxHashMap::default();
    let mut da = |u: &mut Union, k: u32| { let r = u.raiz(k); let n = nombre.len() as u32; *nombre.entry(r).or_insert(n) };
    let mut sig_def = 0u32;
    for (x, p) in b.iter_mut().zip(plan) {
        let mut p = p.into_iter();
        // Mismo recorrido que arriba: `cada` visita los padres antes que los hijos.
        fn pon(e: &mut Ex, f: &mut dyn FnMut(&mut Ex)) { f(e); e.hijos_mut(&mut |h| pon(h, f)) }
        for o in &mut x.ops {
            if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { pon(e, &mut |e| if let Ex::Var(r) = e { *r = da(&mut u, p.next().unwrap_or(0)) }) }
            if let Op::Pon(r, _) = o { *r = da(&mut u, sig_def); sig_def += 1 }
        }
        if let Some(e) = x.fin.ex_mut() { pon(e, &mut |e| if let Ex::Var(r) = e { *r = da(&mut u, p.next().unwrap_or(0)) }) }
    }
    // Una variable que puede leerse sin definir no equivale a su única definición: se le da otra explícita.
    let mut v: Vec<Var> = vacios.into_iter().map(|k| da(&mut u, k)).collect();
    v.sort_unstable(); v.dedup();
    let mut con_def: FxHashSet<Var> = FxHashSet::default();
    for x in b.iter() { for o in &x.ops { if let Op::Pon(r, _) = o { con_def.insert(*r); } } }
    let ini: Vec<Op> = v.into_iter().map(|v| Op::Pon(v, Ex::Indef)).collect();
    // Si la entrada es también destino de saltos no se puede anteponer nada: se crea otra.
    if !ini.is_empty() {
        if pr[0].is_empty() { b[0].ops.splice(0..0, ini); }
        else {
            let man = vec![];
            b.push(Bloque { ops: vec![], fin: Fin::Nada, man, pos: 0 });
            let k = b.len() as u32 - 1;
            b.swap(0, k as usize);
            let cam = |s: &mut u32| if *s == 0 { *s = k } else if *s == k { *s = 0 };
            for x in b.iter_mut() { x.fin.sig_mut(&mut { cam }); x.man.iter_mut().for_each(cam) }
            b[0] = Bloque { ops: ini, fin: Fin::Salta(k), man: vec![], pos: 0 };
        }
    }
    c.nvars = nombre.len() as u32;
}

/// Propaga constantes y copias, resuelve los ámbitos y quita lo que no se usa.
pub fn propagar(c: &mut Cuerpo) {
    for _ in 0..12 {
        let n = c.nvars as usize;
        let mut ndef = vec![0u32; n];
        for x in &c.bloques { for o in &x.ops { if let Op::Pon(r, _) = o { ndef[*r as usize] += 1 } } }
        let mut val: Vec<Option<Ex>> = vec![None; n];
        // Varias definiciones con la misma constante también valen como una.
        let mut distinta = vec![false; n];
        for x in &c.bloques {
            for o in &x.ops {
                let Op::Pon(r, e) = o else { continue };
                let r = *r as usize;
                let vale = e.constante() || matches!(e, Ex::Bin(..) | Ex::Un(..)) && primitiva(e) || ndef[r] == 1 && matches!(e, Ex::Var(u) if ndef[*u as usize] == 1 && *u as usize != r);
                if !vale || distinta[r] { distinta[r] = true; val[r] = None; continue }
                match &val[r] { None => val[r] = Some(e.clone()), Some(o) if o == e && matches!(e, Ex::Entorno(_) | Ex::ObjGlobal | Ex::Indef | Ex::Este | Ex::Param(_) | Ex::Args | Ex::Num(_) | Ex::Str(_) | Ex::Bool(_) | Ex::Nulo | Ex::Bin(..) | Ex::Un(..)) => {}, _ => { distinta[r] = true; val[r] = None } }
            }
        }
        // Cadenas de copias.
        for i in 0..n {
            let mut k = 0;
            while let Some(Ex::Var(u)) = &val[i] {
                let Some(s) = val[*u as usize].clone() else { break };
                val[i] = Some(s);
                k += 1;
                if k > 64 { val[i] = None; break }
            }
        }
        let mut cambio = false;
        let mut resuelve = |e: &mut Ex| {
            match e {
                Ex::Var(v) => if let Some(x) = &val[*v as usize] { *e = x.clone(); cambio = true },
                Ex::CasillaDe(a, i) => if let Ex::Entorno(a) = **a { *e = Ex::Casilla(a, *i); cambio = true },
                _ => {}
            }
        };
        for x in &mut c.bloques { x.cambia(&mut resuelve) }
        for x in &c.bloques { for o in &x.ops { if let Op::Ambito(n, e) = o { c.ambitos[*n as usize] = e.clone() } } }
        let amb = &c.ambitos;
        for x in &mut c.bloques { x.cambia(&mut |e| if let Ex::AmbitoDe(a, k) = e && let Ex::Entorno(a) = **a && let Some(r) = subir(amb, a, *k) { *e = Ex::Entorno(r); cambio = true }) }
        // Lo que nadie usa.
        let mut usos = vec![0u32; n];
        for x in &c.bloques { x.cada(&mut |e| if let Ex::Var(v) = e { usos[*v as usize] += 1 }) }
        for x in &mut c.bloques {
            x.ops.retain_mut(|o| {
                let Op::Pon(v, e) = o else { return !matches!(o, Op::Haz(e) if puro(e)) };
                if matches!(e, Ex::Var(u) if u == v) { cambio = true; return false }
                if usos[*v as usize] > 0 { return true }
                cambio = true;
                if puro(e) { return false }
                *o = Op::Haz(e.toma());
                true
            });
        }
        if !cambio { break }
    }
}

/// Ámbito situado `k` niveles por encima de `a`.
pub fn subir(amb: &[Ex], mut a: Ambito, mut k: u32) -> Option<Ambito> {
    let mut vueltas = 0;
    while k > 0 {
        a = match a {
            Ambito::Padre(n) => return Some(Ambito::Padre(n.checked_add(k)?)),
            Ambito::Local(i) => match amb.get(i as usize)? { Ex::Entorno(a) => *a, _ => return None },
            Ambito::Ninguno => return None,
        };
        k -= 1;
        vueltas += 1;
        if vueltas > 4096 { return None }
    }
    Some(a)
}

/// Junta en una sola variable las que se copian entre sí sin convivir con valores distintos.
pub fn fundir(c: &mut Cuerpo) {
    let mut pares = vec![];
    for x in &c.bloques { for o in &x.ops { if let Op::Pon(a, Ex::Var(b)) = o && a != b { pares.push((*a, *b)) } } }
    if pares.is_empty() || c.bloques.len().saturating_mul(pares.len()) > 40_000_000 { return }
    // Solo interesan las variables que participan en copias.
    let mut idx: FxHashMap<Var, usize> = FxHashMap::default();
    for &(a, b) in &pares { for v in [a, b] { let n = idx.len(); idx.entry(v).or_insert(n); } }
    let n = idx.len();
    let pal = n.div_ceil(64);
    let nb = c.bloques.len();
    if nb.saturating_mul(pal) > 20_000_000 || n.saturating_mul(pal) > 20_000_000 { return }
    let pon = |s: &mut [u64], i: usize| s[i / 64] |= 1 << (i % 64);
    let quita = |s: &mut [u64], i: usize| s[i / 64] &= !(1 << (i % 64));
    let mut viva = vec![0u64; nb * pal];
    // Variables que ya valen la misma constante en ese punto: tampoco chocan entre sí.
    let iguales = |x: &Bloque, k: usize| -> Vec<usize> {
        let Op::Pon(_, e) = &x.ops[k] else { return vec![] };
        if !e.constante() { return vec![] }
        let mut tocadas: Vec<Var> = vec![];
        let mut r = vec![];
        for o in x.ops[..k].iter().rev().take(32) {
            if let Op::Pon(v, f) = o { if f == e && !tocadas.contains(v) && let Some(&i) = idx.get(v) { r.push(i) } tocadas.push(*v) }
        }
        r
    };
    let paso = |x: &Bloque, act: &mut Vec<u64>, man: &[u64], reg: &mut dyn FnMut(usize, Option<usize>, &[u64], usize)| {
        let lee = |e: &Ex, act: &mut Vec<u64>| e.cada(&mut |e| if let Ex::Var(v) = e && let Some(&i) = idx.get(v) { pon(act, i) });
        if let Some(e) = x.fin.ex() { lee(e, act) }
        for (k, o) in x.ops.iter().enumerate().rev() {
            if let Op::Pon(v, e) = o && let Some(&i) = idx.get(v) {
                let cop = if let Ex::Var(u) = e { idx.get(u).copied() } else { None };
                reg(i, cop, act, k);
                quita(act, i);
                for (a, m) in act.iter_mut().zip(man) { *a |= m }
            }
            if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { lee(e, act) }
        }
        for (a, m) in act.iter_mut().zip(man) { *a |= m }
    };
    let cero = vec![0u64; pal];
    // Un `finally` se ejecuta entre cada salida de su zona y el sitio al que iba.
    let mut tras: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for x in &c.bloques { if let Fin::Sale(h, k) = x.fin { tras.entry(h).or_default().push(k) } }
    let salida = |viva: &[u64], x: &Bloque| {
        let mut act = vec![0u64; pal];
        let mut suma = |s: u32| for (a, m) in act.iter_mut().zip(&viva[s as usize * pal..]) { *a |= m };
        x.fin.sig(&mut suma);
        match x.fin { Fin::Sale(h, _) => suma(h), Fin::FinFinal(h) => for &k in tras.get(&h).map_or(&[][..], |v| v) { suma(k) }, _ => {} }
        act
    };
    let man_de = |viva: &[u64], x: &Bloque| x.man.first().map(|&h| viva[h as usize * pal..][..pal].to_vec());
    let mut vueltas = 0;
    loop {
        let mut cambio = false;
        for i in (0..nb).rev() {
            let x = &c.bloques[i];
            let mut act = salida(&viva, x);
            let man = man_de(&viva, x);
            paso(x, &mut act, man.as_deref().unwrap_or(&cero), &mut |_, _, _, _| {});
            if viva[i * pal..][..pal] != act[..] { viva[i * pal..][..pal].copy_from_slice(&act); cambio = true }
        }
        vueltas += 1;
        if !cambio { break }
        if vueltas > 200 { return }
    }
    let mut choca = vec![0u64; n * pal];
    for x in &c.bloques {
        let mut act = salida(&viva, x);
        let man = man_de(&viva, x);
        for (a, m) in act.iter_mut().zip(man.as_deref().unwrap_or(&cero)) { *a |= m }
        paso(x, &mut act, man.as_deref().unwrap_or(&cero), &mut |i, cop, act, k| {
            let ig = iguales(x, k);
            for (k, &w) in act.iter().enumerate() {
                let mut w = w;
                while w != 0 {
                    let j = k * 64 + w.trailing_zeros() as usize;
                    w &= w - 1;
                    if j != i && Some(j) != cop && !ig.contains(&j) { choca[i * pal + j / 64] |= 1 << (j % 64); choca[j * pal + i / 64] |= 1 << (i % 64) }
                }
            }
        });
    }
    let mut u = Union((0..n as u32).collect());
    for (a, b) in pares {
        let (a, b) = (u.raiz(idx[&a] as u32) as usize, u.raiz(idx[&b] as u32) as usize);
        if a == b || choca[a * pal + b / 64] >> (b % 64) & 1 == 1 { continue }
        u.une(a as u32, b as u32);
        let (r, o) = (a.min(b), a.max(b));
        for k in 0..pal {
            let mut w = choca[o * pal + k];
            choca[r * pal + k] |= w;
            while w != 0 { let j = k * 64 + w.trailing_zeros() as usize; w &= w - 1; choca[j * pal + r / 64] |= 1 << (r % 64) }
        }
    }
    let inv: FxHashMap<usize, Var> = idx.iter().map(|(v, i)| (*i, *v)).collect();
    let mapa: FxHashMap<Var, Var> = idx.iter().map(|(v, i)| (*v, inv[&(u.raiz(*i as u32) as usize)])).collect();
    for x in &mut c.bloques {
        x.cambia(&mut |e| if let Ex::Var(v) = e && let Some(n) = mapa.get(v) { *v = *n });
        for o in &mut x.ops { if let Op::Pon(v, _) = o && let Some(n) = mapa.get(v) { *v = *n } }
        x.ops.retain(|o| !matches!(o, Op::Pon(a, Ex::Var(b)) if a == b));
    }
}
