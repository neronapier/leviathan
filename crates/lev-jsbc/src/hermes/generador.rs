//! Generadoras de las versiones 97 en adelante: el compilador las convierte en una máquina de estados.
//!
//! El estado vive en casillas que solo reciben constantes, así que se puede ejecutar la función «sobre el papel»
//! con esos valores conocidos: cada par (bloque, estado) es un punto del código original, cada salida en estado
//! suspendido es un `yield` y la siguiente entrada con esa etiqueta es lo que sigue al `yield`.
use crate::nucleo::ast::*;
use crate::nucleo::ir::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
enum Clave { Casilla(u32), Var(Var), Accion }

type Estado = Vec<(Clave, i64)>;

/// Variable que recibe el valor de `next(valor)`.
const RECIBE: Var = 1 << 27;
/// Estados de la máquina: suspendida en un `yield`, terminada.
const SUSPENDIDA: i64 = 1;
const TERMINADA: i64 = 3;

/// Los valores conocidos se guardan como enteros; estos tres, con números que no usa nadie.
const FALSO: i64 = 1 << 40;
const CIERTO: i64 = FALSO + 1;
const INDEF: i64 = FALSO + 2;
fn num(e: &Ex) -> Option<i64> {
    match e {
        Ex::Num(Real(n)) if n.fract() == 0.0 && n.abs() < 1e9 => Some(*n as i64),
        Ex::Bool(b) => Some(FALSO + *b as i64),
        Ex::Indef => Some(INDEF),
        _ => None,
    }
}
fn dice(v: i64) -> Ex { match v { FALSO => Ex::Bool(false), CIERTO => Ex::Bool(true), INDEF => Ex::Indef, v => Ex::num(v as f64) } }
fn padre0(e: &Ex) -> Option<u32> { match e { Ex::Casilla(Ambito::Padre(0), s) => Some(*s), _ => None } }

/// Valores con los que la función exterior inicia las casillas de su ámbito, y las que inicia con otra cosa.
pub fn iniciales(c: &Cuerpo) -> (FxHashMap<u32, i64>, FxHashSet<u32>) {
    let mut r = FxHashMap::default();
    let mut malas = FxHashSet::default();
    for b in &c.bloques { for o in &b.ops { if let Op::Haz(Ex::Asigna(a, v)) = o && let Ex::Casilla(Ambito::Local(0), s) = **a {
        match num(v) { Some(n) if !r.contains_key(&s) => { r.insert(s, n); } _ => { malas.insert(s); } }
    } } }
    r.retain(|s, _| !malas.contains(s));
    (r, malas)
}

/// Sustituye las casillas que guardan ámbitos por el propio ámbito.
fn ambitos_guardados(c: &mut Cuerpo) -> Result<(), String> {
    for _ in 0..64 {
        let mut hay: FxHashMap<(Ambito, u32), Option<Ambito>> = FxHashMap::default();
        for b in &c.bloques { for o in &b.ops { if let Op::Haz(Ex::Asigna(a, v)) = o && let Ex::Casilla(am, s) = **a {
            match &**v {
                Ex::Entorno(e) => { hay.entry((am, s)).and_modify(|x| if *x != Some(*e) { *x = None }).or_insert(Some(*e)); }
                _ => { hay.entry((am, s)).and_modify(|x| *x = None).or_insert(None); }
            }
        } } }
        hay.retain(|_, v| v.is_some());
        if hay.is_empty() { return Ok(()) }
        for b in &mut c.bloques {
            b.ops.retain(|o| !matches!(o, Op::Haz(Ex::Asigna(a, v)) if matches!(**v, Ex::Entorno(_)) && matches!(**a, Ex::Casilla(am, s) if hay.contains_key(&(am, s)))));
            b.cambia(&mut |e| if let Ex::Casilla(am, s) = e && let Some(Some(x)) = hay.get(&(*am, *s)) { *e = Ex::Entorno(*x) });
        }
        propagar(c);
    }
    Err("ámbitos de la generadora demasiado encadenados".into())
}

struct Gen<'a> {
    b: &'a [Bloque],
    discretas: FxHashSet<u32>,
    seguidas: FxHashSet<Var>,
    vivas: Vec<FxHashSet<Clave>>,
    /// Casilla del estado (suspendida, terminada…).
    estado: u32,
    nodos: FxHashMap<(u32, usize, Estado), u32>,
    sal: Vec<Bloque>,
    pend: Vec<(u32, usize, Estado)>,
}

fn pon(e: &mut Estado, k: Clave, v: i64) { match e.binary_search_by_key(&k, |x| x.0) { Ok(i) => e[i].1 = v, Err(i) => e.insert(i, (k, v)) } }
fn lee(e: &Estado, k: Clave) -> Option<i64> { e.binary_search_by_key(&k, |x| x.0).ok().map(|i| e[i].1) }

impl Gen<'_> {
    /// Aplica lo conocido y simplifica las comparaciones.
    fn fija(&self, x: &Ex, es: &Estado) -> Ex {
        let mut x = x.clone();
        x.cambia(&mut |e| {
            let v = match e {
                Ex::Casilla(Ambito::Padre(0), s) if self.discretas.contains(s) => lee(es, Clave::Casilla(*s)),
                Ex::Var(v) if self.seguidas.contains(v) => lee(es, Clave::Var(*v)),
                Ex::Param(0) => lee(es, Clave::Accion),
                Ex::Param(1) => { *e = Ex::Var(RECIBE); return }
                Ex::Bin(o @ (Bin::IgE | Bin::NoIgE), a, b) => {
                    if let (Some(a), Some(b)) = (num(a), num(b)) { *e = Ex::Bool((a == b) == (*o == Bin::IgE)) }
                    return;
                }
                Ex::Un(Uni::No, a) => { if let Ex::Bool(b) = **a { *e = Ex::Bool(!b) } return }
                _ => return,
            };
            if let Some(v) = v { *e = dice(v) }
        });
        x
    }

    /// Cambio de estado que hace una operación, si es eso lo que hace.
    fn cambia(&self, o: &Op, es: &Estado) -> Option<(Clave, i64)> {
        let (k, v) = match o {
            Op::Haz(Ex::Asigna(a, v)) => (Clave::Casilla(padre0(a).filter(|s| self.discretas.contains(s))?), v.as_ref()),
            Op::Pon(r, v) if self.seguidas.contains(r) => (Clave::Var(*r), v),
            _ => return None,
        };
        num(&self.fija(v, es)).map(|v| (k, v))
    }

    fn nodo(&mut self, b: u32, i: usize, es: &Estado) -> u32 {
        let mut es = es.clone();
        if i == 0 { es.retain(|k| self.vivas[b as usize].contains(&k.0)) }
        if let Some(&n) = self.nodos.get(&(b, i, es.clone())) { return n }
        let n = self.sal.len() as u32;
        self.sal.push(Bloque { ops: vec![], fin: Fin::Nada, man: vec![], pos: self.b[b as usize].pos });
        self.nodos.insert((b, i, es.clone()), n);
        self.pend.push((b, i, es));
        n
    }

    /// Sigue un camino hecho solo de cambios de estado. Devuelve dónde se detiene.
    fn recto(&self, mut b: u32, mut es: Estado) -> (u32, usize, Estado) {
        for _ in 0..4096 {
            let q = &self.b[b as usize];
            for (i, o) in q.ops.iter().enumerate() {
                match self.cambia(o, &es) { Some((k, v)) => pon(&mut es, k, v), None => if !matches!(o, Op::Pon(_, e) if puro(e)) { return (b, i, es) } }
            }
            let sig = match &q.fin {
                Fin::Salta(a) => *a,
                Fin::Si(c, x, y) => match self.fija(c, &es) { Ex::Bool(true) => *x, Ex::Bool(false) => *y, _ => return (b, q.ops.len(), es) },
                Fin::Elige(c, v, d) => match num(&self.fija(c, &es)) { Some(k) => v.iter().find(|x| num(&x.0) == Some(k)).map_or(*d, |x| x.1), None => return (b, q.ops.len(), es) },
                _ => return (b, q.ops.len(), es),
            };
            b = sig;
        }
        (b, 0, es)
    }

    /// ¿Lo único que hace desde `b` es relanzar lo que capturó?
    fn relanza(&self, mut b: u32, mut es: Estado) -> bool {
        let mut exc: Vec<Ex> = vec![];
        for _ in 0..256 {
            let q = &self.b[b as usize];
            for o in &q.ops {
                if let Some((k, v)) = self.cambia(o, &es) { pon(&mut es, k, v); continue }
                match o {
                    Op::Pon(v, e) if *e == Ex::Capturada || exc.contains(e) => exc.push(Ex::Var(*v)),
                    Op::Haz(Ex::Asigna(a, e)) if padre0(a).is_some() && exc.contains(e) => exc.push((**a).clone()),
                    Op::Pon(v, e) if puro(e) && !exc.contains(&Ex::Var(*v)) => {}
                    _ => return false,
                }
            }
            b = match &q.fin {
                Fin::Salta(a) => *a,
                Fin::Si(c, x, y) => match self.fija(c, &es) { Ex::Bool(true) => *x, Ex::Bool(false) => *y, _ => return false },
                Fin::Elige(c, v, d) => match num(&self.fija(c, &es)) { Some(k) => v.iter().find(|x| num(&x.0) == Some(k)).map_or(*d, |x| x.1), None => return false },
                Fin::Lanza(e) => return exc.contains(e) && q.man.is_empty(),
                _ => return false,
            };
        }
        false
    }

    /// Manejador que recibe lo que se lance en ese estado, si no es el que solo marca el final y relanza.
    fn manejador(&mut self, b: u32, es: &Estado) -> Option<u32> {
        let h = *self.b[b as usize].man.first()?;
        let mut es = es.clone();
        es.retain(|k| self.vivas[h as usize].contains(&k.0));
        if self.relanza(h, es.clone()) { return None }
        Some(self.nodo(h, 0, &es))
    }

    fn paso(&mut self, b: u32, ini: usize, mut es: Estado, n: u32) -> Result<(), String> {
        let q = self.b[b as usize].clone();
        let mut ops: Vec<Op> = vec![];
        let man = self.manejador(b, &es);
        self.sal[n as usize].man = man.into_iter().collect();
        let mut fin = None;
        for (i, o) in q.ops.iter().enumerate().skip(ini) {
            if let Some((k, v)) = self.cambia(o, &es) {
                pon(&mut es, k, v);
                // El manejador depende del estado: a partir de aquí es otro nodo.
                if matches!(k, Clave::Casilla(_)) && !q.man.is_empty() && self.manejador(b, &es) != man { fin = Some(Fin::Salta(self.nodo(b, i + 1, &es))); break }
                continue;
            }
            ops.push(match o {
                Op::Pon(v, e) => Op::Pon(*v, self.fija(e, &es)),
                Op::Haz(e) => Op::Haz(self.fija(e, &es)),
                Op::Ambito(a, e) => Op::Ambito(*a, self.fija(e, &es)),
                Op::Depura => Op::Depura,
            });
        }
        let fin = match fin {
            Some(f) => f,
            None => match &q.fin {
                Fin::Salta(a) => Fin::Salta(self.nodo(*a, 0, &es)),
                Fin::Si(c, x, y) => match self.fija(c, &es) {
                    Ex::Bool(v) => Fin::Salta(self.nodo(if v { *x } else { *y }, 0, &es)),
                    c => { let (x, y) = (self.nodo(*x, 0, &es), self.nodo(*y, 0, &es)); Fin::Si(c, x, y) }
                },
                Fin::Elige(c, v, d) => {
                    let c = self.fija(c, &es);
                    if let Some(k) = num(&c) {
                        let t = v.iter().find(|x| num(&x.0) == Some(k)).map_or(*d, |x| x.1);
                        Fin::Salta(self.nodo(t, 0, &es))
                    } else {
                        let v = v.iter().map(|(e, t)| (e.clone(), self.nodo(*t, 0, &es))).collect();
                        Fin::Elige(c, v, self.nodo(*d, 0, &es))
                    }
                }
                Fin::Lanza(e) => Fin::Lanza(self.fija(e, &es)),
                Fin::Nada | Fin::Cede(..) | Fin::Sale(..) | Fin::FinFinal(_) => Fin::Nada,
                Fin::Ret(e) => {
                    let e = self.fija(e, &es);
                    match lee(&es, Clave::Casilla(self.estado)) {
                        Some(TERMINADA) => Fin::Ret(resultado(&mut ops, e, true).ok_or("generadora: final sin resultado reconocible")?),
                        Some(SUSPENDIDA) => {
                            let delegado = resultado(&mut ops, e.clone(), false);
                            // Dónde se lanzaría la excepción de `throw()`.
                            let mut e1 = es.clone();
                            pon(&mut e1, Clave::Accion, 1);
                            let y = self.sal.len() as u32;
                            self.sal.push(Bloque { ops: vec![], fin: Fin::Nada, man: vec![], pos: q.pos });
                            let (lb, li, le) = self.recto(0, e1.clone());
                            let v = match delegado {
                                Some(v) => {
                                    if li != self.b[lb as usize].ops.len() || !matches!(self.b[lb as usize].fin, Fin::Lanza(_)) { return Err("`yield` con reanudación desconocida".into()) }
                                    let h = self.manejador(lb, &le);
                                    self.sal[y as usize].man = h.into_iter().collect();
                                    Ex::Yield(v.b())
                                }
                                // `yield*`: `throw()` también se reenvía, con código propio.
                                None => {
                                    let t = self.nodo(0, 0, &e1);
                                    let h = self.sal.len() as u32;
                                    self.sal.push(Bloque { ops: vec![Op::Pon(RECIBE, Ex::Capturada)], fin: Fin::Salta(t), man: vec![], pos: q.pos });
                                    self.sal[y as usize].man = vec![h];
                                    Ex::Yield(Ex::Expande(e.b()).b())
                                }
                            };
                            self.sal[y as usize].ops = vec![Op::Pon(RECIBE, v)];
                            let mut e2 = es.clone();
                            pon(&mut e2, Clave::Accion, 2);
                            let mut e0 = es.clone();
                            pon(&mut e0, Clave::Accion, 0);
                            let sig = self.nodo(0, 0, &e0);
                            let ret = self.nodo(0, 0, &e2);
                            self.sal[y as usize].fin = Fin::Cede(sig, ret);
                            Fin::Salta(y)
                        }
                        _ => return Err("generadora: salida en un estado desconocido".into()),
                    }
                }
            },
        };
        self.sal[n as usize].ops = ops;
        self.sal[n as usize].fin = fin;
        Ok(())
    }
}

/// Valor de `{ value: x, done: d }` construido al final del bloque; quita las operaciones que lo construyen.
fn resultado(ops: &mut Vec<Op>, e: Ex, hecho: bool) -> Option<Ex> {
    let Ex::Var(o) = e else { return None };
    let i = ops.iter().rposition(|x| matches!(x, Op::Pon(v, Ex::Objeto(_)) if *v == o))?;
    let Op::Pon(_, Ex::Objeto(m)) = &ops[i] else { return None };
    let es = |k: &Ex, s: &str| matches!(k, Ex::Str(k) if **k == *cad(s));
    let [Miembro::Valor(k, v), Miembro::Valor(d, Ex::Bool(b))] = &m[..] else { return None };
    if !es(k, "value") || !es(d, "done") || *b != hecho { return None }
    let mut v = v.clone();
    let mut quita = vec![i];
    for (j, x) in ops.iter().enumerate().skip(i + 1) {
        match x {
            Op::Haz(Ex::Ayuda(Ay::PonRanura, a)) if a[0] == Ex::Var(o) && a[1] == Ex::num(0.0) => { v = a[2].clone(); quita.push(j) }
            Op::Haz(Ex::Asigna(d, x)) if matches!(&**d, Ex::Prop(q, k) if **q == Ex::Var(o) && es(k, "value")) => { v = (**x).clone(); quita.push(j) }
            Op::Pon(_, e) | Op::Haz(e) if e.usa(o) => return None,
            _ => {}
        }
    }
    for j in quita.into_iter().rev() { ops.remove(j); }
    Some(v)
}

/// Reconstruye el cuerpo de la generadora. `ini` son los valores iniciales de las casillas de la envoltura.
pub fn reconstruir(c: &mut Cuerpo, (ini, malas): &(FxHashMap<u32, i64>, FxHashSet<u32>), anidar: bool) -> Result<(), String> {
    ambitos_guardados(c)?;
    constantes(c);
    let b = &c.bloques;
    let mut val: FxHashMap<Var, Vec<&Ex>> = FxHashMap::default();
    let mut cas: FxHashMap<u32, Vec<&Ex>> = FxHashMap::default();
    for x in b { for o in &x.ops { match o {
        Op::Pon(v, e) => val.entry(*v).or_default().push(e),
        Op::Haz(Ex::Asigna(a, e)) if let Some(s) = padre0(a) => cas.entry(s).or_default().push(e),
        _ => {}
    } } }
    // Valores que dependen de la acción pedida (`next`, `throw` o `return`).
    let mut acc: FxHashSet<Var> = FxHashSet::default();
    loop {
        let n = acc.len();
        for (v, l) in &val { if l.iter().any(|e| { let mut s = false; e.cada(&mut |e| s |= *e == Ex::Param(0) || matches!(e, Ex::Var(w) if acc.contains(w))); s && matches!(e, Ex::Var(_) | Ex::Param(0) | Ex::Bin(Bin::IgE | Bin::NoIgE, ..)) }) { acc.insert(*v); } }
        if acc.len() == n { break }
    }
    // Casillas de control: iniciadas con una constante, o que recuerdan si se pidió `return()`.
    let mut ini = ini.clone();
    for (s, l) in &cas { if !ini.contains_key(s) && !malas.contains(s) && l.iter().any(|e| matches!(e, Ex::Var(v) if acc.contains(v)) || matches!(e, Ex::Bin(Bin::IgE, a, _) if **a == Ex::Param(0))) { ini.insert(*s, INDEF); } }
    let mut discretas: FxHashSet<u32> = ini.keys().copied().collect();
    let mut seguidas: FxHashSet<Var> = val.keys().copied().collect();
    fn sabe(e: &Ex, d: &FxHashSet<u32>, v: &FxHashSet<Var>) -> bool {
        match e {
            Ex::Param(0) => true,
            Ex::Var(w) => v.contains(w),
            Ex::Bin(Bin::IgE | Bin::NoIgE, a, b) => sabe(a, d, v) && sabe(b, d, v),
            Ex::Un(Uni::No, a) => sabe(a, d, v),
            e => num(e).is_some() || padre0(e).is_some_and(|s| d.contains(&s)),
        }
    }
    loop {
        let n = seguidas.len() + discretas.len();
        let q: Vec<Var> = seguidas.iter().copied().filter(|v| !val[v].iter().all(|e| sabe(e, &discretas, &seguidas))).collect();
        for v in q { seguidas.remove(&v); }
        let q: Vec<u32> = discretas.iter().copied().filter(|s| cas.get(s).is_some_and(|l| !l.iter().all(|e| sabe(e, &discretas, &seguidas)))).collect();
        for s in q { discretas.remove(&s); }
        if seguidas.len() + discretas.len() == n { break }
    }
    // De las variables interesan las que tocan el estado: salen de una casilla de control o de la acción, o van a parar a una.
    let mut toca: FxHashSet<Var> = FxHashSet::default();
    for (v, l) in &val { if seguidas.contains(v) && l.iter().any(|e| { let mut s = false; e.cada(&mut |e| s |= *e == Ex::Param(0) || padre0(e).is_some_and(|s| discretas.contains(&s))); s }) { toca.insert(*v); } }
    for (s, l) in &cas { if discretas.contains(s) { for e in l { e.cada(&mut |e| if let Ex::Var(w) = e { toca.insert(*w); }) } } }
    loop {
        let n = toca.len();
        for (v, l) in &val { if seguidas.contains(v) { for e in l { let mut ws = vec![]; e.cada(&mut |e| if let Ex::Var(w) = e { ws.push(*w) }); for w in ws { if toca.contains(v) { toca.insert(w); } else if toca.contains(&w) { toca.insert(*v); } } } } }
        if toca.len() == n { break }
    }
    seguidas.retain(|v| toca.contains(v));

    // El estado es la casilla que se pone a «terminada» antes de devolver.
    let mut votos: FxHashMap<u32, u32> = FxHashMap::default();
    if let Some(x) = b.first() {
        // La primera comparación de la entrada es `estado === ejecutándose`.
        let mut act: FxHashMap<Var, u32> = FxHashMap::default();
        for o in &x.ops { if let Op::Pon(v, e) = o && let Some(s) = padre0(e) { act.insert(*v, s); } }
        if let Fin::Si(e, ..) = &x.fin { let e = if let Ex::Var(v) = e { val[v].first().copied().unwrap_or(e) } else { e }; e.cada(&mut |e| { if let Some(s) = padre0(e) { *votos.entry(s).or_default() += 1 } if let Ex::Var(v) = e && let Some(s) = act.get(v) { *votos.entry(*s).or_default() += 1 } }) }
    }
    let estado = votos.into_iter().filter(|v| discretas.contains(&v.0)).max_by_key(|v| (v.1, std::cmp::Reverse(v.0))).map(|v| v.0).ok_or("máquina de estados no reconocida")?;

    // Qué parte del estado importa a la entrada de cada bloque.
    let usa = |e: &Ex, s: &mut FxHashSet<Clave>| e.cada(&mut |e| match e {
        Ex::Casilla(Ambito::Padre(0), k) if discretas.contains(k) => { s.insert(Clave::Casilla(*k)); }
        Ex::Var(v) if seguidas.contains(v) => { s.insert(Clave::Var(*v)); }
        Ex::Param(0) => { s.insert(Clave::Accion); }
        _ => {}
    });
    // Puntos en que la máquina se da por terminada: desde ahí el resto del estado no importa.
    let tres = |e: &Ex| *e == Ex::num(TERMINADA as f64) || matches!(e, Ex::Var(v) if val.get(v).is_some_and(|l| l.iter().all(|e| **e == Ex::num(TERMINADA as f64))));
    let acaba = |mut x: usize, mut i: usize| {
        for _ in 0..32 {
            for o in &b[x].ops[i..] { if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o {
                let mut s = FxHashSet::default();
                match e { Ex::Asigna(a, v) if padre0(a).is_some() => usa(v, &mut s), e => usa(e, &mut s) }
                if s.iter().any(|k| !matches!(k, Clave::Var(_))) { return false }
            } }
            match b[x].fin { Fin::Ret(_) | Fin::Lanza(_) => return true, Fin::Salta(t) => { x = t as usize; i = 0 } _ => return false }
        }
        false
    };
    let mut fines: FxHashSet<(usize, usize)> = FxHashSet::default();
    for (i, x) in b.iter().enumerate() { for (j, o) in x.ops.iter().enumerate() { if let Op::Haz(Ex::Asigna(a, v)) = o && padre0(a) == Some(estado) && tres(v) && acaba(i, j + 1) { fines.insert((i, j)); } } }
    let mut vivas: Vec<FxHashSet<Clave>> = vec![FxHashSet::default(); b.len()];
    loop {
        let mut cambio = false;
        for i in (0..b.len()).rev() {
            let x = &b[i];
            let mut s: FxHashSet<Clave> = FxHashSet::default();
            x.fin.sig(&mut |t| s.extend(vivas[t as usize].iter().copied()));
            if matches!(x.fin, Fin::Ret(_)) { s.extend(vivas[0].iter().copied()); s.insert(Clave::Casilla(estado)); }
            if let Some(e) = x.fin.ex() { usa(e, &mut s) }
            for (j, o) in x.ops.iter().enumerate().rev() {
                if fines.contains(&(i, j)) { s.clear() }
                match o {
                    Op::Haz(Ex::Asigna(a, v)) if padre0(a).is_some_and(|k| discretas.contains(&k)) => { if let Some(k) = padre0(a) { s.remove(&Clave::Casilla(k)); } usa(v, &mut s) }
                    Op::Pon(v, e) => { s.remove(&Clave::Var(*v)); usa(e, &mut s) }
                    Op::Haz(e) | Op::Ambito(_, e) => usa(e, &mut s),
                    Op::Depura => {}
                }
                if let Some(&h) = x.man.first() { s.extend(vivas[h as usize].iter().copied()) }
            }
            if let Some(&h) = x.man.first() { s.extend(vivas[h as usize].iter().copied()) }
            if s.len() != vivas[i].len() { vivas[i] = s; cambio = true }
        }
        if !cambio { break }
    }
    let mut es: Estado = ini.iter().filter(|(s, _)| discretas.contains(s)).map(|(s, v)| (Clave::Casilla(*s), *v)).collect();
    es.push((Clave::Accion, 0));
    es.sort_unstable();
    let mut g = Gen { b, discretas, seguidas, vivas, estado, nodos: FxHashMap::default(), sal: vec![], pend: vec![] };
    g.nodo(0, 0, &es);
    while let Some((b, i, es)) = g.pend.pop() {
        let n = g.nodos[&(b, i, es.clone())];
        g.paso(b, i, es, n)?;
        if g.sal.len() > 40_000 { return Err("máquina de estados demasiado grande".into()) }
    }
    c.bloques = g.sal;
    // Lo que no puede fallar no necesita protección: los cambios de estado partían las zonas.
    for x in &mut c.bloques { if x.ops.iter().all(|o| match o { Op::Pon(_, e) => puro(e), Op::Haz(Ex::Asigna(a, e)) => matches!(**a, Ex::Casilla(..)) && puro(e), Op::Haz(_) => false, _ => true }) && !matches!(x.fin, Fin::Lanza(_) | Fin::Cede(..)) && x.fin.ex().is_none_or(puro) { x.man.clear() } }
    minimizar(&mut c.bloques);
    // La máquina solo anota el manejador interior; el exterior es el que cubre al propio manejador.
    if anidar {
        let b = &c.bloques;
        let cubre = |h: u32| {
            let mut x = h;
            for _ in 0..64 {
                let q = &b[x as usize];
                if let Some(m) = q.man.first() { return Some(*m) }
                if !q.ops.iter().all(|o| matches!(o, Op::Pon(_, e) if puro(e)) || matches!(o, Op::Haz(Ex::Asigna(_, e)) if puro(e))) { return None }
                match q.fin { Fin::Salta(t) => x = t, _ => return None }
            }
            None
        };
        let mans: Vec<Vec<u32>> = b.iter().map(|x| { let mut m = x.man.clone(); while let Some(h) = m.last() && m.len() < 64 && let Some(k) = cubre(*h) && !m.contains(&k) { m.push(k) } m }).collect();
        for (x, m) in c.bloques.iter_mut().zip(mans) { x.man = m }
    }
    Ok(())
}

/// Junta los puntos que solo se distinguen por estado que ya no importa: mismo código y mismas continuaciones.
fn minimizar(b: &mut [Bloque]) {
    let n = b.len();
    // Los bloques vacíos que solo saltan no cuentan.
    let ir = |b: &[Bloque], mut x: u32| { for _ in 0..n { let q = &b[x as usize]; match q.fin { Fin::Salta(t) if q.ops.is_empty() && t != x => x = t, _ => break } } x };
    let dest: Vec<u32> = (0..n as u32).map(|x| ir(b, x)).collect();
    for x in b.iter_mut() { x.fin.sig_mut(&mut |t| *t = dest[*t as usize]); x.man.iter_mut().for_each(|h| *h = dest[*h as usize]) }
    let mut num: FxHashMap<String, u32> = FxHashMap::default();
    let mut clase: Vec<u32> = b.iter().map(|x| {
        let mut f = x.fin.clone();
        f.sig_mut(&mut |t| *t = 0);
        let k = num.len() as u32;
        *num.entry(format!("{:?}{:?}{}", x.ops, f, x.man.len())).or_insert(k)
    }).collect();
    let mut cuantas = num.len();
    loop {
        let mut num: FxHashMap<Vec<u32>, u32> = FxHashMap::default();
        let nueva: Vec<u32> = b.iter().enumerate().map(|(i, x)| {
            let mut v = vec![clase[i]];
            x.fin.sig(&mut |t| v.push(clase[t as usize]));
            v.extend(x.man.iter().map(|h| clase[*h as usize]));
            let k = num.len() as u32;
            *num.entry(v).or_insert(k)
        }).collect();
        clase = nueva;
        if num.len() == cuantas { break }
        cuantas = num.len();
    }
    let mut rep: Vec<u32> = vec![u32::MAX; cuantas];
    for (i, c) in clase.iter().enumerate() { if rep[*c as usize] == u32::MAX { rep[*c as usize] = i as u32 } }
    for x in b.iter_mut() { x.fin.sig_mut(&mut |t| *t = rep[clase[*t as usize] as usize]); x.man.iter_mut().for_each(|h| *h = rep[clase[*h as usize] as usize]) }
}

/// Si la envoltura solo guarda parámetros y estado, esas casillas pasan a ser variables de la generadora.
pub fn absorber(c: &mut Cuerpo, ext: &Cuerpo) -> bool {
    let mut val: FxHashMap<u32, Ex> = FxHashMap::default();
    let mut b = 0usize;
    for _ in 0..=ext.bloques.len() {
        for o in &ext.bloques[b].ops {
            match o {
                Op::Ambito(0, _) => {}
                Op::Haz(Ex::Asigna(a, v)) => {
                    let Ex::Casilla(Ambito::Local(0), s) = **a else { return false };
                    if !matches!(**v, Ex::Param(_) | Ex::Este | Ex::Args | Ex::Resto(_)) && num(v).is_none() && !v.constante() || matches!(**v, Ex::Entorno(_)) { return false }
                    if val.insert(s, (**v).clone()).is_some() { return false }
                }
                Op::Pon(_, Ex::Ayuda(Ay::Generador, a)) if matches!(&a[0], Ex::Func(_, e) if **e == Ex::Entorno(Ambito::Local(0))) => {}
                // `g.next()`: deja los parámetros preparados.
                Op::Pon(_, Ex::Prop(g, k)) if matches!(**g, Ex::Var(_)) && matches!(&**k, Ex::Str(k) if **k == *cad("next")) => {}
                Op::Pon(_, Ex::LlamaCon(_, g, a)) | Op::Haz(Ex::LlamaCon(_, g, a)) if a.is_empty() && matches!(**g, Ex::Var(_)) => {}
                _ => return false,
            }
        }
        match ext.bloques[b].fin { Fin::Salta(t) => b = t as usize, Fin::Ret(_) => break, _ => return false }
    }
    let mut capta = false;
    for x in &c.bloques { x.cada(&mut |e| capta |= matches!(e, Ex::Entorno(Ambito::Padre(0)) | Ex::Este | Ex::Args)) }
    if capta { return false }
    // Las que nadie escribe aquí se sustituyen por su valor; las demás son variables.
    let mut pone: FxHashSet<u32> = FxHashSet::default();
    let mut lee: Vec<u32> = vec![];
    for x in &c.bloques {
        for o in &x.ops { if let Op::Haz(Ex::Asigna(a, _)) = o && let Some(s) = padre0(a) { pone.insert(s); } }
        x.cada(&mut |e| if let Some(s) = padre0(e) && !lee.contains(&s) { lee.push(s) });
    }
    let base = 1u32 << 26;
    if lee.iter().any(|s| *s >= base) { return false }
    let vale = |s: u32| if pone.contains(&s) { Ex::Var(base + s) } else { val.get(&s).cloned().unwrap_or(Ex::Indef) };
    for x in &mut c.bloques {
        for o in &mut x.ops {
            if let Op::Haz(Ex::Asigna(a, v)) = o && let Some(s) = padre0(a) { *o = Op::Pon(base + s, v.toma()) }
        }
        x.cambia(&mut |e| if let Some(s) = padre0(e) { *e = vale(s) });
    }
    lee.sort_unstable();
    let ini: Vec<Op> = lee.iter().filter(|s| pone.contains(s)).map(|s| Op::Pon(base + s, val.get(s).cloned().unwrap_or(Ex::Indef))).collect();
    let k = c.bloques.len() as u32;
    let cero = std::mem::replace(&mut c.bloques[0], Bloque { ops: ini, fin: Fin::Salta(k), man: vec![], pos: 0 });
    c.bloques.push(cero);
    for x in &mut c.bloques { x.fin.sig_mut(&mut |t| if *t == 0 { *t = k }); }
    true
}
