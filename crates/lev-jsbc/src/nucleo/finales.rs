//! Lo que el compilador reparte por el grafo y en el original era una sola construcción:
//! `yield*` (un bucle que reenvía cada mensaje) y `finally` (una copia del código en cada salida).
use super::ast::*;
use super::ir::*;
use rustc_hash::{FxHashMap, FxHashSet};

fn lit(e: &Ex, s: &str) -> bool { match e { Ex::Str(k) => k.iter().copied().eq(s.encode_utf16()), Ex::Lit(k) => *k == s, _ => false } }
fn prop<'a>(e: &'a Ex, s: &str) -> Option<&'a Ex> { match e { Ex::Prop(a, k) if lit(k, s) => Some(a), _ => None } }

/// Definiciones únicas de variables y casillas, para seguir copias.
struct Defs { var: FxHashMap<Var, Option<Ex>>, varias: FxHashMap<Var, Vec<Ex>>, cas: FxHashMap<(Ambito, u32), Option<Ex>> }

impl Defs {
    fn de(b: &[Bloque]) -> Defs {
        let mut d = Defs { var: FxHashMap::default(), varias: FxHashMap::default(), cas: FxHashMap::default() };
        for x in b { for o in &x.ops { match o {
            Op::Pon(v, e) => { d.varias.entry(*v).or_default().push(e.clone()); d.var.entry(*v).and_modify(|x| *x = None).or_insert_with(|| Some(e.clone())); }
            Op::Haz(Ex::Asigna(a, e)) => if let Ex::Casilla(a, s) = **a { d.cas.entry((a, s)).and_modify(|x| *x = None).or_insert_with(|| Some((**e).clone())); },
            _ => {}
        } } }
        d
    }
    /// Origen de un valor: la última variable cuya definición ya no es una copia.
    fn origen(&self, e: &Ex) -> Ex {
        let mut e = e.clone();
        for _ in 0..32 {
            let s = match &e {
                Ex::Var(v) => match self.var.get(v) { Some(Some(x @ (Ex::Var(_) | Ex::Casilla(..)))) => x.clone(), _ => break },
                Ex::Casilla(a, s) => match self.cas.get(&(*a, *s)) { Some(Some(x)) => x.clone(), _ => break },
                _ => break,
            };
            e = s;
        }
        e
    }
    /// Expresión que define un valor.
    fn valor(&self, e: &Ex) -> Ex {
        let o = self.origen(e);
        let Ex::Var(v) = &o else { return o };
        match self.var.get(v) {
            Some(Some(x)) => x.clone(),
            // Varias llamadas a lo mismo cuentan como una (los argumentos pueden variar).
            Some(None) => {
                let l = &self.varias[v];
                let Ex::LlamaCon(f, t, a) = &l[0] else { return o };
                let (f, t) = (self.origen(f), self.origen(t));
                if l.iter().all(|e| matches!(e, Ex::LlamaCon(g, u, b) if self.origen(g) == f && self.origen(u) == t && a.len() == b.len())) { l[0].clone() } else { o }
            }
            None => o,
        }
    }
}

macro_rules! mal { () => {{
    #[cfg(feature = "traza")]
    eprintln!("yield* sin reconocer, línea {}", line!());
    Err("`yield*` con forma desconocida".into())
}} }

/// Recompone cada `yield*`.
pub fn delegar(c: &mut Cuerpo) -> Result<(), String> {
    let hay = |c: &Cuerpo| { let mut h = false; for x in &c.bloques { for o in &x.ops { h |= matches!(o, Op::Pon(_, Ex::Yield(y)) if matches!(**y, Ex::Expande(_))) } } h };
    if !hay(c) { return Ok(()) }
    let es = |o: &Op| matches!(o, Op::Pon(_, Ex::Ayuda(Ay::ObjetoEs, a)) | Op::Haz(Ex::Ayuda(Ay::ObjetoEs, a)) if a.len() == 2 && lit(&a[1], "iterator is not an object"));
    for _ in 0..1000 {
        let antes = c.bloques.iter().flat_map(|x| &x.ops).filter(|o| es(o)).count();
        let Some((s, i)) = c.bloques.iter().enumerate().find_map(|(s, x)| x.ops.iter().position(es).map(|i| (s, i))) else { break };
        una(c, s, i)?;
        poda(&mut c.bloques);
        if c.bloques.iter().flat_map(|x| &x.ops).filter(|o| es(o)).count() >= antes { return mal!() }
    }
    poda(&mut c.bloques);
    if hay(c) { return mal!() }
    propagar(c);
    Ok(())
}

fn una(c: &mut Cuerpo, s: usize, i: usize) -> Result<(), String> {
    let mut d = Defs::de(&c.bloques);
    // Varios `yield*` reutilizan las mismas casillas: aquí valen las que rellena este.
    let mut propias: FxHashSet<(Ambito, u32)> = FxHashSet::default();
    for o in &c.bloques[s].ops { if let Op::Haz(Ex::Asigna(a, e)) = o && let Ex::Casilla(a, k) = **a && matches!(**e, Ex::Var(_)) { d.cas.insert((a, k), Some((**e).clone())); propias.insert((a, k)); } }
    let b = &c.bloques;
    let (Op::Pon(_, Ex::Ayuda(_, a)) | Op::Haz(Ex::Ayuda(_, a))) = &b[s].ops[i] else { return Ok(())  };
    let it = d.origen(&a[0]);
    // Llamada al iterador que decide cada bloque: `si resultado.done`.
    let hecho = |x: &Bloque| -> Option<(Ex, u32)> {
        let Fin::Si(e, a, z) = &x.fin else { return None };
        let (e, a) = if let Ex::Un(Uni::No, e) = e { (&**e, z) } else { (e, a) };
        let r = d.valor(e);
        Some((d.origen(prop(&r, "done")?), *a))
    };
    // Las copias del resultado hasta el punto de salida no cuentan.
    let cae = |mut t: u32| {
        let copia = |e: &Ex| matches!(d.valor(e), Ex::LlamaCon(_, h, _) if d.origen(&h) == it);
        for _ in 0..32 {
            let q = &b[t as usize];
            let Fin::Salta(n) = q.fin else { break };
            if !q.ops.iter().all(|o| matches!(o, Op::Pon(_, e) if copia(e)) || matches!(o, Op::Haz(Ex::Asigna(a, e)) if matches!(**a, Ex::Casilla(..)) && copia(e))) { break }
            t = n;
        }
        t
    };
    let (mut sale, mut vuelve) = (None, None);
    let mut fines: Vec<Ex> = vec![];
    // Salidas repetidas del bucle: valen si son la misma continuación.
    let mut otras: Vec<u32> = vec![];
    // Bloques a los que se llega desde aquí; el bucle es la parte que alcanza un `yield` delegado.
    let mut reg: FxHashSet<u32> = FxHashSet::default();
    let mut pila = vec![];
    b[s].fin.sig(&mut |t| pila.push(t));
    let mira = |x: &Bloque, sale: &mut Option<u32>, vuelve: &mut Option<u32>, fines: &mut Vec<Ex>, pila: &mut Vec<u32>, otras: &mut Vec<u32>| -> bool {
        let Some((r, t)) = hecho(x) else { return false };
        let Ex::LlamaCon(f, th, arg) = d.valor(&r) else { return false };
        if d.origen(&th) != it { return false }
        let f = d.valor(&f);
        let vuelta = matches!(&f, Ex::Ayuda(Ay::Metodo, m) if lit(&m[1], "return")) || prop(&f, "return").is_some();
        if vuelta && arg.len() == 1 { *vuelve = Some(cae(t)) } else { let t = cae(t); if sale.is_some_and(|s| s != t) { otras.push(t) } else { *sale = Some(t) } }
        if !fines.contains(&r) { fines.push(r) }
        x.fin.sig(&mut |y| if y != t { pila.push(y) });
        true
    };
    if hecho(&b[s]).is_some() { pila.clear(); mira(&b[s], &mut sale, &mut vuelve, &mut fines, &mut pila, &mut otras); }
    while let Some(x) = pila.pop() {
        if x as usize == s || !reg.insert(x) { continue }
        let q = &b[x as usize];
        if let Some(&h) = q.man.first() && q.ops.iter().any(|o| matches!(o, Op::Pon(_, Ex::Yield(y)) if matches!(**y, Ex::Expande(_)))) { pila.push(h) }
        if mira(q, &mut sale, &mut vuelve, &mut fines, &mut pila, &mut otras) { continue }
        q.fin.sig(&mut |y| pila.push(y));
        if reg.len() > 400 { return Ok(())  }
    }
    let (Some(sale), Some(vuelve)) = (sale, vuelve) else { return Ok(())  };
    if !reg.iter().any(|x| b[*x as usize].ops.iter().any(|o| matches!(o, Op::Pon(_, Ex::Yield(y)) if matches!(**y, Ex::Expande(_))))) { return Ok(())  }
    // `x[Symbol.iterator]()`.
    let (Ex::Var(iv), Ex::LlamaCon(f, x, arg)) = (&it, d.valor(&it)) else { return mal!()  };
    let k = match d.valor(&f) { Ex::Prop(o, k) if d.origen(&o) == d.origen(&x) => d.valor(&k), _ => return mal!()  };
    if !arg.is_empty() || prop(&k, "iterator").is_none() { return mal!()  }
    for x in &reg { for o in &b[*x as usize].ops { if let Op::Haz(Ex::Asigna(a, _)) = o && let Ex::Casilla(a, k) = **a && propias.contains(&(a, k)) && matches!(d.valor(&Ex::Casilla(a, k)), Ex::LlamaCon(..) | Ex::Prop(..)) { return mal!() } } }
    for y in otras {
        let mut p = Par { b, exc: Var::MAX, var: FxHashMap::default(), amb: FxHashMap::default(), man: FxHashMap::default(), extra: vec![], copia: FxHashSet::default(), fin: None, vistos: FxHashSet::default(), mismas: FxHashSet::default(), llegadas: FxHashMap::default(), hechas: FxHashSet::default() };
        if !p.casa((sale, 0), (y, 0)) { return mal!() }
    }
    let man = b[s].man.clone();
    let t = c.nvars;
    c.nvars += 1;
    // Casillas y variables que guardan el resultado: solo se les mira `value`.
    let es_fin = |e: &Ex, prof: &dyn Fn(&Ex) -> bool| fines.contains(&d.origen(e)) || prof(e);
    let mut vs: FxHashSet<Var> = FxHashSet::default();
    let mut cs: FxHashSet<(Ambito, u32)> = FxHashSet::default();
    loop {
        let m = vs.len() + cs.len();
        for (j, x) in b.iter().enumerate() { if !reg.contains(&(j as u32)) && j != s { for o in &x.ops { if let Op::Pon(v, Ex::Var(w)) = o && vs.contains(w) { vs.insert(*v); } } continue } for o in &x.ops {
            let vale = |e: &Ex| es_fin(e, &|e| matches!(e, Ex::Var(v) if vs.contains(v)) || matches!(e, Ex::Casilla(a, s) if cs.contains(&(*a, *s))));
            match o {
                Op::Pon(v, e @ (Ex::Var(_) | Ex::Casilla(..))) if vale(e) => { vs.insert(*v); }
                Op::Haz(Ex::Asigna(a, e)) if vale(e) => if let Ex::Casilla(a, s) = **a { cs.insert((a, s)); },
                _ => {}
            }
        } }
        if vs.len() + cs.len() == m { break }
    }
    for f in &fines { if let Ex::Var(v) = f { vs.insert(*v); } }
    let b = &mut c.bloques;
    let resultado = |e: &Ex| matches!(e, Ex::Var(v) if vs.contains(v)) || matches!(e, Ex::Casilla(a, s) if cs.contains(&(*a, *s)));
    // Casillas donde se guarda el propio iterador o su `next`.
    let interna = |e: &Ex| d.origen(e) == it || prop(&d.valor(e), "next").is_some_and(|o| d.origen(o) == it) || resultado(e);
    // Lecturas del resultado: en variables, donde sea; en casillas, hasta que se vuelvan a escribir.
    let mut pila = vec![sale, vuelve];
    let mut visto: FxHashSet<u32> = FxHashSet::default();
    let mut copias = vs.clone();
    while let Some(x) = pila.pop() {
        if reg.contains(&x) || x as usize == s || !visto.insert(x) { continue }
        let q = &mut b[x as usize];
        let mut sigue = true;
        q.ops.retain_mut(|o| {
            if !sigue { return true }
            let quita = matches!(o, Op::Pon(_, e @ Ex::Casilla(..)) if resultado(e));
            if let Op::Pon(v, _) = o && quita { copias.insert(*v); }
            if let Op::Haz(Ex::Asigna(a, _)) = o && resultado(a) { sigue = false; return true }
            if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { e.cambia(&mut |e| if let Ex::Prop(a, k) = e && lit(k, "value") && resultado(a) { *e = Ex::Var(t) }) }
            !quita
        });
        if sigue { q.fin.sig(&mut |t| pila.push(t)) }
    }
    for (j, x) in b.iter_mut().enumerate() {
        if reg.contains(&(j as u32)) { continue }
        x.cambia(&mut |e| if let Ex::Prop(a, k) = e && lit(k, "value") && matches!(**a, Ex::Var(v) if copias.contains(&v)) { *e = Ex::Var(t) });
        x.ops.retain(|o| match o {
            Op::Haz(Ex::Asigna(a, e)) if j == s && matches!(**a, Ex::Casilla(..)) => !interna(e),
            Op::Pon(_, Ex::Var(v)) => !copias.contains(v),
            _ => true,
        });
    }
    // Todo lo que preparaba el bucle desaparece; el iterable se evalúa donde se pedía el iterador.
    let mut puesto = false;
    for x in b.iter_mut() { for o in &mut x.ops { if let Op::Pon(v, e) = o && v == iv { *e = (*x_de(&x_clon(&d, &it))?).clone(); puesto = true } } }
    if !puesto { return mal!()  }
    // La lectura de `x[Symbol.iterator]` también la hace `yield*`.
    if let Ex::Var(f) = d.origen(&f) { for x in b.iter_mut() { x.ops.retain(|o| !matches!(o, Op::Pon(v, Ex::Prop(..)) if *v == f)) } }
    if let Ex::Prop(_, k) = d.valor(&f) && let Ex::Var(k) = d.origen(&k) {
        let mut usos = 0;
        for x in b.iter() { x.cada(&mut |e| usos += (*e == Ex::Var(k)) as u32) }
        if usos == 0 { for x in b.iter_mut() { x.ops.retain(|o| !matches!(o, Op::Pon(v, _) if *v == k)) } }
    }
    let q = &mut b[s];
    let Some(i) = q.ops.iter().position(|o| matches!(o, Op::Pon(_, Ex::Ayuda(Ay::ObjetoEs, a)) | Op::Haz(Ex::Ayuda(Ay::ObjetoEs, a)) if a.len() == 2 && lit(&a[1], "iterator is not an object") && d.origen(&a[0]) == it)) else { return mal!()  };
    // Detrás solo pueden quedar lecturas de constantes que usaba el bucle y la primera petición.
    let resto = q.ops.split_off(i);
    let de_it = |e: &Ex| { let mut si = e.constante() || matches!(e, Ex::Ayuda(Ay::ObjetoEs, _) | Ex::Casilla(..)) || prop(e, "next").is_some() || prop(e, "done").is_some() || matches!(e, Ex::LlamaCon(_, t, _) if d.origen(t) == it); si |= puro(e); si };
    for o in resto { match o {
        Op::Pon(v, e) if e.constante() || puro(&e) => q.ops.push(Op::Pon(v, e)),
        Op::Pon(_, e) | Op::Haz(e) if de_it(&e) => {}
        Op::Haz(Ex::Asigna(a, e)) if matches!(*a, Ex::Casilla(..)) => if !interna(&e) { q.ops.push(Op::Haz(Ex::Asigna(a, e))) },
        _ => return mal!() ,
    } }
    let nuevo = b.len() as u32;
    b.push(Bloque { ops: vec![Op::Pon(t, Ex::YieldDe(it.clone().b()))], fin: Fin::Cede(sale, vuelve), man, pos: b[s].pos });
    b[s].fin = Fin::Salta(nuevo);
    Ok(())
}

/// Imprime los bloques, para depurar.
#[cfg(feature = "traza")]
pub fn vuelca(b: &[Bloque]) { for (i, b) in b.iter().enumerate() { eprintln!("B{i} man={:?}", b.man); for o in &b.ops { eprintln!("   {o:?}") } eprintln!("   => {:?}", b.fin) } }

fn x_clon(d: &Defs, it: &Ex) -> Ex { d.valor(it) }
fn x_de(e: &Ex) -> Result<&Ex, String> { match e { Ex::LlamaCon(_, x, _) => Ok(x), _ => mal!() } }

/// Adónde se va tras cada `finally` ya formado, según por dónde se entró.
fn tras_final(b: &[Bloque]) -> FxHashMap<u32, Vec<u32>> {
    let mut m: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for x in b { if let Fin::Sale(h, k) = x.fin { m.entry(h).or_default().push(k) } }
    m
}
/// Sucesores contando el paso por los `finally`.
fn siguen(x: &Bloque, tras: &FxHashMap<u32, Vec<u32>>, f: &mut dyn FnMut(u32)) {
    x.fin.sig(f);
    match &x.fin { Fin::Sale(h, _) => f(*h), Fin::FinFinal(h) => for k in tras.get(h).into_iter().flatten() { f(*k) }, _ => {} }
}

/// Variables vivas a la entrada de cada bloque.
fn vivas(b: &[Bloque], tras: &FxHashMap<u32, Vec<u32>>) -> Vec<FxHashSet<Var>> {
    let mut v: Vec<FxHashSet<Var>> = vec![FxHashSet::default(); b.len()];
    loop {
        let mut cambio = false;
        for i in (0..b.len()).rev() {
            let mut s = FxHashSet::default();
            let x = &b[i];
            siguen(x, tras, &mut |t| s.extend(v[t as usize].iter().copied()));
            let lee = |e: &Ex, s: &mut FxHashSet<Var>| e.cada(&mut |e| if let Ex::Var(v) = e { s.insert(*v); });
            if let Some(e) = x.fin.ex() { lee(e, &mut s) }
            for o in x.ops.iter().rev() { match o { Op::Pon(v, e) => { s.remove(v); lee(e, &mut s) } Op::Haz(e) | Op::Ambito(_, e) => lee(e, &mut s), Op::Depura => {} } }
            if let Some(&h) = x.man.first() { s.extend(v[h as usize].iter().copied()) }
            if s.len() != v[i].len() { v[i] = s; cambio = true }
        }
        if !cambio { return v }
    }
}

type Pos = (u32, usize);

/// Salta los bloques que solo saltan.
fn avanza(b: &[Bloque], mut p: Pos) -> Pos {
    for _ in 0..1000 {
        let x = &b[p.0 as usize];
        if p.1 < x.ops.len() { return p }
        match x.fin { Fin::Salta(t) => p = (t, 0), _ => return p }
    }
    p
}

/// Asignación que la copia hace y el manejador no: otra copia del destino de esa operación, el valor
/// de una operación que el manejador descarta, o un valor aparte, puesto antes de ella.
#[derive(Clone, Debug, PartialEq)]
enum Extra { Destino, Resultado, Valor(Ex) }

struct Par<'a> {
    b: &'a [Bloque],
    exc: Var,
    var: FxHashMap<Var, Var>,
    amb: FxHashMap<u32, u32>,
    man: FxHashMap<u32, u32>,
    /// Asignaciones que la copia hace y el manejador no necesitaba: (posición, tras la operación, variable, valor).
    extra: Vec<(Pos, Var, Extra)>,
    copia: FxHashSet<u32>,
    fin: Option<Pos>,
    vistos: FxHashSet<(Pos, Pos)>,
    /// Variables a las que la copia y el manejador dan el mismo valor.
    mismas: FxHashSet<Var>,
    /// Veces que se llega a cada punto del manejador, y en cuáles la copia hace cada asignación de `extra`.
    llegadas: FxHashMap<Pos, u32>,
    hechas: FxHashSet<(Pos, Var, u32)>,
}

impl Par<'_> {
    /// La expresión de la copia, dicha con las variables del manejador.
    fn pasa(&self, e: &Ex) -> Ex {
        let mut e = e.clone();
        e.cambia(&mut |e| match e {
            Ex::Var(v) => if let Some(w) = self.var.get(v) { *v = *w },
            Ex::Casilla(Ambito::Local(a), _) | Ex::Entorno(Ambito::Local(a)) => if let Some(w) = self.amb.get(a) { *a = *w },
            _ => {}
        });
        e
    }
    fn apunta(&mut self, f: Pos, w: Var, e: Extra) {
        self.hechas.insert((f, w, self.llegadas.get(&f).copied().unwrap_or(0)));
        self.extra.push((f, w, e));
    }
    /// Si la copia hace esa asignación en todos los caminos que llegan ahí.
    fn siempre(&self, f: Pos, w: Var) -> bool { (1..=self.llegadas.get(&f).copied().unwrap_or(0)).all(|n| self.hechas.contains(&(f, w, n))) }
    fn casa(&mut self, f: Pos, c: Pos) -> bool {
        let mut pend = vec![(f, c)];
        while let Some((f, c)) = pend.pop() {
            let (mut f, mut c) = (f, c);
            if !self.vistos.insert((avanza(self.b, f), avanza(self.b, c))) { continue }
            let mut ultima = None;
            loop {
                let (f0, c0) = (f, c);
                f = avanza(self.b, f);
                for p in [f0, f] { if ultima != Some(p) { ultima = Some(p); *self.llegadas.entry(p).or_default() += 1 } }
                let (x, _) = (&self.b[f.0 as usize], 0);
                if f.1 == x.ops.len() && matches!(&x.fin, Fin::Lanza(Ex::Var(v)) if *v == self.exc) {
                    // Lo que quede de asignaciones simples en la copia ya es de la continuación.
                    let c = avanza(self.b, c);
                    if self.fin.is_some_and(|p| p != c) { return false }
                    self.fin = Some(c);
                    break;
                }
                c = avanza(self.b, c);
                let y = &self.b[c.0 as usize];
                self.copia.insert(c.0);
                // Los mismos manejadores por fuera, y emparejados los de dentro.
                if x.man.len() != y.man.len() { return false }
                for (&a, &z) in x.man.iter().zip(&y.man) {
                    if a == z { continue }
                    match self.man.get(&z) { Some(&w) => if w != a { return false }, None => { self.man.insert(z, a); pend.push(((a, 0), (z, 0))) } }
                }
                let (of, oc) = (x.ops.get(f.1), y.ops.get(c.1));
                match (of, oc) {
                    (Some(Op::Pon(v, e)), Some(Op::Pon(w, g))) if self.pasa(g) == *e => {
                        if v != w {
                            self.var.insert(*w, *v);
                            self.apunta(f, *w, Extra::Destino);
                        } else { self.mismas.insert(*v); }
                    }
                    (Some(Op::Haz(e)), Some(Op::Pon(w, g))) if self.pasa(g) == *e => self.apunta(f, *w, Extra::Resultado),
                    (Some(Op::Haz(e)), Some(Op::Haz(g))) if self.pasa(g) == *e => {}
                    (Some(Op::Ambito(n, e)), Some(Op::Ambito(m, g))) if self.pasa(g) == *e => { self.amb.insert(*m, *n); }
                    (Some(Op::Depura), Some(Op::Depura)) => {}
                    (_, Some(Op::Pon(w, g))) if puro(g) => {
                        // Si el manejador ya ha saltado y la copia no, la asignación es solo de esta rama: va antes del salto.
                        if c == c0 && f != f0 { if let Some(n) = self.llegadas.get_mut(&f) { *n -= 1 } f = f0; ultima = Some(f0) }
                        let g = self.pasa(g);
                        self.apunta(f, *w, Extra::Valor(g));
                        c.1 += 1;
                        continue;
                    }
                    (None, None) => {
                        let mut ig = |a: &[u32], z: &[u32]| { if a.len() != z.len() { return false } for (a, z) in a.iter().zip(z) { pend.push(((*a, 0), (*z, 0))) } true };
                        let (mut l, mut m) = (vec![], vec![]);
                        x.fin.sig(&mut |t| l.push(t));
                        y.fin.sig(&mut |t| m.push(t));
                        let fin = match (&x.fin, &y.fin) {
                            (Fin::Si(e, ..), Fin::Si(g, ..)) | (Fin::Ret(e), Fin::Ret(g)) | (Fin::Lanza(e), Fin::Lanza(g)) => *e == self.pasa(g),
                            (Fin::Elige(e, v, _), Fin::Elige(g, w, _)) => *e == self.pasa(g) && v.len() == w.len() && v.iter().zip(w).all(|(a, z)| a.0 == z.0),
                            (Fin::Nada, Fin::Nada) | (Fin::Cede(..), Fin::Cede(..)) => true,
                            (Fin::Sale(h, _), Fin::Sale(k, _)) | (Fin::FinFinal(h), Fin::FinFinal(k)) => h == k || self.man.get(k) == Some(h),
                            _ => false,
                        };
                        if !fin || !ig(&l, &m) { return false }
                        break;
                    }
                    _ => return false,
                }
                f.1 += 1;
                c.1 += 1;
                if self.vistos.len() > 4000 { return false }
            }
        }
        true
    }
}

fn no_lanza(b: &Bloque) -> bool {
    b.ops.iter().all(|o| match o { Op::Pon(_, e) => puro(e) && !matches!(e, Ex::Capturada), Op::Haz(Ex::Asigna(a, e)) => matches!(**a, Ex::Casilla(..)) && puro(e), Op::Haz(_) => false, _ => true })
        && !matches!(b.fin, Fin::Lanza(_) | Fin::Cede(..) | Fin::Ret(_)) && b.fin.ex().is_none_or(puro)
}

/// Junta las copias de cada `finally`. Devuelve si cambió algo.
pub fn finales(c: &mut Cuerpo) -> bool {
    let mut hs: Vec<(usize, u32)> = vec![];
    let mut cub: FxHashMap<u32, usize> = FxHashMap::default();
    for x in &c.bloques { for h in &x.man { *cub.entry(*h).or_default() += 1 } }
    hs.extend(cub.into_iter().map(|(h, n)| (n, h)));
    // Primero los interiores: su zona es menor.
    hs.sort_unstable();
    if hs.len().saturating_mul(c.bloques.len()) > 4_000_000 { return false }
    let mut algo = false;
    for (_, h) in hs {
        algo |= uno(c, h);
        #[cfg(feature = "traza")]
        { eprintln!("#### tras {h}"); vuelca(&c.bloques); }
    }
    poda(&mut c.bloques);
    algo
}

fn uno(c: &mut Cuerpo, h: u32) -> bool {
    let b = &c.bloques;
    let exc = match b[h as usize].ops.first() { Some(Op::Pon(v, Ex::Capturada)) => *v, _ => return false };
    // El manejador ha de acabar relanzando lo que capturó, y no mirarlo para nada más.
    let mut zona: FxHashSet<u32> = (0..b.len() as u32).filter(|x| b[*x as usize].man.contains(&h)).collect();
    if zona.contains(&h) { return false }
    let mut cuerpo: FxHashSet<u32> = FxHashSet::default();
    let mut pila = vec![h];
    let mut relanza = false;
    while let Some(x) = pila.pop() {
        if !cuerpo.insert(x) { continue }
        if zona.contains(&x) || cuerpo.len() > 300 { return false }
        let q = &b[x as usize];
        let mut usa = 0;
        for o in &q.ops { if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o && e.usa(exc) { usa += 1 } }
        match &q.fin { Fin::Lanza(Ex::Var(v)) if *v == exc => relanza = true, f => if f.ex().is_some_and(|e| e.usa(exc)) { usa += 1 } }
        if usa > 0 { return false }
        q.fin.sig(&mut |t| pila.push(t));
        if let Some(m) = q.man.first() { pila.push(*m) }
    }
    if !relanza { return false }
    // Otros caminos no pueden entrar en el manejador.
    for (i, x) in b.iter().enumerate() { if !cuerpo.contains(&(i as u32)) { let mut m = false; x.fin.sig(&mut |t| m |= cuerpo.contains(&t)); if m { return false } } }
    if avanza(b, (h, 1)) != (h, 1) || b[h as usize].ops.len() > 1 || !matches!(&b[h as usize].fin, Fin::Lanza(_)) {} else {
        // `catch (e) { throw e }`: no hace nada.
        for x in &mut c.bloques { x.man.retain(|m| *m != h) }
        return true;
    }
    // Trozos sin protección, que no pueden fallar, entre medias de la zona.
    let pr = preds(b);
    let mut ext: FxHashSet<u32> = (0..b.len() as u32).filter(|x| !zona.contains(x) && !cuerpo.contains(x) && *x != 0 && no_lanza(&b[*x as usize])).collect();
    loop {
        let n = ext.len();
        let q: Vec<u32> = ext.iter().copied().filter(|&x| {
            let mut sig = true;
            b[x as usize].fin.sig(&mut |t| sig &= zona.contains(&t) || ext.contains(&t));
            !sig || pr[x as usize].is_empty() || !pr[x as usize].iter().all(|p| zona.contains(p) || ext.contains(p))
        }).collect();
        for x in q { ext.remove(&x); }
        if ext.len() == n { break }
    }
    zona.extend(&ext);
    let mut lista: Vec<u32> = zona.iter().copied().collect();
    lista.sort_unstable();
    let fuera: Vec<u32> = lista.iter().find(|x| !ext.contains(x)).map(|x| { let m = &b[*x as usize].man; m[m.iter().position(|k| *k == h).unwrap_or(0) + 1..].to_vec() }).unwrap_or_default();
    let mut sal: Vec<u32> = vec![];
    for &x in &lista {
        if matches!(b[x as usize].fin, Fin::Ret(_)) { return false }
        b[x as usize].fin.sig(&mut |t| if !zona.contains(&t) && !sal.contains(&t) { sal.push(t) });
    }
    if sal.is_empty() { return false }
    let tras = tras_final(b);
    let viva = vivas(b, &tras);
    let mut cont: Vec<(u32, Pos)> = vec![];
    let mut extras: FxHashMap<(Pos, Var), (usize, Extra)> = FxHashMap::default();
    // Lo que el manejador escribe para sí. Si hace falta después de la copia, esta no lo tocaba: necesita otro nombre.
    let propias: FxHashSet<Var> = cuerpo.iter().flat_map(|x| &b[*x as usize].ops).filter_map(|o| match o { Op::Pon(v, _) if *v != exc => Some(*v), _ => None }).collect();
    let mut choca: Vec<Var> = vec![];
    let mut comunes: FxHashSet<Var> = FxHashSet::default();
    let mut por_salida: Vec<(Vec<(Pos, Var, Extra)>, Pos)> = vec![];
    for &y in &sal {
        let mut p = Par { b, exc, var: FxHashMap::default(), amb: FxHashMap::default(), man: FxHashMap::default(), extra: vec![], copia: FxHashSet::default(), fin: None, vistos: FxHashSet::default(), mismas: FxHashSet::default(), llegadas: FxHashMap::default(), hechas: FxHashSet::default() };
        if !p.casa((h, 1), (y, 0)) { return false }
        let Some(k) = p.fin else { return false };
        // Solo importan las asignaciones que se leen después de la copia.
        let kb = &b[k.0 as usize];
        let mut v: FxHashSet<Var> = FxHashSet::default();
        {
            let lee = |e: &Ex, s: &mut FxHashSet<Var>| e.cada(&mut |e| if let Ex::Var(v) = e { s.insert(*v); });
            siguen(kb, &tras, &mut |t| v.extend(viva[t as usize].iter().copied()));
            if let Some(e) = kb.fin.ex() { lee(e, &mut v) }
            for o in kb.ops[k.1..].iter().rev() { match o { Op::Pon(w, e) => { v.remove(w); lee(e, &mut v) } Op::Haz(e) | Op::Ambito(_, e) => lee(e, &mut v), Op::Depura => {} } }
            if let Some(&m) = kb.man.first() { v.extend(viva[m as usize].iter().copied()) }
        }
        for w in &propias { if v.contains(w) { if p.mismas.contains(w) { comunes.insert(*w); } else if !choca.contains(w) { choca.push(*w) } } }
        // Y las que estas necesitan: `t = ++x; y = t` guarda en `t` algo que después nadie más lee.
        let mut hace_falta = v.clone();
        loop {
            let n = hace_falta.len();
            for (_, w, e) in &p.extra { if let Extra::Valor(e) = e && hace_falta.contains(w) { e.cada(&mut |e| if let Ex::Var(x) = e { hace_falta.insert(*x); }) } }
            if hace_falta.len() == n { break }
        }
        if p.extra.iter().any(|e| hace_falta.contains(&e.1) && !p.siempre(e.0, e.1)) { return false }
        let ex: Vec<_> = p.extra.into_iter().filter(|e| hace_falta.contains(&e.1)).collect();
        por_salida.push((ex.clone(), k));
        for (q, w, e) in ex { let n = extras.len(); if extras.entry((q, w)).or_insert_with(|| (n, e.clone())).1 != e { return false } }
        // Y ninguna otra salida puede perder un valor que conservaba.
        cont.push((y, k));
        if por_salida.len() > 1 || !extras.is_empty() {
            for ((_, w), _) in extras.iter() { if v.contains(w) && !por_salida.last().is_some_and(|l| l.0.iter().any(|x| x.1 == *w)) { return false } }
        }
        for m in &fuera { if extras.keys().any(|(_, w)| viva[*m as usize].contains(w)) { return false } }
    }
    for (ex, k) in &por_salida { // segunda vuelta: las primeras salidas frente a las asignaciones de las últimas
        let kb = &b[k.0 as usize];
        for (_, w) in extras.keys() {
            if ex.iter().any(|x| x.1 == *w) { continue }
            let mut lee = false;
            let mut tapa = false;
            for o in &kb.ops[k.1..] { if let Op::Pon(_, e) | Op::Haz(e) | Op::Ambito(_, e) = o { lee |= !tapa && e.usa(*w) } if let Op::Pon(v, _) = o { tapa |= v == w } }
            if !tapa { lee |= kb.fin.ex().is_some_and(|e| e.usa(*w)); siguen(kb, &tras, &mut |t| lee |= viva[t as usize].contains(w)) }
            if lee { return false }
        }
    }
    let def: FxHashSet<Var> = cuerpo.iter().flat_map(|x| &b[*x as usize].ops).filter_map(|o| match o { Op::Pon(v, _) => Some(*v), _ => None }).chain(extras.keys().map(|k| k.1)).collect();
    choca.sort_unstable();
    for v in &choca { if comunes.contains(v) || extras.keys().any(|k| k.1 == *v) || fuera.iter().any(|m| viva[*m as usize].contains(v)) { return false } }
    // Todo casa: se escribe.
    let b = &mut c.bloques;
    let mut ins: Vec<((Pos, Var), (usize, Extra))> = extras.into_iter().collect();
    // Desde el final para no mover las posiciones. En el mismo sitio, primero lo que va tras la operación, y los
    // valores sueltos del último al primero, para que queden en su orden.
    ins.sort_by_key(|((p, _), (n, e))| (std::cmp::Reverse(*p), matches!(e, Extra::Valor(_)), std::cmp::Reverse(*n)));
    for ((p, w), (_, e)) in ins {
        let q = &mut b[p.0 as usize];
        match e {
            Extra::Destino | Extra::Resultado => match q.ops.get_mut(p.1) {
                Some(Op::Pon(v, _)) => { let v = *v; q.ops.insert(p.1 + 1, Op::Pon(w, Ex::Var(v))) }
                Some(o) => if let Op::Haz(e) = o { *o = Op::Pon(w, e.toma()) },
                None => {}
            },
            Extra::Valor(e) => q.ops.insert(p.1.min(q.ops.len()), Op::Pon(w, e)),
        }
    }
    for &x in &cuerpo { if matches!(&b[x as usize].fin, Fin::Lanza(Ex::Var(v)) if *v == exc) { b[x as usize].fin = Fin::FinFinal(h) } }
    b[h as usize].ops.remove(0);
    for v in choca {
        let t = c.nvars;
        c.nvars += 1;
        for &x in &cuerpo {
            let q = &mut b[x as usize];
            q.cambia(&mut |e| if *e == Ex::Var(v) { *e = Ex::Var(t) });
            for o in &mut q.ops { if let Op::Pon(w, _) = o && *w == v { *w = t } }
        }
        b[h as usize].ops.insert(0, Op::Pon(t, Ex::Var(v)));
    }
    for &x in &ext { let mut m = vec![h]; m.extend(&fuera); b[x as usize].man = m }
    let mut nuevo: FxHashMap<u32, u32> = FxHashMap::default();
    for (y, k) in cont {
        let n = b.len() as u32;
        let q = &b[k.0 as usize];
        let resto = Bloque { ops: q.ops[k.1..].to_vec(), fin: q.fin.clone(), man: q.man.clone(), pos: q.pos };
        let simple = resto.ops.is_empty() && match &resto.fin { Fin::Ret(Ex::Var(v)) => !def.contains(v), Fin::Ret(e) => e.constante(), _ => false };
        if simple {
            let mut m = vec![h];
            m.extend(&fuera);
            b.push(Bloque { man: m, ..resto });
        } else {
            let destino = if k.1 == 0 { k.0 } else { b.push(resto); n };
            b.push(Bloque { ops: vec![], fin: Fin::Sale(h, destino), man: fuera.clone(), pos: 0 });
        }
        nuevo.insert(y, b.len() as u32 - 1);
    }
    for x in lista { b[x as usize].fin.sig_mut(&mut |t| if let Some(n) = nuevo.get(t) { *t = *n }); }
    true
}

/// Quita el camino que sigue `return()` en cada `yield`. Devuelve si alguno hacía algo que se pierde.
pub fn abandonos(c: &mut Cuerpo) -> (bool, bool) {
    let (mut pierde, mut cierra) = (false, false);
    for i in 0..c.bloques.len() {
        let Fin::Cede(s, r) = c.bloques[i].fin else { continue };
        let mut p = r;
        for _ in 0..64 {
            let q = &c.bloques[p as usize];
            if q.ops.iter().any(|o| matches!(o, Op::Haz(Ex::Ayuda(Ay::Cierra, _)))) { cierra = true }
            let malo = q.ops.iter().any(|o| !matches!(o, Op::Pon(_, e) if puro(e)) && !matches!(o, Op::Haz(Ex::Ayuda(Ay::Cierra, _))));
            match q.fin { Fin::Salta(t) | Fin::Sale(_, t) if !malo => { p = t; continue } Fin::Ret(_) if !malo => {} _ => pierde = true }
            break;
        }
        c.bloques[i].fin = Fin::Salta(s);
    }
    (pierde, cierra)
}

