//! Dónde se declara cada variable y cada casilla de cierre.
use super::ast::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Casillas de fuera que usa una función o las que contiene: (nivel, casilla) → ¿la escribe?
pub type Fuera = FxHashMap<(u32, u32), bool>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Cosa { Var(Var), Casilla(u32, u32) }

#[derive(Default, Debug)]
pub struct Declarado {
    /// Declaradas en la cabecera de un `for`.
    pub cabecera: FxHashSet<Var>,
    pub constantes: FxHashSet<Cosa>,
    /// `let` y `const` cuya zona muerta es la del propio JavaScript.
    pub nativas: FxHashSet<Cosa>,
}

struct D<'a> {
    fuera: &'a dyn Fn(u32) -> Option<&'a Fuera>,
    /// Padre de cada ámbito local, para resolver lo que usan las funciones interiores.
    ambitos: &'a [Ex],
    total: FxHashMap<Cosa, u32>,
    escribe: FxHashMap<Cosa, u32>,
    capturada: FxHashSet<Cosa>,
    puesto: FxHashSet<Cosa>,
    /// Bucle en que nace cada ámbito (número de orden del bucle; 0 fuera de todos).
    nace: FxHashMap<u32, u32>,
    bucles: u32,
    sal: Declarado,
    error: Option<String>,
}

type Usos = FxHashMap<Cosa, u32>;

impl D<'_> {
    fn ex(&mut self, e: &Ex, u: &mut Usos, cuenta: bool) {
        let mut usa = |d: &mut Self, c: Cosa, esc: bool| {
            *u.entry(c).or_default() += 1;
            if cuenta { *d.total.entry(c).or_default() += 1; if esc { *d.escribe.entry(c).or_default() += 1 } }
        };
        match e {
            Ex::Var(v) => usa(self, Cosa::Var(*v), false),
            Ex::Casilla(Ambito::Local(a), s) => usa(self, Cosa::Casilla(*a, *s), false),
            Ex::Asigna(a, _) | Ex::AsignaOp(_, a, _) | Ex::Paso(_, _, a) => {
                match **a { Ex::Var(v) => usa(self, Cosa::Var(v), true), Ex::Casilla(Ambito::Local(a), s) => usa(self, Cosa::Casilla(a, s), true), _ => {} }
                if matches!(e, Ex::AsignaOp(..) | Ex::Paso(..)) && let (Ex::Var(_) | Ex::Casilla(..), true) = (&**a, cuenta) {
                    // Leer y escribir a la vez: no puede ser constante.
                    let c = match **a { Ex::Var(v) => Cosa::Var(v), Ex::Casilla(Ambito::Local(a), s) => Cosa::Casilla(a, s), _ => Cosa::Var(u32::MAX) };
                    *self.escribe.entry(c).or_default() += 1;
                }
            }
            Ex::Func(f, en) => {
                if let Ex::Entorno(a) = **en && let Some(fu) = (self.fuera)(*f) {
                    for (&(n, s), &esc) in fu {
                        if let Some(Ambito::Local(a)) = super::ir::subir(self.ambitos, a, n) {
                            let c = Cosa::Casilla(a, s);
                            usa(self, c, esc);
                            if cuenta { self.capturada.insert(c); if esc { *self.escribe.entry(c).or_default() += 1 } }
                        }
                    }
                }
            }
            _ => {}
        }
        e.hijos(&mut |h| self.ex(h, u, cuenta));
    }

    fn sentencia(&mut self, s: &mut St, u: &mut Usos, bucle: u32) {
        s.exprs(&mut |e| self.ex(e, u, false));
        if let St::Intenta(_, Some((Some(p), _)), _) = s { *u.entry(Cosa::Var(*p)).or_default() += 1 }
        let es_bucle = matches!(s, St::Bucle(..) | St::Cada(..));
        let b = if es_bucle { self.bucles += 1; self.bucles } else { bucle };
        s.listas_mut(&mut |l| for (c, n) in self.lista(l, b) { *u.entry(c).or_default() += n });
        // Variables que solo viven en la cabecera y el cuerpo del `for`.
        let todo = |d: &Self, v: Var, u: &Usos| u.get(&Cosa::Var(v)) == d.total.get(&Cosa::Var(v)) && !d.puesto.contains(&Cosa::Var(v));
        let v = match s {
            St::Cada(_, _, Ex::Var(v), ..) => *v,
            St::Bucle(_, Clase_::Para(Some(i), ..), _) => match &**i { St::Ex(Ex::Asigna(a, e)) if matches!(**a, Ex::Var(v) if !e.usa(v)) => match **a { Ex::Var(v) => v, _ => return }, _ => return },
            _ => return,
        };
        if todo(self, v, u) {
            self.puesto.insert(Cosa::Var(v));
            self.sal.cabecera.insert(v);
            if matches!(s, St::Cada(..)) && !self.escribe.contains_key(&Cosa::Var(v)) { self.sal.constantes.insert(Cosa::Var(v)); }
        }
    }

    fn lista(&mut self, l: &mut Vec<St>, bucle: u32) -> Usos {
        let mut tot: Usos = FxHashMap::default();
        let mut primero: FxHashMap<Cosa, usize> = FxHashMap::default();
        for (i, s) in l.iter_mut().enumerate() {
            let mut u = FxHashMap::default();
            self.sentencia(s, &mut u, bucle);
            for (c, n) in u { *tot.entry(c).or_default() += n; primero.entry(c).or_insert(i); }
        }
        let mut aqui: Vec<(usize, Cosa)> = primero.iter().filter(|(c, _)| tot[c] == self.total.get(c).copied().unwrap_or(0) && !self.puesto.contains(c)).map(|(c, i)| (*i, *c)).collect();
        aqui.sort_unstable();
        let mut antes: Vec<(usize, St)> = vec![];
        for (i, c) in aqui {
            let e = match c { Cosa::Var(v) => Ex::Var(v), Cosa::Casilla(a, s) => Ex::Casilla(Ambito::Local(a), s) };
            if let Cosa::Casilla(a, _) = c {
                let n = self.nace.get(&a).copied().unwrap_or(0);
                if n != bucle {
                    // Todavía dentro de un bucle interior al nacimiento: se sube.
                    if n < bucle { continue }
                    if self.capturada.contains(&c) { self.error = Some("ámbito de cierres creado en un bucle y usado fuera de él".into()) }
                }
            }
            let unica = self.escribe.get(&c).copied().unwrap_or(0) == 1;
            let inicia = match &l[i] {
                St::Ex(Ex::Asigna(a, x)) if **a == e => {
                    let mut u = FxHashMap::default();
                    self.ex(x, &mut u, false);
                    !u.contains_key(&c) || matches!(**x, Ex::Func(..)) && unica
                }
                _ => false,
            };
            if inicia {
                let St::Ex(Ex::Asigna(a, x)) = std::mem::replace(&mut l[i], St::Depura) else { continue };
                l[i] = St::Decl(unica, *a, Some(*x));
                if unica { self.sal.constantes.insert(c); }
            } else {
                if matches!(c, Cosa::Var(_)) && bucle != 0 && !asigna_siempre(&l[i], &e) { continue }
                antes.push((i, St::Decl(false, e, None)));
            }
            self.puesto.insert(c);
        }
        // Las casillas nacen después del punto en que se crea su ámbito; las variables, justo antes de usarse.
        for (i, d) in antes.into_iter().rev() { l.insert(i, d) }
        tot
    }
}

fn cosa(e: &Ex) -> Option<Cosa> { match e { Ex::Var(v) => Some(Cosa::Var(*v)), Ex::Casilla(Ambito::Local(a), s) => Some(Cosa::Casilla(*a, *s)), _ => None } }

/// `x = $vacio; …; x = valor` en la misma lista es `let x = valor`: lo que la lea antes falla igual que en el original.
fn lexicas(d: &mut D, l: &mut Vec<St>) -> Usos {
    let mut por: Vec<Usos> = Vec::with_capacity(l.len());
    for s in l.iter_mut() {
        let mut u: Usos = FxHashMap::default();
        s.exprs(&mut |e| d.ex(e, &mut u, false));
        if let St::Intenta(_, Some((Some(p), _)), _) = s { *u.entry(Cosa::Var(*p)).or_default() += 1 }
        s.listas_mut(&mut |l| for (c, n) in lexicas(d, l) { *u.entry(c).or_default() += n });
        por.push(u);
    }
    let da = |s: &St| match s { St::Ex(Ex::Asigna(a, b)) => cosa(a).map(|k| (k, **b == Ex::Vacio)), _ => None };
    let mut quita = vec![];
    // Primera asignación de cada cosa después de cada punto.
    let vacias: Vec<(usize, Cosa)> = l.iter().enumerate().filter_map(|(i, s)| da(s).filter(|x| x.1).map(|x| (i, x.0))).collect();
    if vacias.len().saturating_mul(l.len()) > 50_000_000 { return junta(por) }
    for (i, k) in vacias {
        if d.puesto.contains(&k) || por[i..].iter().filter_map(|u| u.get(&k)).sum::<u32>() != d.total.get(&k).copied().unwrap_or(0) { continue }
        let Some(j) = (i + 1..l.len()).find(|j| da(&l[*j]).is_some_and(|x| x.0 == k)) else { continue };
        if da(&l[j]) == Some((k, true)) { continue }
        // Ninguna otra escritura directa entre medias, ni otro nacimiento.
        let mut mal = false;
        let mut n = 0;
        for (m, s) in l.iter().enumerate().skip(i) {
            if !por[m].contains_key(&k) { continue }
            s.todas(&mut |e| if let Ex::Asigna(a, b) = e && cosa(a) == Some(k) { n += 1; mal |= m < j && m > i || **b == Ex::Vacio && m > i } else if let Ex::AsignaOp(_, a, _) | Ex::Paso(_, _, a) = e && cosa(a) == Some(k) { n += 1; mal |= m < j });
            if let St::Cada(_, _, a, ..) = s && cosa(a) == Some(k) { mal = true }
        }
        if mal { continue }
        let St::Ex(Ex::Asigna(a, x)) = std::mem::replace(&mut l[j], St::Depura) else { continue };
        let unica = n == 2 && d.escribe.get(&k).copied().unwrap_or(0) == 2;
        l[j] = St::Decl(unica, *a, Some(*x));
        if unica { d.sal.constantes.insert(k); }
        d.puesto.insert(k);
        d.sal.nativas.insert(k);
        quita.push(i);
    }
    for i in quita.into_iter().rev() { l.remove(i); }
    junta(por)
}
fn junta(v: Vec<Usos>) -> Usos { let mut r: Usos = FxHashMap::default(); for u in v { for (c, n) in u { *r.entry(c).or_default() += n } } r }

/// ¿La sentencia da valor a `x` en cualquier camino antes de leerla?
fn asigna_siempre(s: &St, x: &Ex) -> bool {
    let lista = |l: &[St]| {
        for s in l {
            if asigna_siempre(s, x) { return true }
            let mut u = false;
            s.todas(&mut |e| u |= e == x);
            if u { return false }
            if matches!(s, St::Ret(_) | St::Lanza(_) | St::Rompe(_) | St::Sigue(_)) { return true }
        }
        false
    };
    let usa = |e: &Ex| { let mut u = false; e.cada(&mut |e| u |= e == x); u };
    match s {
        St::Ex(Ex::Asigna(a, b)) => **a == *x && !usa(b),
        St::Si(c, a, b) => !usa(c) && lista(a) && lista(b),
        _ => false,
    }
}

pub fn declarar<'a>(l: &mut Vec<St>, ya: &FxHashSet<(u32, u32)>, ambitos: &'a [Ex], fuera: &'a dyn Fn(u32) -> Option<&'a Fuera>) -> Result<Declarado, String> {
    let mut d = D { fuera, ambitos, total: FxHashMap::default(), escribe: FxHashMap::default(), capturada: FxHashSet::default(), puesto: FxHashSet::default(), nace: FxHashMap::default(), bucles: 0, sal: Declarado::default(), error: None };
    fn cuenta(d: &mut D, l: &[St], bucle: u32, n: &mut u32) {
        for s in l {
            if let St::Ambito(a) = s { d.nace.insert(*a, bucle); }
            let mut u = FxHashMap::default();
            s.exprs(&mut |e| d.ex(e, &mut u, true));
            // El parámetro de `catch` lo declara la propia cláusula.
            if let St::Intenta(_, Some((Some(p), _)), _) = s { d.puesto.insert(Cosa::Var(*p)); *d.total.entry(Cosa::Var(*p)).or_default() += 1 }
            // Misma numeración que en `sentencia`.
            let b = if matches!(s, St::Bucle(..) | St::Cada(..)) { *n += 1; *n } else { bucle };
            s.listas(&mut |l| cuenta(d, l, b, n));
        }
    }
    // Las que son un parámetro ya están declaradas.
    d.puesto.extend(ya.iter().map(|(a, s)| Cosa::Casilla(*a, *s)));
    let mut n = 0;
    cuenta(&mut d, l, 0, &mut n);
    lexicas(&mut d, l);
    d.lista(l, 0);
    if let Some(e) = d.error { return Err(e) }
    Ok(d.sal)
}
