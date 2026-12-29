//! Saturación de una función ya recuperada, solo donde hay modismos del compilador o MBA.
//!
//! En código corriente la mejora no paga el coste ni el riesgo de perder compartición, así que un filtro
//! lineal marca antes los nodos que delatan un modismo. Un cambio se queda si la expresión tiene menos
//! símbolos y la función entera no pasa a tener más nodos distintos.
use crate::coste::rara;
use crate::escribir::{Medida, Texto};
use crate::{Opciones, saturar};
use lev_nucleo::func::{Ef, FinB, Func, Objetivo, hijos};
use lev_nucleo::ir::{B, Efecto, Grafo, Id, Nodo, U};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Cambio {
    /// Expresiones con algún modismo, y las que se han cambiado.
    pub miradas: usize,
    pub cambiadas: usize,
    /// Medida de las cambiadas.
    pub antes: Medida,
    pub despues: Medida,
}

/// ¿Es este nodo, por sí solo, señal de un modismo? Mira como mucho sus nietos.
pub fn modismo(g: &Grafo, i: Id) -> bool {
    let w = g.w(i);
    let k = |x: Id| g.constante(x);
    let op = |x: Id| if let Nodo::Bin(o, a, b) = g.n(x) { Some((o, a, b)) } else { None };
    // Operación de bits entre dos valores: con una máscara constante es código corriente.
    let bits = |x: Id| matches!(op(x), Some((B::And | B::Or | B::Xor, _, b)) if k(b).is_none());
    let escalada = |x: Id| match g.n(x) {
        Nodo::Bin(B::Mul | B::Shl, a, b) if k(b).is_some() => bits(a),
        Nodo::Un(U::Neg | U::Not, a) => bits(a),
        _ => bits(x),
    };
    let magico = |x: Id| matches!(op(x), Some((B::Mul, _, b)) if g.w(x) >= 16 && k(b).is_some_and(|c| c & 1 == 1 && rara(c, g.w(x))));
    // Signo repetido por todo el ancho.
    let signo = |x: Id| matches!(op(x), Some((B::Sar, _, b)) if k(b) == Some(g.w(x) as u64 - 1));
    match g.n(i) {
        Nodo::Bin(B::MulHU | B::MulHS, _, b) => k(b).is_some(),
        Nodo::Bin(B::Shr | B::Sar, a, b) if k(b).is_some() => {
            // Producto por una constante mágica, o división con signo por una potencia de dos.
            matches!(op(a), Some((B::Mul, _, m)) if k(b) >= Some(w as u64 / 2) && k(m).is_some_and(|m| m.count_ones() > 2))
                || matches!((g.n(i), g.n(a)), (Nodo::Bin(B::Sar, ..), Nodo::Si(..)))
                || matches!((g.n(i), op(a)), (Nodo::Bin(B::Sar, ..), Some((B::Add, x, y))) if [x, y].iter().any(|x| signo(*x) || matches!(op(*x), Some((B::Shr, _, _)))))
        }
        // Prueba de divisibilidad.
        Nodo::Bin(B::Ult, a, b) => [(a, b), (b, a)].iter().any(|(p, c)| {
            k(*c).is_some() && (magico(*p) || matches!(op(*p), Some((B::Add | B::Or, x, y)) if [x, y].iter().any(|x| magico(*x) || matches!(op(*x), Some((B::Shr | B::Shl, z, _)) if magico(z) || matches!(op(z), Some((B::Add, z, _)) if magico(z))))))
        }),
        Nodo::Bin(B::Add | B::Sub, a, b) if w >= 8 => escalada(a) || escalada(b) || matches!((op(a), signo(b)), (Some((B::Xor, ..)), true)),
        // Selección hecha con máscaras de signo.
        Nodo::Bin(B::And, a, b) if w >= 32 => [a, b].iter().any(|x| matches!(g.n(*x), Nodo::Un(U::Neg, c) if matches!(g.n(c), Nodo::Un(U::Zext, d) if g.w(d) == 1)) || matches!(g.n(*x), Nodo::Un(U::Sext, d) if g.w(d) == 1)),
        _ => false,
    }
}

/// Dónde se usa cada expresión: bloque y efecto delante del que ya debe estar calculada.
fn sitios(f: &mut Func) -> Vec<(usize, usize, &mut Id)> {
    let mut v = vec![];
    let largo: Vec<usize> = f.b.iter().map(|b| b.ef.len()).collect();
    let pred: Vec<Vec<usize>> = f.b.iter().map(|b| b.pred.clone()).collect();
    for (n, b) in f.b.iter_mut().enumerate() {
        for (k, (_, e)) in b.ef.iter_mut().enumerate() {
            let ids: Vec<&mut Id> = match e {
                Ef::Leer { dir, .. } => vec![dir],
                Ef::Escribir { dir, val, .. } => vec![dir, val],
                Ef::Dividir { hi, lo, d, .. } => vec![hi, lo, d],
                Ef::Llamar { a, args, .. } => {
                    let mut v: Vec<&mut Id> = args.iter_mut().collect();
                    if let Objetivo::Indirecto(x) = a {
                        v.push(x);
                    }
                    v
                }
            };
            v.extend(ids.into_iter().map(|i| (n, k, i)));
        }
        let ids: Vec<&mut Id> = match &mut b.fin {
            FinB::Rama { c, .. } => vec![c],
            FinB::Salto { v, .. } => vec![v],
            FinB::Retorna { ent, flot, seg, a, st: [x, y, z], mas } => [ent, flot, seg, a, x, y, z].into_iter().chain(mas).collect(),
            _ => vec![],
        };
        v.extend(ids.into_iter().map(|i| (n, largo[n], i)));
    }
    let mut ph: Vec<_> = f.phis.iter_mut().collect();
    ph.sort_unstable_by_key(|p| *p.0);
    for (_, p) in ph {
        for (i, b) in p.args.iter_mut().zip(&pred[p.b]) {
            v.push((*b, largo[*b], i));
        }
    }
    v
}

/// Nodos vivos de la función, por cuentas de referencias; los cocientes cuentan como un nodo más.
struct Vivos<'a> {
    g: &'a Grafo,
    div: &'a FxHashMap<u32, Efecto>,
    n: FxHashMap<Id, u32>,
}
impl Vivos<'_> {
    fn hijos(&self, i: Id) -> Vec<Id> {
        match self.g.n(i) {
            Nodo::Tmp(t) => match self.div.get(&t) {
                Some(Efecto::Dividir { lo, d, .. }) => vec![*lo, *d],
                _ => vec![],
            },
            n => hijos(n),
        }
    }
    /// Añade o quita un uso; devuelve cuántos nodos nacen o mueren.
    fn uso(&mut self, r: Id, mas: bool) -> i64 {
        let (mut pila, mut total) = (vec![r], 0);
        while let Some(i) = pila.pop() {
            let c = self.n.entry(i).or_insert(0);
            let cambia = if mas { *c == 0 } else { *c == 1 };
            *c = if mas { *c + 1 } else { c.saturating_sub(1) };
            if cambia {
                total += 1;
                pila.extend(self.hijos(i));
            }
        }
        total
    }
    fn cambia(&mut self, de: Id, a: Id) -> i64 {
        self.uso(a, true) - self.uso(de, false)
    }
}

/// Opciones para usarla dentro del decompilador: unos 300 ms por función en el peor caso.
pub fn opciones() -> Opciones {
    Opciones { conflictos: 2_000, tanteo: 40, trabajo: 200_000, solo_modismos: true, ..Default::default() }
}

/// Compila las reglas, unos 200 ms que si no paga la primera función.
pub fn preparar() {
    crate::reglas::compiladas();
    crate::magia::compiladas();
}

pub fn simplificar(f: &mut Func, op: &Opciones) -> Cambio {
    let mut r = Cambio::default();
    // Los operandos de un nodo son siempre anteriores a él.
    let mut marca = vec![false; f.g.tam()];
    for i in 0..marca.len() {
        let id = Id(i as u32);
        marca[i] = modismo(&f.g, id) || hijos(f.g.n(id)).iter().any(|h| marca[h.0 as usize]);
    }
    let usadas: Vec<Id> = sitios(f).into_iter().map(|s| *s.2).collect();
    let mut raices: Vec<Id> = usadas.iter().copied().filter(|i| marca[i.0 as usize]).collect();
    raices.sort_unstable();
    raices.dedup();
    r.miradas = raices.len();
    if raices.is_empty() {
        return r;
    }
    // Se trabaja en una copia: lo que no se acepte no deja rastro en la función.
    let mut g = f.g.clone();
    let comunes = g.tam();
    let s = saturar(&mut g, &raices, &Opciones { solo_modismos: true, ..*op });
    let div: FxHashMap<u32, Efecto> = s.divisiones.iter().flat_map(|e| if let Efecto::Dividir { q, r, .. } = *e { vec![(q, *e), (r, *e)] } else { vec![] }).collect();
    let (ta, tb) = (Texto::nuevo(&g, &[]), Texto::nuevo(&g, &s.divisiones));
    let mut nueva: FxHashMap<Id, (Id, Medida, Medida)> = FxHashMap::default();
    for (a, b) in raices.iter().zip(&s.raices) {
        let (x, y) = (ta.medir(*a), tb.medir(*b));
        if a != b && y.simbolos < x.simbolos && y.opacos <= x.opacos {
            nueva.insert(*a, (*b, x, y));
        }
    }
    // Compartición: se parte de todo cambiado, porque varias expresiones pueden dejar de usar juntas lo mismo,
    // y se deshace cada cambio que añada nodos.
    let mut v = Vivos { g: &g, div: &div, n: FxHashMap::default() };
    let mut veces: FxHashMap<Id, u32> = FxHashMap::default();
    for i in &usadas {
        *veces.entry(*i).or_insert(0) += 1;
        v.uso(nueva.get(i).map_or(*i, |x| x.0), true);
    }
    loop {
        let antes = nueva.len();
        for a in &raices {
            let Some((b, ..)) = nueva.get(a).copied() else { continue };
            let deshacer = |v: &mut Vivos, x, y| (0..veces[a]).map(|_| v.cambia(x, y)).sum::<i64>();
            if deshacer(&mut v, b, *a) < 0 {
                nueva.remove(a);
            } else {
                deshacer(&mut v, *a, b);
            }
        }
        if nueva.len() == antes {
            break;
        }
    }
    if nueva.is_empty() {
        return r;
    }
    r.cambiadas = nueva.len();
    for (_, x, y) in nueva.values() {
        r.antes.simbolos += x.simbolos;
        r.antes.opacos += x.opacos;
        r.despues.simbolos += y.simbolos;
        r.despues.opacos += y.opacos;
    }
    // Se copian a la función. Cada bloque calcula sus cocientes delante del primer efecto que los usa: el
    // divisor es una constante segura y el dividendo ya lo necesitaba la expresión de partida.
    let mut destino = std::mem::take(&mut f.g);
    let mut poner: Vec<Vec<(usize, Ef)>> = vec![vec![]; f.b.len()];
    let mut por_bloque: FxHashMap<usize, Copias> = FxHashMap::default();
    let mut ss = sitios(f);
    ss.sort_by_key(|s| (s.0, s.1));
    for (b, k, i) in ss {
        if let Some((n, ..)) = nueva.get(i) {
            *i = copiar(&g, &mut destino, comunes, *n, &div, por_bloque.entry(b).or_default(), &mut |e| poner[b].push((k, e)));
        }
    }
    f.g = destino;
    for (b, v) in f.b.iter_mut().zip(poner) {
        for (k, e) in v.into_iter().rev() {
            let dir = b.ef.get(k).map_or(b.fin_dir, |e| e.0);
            b.ef.insert(k, (dir, e));
        }
    }
    r
}
/// Copias ya hechas en un bloque: nodos y mitades de divisiones.
#[derive(Default)]
struct Copias {
    nodos: FxHashMap<Id, Id>,
    mitades: FxHashMap<u32, Id>,
}
/// Pasa una expresión de `g` a `d`, que tiene ya sus primeros `comunes` nodos. Los temporales de división se
/// renuevan en cada bloque.
fn copiar(g: &Grafo, d: &mut Grafo, comunes: usize, raiz: Id, div: &FxHashMap<u32, Efecto>, c: &mut Copias, emitir: &mut dyn FnMut(Ef)) -> Id {
    let mut pila = vec![raiz];
    while let Some(&i) = pila.last() {
        if (i.0 as usize) < comunes {
            c.nodos.insert(i, i);
        }
        if c.nodos.contains_key(&i) {
            pila.pop();
            continue;
        }
        let n = g.n(i);
        let efecto = if let Nodo::Tmp(t) = n { div.get(&t).filter(|_| !c.mitades.contains_key(&t)).copied() } else { None };
        let deps = match efecto {
            Some(Efecto::Dividir { hi, lo, d, .. }) => vec![hi, lo, d],
            _ => hijos(n),
        };
        let antes = pila.len();
        pila.extend(deps.into_iter().filter(|h| !c.nodos.contains_key(h)));
        if pila.len() > antes {
            continue;
        }
        let w = g.w(i);
        if let Some(Efecto::Dividir { q, r, w, signo, hi, lo, d: dv }) = efecto {
            let ((nq, iq), (nr, ir)) = (d.tmp(w), d.tmp(w));
            emitir(Ef::Dividir { q: nq, r: nr, w, signo, hi: c.nodos[&hi], lo: c.nodos[&lo], d: c.nodos[&dv] });
            c.mitades.extend([(q, iq), (r, ir)]);
        }
        let e = |h: Id| c.nodos[&h];
        let nuevo = match n {
            Nodo::Un(o, a) => Nodo::Un(o, e(a)),
            Nodo::Bin(o, a, b) => Nodo::Bin(o, e(a), e(b)),
            Nodo::Si(x, a, b) => Nodo::Si(e(x), e(a), e(b)),
            // Los nodos que la saturación no conoce ya estaban; solo queda lo que ella crea.
            n => n,
        };
        let nuevo = match nuevo {
            Nodo::Tmp(t) if c.mitades.contains_key(&t) => c.mitades[&t],
            n => d.crudo(n, w),
        };
        c.nodos.insert(i, nuevo);
    }
    c.nodos[&raiz]
}
