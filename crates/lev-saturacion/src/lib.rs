//! Reescritura de expresiones por saturación de igualdades: del `Grafo` y unas raíces a otras equivalentes
//! y más fáciles de leer.
//!
//! Garantías: toda regla fija está demostrada por `lev-logica` para cada ancho y cualquier valor de sus
//! variables (`tests/reglas.rs`); las que dependen de constantes concretas se demuestran al usarlas; y, con
//! `Opciones::comprobar`, cada resultado se vuelve a demostrar entero y, si no se consigue, se conserva la
//! expresión de partida. Los límites son de iteraciones, nodos y conflictos, nunca de reloj.
#![forbid(unsafe_code)]
pub mod coste;
pub mod escribir;
pub mod funcion;
pub mod lengua;
pub mod magia;
pub mod mba;
pub mod reglas;

use crate::coste::Pesos;
use crate::lengua::*;
use egg::{BackoffScheduler, CostFunction, Extractor, Language, RecExpr, Runner};
use lev_logica::Veredicto;
use lev_nucleo::ir::{Efecto, Grafo, Id, Nodo};
use rustc_hash::{FxHashMap, FxHashSet};
use std::time::Duration;

#[derive(Clone, Copy, Debug)]
pub struct Opciones {
    pub pesos: Pesos,
    pub iteraciones: usize,
    pub nodos: usize,
    /// Tamaño máximo de cada trozo; lo que quede más hondo se trata aparte y aquí es una incógnita.
    pub trozo: usize,
    /// Volver a demostrar cada resultado entero.
    pub comprobar: bool,
    /// Conflictos del SAT por comprobación.
    pub conflictos: u64,
    /// Los del primer intento cuando queda el recurso de separar los cocientes.
    pub tanteo: u64,
    /// Tope de trabajo de cada llamada a `saturar`, en unidades de un microsegundo aproximado (`Trabajo`). Al
    /// agotarse, lo que falta se queda como estaba. No depende del reloj: el resultado es siempre el mismo.
    pub trabajo: u64,
    pub mba: bool,
    pub magia: bool,
    /// Dejar como están los trozos sin ningún modismo (`funcion::modismo`).
    pub solo_modismos: bool,
}
impl Default for Opciones {
    fn default() -> Self {
        Self { pesos: Pesos::default(), iteraciones: 8, nodos: 4_000, trozo: 80, comprobar: true, conflictos: 20_000, tanteo: 20_000, trabajo: u64::MAX, mba: true, magia: true, solo_modismos: false }
    }
}
/// Coste de cada nodo del e-grafo, en unidades de `Opciones::trabajo`.
const NODO: u64 = 4;
#[derive(Clone, Debug, Default)]
pub struct Informe {
    pub trozos: usize,
    pub mejorados: usize,
    /// Mejoras descartadas porque la comprobación final no pudo demostrarlas.
    pub sin_demostrar: usize,
    /// Descartadas por un error: comprobación con contraejemplo, contradicción en el e-grafo o fallo interno.
    pub errores: Vec<String>,
    /// Trozos en los que se alcanzó el límite de nodos o de iteraciones.
    pub cortados: usize,
}
pub struct Resultado {
    /// Las nuevas raíces, en el mismo orden, dentro del mismo grafo.
    pub raices: Vec<Id>,
    /// Definen los temporales de cociente y resto que aparecen. Su divisor es una constante distinta de 0 y de
    /// -1, así que nunca fallan y pueden ejecutarse antes de usar cada raíz.
    pub divisiones: Vec<Efecto>,
    pub informe: Informe,
}

/// Simplifica cada raíz. El grafo solo crece: los nodos que tenía no cambian.
pub fn saturar(g: &mut Grafo, raices: &[Id], op: &Opciones) -> Resultado {
    let usos = usos(g, raices);
    let mut o = Obrador { g, op, usos, hechos: FxHashMap::default(), cortes: FxHashMap::default(), queda: op.trabajo, cobradas: FxHashSet::default(), divisiones: vec![], informe: Informe::default() };
    for r in raices {
        o.resolver(*r);
    }
    Resultado { raices: raices.iter().map(|r| o.hechos[r]).collect(), divisiones: o.divisiones, informe: o.informe }
}

/// Cuántas veces se usa cada nodo desde las raíces.
fn usos(g: &Grafo, raices: &[Id]) -> FxHashMap<Id, u32> {
    let mut n: FxHashMap<Id, u32> = FxHashMap::default();
    let mut pila = raices.to_vec();
    while let Some(i) = pila.pop() {
        let c = n.entry(i).or_insert(0);
        *c += 1;
        if *c == 1 {
            pila.extend(descomponer(g, i).into_iter().flat_map(|d| d.1));
        }
    }
    n
}
struct Obrador<'a> {
    g: &'a mut Grafo,
    op: &'a Opciones,
    usos: FxHashMap<Id, u32>,
    hechos: FxHashMap<Id, Id>,
    /// Nodos que deben quedar como hojas al tratar una raíz cuyo resultado entero no se pudo demostrar.
    cortes: FxHashMap<Id, FxHashSet<Id>>,
    queda: u64,
    cobradas: FxHashSet<ClaveMagica>,
    divisiones: Vec<Efecto>,
    informe: Informe,
}
/// Operación y operandos de un nodo; `None` si se trata como un valor opaco.
fn descomponer(g: &Grafo, i: Id) -> Option<(Op, Vec<Id>)> {
    match g.n(i) {
        Nodo::Const(k) => Some((Op::K(k), vec![])),
        Nodo::Un(op, a) => Some((Op::Un(op), vec![a])),
        Nodo::Bin(op, a, b) => Some((Op::Bin(op), vec![a, b])),
        Nodo::Si(c, a, b) => Some((Op::Si, vec![c, a, b])),
        // Hojas, y cualquier nodo que no se conozca: se conserva tal cual.
        _ => None,
    }
}
impl Obrador<'_> {
    fn resolver(&mut self, raiz: Id) {
        // Pila explícita: primero los trozos de los que depende cada uno.
        let mut pila = vec![raiz];
        while let Some(&r) = pila.last() {
            if self.hechos.contains_key(&r) {
                pila.pop();
                continue;
            }
            if descomponer(self.g, r).is_none_or(|x| x.1.is_empty()) {
                self.hechos.insert(r, r);
                continue;
            }
            let (x, ids) = self.trozo(r);
            let faltan: Vec<Id> = x.as_ref().iter().zip(&ids).filter(|(e, i)| matches!(e.op, Op::Hoja(_)) && !self.hechos.contains_key(i)).map(|x| *x.1).collect();
            if !faltan.is_empty() {
                pila.extend(faltan);
            } else if let Some(n) = self.mejorar(r, x, &ids) {
                self.hechos.insert(r, n);
            }
        }
    }
    /// Expresión de `r` por anchura hasta el tamaño máximo, y el nodo del grafo de cada parte; lo demás
    /// queda como hojas.
    fn trozo(&self, r: Id) -> (RecExpr<E>, Vec<Id>) {
        let fijos = self.cortes.get(&r);
        let max = self.op.trozo.max(1);
        let mut dentro: FxHashMap<Id, (Op, Vec<Id>)> = FxHashMap::default();
        let mut cola = std::collections::VecDeque::from([r]);
        while let Some(i) = cola.pop_front() {
            if dentro.contains_key(&i) || dentro.len() >= max || fijos.is_some_and(|f| f.contains(&i)) {
                continue;
            }
            if let Some(d) = descomponer(self.g, i) {
                cola.extend(&d.1);
                dentro.insert(i, d);
            }
        }
        if dentro.len() >= max {
            // No cabe. Si los trozos se solaparan, cada uno reescribiría a su modo lo que comparten y el
            // grafo crecería; así que solo entra lo que nadie más usa. Un nodo es siempre posterior a sus
            // operandos, luego por orden descendente ya se han visto todos sus usos.
            dentro.clear();
            let mut vistos: FxHashMap<Id, u32> = FxHashMap::default();
            let mut cola = std::collections::BinaryHeap::from([r]);
            while let Some(i) = cola.pop() {
                let suyo = i == r || vistos[&i] == self.usos.get(&i).copied().unwrap_or(0);
                if !suyo || dentro.len() >= max || fijos.is_some_and(|f| f.contains(&i)) {
                    continue;
                }
                if let Some(d) = descomponer(self.g, i) {
                    for h in &d.1 {
                        let v = vistos.entry(*h).or_insert(0);
                        *v += 1;
                        if *v == 1 {
                            cola.push(*h);
                        }
                    }
                    dentro.insert(i, d);
                }
            }
        }
        let mut x = RecExpr::default();
        let mut hecho: FxHashMap<Id, egg::Id> = FxHashMap::default();
        let mut ids = vec![];
        let mut pila = vec![r];
        while let Some(&i) = pila.last() {
            if hecho.contains_key(&i) {
                pila.pop();
                continue;
            }
            let w = self.g.w(i);
            let e = match dentro.get(&i) {
                None => E::hoja(i.0, w),
                Some((op, h)) => {
                    let n = pila.len();
                    pila.extend(h.iter().copied().filter(|x| !hecho.contains_key(x)));
                    if pila.len() > n {
                        continue;
                    }
                    let v: Vec<egg::Id> = h.iter().map(|x| hecho[x]).collect();
                    E::nuevo(*op, w, h.first().map_or(0, |a| self.g.w(*a)), &v)
                }
            };
            // Dos nodos distintos nunca dan la misma parte, así que los índices van a la par.
            let n = x.add(e);
            ids.resize(usize::from(n) + 1, i);
            hecho.insert(i, n);
            pila.pop();
        }
        (x, ids)
    }
    /// `None` si hay que volver a intentarlo con más cortes.
    fn mejorar(&mut self, r: Id, x: RecExpr<E>, ids: &[Id]) -> Option<Id> {
        self.informe.trozos += 1;
        let hojas: FxHashMap<u32, Id> = x.as_ref().iter().filter_map(|e| if let Op::Hoja(i) = e.op { Some((i, self.hechos[&Id(i)])) } else { None }).collect();
        let mut pesos = self.op.pesos;
        let antes = pesos.cost_rec(&x);
        let interesa = self.queda > 0 && (!self.op.solo_modismos || x.as_ref().iter().zip(ids).any(|(e, i)| !matches!(e.op, Op::Hoja(_)) && funcion::modismo(self.g, *i)));
        let (mejor, cocientes) = if interesa { self.buscar(&x) } else { (None, vec![]) };
        // Si hay cocientes que tratar por separado, el primer intento es solo un tanteo.
        let conflictos = if self.cortes.contains_key(&r) || cocientes.iter().all(|k| ids[*k] == r) { self.op.conflictos } else { self.op.conflictos.min(self.op.tanteo) };
        if let Some(y) = mejor.filter(|y| pesos.cost_rec(y) < antes) {
            let vale = divisiones_seguras(&y) && (!self.op.comprobar || match comprobar_con(&x, &y, conflictos, &mut self.queda) {
                Ok(Veredicto::Demostrado) => true,
                Ok(Veredicto::SinDecidir(_)) => {
                    // Lo que suele atascar la demostración son divisiones unas dentro de otras: se hace cada
                    // cociente por separado y se deja como incógnita para lo que lo usa.
                    let c: FxHashSet<Id> = cocientes.iter().map(|k| ids[*k]).filter(|i| *i != r).collect();
                    if !c.is_empty() && !self.cortes.contains_key(&r) {
                        self.cortes.insert(r, c);
                        return None;
                    }
                    self.informe.sin_demostrar += 1;
                    false
                }
                e => {
                    self.informe.errores.push(format!("{e:?} al pasar de {x:?} a {y:?}"));
                    false
                }
            });
            if vale {
                self.informe.mejorados += 1;
                return Some(Salida { g: self.g, ef: &mut self.divisiones }.expresion(&y, &hojas));
            }
        }
        if hojas.iter().all(|(a, b)| Id(*a) == *b) {
            return Some(r);
        }
        Some(Salida { g: self.g, ef: &mut self.divisiones }.expresion(&x, &hojas))
    }
    /// La mejor forma encontrada y las partes de `x` que resultan ser un cociente o un resto.
    fn buscar(&mut self, x: &RecExpr<E>) -> (Option<RecExpr<E>>, Vec<usize>) {
        let mut g = GrafoE::new(Constantes { cobradas: std::mem::take(&mut self.cobradas), ..Default::default() });
        let mut ids: Vec<egg::Id> = vec![];
        for e in x.as_ref() {
            let e = (*e).map_children(|h| ids[usize::from(h)]);
            ids.push(g.add(e));
        }
        let Some(&raiz) = ids.last() else { return (None, vec![]) };
        if self.op.mba {
            let mut pesos = self.op.pesos;
            for m in mba::candidatas(x.as_ref()) {
                let coste = pesos.cost_rec(&m.original);
                for c in &m.formas {
                    // Se demuestra para cualquier valor de los átomos, sin mirar qué son.
                    if pesos.cost_rec(c) >= coste || comprobar_con(&m.original, c, self.op.conflictos.min(2_000), &mut self.queda) != Ok(Veredicto::Demostrado) {
                        continue;
                    }
                    let mut nuevos: Vec<egg::Id> = vec![];
                    for e in c.as_ref() {
                        let n = match e.op {
                            Op::Hoja(i) => ids[i as usize],
                            _ => g.add((*e).map_children(|h| nuevos[usize::from(h)])),
                        };
                        nuevos.push(n);
                    }
                    if let Some(n) = nuevos.last() {
                        g.union(ids[m.nodo], *n);
                    }
                }
            }
        }
        g.analysis.queda = self.queda;
        g.rebuild();
        let fijas = reglas::compiladas();
        let magia: &[_] = if self.op.magia { magia::compiladas() } else { &[] };
        let mut runner = Runner::<E, Constantes>::new(Constantes::default())
            .with_egraph(g)
            .with_iter_limit(self.op.iteraciones)
            .with_node_limit(self.op.nodos)
            // El reloj no debe influir en el resultado.
            .with_time_limit(Duration::from_secs(1 << 30))
            .with_scheduler(BackoffScheduler::default().with_initial_match_limit(400).with_ban_length(2))
            .run(fijas.iter().chain(magia));
        self.cobradas = std::mem::take(&mut runner.egraph.analysis.cobradas);
        if self.queda != u64::MAX {
            self.queda = runner.egraph.analysis.queda.saturating_sub(NODO * runner.egraph.total_size() as u64);
        }
        self.informe.cortados += !matches!(runner.stop_reason, Some(egg::StopReason::Saturated)) as usize;
        if runner.egraph.analysis.contradiccion {
            self.informe.errores.push(format!("constantes contradictorias en {x:?}"));
            return (None, vec![]);
        }
        let g = &runner.egraph;
        let cocientes = (0..ids.len()).filter(|k| g[ids[*k]].iter().any(|e| matches!(e.op, Op::Div { .. } | Op::Resto { .. }))).collect();
        (Some(Extractor::new(g, self.op.pesos).find_best(raiz).1), cocientes)
    }
}
/// El divisor es siempre una constante distinta de 0 y de -1: la división no puede fallar.
fn divisiones_seguras(x: &RecExpr<E>) -> bool {
    x.as_ref().iter().all(|e| match (e.op, e.children()) {
        (Op::Div { .. } | Op::Resto { .. }, [_, d]) => matches!(x[*d].op, Op::K(k) if k != 0 && k != lev_nucleo::ir::masc(e.w)),
        _ => true,
    })
}
/// ¿Son iguales dos expresiones para cualquier valor de sus hojas?
pub fn comprobar(a: &RecExpr<E>, b: &RecExpr<E>, conflictos: u64) -> Result<Veredicto, String> {
    comprobar_con(a, b, conflictos, &mut { u64::MAX })
}
fn comprobar_con(a: &RecExpr<E>, b: &RecExpr<E>, conflictos: u64, queda: &mut u64) -> Result<Veredicto, String> {
    let mut g = Grafo::default();
    let mut hojas = FxHashMap::default();
    for e in a.as_ref().iter().chain(b.as_ref()) {
        if let Op::Hoja(i) = e.op {
            hojas.entry(i).or_insert_with(|| g.tmp(e.w).1);
        }
    }
    let mut ef = vec![];
    let mut s = Salida { g: &mut g, ef: &mut ef };
    let (x, y) = (s.expresion(a, &hojas), s.expresion(b, &hojas));
    if x == y {
        return Ok(Veredicto::Demostrado);
    }
    // Las divisiones se suponen completadas: solo es lícito si no pueden fallar.
    if !divisiones_seguras(a) || !divisiones_seguras(b) {
        return Err("división por un valor no comprobado".into());
    }
    lev_logica::demostrar_hasta(&g, x, y, &[], &ef, conflictos, queda).map_err(|e| e.0)
}
