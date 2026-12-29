//! Decide igualdades: simulación, estructura, SAT y barrido de equivalencias internas.
use crate::aig::{leer, Lit, F, V};
use crate::lrat;
use crate::sat::{Fallo, Res, Sat};
use crate::traducir::*;
use lev_nucleo::emular::{self, Evaluador};
use lev_nucleo::ir::*;
use rustc_hash::FxHashMap;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug)]
pub struct Limite {
    pub tiempo: Duration,
    /// Conflictos totales del SAT. Fijarlo, con tiempo de sobra, da resultados reproducibles.
    pub conflictos: u64,
}
impl Default for Limite {
    fn default() -> Self {
        Self { tiempo: Duration::from_secs(10), conflictos: u64::MAX }
    }
}

/// Valor de cada incógnita que interviene. Las que faltan no influyen (valen 0).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Asignacion(pub Vec<(Hoja, u64)>);

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Motivo {
    Limite,
    /// Solo difieren según lo que valgan operaciones de coma flotante, que no se interpretan.
    Flotante,
    /// Ninguna entrada cumple los supuestos: la igualdad sería cierta, pero vacía.
    SupuestosContradictorios,
    /// No difieren, pero no se pudo comprobar que los supuestos sean posibles.
    SupuestosSinComprobar,
    AnchosDistintos,
    Malformado(String),
}
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Veredicto {
    Demostrado,
    Contraejemplo(Asignacion),
    SinDecidir(Motivo),
}
/// Fallo de este crate: no dice nada sobre los valores comparados.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ErrorInterno(pub String);

#[derive(Clone, Debug, Default)]
pub struct Medidas {
    /// Etapa que decidió: simulación, estructura, álgebra, SAT o barrido.
    pub etapa: &'static str,
    pub puertas: usize,
    pub conflictos: u64,
    /// Pasos de la prueba comprobada; 0 si bastó la estructura.
    pub pasos: usize,
    pub tiempo: Duration,
}

/// Demuestra gastando como mucho `tope` conflictos y `*queda` unidades de trabajo. Un conflicto cuesta en
/// proporción a las puertas del circuito, que solo se conocen tras un primer intento corto. Una unidad es un
/// microsegundo aproximado; con `u64::MAX` no hay tope. No depende del reloj, así que es reproducible.
pub fn demostrar_hasta(g: &Grafo, a: Id, b: Id, cond: &[Id], ef: &[Efecto], tope: u64, queda: &mut u64) -> Result<Veredicto, ErrorInterno> {
    const PRIMERO: u64 = 40;
    let mut conflictos = tope.min(if *queda == u64::MAX { tope } else { PRIMERO });
    loop {
        let l = Limite { tiempo: Duration::from_secs(600), conflictos };
        let (v, m) = demostrar(g, a, b, cond, ef, l)?;
        if *queda == u64::MAX {
            return Ok(v);
        }
        let cada = 20 + m.puertas as u64 / 100;
        *queda = queda.saturating_sub(m.puertas as u64 / 7 + m.conflictos * cada);
        let otra = tope.min(*queda / cada);
        if !matches!(v, Veredicto::SinDecidir(_)) || conflictos > PRIMERO || otra <= PRIMERO {
            return Ok(v);
        }
        conflictos = otra;
    }
}
/// ¿Son iguales `a` y `b` en toda entrada en la que todos los `supuestos` son distintos de cero?
pub fn equivalentes(g: &Grafo, a: Id, b: Id, supuestos: &[Id], limite: Limite) -> Result<Veredicto, ErrorInterno> {
    demostrar(g, a, b, supuestos, &[], limite).map(|r| r.0)
}

/// Como `equivalentes`, pero define los temporales que producen los efectos `Dividir` de `efectos`
/// y supone que esas divisiones no fallan. Los demás efectos se ignoran: sus temporales son libres.
pub fn demostrar(g: &Grafo, a: Id, b: Id, supuestos: &[Id], efectos: &[Efecto], limite: Limite) -> Result<(Veredicto, Medidas), ErrorInterno> {
    let ini = Instant::now();
    let mut m = Medidas::default();
    let mut q = match Consulta::nueva(g, a, b, supuestos, efectos, ini + limite.tiempo, limite.conflictos) {
        Ok(q) => q,
        Err(e) => return Ok((Veredicto::SinDecidir(e), m)),
    };
    let r = q.decidir(&mut m);
    m.puertas = q.c.aig.tam();
    m.conflictos = q.sat.conflictos;
    let r = match r {
        Ok(v) => v,
        Err(Alto::Limite) => Veredicto::SinDecidir(Motivo::Limite),
        Err(Alto::Error(e)) => return Err(ErrorInterno(e)),
    };
    m.tiempo = ini.elapsed();
    Ok((r, m))
}

enum Alto {
    Limite,
    Error(String),
}
impl From<Fallo> for Alto {
    fn from(f: Fallo) -> Self {
        match f {
            Fallo::Limite => Alto::Limite,
            Fallo::Interno(e) => Alto::Error(format!("solucionador: {e}")),
        }
    }
}

struct Azar(u64);
impl Azar {
    fn sig(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Literales que resumen la pregunta en una de las traducciones.
#[derive(Clone, Copy)]
struct Meta {
    /// Hay diferencia y se cumplen los supuestos.
    difieren: Lit,
    /// Se cumplen los supuestos.
    posible: Lit,
    /// `difieren` más la congruencia de las operaciones de coma flotante: lo que se intenta refutar.
    objetivo: Lit,
}
type Palabra = [u64; 64];

struct Consulta<'g> {
    g: &'g Grafo,
    a: Id,
    b: Id,
    supuestos: Vec<Id>,
    orden: Vec<Id>,
    constantes: Vec<u64>,
    c: Comun,
    sat: Sat,
    plazo: Instant,
    conflictos: u64,
    azar: Azar,
    /// Simulaciones: valor de cada variable del circuito en 64 casos.
    casos: Vec<Vec<u64>>,
    posible_visto: bool,
}

const RONDAS: usize = 12;

impl<'g> Consulta<'g> {
    fn nueva(g: &'g Grafo, a: Id, b: Id, sup: &[Id], efectos: &[Efecto], plazo: Instant, conflictos: u64) -> Result<Self, Motivo> {
        let mut c = Comun::default();
        for e in efectos {
            if let Efecto::Dividir { q, r, w, signo, hi, lo, d } = *e {
                if [hi, lo, d].iter().any(|x| x.0 as usize >= g.tam() || g.w(*x) != w) {
                    return Err(Motivo::Malformado("operandos de una división".into()));
                }
                if q == r || c.divs.insert(q, (hi, lo, d, signo, false)).is_some() || c.divs.insert(r, (hi, lo, d, signo, true)).is_some() {
                    return Err(Motivo::Malformado("temporal definido dos veces".into()));
                }
            }
        }
        let raices = [&[a, b], sup].concat();
        let orden = alcance(g, &raices, &c.divs).map_err(Motivo::Malformado)?;
        if g.w(a) != g.w(b) {
            return Err(Motivo::AnchosDistintos);
        }
        let mut constantes: Vec<u64> = orden.iter().filter_map(|i| g.constante(*i)).flat_map(|k| [k, k.wrapping_add(1), k.wrapping_sub(1), k.wrapping_neg()]).collect();
        constantes.extend([0, 1, u64::MAX, 1 << 63, (1 << 63) - 1, 1 << 31, (1 << 31) - 1, 1 << 7, 127, 1 << 15, 0xffff_ffff]);
        constantes.sort_unstable();
        constantes.dedup();
        Ok(Self {
            g, a, b, supuestos: sup.to_vec(), orden, constantes, c, sat: Sat::default(), plazo, conflictos, azar: Azar(0x1e71a7a),
            casos: vec![], posible_visto: false,
        })
    }

    fn decidir(&mut self, m: &mut Medidas) -> Result<Veredicto, Alto> {
        m.etapa = "simulación";
        let g = self.g;
        let mut directa = Traductor::nuevo(g, false);
        if !directa.traducir(&mut self.c, &self.orden, Some(self.plazo)) {
            return Err(Alto::Limite);
        }
        let meta = self.meta(&mut directa);
        if let Some(v) = self.simular(&directa, meta)? {
            return Ok(v);
        }
        m.etapa = "estructura";
        if meta.objetivo == F {
            return self.demostrado(meta);
        }
        m.etapa = "álgebra";
        let mut algebra = Traductor::nuevo(g, true);
        if !algebra.traducir(&mut self.c, &self.orden, Some(self.plazo)) {
            return Err(Alto::Limite);
        }
        let otra = self.meta(&mut algebra);
        if let Some(v) = self.simular(&algebra, otra)? {
            return Ok(v);
        }
        if otra.objetivo == F {
            return self.demostrado(otra);
        }
        // Primero, entradas estrechas: los contraejemplos suelen ser pequeños.
        m.etapa = "SAT";
        let (ta, tb) = (self.c.aig.cono(&[meta.objetivo]).len(), self.c.aig.cono(&[otra.objetivo]).len());
        let metas = if tb < ta { [otra, meta] } else { [meta, otra] };
        for ancho in [4, 8, 16] {
            let altos: Vec<Lit> = self.c.hojas.values().flat_map(|b| b[ancho..].iter().map(|l| !*l)).collect();
            if let Some(v) = self.sat(metas[0], &altos, 500, m)? {
                return Ok(v);
            }
        }
        for t in metas {
            if let Some(v) = self.sat(t, &[], 4000, m)? {
                return Ok(v);
            }
        }
        // Barrido: demostrar de abajo arriba las igualdades internas que sugiere la simulación.
        m.etapa = "barrido";
        let mut iguales = vec![false; self.c.aig.tam()];
        let mut tope = 60;
        loop {
            for t in metas {
                if let Some(v) = self.barrer(t, tope, &mut iguales)? {
                    return Ok(v);
                }
                if let Some(v) = self.sat(t, &[], tope * 100, m)? {
                    return Ok(v);
                }
            }
            tope *= 6;
        }
    }

    fn meta(&mut self, t: &mut Traductor) -> Meta {
        let (a, b) = (t.bits[&self.a].clone(), t.bits[&self.b].clone());
        let mut posible = V;
        for s in &self.supuestos {
            let s = self.c.aig.alguno(&t.bits[s]);
            posible = self.c.aig.y(posible, s);
        }
        let mut divs: Vec<u32> = self.orden.iter().filter_map(|i| if let Nodo::Tmp(t) = self.g.n(*i) { Some(t) } else { None }).collect();
        divs.dedup();
        for d in divs {
            if let Some((_, _, v)) = t.efecto_dividir(&mut self.c, d) {
                posible = self.c.aig.y(posible, v);
            }
        }
        let igual = if t.algebra { t.igualdad(&mut self.c, self.a, self.b) } else { None };
        let dist = igual.map_or_else(|| self.c.aig.distintos(&a, &b), |l| !l);
        let difieren = self.c.aig.y(dist, posible);
        // Congruencia: mismos argumentos, mismo resultado. Omitir pares solo hace más difícil demostrar.
        let apps = std::mem::take(&mut self.c.apps);
        let mut objetivo = difieren;
        let mut pares = 0;
        for (i, x) in apps.iter().enumerate() {
            for y in &apps[..i] {
                if pares < 2000 && x.congruente(y) {
                    pares += 1;
                    let ds: Vec<Lit> = x.args.iter().zip(&y.args).map(|(p, q)| self.c.aig.distintos(p, q)).collect();
                    let args = self.c.aig.alguno(&ds);
                    let sal = self.c.aig.distintos(&x.sal, &y.sal);
                    let vale = self.c.aig.o(args, !sal);
                    objetivo = self.c.aig.y(objetivo, vale);
                }
            }
        }
        self.c.apps = apps;
        Meta { difieren, posible, objetivo }
    }

    // ----- Simulación -----

    fn valores(&mut self, ronda: usize) -> FxHashMap<Hoja, Palabra> {
        let mut r: FxHashMap<Hoja, Palabra> = FxHashMap::default();
        let hojas: Vec<Hoja> = self.c.hojas.keys().copied().collect();
        let mut previa: Option<Palabra> = None;
        for h in hojas {
            let mut p = [0; 64];
            for (j, v) in p.iter_mut().enumerate() {
                let x = self.azar.sig();
                let k = self.constantes[(self.azar.sig() % self.constantes.len() as u64) as usize];
                *v = match (x >> 32) % 8 {
                    _ if ronda == 0 && j < 2 => [0, u64::MAX][j],
                    0 | 1 => k,
                    2 => x & 0xff,
                    3 => (x & 0xff).wrapping_neg(),
                    4 => self.azar.sig() >> (x % 64),
                    5 => previa.map_or(k, |p| p[j]),
                    6 => k ^ 1 << (x % 64),
                    _ => self.azar.sig(),
                };
            }
            previa = Some(p);
            r.insert(h, p);
        }
        r
    }

    /// Ejecuta ambos lados con `emular` y con el circuito. Si no coinciden, la traducción está mal.
    fn simular(&mut self, t: &Traductor, meta: Meta) -> Result<Option<Veredicto>, Alto> {
        self.casos.clear();
        for ronda in 0..RONDAS {
            if ronda > 0 && Instant::now() >= self.plazo {
                break;
            }
            let hojas = self.valores(ronda);
            let (vals, validos) = self.ejecutar(&hojas);
            let mut w = vec![0u64; self.c.aig.tam()];
            for (h, lits) in &self.c.hojas {
                poner(&mut w, lits, &hojas[h]);
            }
            for app in &self.c.apps {
                poner(&mut w, &app.sal, &vals[&app.id]);
            }
            self.c.aig.simular(&mut w, 1);
            for i in &self.orden {
                let (v, bits) = (&vals[i], &t.bits[i]);
                for (k, l) in bits.iter().enumerate() {
                    let esperado = (0..64).fold(0, |s, j| s | (v[j] >> k & 1) << j);
                    if (esperado ^ leer(&w, *l)) & validos != 0 {
                        return Err(Alto::Error(format!("el circuito de {i:?} {:?} no coincide con emular en el bit {k}", self.g.n(*i))));
                    }
                }
            }
            self.posible_visto |= leer(&w, meta.posible) & validos != 0;
            let d = leer(&w, meta.difieren) & validos;
            if d != 0 {
                return self.contraejemplo(&w, d.trailing_zeros(), meta).map(Some);
            }
            self.casos.push(w);
        }
        Ok(None)
    }
    fn ejecutar(&self, hojas: &FxHashMap<Hoja, Palabra>) -> (FxHashMap<Id, Palabra>, u64) {
        let mut vals: FxHashMap<Id, Palabra> = FxHashMap::default();
        let mut validos = u64::MAX;
        for &i in &self.orden {
            let (n, w) = (self.g.n(i), self.g.w(i));
            let leer = |h: Hoja| hojas.get(&h).map_or([0; 64], |p| p.map(|v| v & masc(w)));
            let p = match n {
                Nodo::Const(c) => [c; 64],
                Nodo::Reg(r) => leer(Hoja::Reg(r)),
                Nodo::Phi(p) => leer(Hoja::Phi(p)),
                Nodo::Indef(p) => leer(Hoja::Indef(p)),
                Nodo::Tmp(t) => match self.c.divs.get(&t) {
                    None => leer(Hoja::Tmp(t)),
                    Some((hi, lo, d, signo, resto)) => std::array::from_fn(|j| {
                        let r = emular::dividir(vals[hi][j], vals[lo][j], vals[d][j], self.g.w(*d), *signo);
                        if r.is_none() {
                            validos &= !(1 << j);
                        }
                        let (q, r) = r.unwrap_or_default();
                        (if *resto { r } else { q }) & masc(w)
                    }),
                },
                Nodo::Un(op, a) => vals[&a].map(|x| emular::un(op, x, self.g.w(a), w)),
                Nodo::Bin(op, a, b) => std::array::from_fn(|j| emular::bin(op, vals[&a][j], vals[&b][j], self.g.w(a))),
                #[cfg(feature = "ampliado")]
                Nodo::Fma(a, b, c) => std::array::from_fn(|j| emular::fma(vals[&a][j], vals[&b][j], vals[&c][j], w)),
                #[cfg(feature = "ampliado")]
                Nodo::Real80(op, p, v) => std::array::from_fn(|j| lev_nucleo::f80::opera(op, p, v.map(|x| vals[&x][j]), w)),
                Nodo::Si(c, a, b) => std::array::from_fn(|j| vals[if vals[&c][j] != 0 { &a } else { &b }][j]),
            };
            vals.insert(i, p);
        }
        (vals, validos)
    }

    // ----- Resultados -----

    /// Convierte el caso `j` de `w`, que cumple `difieren`, en un contraejemplo comprobado.
    fn contraejemplo(&self, w: &[u64], j: u32, meta: Meta) -> Result<Veredicto, Alto> {
        if !self.c.apps.is_empty() && !self.sin_flotantes(w, j, meta.difieren) {
            return Ok(Veredicto::SinDecidir(Motivo::Flotante));
        }
        let ancho = |h: &Hoja| self.orden.iter().filter(|i| hoja_de(self.g.n(**i)) == Some(*h)).map(|i| self.g.w(*i)).max().unwrap_or(1);
        let valor = |b: &[Lit]| b.iter().enumerate().fold(0, |s, (k, l)| s | (leer(w, *l) >> j & 1) << k);
        let a = Asignacion(self.c.hojas.iter().map(|(h, b)| (*h, valor(b) & masc(ancho(h)))).collect());
        if self.confirmar(&a) { Ok(Veredicto::Contraejemplo(a)) } else { Err(Alto::Error(format!("contraejemplo sin confirmar: {a:?}"))) }
    }
    /// ¿Hay diferencia valgan lo que valgan las operaciones de coma flotante? Simulación con incógnitas.
    fn sin_flotantes(&self, w: &[u64], j: u32, meta: Lit) -> bool {
        let g = &self.c.aig;
        let mut v: Vec<Option<bool>> = (0..g.tam()).map(|i| (g.puerta(i).is_none()).then(|| w[i] >> j & 1 == 1)).collect();
        for l in self.c.apps.iter().flat_map(|a| a.sal.iter()) {
            v[l.var()] = None;
        }
        let lee = |v: &[Option<bool>], l: Lit| v[l.var()].map(|x| x ^ l.neg());
        for i in 1..g.tam() {
            if let Some((a, b)) = g.puerta(i) {
                v[i] = match (lee(&v, a), lee(&v, b)) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                };
            }
        }
        lee(&v, meta) == Some(true)
    }
    /// Ejecuta ambos valores con el evaluador de lev-nucleo.
    fn confirmar(&self, a: &Asignacion) -> bool {
        // El evaluador da un único valor a todo lo indefinido: aquí cada incógnita pasa a ser un temporal.
        let mut g = Grafo::default();
        let mut ids: FxHashMap<Id, Id> = FxHashMap::default();
        let mut regs = [0; Reg::TOTAL];
        let base = 1 + self.orden.iter().map(|i| if let Nodo::Tmp(t) = self.g.n(*i) { t } else { 0 }).max().unwrap_or(0);
        let mut nuevos = vec![];
        for i in &self.orden {
            let n = match self.g.n(*i) {
                Nodo::Un(op, a) => Nodo::Un(op, ids[&a]),
                Nodo::Bin(op, a, b) => Nodo::Bin(op, ids[&a], ids[&b]),
                Nodo::Si(c, a, b) => Nodo::Si(ids[&c], ids[&a], ids[&b]),
                h @ (Nodo::Phi(_) | Nodo::Indef(_)) => {
                    let h = hoja_de(h).unwrap();
                    let k = nuevos.iter().position(|x| *x == h).unwrap_or_else(|| {
                        nuevos.push(h);
                        nuevos.len() - 1
                    });
                    Nodo::Tmp(base + k as u32)
                }
                #[cfg(feature = "ampliado")]
                Nodo::Fma(a, b, c) => Nodo::Fma(ids[&a], ids[&b], ids[&c]),
                #[cfg(feature = "ampliado")]
                Nodo::Real80(op, p, v) => Nodo::Real80(op, p, v.map(|x| ids[&x])),
                n @ (Nodo::Const(_) | Nodo::Reg(_) | Nodo::Tmp(_)) => n,
            };
            ids.insert(*i, g.crudo(n, self.g.w(*i)));
        }
        let valor = |h: Hoja| a.0.iter().find(|x| x.0 == h).map_or(0, |x| x.1);
        for (h, v) in &a.0 {
            if let Hoja::Reg(r) = h {
                regs[r.0 as usize] = *v;
            }
        }
        let mut e = Evaluador::nuevo(&g, &regs);
        for (k, h) in nuevos.iter().enumerate() {
            e.tmps.insert(base + k as u32, valor(*h));
        }
        for i in &self.orden {
            let Nodo::Tmp(t) = self.g.n(*i) else { continue };
            let v = match self.c.divs.get(&t) {
                None => valor(Hoja::Tmp(t)),
                Some((hi, lo, d, signo, resto)) => {
                    let (x, y, z) = (e.valor(ids[hi]), e.valor(ids[lo]), e.valor(ids[d]));
                    match emular::dividir(x, y, z, self.g.w(*d), *signo) {
                        None => return false,
                        Some((q, r)) => if *resto { r } else { q },
                    }
                }
            };
            e.tmps.insert(t, v);
        }
        self.supuestos.iter().all(|s| e.valor(ids[s]) != 0) && e.valor(ids[&self.a]) != e.valor(ids[&self.b])
    }

    /// Cierra una demostración: los supuestos deben ser posibles.
    fn demostrado(&mut self, meta: Meta) -> Result<Veredicto, Alto> {
        if self.posible_visto || meta.posible == V {
            return Ok(Veredicto::Demostrado);
        }
        if meta.posible == F {
            return Ok(Veredicto::SinDecidir(Motivo::SupuestosContradictorios));
        }
        self.sat.cargar(&self.c.aig, &[meta.posible])?;
        let plazo = self.plazo.max(Instant::now() + Duration::from_secs(1));
        Ok(match self.sat.resolver(&[meta.posible], 20_000, plazo) {
            Ok(Res::Sat) => Veredicto::Demostrado,
            Ok(Res::Insat(_)) => Veredicto::SinDecidir(Motivo::SupuestosContradictorios),
            Err(Fallo::Limite) => Veredicto::SinDecidir(Motivo::SupuestosSinComprobar),
            Err(e) => return Err(e.into()),
        })
    }

    // ----- SAT -----

    fn cupo(&self, max: u64) -> Result<u64, Alto> {
        let queda = self.conflictos.saturating_sub(self.sat.conflictos);
        if queda == 0 || Instant::now() >= self.plazo { Err(Alto::Limite) } else { Ok(max.min(queda)) }
    }
    /// Busca una diferencia. `None` si no se decide con ese cupo (o si solo se refutó bajo `extra`).
    fn sat(&mut self, meta: Meta, extra: &[Lit], max: u64, m: &mut Medidas) -> Result<Option<Veredicto>, Alto> {
        let max = self.cupo(max)?;
        if meta.objetivo == V {
            return self.contraejemplo(&self.casos[0], 0, meta).map(Some);
        }
        self.sat.cargar(&self.c.aig, &[meta.objetivo])?;
        let sup: Vec<Lit> = extra.iter().copied().filter(|l| self.sat.conoce(*l)).chain([meta.objetivo]).collect();
        match self.sat.resolver(&sup, max, self.plazo) {
            Err(Fallo::Limite) => Ok(None),
            Err(e) => Err(e.into()),
            Ok(Res::Sat) => {
                let mut w: Vec<u64> = (0..self.c.aig.tam()).map(|v| self.sat.modelo(v) as u64).collect();
                self.c.aig.simular(&mut w, 1);
                if leer(&w, meta.difieren) & 1 == 0 {
                    return Err(Alto::Error("la solución del SAT no cumple el circuito".into()));
                }
                self.contraejemplo(&w, 0, meta).map(Some)
            }
            Ok(Res::Insat(c)) if c == [!meta.objetivo] => {
                lrat::comprobar(&self.c.aig, &self.sat.prueba, !meta.objetivo).map_err(|e| Alto::Error(format!("prueba rechazada: {e}")))?;
                m.pasos = self.sat.prueba.pasos;
                self.demostrado(meta).map(Some)
            }
            Ok(Res::Insat(_)) => Ok(None),
        }
    }

    /// Demuestra, en orden, parejas de puertas que coinciden en todas las simulaciones.
    fn barrer(&mut self, meta: Meta, tope: u64, iguales: &mut Vec<bool>) -> Result<Option<Veredicto>, Alto> {
        iguales.resize(self.c.aig.tam(), false);
        let cono = self.c.aig.cono(&[meta.objetivo]);
        let mut firmas: Vec<u64> = vec![0; self.c.aig.tam()];
        for w in &self.casos {
            mezclar(&mut firmas, &self.casos[0], w);
        }
        let mut clases: FxHashMap<u64, usize> = FxHashMap::from_iter([(firmas[0], 0)]);
        let mut k = 0;
        while k < cono.len() {
            let v = cono[k];
            if iguales[v] {
                k += 1;
                continue;
            }
            let Some(&r) = clases.get(&firmas[v]) else {
                clases.insert(firmas[v], v);
                k += 1;
                continue;
            };
            if self.c.aig.puerta(v).is_none() {
                k += 1;
                continue;
            }
            let fase = |v: usize| self.casos[0][v] & 1 == 1;
            // x e y valen lo mismo en todos los casos vistos.
            let (x, y) = (Lit(2 * r as u32 + fase(r) as u32), Lit(2 * v as u32 + fase(v) as u32));
            let max = self.cupo(tope)?;
            self.sat.cargar(&self.c.aig, &[x, y])?;
            let mut caso = false;
            let mut probadas = 0;
            for (p, q) in [(x, !y), (!x, y)] {
                let sup: Vec<Lit> = [p, q].into_iter().filter(|l| *l != V).collect();
                if sup.contains(&F) {
                    probadas += 1;
                    continue;
                }
                match self.sat.resolver(&sup, max, self.plazo) {
                    Ok(Res::Insat(_)) => probadas += 1,
                    Ok(Res::Sat) => {
                        caso = true;
                        break;
                    }
                    Err(Fallo::Limite) => break,
                    Err(e) => return Err(e.into()),
                }
            }
            if !caso {
                iguales[v] = probadas == 2;
                k += 1;
                continue;
            }
            // Un caso nuevo separa la pareja; se añade con variaciones al azar y se rehacen las clases.
            let mut w = vec![0; self.c.aig.tam()];
            for (i, p) in w.iter_mut().enumerate() {
                if i > 0 && self.c.aig.puerta(i).is_none() {
                    let ruido = self.azar.sig() & self.azar.sig() & self.azar.sig() & !1;
                    *p = ruido ^ if self.sat.modelo(i) { u64::MAX } else { 0 };
                }
            }
            self.c.aig.simular(&mut w, 1);
            let d = leer(&w, meta.objetivo);
            if d != 0 {
                return self.contraejemplo(&w, d.trailing_zeros(), meta).map(Some);
            }
            mezclar(&mut firmas, &self.casos[0], &w);
            self.casos.push(w);
            clases.clear();
            clases.insert(firmas[0], 0);
            for &u in &cono[..k] {
                if !iguales[u] {
                    clases.entry(firmas[u]).or_insert(u);
                }
            }
            // Si ni así se separan, la pareja no se reintenta en esta pasada.
            if clases.get(&firmas[v]) == Some(&r) {
                k += 1;
            }
        }
        Ok(None)
    }
}

fn hoja_de(n: Nodo) -> Option<Hoja> {
    Some(match n {
        Nodo::Reg(r) => Hoja::Reg(r),
        Nodo::Tmp(t) => Hoja::Tmp(t),
        Nodo::Phi(p) => Hoja::Phi(p),
        Nodo::Indef(p) => Hoja::Indef(p),
        _ => return None,
    })
}
/// Reparte 64 valores entre las variables de sus bits.
fn poner(w: &mut [u64], bits: &[Lit], v: &Palabra) {
    for (k, l) in bits.iter().enumerate() {
        w[l.var()] = (0..64).fold(0, |s, j| s | (v[j] >> k & 1) << j);
    }
}
/// Acumula un caso en las firmas. `fases` (el primer caso) decide qué variables se comparan negadas.
fn mezclar(firmas: &mut [u64], fases: &[u64], w: &[u64]) {
    for ((f, x), z) in firmas.iter_mut().zip(w).zip(fases) {
        *f = Azar(*f ^ x ^ (z & 1).wrapping_neg()).sig();
    }
}
