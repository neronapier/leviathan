//! Etapa 4 (tipos): estructuras, clases y enumeraciones a partir de los accesos a memoria.
//!
//! Cada puntero tiene un nodo que representa el objeto apuntado. Los nodos se funden cuando un valor pasa
//! de una función a otra o se guarda en un campo (análisis de Steensgaard, casi lineal). Dos nodos cuyos
//! accesos se contradicen no se funden, y un parámetro que su función nunca mira no une a quienes la llaman:
//! así `void *` no mezcla tipos ajenos.
use crate::ancla::{Ancla, CampoPropio, Propia, QueHay};
use crate::grafo::Indice;
use crate::material::*;
use crate::proyecto::*;
use crate::rutas::Unicos;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};

/// Reservas de memoria: posición del tamaño entre los argumentos.
fn reserva(n: &str, a: &[Valor]) -> Option<u64> {
    let num = |k: usize| match a.get(k) { Some(Valor::Numero(x)) if (1..1 << 24).contains(x) => Some(*x), _ => None };
    match n {
        "malloc" | "_Znwm" | "_Znwj" | "??2@YAPEAX_K@Z" | "g_malloc" | "g_malloc0" => num(0),
        "calloc" => num(0)?.checked_mul(num(1)?),
        "aligned_alloc" | "memalign" => num(1),
        "HeapAlloc" => num(2),
        _ => None,
    }
}

#[derive(Default)]
struct Nodo {
    /// Desplazamiento -> anchos vistos (un bit por cada potencia de 2).
    campos: BTreeMap<i64, u8>,
    /// Objeto al que apunta el puntero guardado en ese campo.
    apunta: BTreeMap<i64, u32>,
    /// Objeto que empieza en ese desplazamiento del propio.
    dentro: BTreeMap<i64, u32>,
    /// La estructura del usuario que es.
    propia: Option<u32>,
}
struct Union {
    padre: Vec<u32>,
    n: Vec<Nodo>,
}
impl Union {
    fn nuevo(&mut self) -> u32 {
        self.padre.push(self.padre.len() as u32);
        self.n.push(Nodo::default());
        self.padre.len() as u32 - 1
    }
    fn raiz(&mut self, mut a: u32) -> u32 {
        while self.padre[a as usize] != a {
            let p = self.padre[self.padre[a as usize] as usize];
            self.padre[a as usize] = p;
            a = p;
        }
        a
    }
    /// Los accesos de ambos no caben en un mismo objeto.
    fn choca(&self, a: u32, b: u32) -> bool {
        if self.distintas(a, b) { return true }
        let (a, b) = (&self.n[a as usize].campos, &self.n[b as usize].campos);
        let (a, b) = if a.len() <= b.len() { (a, b) } else { (b, a) };
        let mut mal = 0;
        for (d, m) in a {
            match b.get(d) {
                Some(x) if x & m != 0 => {}
                Some(_) => mal += 1,
                // Cae a mitad de un campo ancho del otro.
                None => if b.range(d.saturating_sub(7)..*d).any(|(e, x)| *e > d.saturating_sub(1i64 << (7 - x.leading_zeros()).min(3))) { mal += 1 },
            }
        }
        mal > 0
    }
    /// Dos estructuras que el usuario distingue no son la misma.
    fn distintas(&self, a: u32, b: u32) -> bool {
        matches!((self.n[a as usize].propia, self.n[b as usize].propia), (Some(a), Some(b)) if a != b)
    }
    fn funde(&mut self, a: u32, b: u32) {
        self.funde_con(a, b, false)
    }
    /// `manda`: lo dice el usuario de una estructura suya, y los accesos de `a` y `b` no cuentan.
    fn funde_con(&mut self, a: u32, b: u32, mut manda: bool) {
        let mut pila = vec![(a, b)];
        while let Some((a, b)) = pila.pop() {
            let (mut a, mut b) = (self.raiz(a), self.raiz(b));
            let manda = std::mem::take(&mut manda);
            if a == b || self.choca(a, b) && (!manda || self.distintas(a, b)) { continue }
            let tam = |n: &Nodo| n.campos.len() + n.apunta.len() + n.dentro.len();
            if (tam(&self.n[a as usize]), b) < (tam(&self.n[b as usize]), a) { std::mem::swap(&mut a, &mut b) }
            self.padre[b as usize] = a;
            let x = std::mem::take(&mut self.n[b as usize]);
            let y = &mut self.n[a as usize];
            y.propia = y.propia.or(x.propia);
            x.campos.into_iter().for_each(|(d, m)| *y.campos.entry(d).or_default() |= m);
            for (de, a) in [(x.apunta, &mut y.apunta), (x.dentro, &mut y.dentro)] {
                for (d, h) in de {
                    if let Some(o) = a.insert(d, h) { pila.push((o, h)) }
                }
            }
        }
    }
    fn hijo(&mut self, a: u32, d: i64, apunta: bool) -> u32 {
        let r = self.raiz(a) as usize;
        let t = if apunta { &self.n[r].apunta } else { &self.n[r].dentro };
        if let Some(h) = t.get(&d) { return *h }
        let h = self.nuevo();
        if apunta { self.n[r].apunta.insert(d, h) } else { self.n[r].dentro.insert(d, h) };
        h
    }
}

/// Tabla virtual hallada en los datos.
pub struct Tabla {
    pub dir: u64,
    pub metodos: Vec<u64>,
    pub nombre: Option<String>,
    /// Tabla de información de tipos y las de sus bases.
    info: Option<u64>,
    bases: Vec<u64>,
}

/// Nombre legible de un tipo codificado según la ABI de Itanium (`N5ninja5StateE`); solo nombres sencillos.
pub fn nombre_rtti(s: &str) -> Option<String> {
    let s = s.strip_prefix('*').unwrap_or(s);
    let (mut s, mut anidado) = match s.strip_prefix('N') { Some(x) => (x.strip_suffix('E')?, true), None => (s, false) };
    let mut r: Vec<&str> = vec![];
    while !s.is_empty() {
        if let Some(x) = s.strip_prefix("St") { r.push("std"); s = x; anidado = true; continue }
        let n = s.bytes().take_while(|c| c.is_ascii_digit()).count();
        let k: usize = s[..n].parse().ok()?;
        let x = s[n..].get(..k)?;
        if k == 0 || !x.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') { return None }
        r.push(if x.starts_with("_GLOBAL__N") { "anonimo" } else { x });
        s = &s[n + k..];
        if !anidado && !s.is_empty() { return None }
    }
    (!r.is_empty()).then(|| r.join("::"))
}

/// Series de punteros a función consecutivos a las que precede información de tipos, o que un constructor
/// guarda al principio de un objeto (`citadas`).
fn tablas(i: &Indice, citadas: &FxHashSet<u64>) -> Vec<Tabla> {
    let p: FxHashMap<u64, u64> = i.u.punteros.iter().copied().collect();
    let mut dirs: Vec<u64> = p.iter().filter(|x| i.pos.contains_key(x.1)).map(|x| *x.0).collect();
    dirs.sort_unstable();
    let info = |t: u64| p.get(&t.wrapping_sub(8)).copied().filter(|x| !i.pos.contains_key(x)).and_then(|x| {
        let n = i.cadena.get(p.get(&x.wrapping_add(8))?)?;
        Some((x, nombre_rtti(n)?))
    });
    let mut r = vec![];
    let mut k = 0;
    while k < dirs.len() {
        let t = dirs[k];
        let ti = info(t);
        k += 1;
        if ti.is_none() && !citadas.contains(&t) { continue }
        let mut m = vec![p[&t]];
        while k < dirs.len() && dirs[k] == t.wrapping_add(8 * m.len() as u64) && !citadas.contains(&dirs[k]) { m.push(p[&dirs[k]]); k += 1 }
        let (info, nombre) = ti.unzip();
        // Herencia simple en +16; múltiple desde +24, cada 16 bytes.
        let bases = info.map_or(vec![], |x| [16, 24, 40, 56].iter().filter_map(|d| p.get(&x.wrapping_add(*d)).copied()).filter(|b| p.get(&b.wrapping_add(8)).is_some_and(|n| i.cadena.contains_key(n))).collect());
        r.push(Tabla { dir: t, metodos: m, nombre, info, bases });
    }
    r
}

/// Punteros con los que trabaja cada función, resueltos a nodos.
struct Nodos {
    param: Vec<u32>,
    ret: u32,
    val: Vec<u32>,
}

#[derive(Default)]
struct Visto {
    /// ancho -> (lecturas, escrituras)
    anchos: BTreeMap<u8, (u32, u32)>,
    nat: BTreeMap<Naturaleza, u32>,
    escala: Option<u32>,
    func: BTreeSet<u32>,
}

/// Una función lee o escribe un campo de un tipo, `n` veces.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UsoCampo {
    /// Posición de la función en el índice.
    pub f: u32,
    pub tipo: u32,
    pub desp: u64,
    pub escribe: bool,
    pub n: u32,
}

pub fn tipos(i: &Indice, propias: &[bool], conc: &mut Vec<Conclusion>) -> Vec<Tipo> {
    con_usos(i, propias, conc).0
}
pub fn con_usos(i: &Indice, propias: &[bool], conc: &mut Vec<Conclusion>) -> (Vec<Tipo>, Vec<UsoCampo>) {
    let n = i.f.len();
    // Un parámetro cuenta si su función accede a él o lo pasa a otra que lo hace.
    let mut mira: Vec<Vec<bool>> = i.f.par_iter().map(|f| {
        let mut v = vec![false; f.parametros as usize];
        for a in &f.accesos {
            match f.valores.get(a.v as usize) {
                Some(OrigenValor::Parametro(p)) => if let Some(x) = v.get_mut(*p as usize) { *x = true },
                // Un puntero que recorre una lista empieza en el parámetro y sigue por un campo.
                Some(OrigenValor::Mezcla(o)) => for o in o {
                    if let Valor::Local { v: w, desp: 0 } = o && let Some(OrigenValor::Parametro(p)) = f.valores.get(*w as usize) && let Some(x) = v.get_mut(*p as usize) { *x = true }
                },
                _ => {}
            }
        }
        v
    }).collect();
    // Lo que el usuario da por puntero a un tipo cuenta como mirado.
    let cor = &i.u.correccion;
    for (d, p, _) in &cor.apuntan {
        if let (Some(k), Papel::Parametro(p)) = (i.pos.get(d), p) && let Some(x) = mira[*k as usize].get_mut(*p as usize) { *x = true }
    }
    let mut pila: Vec<(u32, u16)> = mira.iter().enumerate().flat_map(|(k, v)| v.iter().enumerate().filter(|x| *x.1).map(move |x| (k as u32, x.0 as u16))).collect();
    // (función, parámetro) -> quién se lo pasa desde un parámetro propio.
    let mut pasa: FxHashMap<(u32, u16), Vec<(u32, u16)>> = FxHashMap::default();
    for (k, f) in i.f.iter().enumerate() {
        for l in &f.llamadas {
            let Destino::Funcion(d) = l.a else { continue };
            let Some(g) = i.pos.get(&d) else { continue };
            for (j, a) in l.args.iter().enumerate() {
                if let Valor::Local { v, desp: 0 } = a && let Some(OrigenValor::Parametro(p)) = f.valores.get(*v as usize) { pasa.entry((*g, j as u16)).or_default().push((k as u32, *p)) }
            }
        }
    }
    while let Some(x) = pila.pop() {
        for (k, p) in pasa.get(&x).map_or(&[][..], |v| v) {
            if let Some(m) = mira[*k as usize].get_mut(*p as usize) && !std::mem::replace(m, true) { pila.push((*k, *p)) }
        }
    }

    let mut u = Union { padre: vec![], n: vec![] };
    let mut glob: FxHashMap<(u64, bool), u32> = FxHashMap::default();
    let mut nod: Vec<Nodos> = Vec::with_capacity(n);
    for f in &i.f {
        let param = (0..f.parametros).map(|_| u.nuevo()).collect();
        let val = f.valores.iter().map(|_| u.nuevo()).collect();
        nod.push(Nodos { param, ret: u.nuevo(), val });
    }
    // Primero los accesos propios: así los choques se ven antes de fundir nada.
    for (f, x) in i.f.iter().zip(&nod) {
        for a in f.accesos.iter().filter(|a| a.ancho.is_power_of_two() && a.ancho <= 8) {
            if let Some(v) = x.val.get(a.v as usize) { *u.n[*v as usize].campos.entry(a.desp).or_default() |= 1 << a.ancho.trailing_zeros() }
        }
    }
    let citadas: FxHashSet<u64> = i.f.iter().flat_map(|f| &f.accesos).filter(|a| a.desp == 0 && a.escribe).filter_map(|a| match a.guarda { Valor::Dato(d) => Some(d), _ => None }).collect();
    let tab = tablas(i, &citadas);
    let tab_n: FxHashMap<u64, u32> = tab.iter().enumerate().map(|(k, t)| (t.dir, k as u32)).collect();
    let por_info: FxHashMap<u64, u32> = tab.iter().enumerate().filter_map(|(k, t)| Some((t.info?, k as u32))).collect();
    let desciende = |mut a: u32, b: u32| {
        for _ in 0..16 {
            if a == b { return true }
            match tab[a as usize].bases.first().and_then(|x| por_info.get(x)) { Some(p) => a = *p, None => return false }
        }
        false
    };
    let nodo_tab: Vec<u32> = tab.iter().map(|_| u.nuevo()).collect();

    // Primero lo que dice el usuario.
    let nodo_propia: Vec<u32> = cor.propias.iter().map(|p| { let k = u.nuevo(); u.n[k as usize].propia = Some(p.id); k }).collect();
    let mut une = vec![];
    for (p, k) in cor.propias.iter().zip(&nodo_propia) {
        for c in p.campos.iter().filter(|c| c.elementos == 1) {
            u.n[*k as usize].campos.insert(c.desp as i64, 1 << c.ancho.trailing_zeros());
            if let QueHay::Puntero(Some(a)) = c.que { une.push((u.hijo(*k, c.desp as i64, true), a)) }
        }
    }
    for (d, c, a) in &cor.datos { une.push((*glob.entry((*d, *c)).or_insert_with(|| u.nuevo()), *a)) }
    let papel = |d: &u64, p: &Papel| i.pos.get(d).and_then(|k| match p { Papel::Parametro(p) => nod[*k as usize].param.get(*p as usize).copied(), Papel::Retorno => Some(nod[*k as usize].ret) });
    une.extend(cor.apuntan.iter().filter_map(|(d, p, a)| Some((papel(d, p)?, *a))));
    // Las suyas antes: a ellas se une lo que diga de lo demás.
    une.sort_by_key(|x| !matches!(x.1, Ancla::Propia(_)));
    let sobre: Vec<(u32, Ancla)> = cor.propias.iter().zip(&nodo_propia).filter_map(|(p, k)| Some((*k, p.sobre?))).collect();
    for (x, a, manda) in sobre.iter().map(|x| (x.0, x.1, true)).chain(une.iter().map(|x| (x.0, x.1, matches!(x.1, Ancla::Propia(_))))) {
        let otro = match &a {
            Ancla::Uso(d, p) => papel(d, p),
            Ancla::Global(d, c) => Some(*glob.entry((*d, *c)).or_insert_with(|| u.nuevo())),
            Ancla::Tabla(d) => tab_n.get(d).map(|k| nodo_tab[*k as usize]),
            Ancla::Propia(n) => cor.propias.iter().position(|p| p.id == *n).map(|k| nodo_propia[k]),
        };
        if let Some(y) = otro { u.funde_con(x, y, manda) }
    }
    // De lo más seguro a lo menos: si dos uniones se contradicen, vale la primera.
    for (f, x) in i.f.iter().zip(&nod) {
        for (k, o) in f.valores.iter().enumerate() {
            let yo = x.val[k];
            match o {
                OrigenValor::Parametro(p) => if let Some(p) = x.param.get(*p as usize) { u.funde(*p, yo) },
                OrigenValor::CargaGlobal(d) | OrigenValor::DirGlobal(d) => {
                    let g = *glob.entry((*d, matches!(o, OrigenValor::CargaGlobal(_)))).or_insert_with(|| u.nuevo());
                    u.funde(g, yo)
                }
                OrigenValor::Mezcla(a) => for a in a {
                    if let Valor::Local { v, desp: 0 } = a && let Some(v) = x.val.get(*v as usize) { u.funde(*v, yo) }
                },
                _ => {}
            }
        }
    }
    let valor = |u: &mut Union, glob: &mut FxHashMap<(u64, bool), u32>, x: &Nodos, a: &Valor| match a {
        Valor::Local { v, desp } => x.val.get(*v as usize).map(|v| if *desp == 0 { *v } else { u.hijo(*v, *desp, false) }),
        Valor::Dato(d) if !i.cadena.contains_key(d) => Some(*glob.entry((*d, false)).or_insert_with(|| u.nuevo())),
        _ => None,
    };
    // Entre funciones.
    let mut tam: Vec<(u32, u64)> = vec![];
    let mut ret_visto: Vec<bool> = i.f.iter().map(|f| f.retornos.iter().any(|r| match r {
        Valor::Local { v, desp: 0 } => match f.valores.get(*v as usize) {
            Some(OrigenValor::Carga { .. } | OrigenValor::CargaGlobal(_) | OrigenValor::DirGlobal(_)) => true,
            Some(_) => f.accesos.iter().any(|a| a.v == *v),
            None => false,
        },
        _ => false,
    })).collect();
    for (d, p, _) in &cor.apuntan { if let (Some(k), Papel::Retorno) = (i.pos.get(d), p) { ret_visto[*k as usize] = true } }
    for (k, f) in i.f.iter().enumerate() {
        for r in f.retornos.iter().filter(|_| ret_visto[k]) {
            if let Some(v) = valor(&mut u, &mut glob, &nod[k], r) { u.funde(v, nod[k].ret) }
        }
        for l in &f.llamadas {
            let Destino::Funcion(d) = l.a else { continue };
            let Some(g) = i.pos.get(&d).map(|g| *g as usize) else { continue };
            for (j, a) in l.args.iter().enumerate().filter(|(j, _)| mira[g].get(*j) == Some(&true)) {
                if let Some(v) = valor(&mut u, &mut glob, &nod[k], a) { u.funde(v, nod[g].param[j]) }
            }
        }
        for (v, o) in f.valores.iter().enumerate() {
            let OrigenValor::Retorno(l) = o else { continue };
            let Some(l) = f.llamadas.get(*l as usize) else { continue };
            if let Destino::Funcion(d) = l.a && let Some(g) = i.pos.get(&d) && ret_visto[*g as usize] { u.funde(nod[*g as usize].ret, nod[k].val[v]) }
            if let Some(t) = i.importa(l).and_then(|n| reserva(n, &l.args)) { tam.push((nod[k].val[v], t)) }
        }
    }

    // Punteros guardados en campos: un mismo campo puede servir a varios tipos (uniones, contenedores).
    for (f, x) in i.f.iter().zip(&nod) {
        for (k, o) in f.valores.iter().enumerate() {
            if let OrigenValor::Carga { v, desp } = o && (*v as usize) < x.val.len() { let h = u.hijo(x.val[*v as usize], *desp, true); u.funde(h, x.val[k]) }
        }
    }
    for (f, x) in i.f.iter().zip(&nod) {
        let mut mia: BTreeMap<u32, u32> = BTreeMap::new();
        for a in f.accesos.iter().filter(|a| a.ancho == 8 && a.escribe && a.escala.is_none()) {
            let Some(v) = x.val.get(a.v as usize) else { continue };
            if let (0, Valor::Dato(d)) = (a.desp, a.guarda) && let Some(t) = tab_n.get(&d) {
                // Un constructor escribe también las tablas de sus bases: vale la más derivada.
                let e = mia.entry(*v).or_insert(*t);
                if desciende(*t, *e) { *e = *t }
                continue;
            }
            if let Some(w) = valor(&mut u, &mut glob, x, &a.guarda) { let h = u.hijo(*v, a.desp, true); u.funde(h, w) }
        }
        mia.into_iter().for_each(|(v, t)| u.funde(v, nodo_tab[t as usize]));
    }
    // Un método que solo está en una tabla recibe un objeto de esa clase.
    let mut veces: FxHashMap<u64, u32> = FxHashMap::default();
    tab.iter().flat_map(|t| &t.metodos).for_each(|m| *veces.entry(*m).or_default() += 1);
    for (t, nt) in tab.iter().zip(&nodo_tab) {
        for m in t.metodos.iter().filter(|m| veces[m] == 1) {
            if let Some(p) = i.pos.get(m).and_then(|k| nod[*k as usize].param.first()) { u.funde(*p, *nt) }
        }
    }
    // Recuento definitivo por clase de nodo.
    let mut vis: FxHashMap<u32, BTreeMap<i64, Visto>> = FxHashMap::default();
    let mut copias: FxHashMap<u32, u32> = FxHashMap::default();
    let mut enums: FxHashMap<(u32, i64), (BTreeSet<u64>, u64)> = FxHashMap::default();
    for (k, f) in i.f.iter().enumerate() {
        for a in &f.accesos {
            let Some(v) = nod[k].val.get(a.v as usize) else { continue };
            let r = u.raiz(*v);
            if !a.ancho.is_power_of_two() || a.ancho > 8 { *copias.entry(r).or_default() += 1; continue }
            let c = vis.entry(r).or_default().entry(a.desp).or_default();
            let w = c.anchos.entry(a.ancho).or_default();
            if a.escribe { w.1 += 1 } else { w.0 += 1 }
            *c.nat.entry(match a.guarda { Valor::Dato(_) | Valor::Funcion(_) if a.ancho == 8 => Naturaleza::Puntero, _ => a.naturaleza }).or_default() += 1;
            c.escala = c.escala.or(a.escala);
            c.func.insert(k as u32);
        }
        for c in f.casos.iter().filter(|c| c.constantes.len() >= 3 && c.constantes.iter().all(|x| *x < 1 << 16)) {
            if let Some(v) = nod[k].val.get(c.v as usize) {
                let e = enums.entry((u.raiz(*v), c.desp)).or_insert((BTreeSet::new(), f.dir));
                e.0.extend(&c.constantes);
            }
        }
    }
    let mut tams: FxHashMap<u32, BTreeSet<u64>> = FxHashMap::default();
    for (v, t) in tam { let r = u.raiz(v); tams.entry(r).or_default().insert(t); }
    let mut usos: FxHashMap<u32, Vec<(Ref, Papel)>> = FxHashMap::default();
    for (k, x) in nod.iter().enumerate() {
        let r = i.refe(k as u32);
        for (p, v) in x.param.iter().enumerate().filter(|(p, _)| mira[k][*p]) { usos.entry(u.raiz(*v)).or_default().push((r, Papel::Parametro(p as u16))) }
        if ret_visto[k] { usos.entry(u.raiz(x.ret)).or_default().push((r, Papel::Retorno)) }
    }
    let mut globales: FxHashMap<u32, Vec<(u64, bool)>> = FxHashMap::default();
    for (g, v) in &glob { globales.entry(u.raiz(*v)).or_default().push(*g) }
    let mut clase: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for (t, v) in nodo_tab.iter().enumerate() { clase.entry(u.raiz(*v)).or_default().push(t as u32) }

    // Los campos vistos a través de un puntero interior son también del objeto que lo contiene.
    let mut dentro: Vec<(u32, i64, u32)> = vec![];
    for r in 0..u.n.len() as u32 {
        if u.padre[r as usize] != r { continue }
        let v: Vec<(i64, u32)> = u.n[r as usize].dentro.iter().filter(|x| *x.0 > 0).map(|x| (*x.0, *x.1)).collect();
        dentro.extend(v.into_iter().map(|(d, h)| (r, d, u.raiz(h))).filter(|x| x.0 != x.2));
    }
    let mut extra: Vec<(u32, i64, Visto)> = vec![];
    for (r, d, h) in dentro {
        for (e, v) in vis.get(&h).into_iter().flatten().filter(|x| *x.0 >= 0).take(64) {
            extra.push((r, d.saturating_add(*e), Visto { anchos: v.anchos.clone(), nat: v.nat.clone(), escala: v.escala, func: v.func.iter().take(8).copied().collect() }));
        }
    }
    for (r, d, v) in extra {
        let c = vis.entry(r).or_default().entry(d).or_default();
        v.anchos.into_iter().for_each(|(w, n)| { let x = c.anchos.entry(w).or_default(); x.0 += n.0; x.1 += n.1 });
        v.nat.into_iter().for_each(|(w, n)| *c.nat.entry(w).or_default() += n);
        c.func.extend(v.func);
    }

    let suyas: FxHashMap<u32, usize> = nodo_propia.iter().enumerate().map(|(k, v)| (u.raiz(*v), k)).collect();
    let raices: Vec<Vec<u32>> = nod.iter().map(|x| x.val.iter().map(|v| u.raiz(*v)).collect()).collect();
    // Estructura: algún campo más allá del principio. Se numeran por su primer uso.
    let mut ids: Vec<(u64, u32)> = vis.iter().filter(|(r, c)| {
        let f: BTreeSet<u32> = c.values().flat_map(|v| v.func.iter().take(8).copied()).collect();
        c.keys().any(|d| *d > 0) && f.iter().any(|k| propias[*k as usize]) || clase.contains_key(r) || suyas.contains_key(r)
    }).map(|(r, c)| (c.values().filter_map(|v| v.func.first()).min().map_or(0, |k| i.f[*k as usize].dir), *r)).collect();
    ids.extend(clase.keys().chain(suyas.keys().filter(|r| !clase.contains_key(r))).filter(|r| !vis.contains_key(r)).map(|r| (0, *r)));
    ids.sort_unstable();
    let num: FxHashMap<u32, u32> = ids.iter().enumerate().map(|(k, x)| (x.1, k as u32)).collect();
    let mut nombres = Unicos::default();
    // El nombre del usuario es suyo: ningún otro tipo lo usa, venga antes o después.
    let mut unico = |s: String, suyo: bool| nombres.toma(&s, |r| suyo || !cor.nombres.iter().map(|n| &n.1).chain(cor.propias.iter().map(|p| &p.nombre)).any(|n| n == r));
    let mut tipos: Vec<Tipo> = vec![];
    let mut de_tabla: FxHashMap<u32, u32> = FxHashMap::default();
    for (k, (_, r)) in ids.iter().enumerate() {
        let vacio = BTreeMap::new();
        let c = vis.get(r).unwrap_or(&vacio);
        let (mut campos, mut tam_minimo) = campos(c, |d| u.n[*r as usize].apunta.get(&d).copied(), &u.padre, &num);
        let propia = suyas.get(r).map(|k| &cor.propias[*k]);
        if let Some(p) = propia {
            campos = declarados(p, campos, c, |d| u.n[*r as usize].apunta.get(&d).map(|a| { let mut a = *a; while u.padre[a as usize] != a { a = u.padre[a as usize] } a }).and_then(|a| num.get(&a).copied()));
            tam_minimo = tam_minimo.max(p.tam);
        }
        let ts: Vec<u32> = clase.get(r).cloned().unwrap_or_default();
        // La más derivada da el nombre; si hay varias sin parentesco, ninguna.
        let jefe = ts.iter().copied().find(|t| ts.iter().all(|x| desciende(*t, *x)));
        ts.iter().for_each(|t| { de_tabla.insert(*t, k as u32); });
        let real = jefe.and_then(|t| tab[t as usize].nombre.as_deref());
        let mut us = usos.remove(r).unwrap_or_default();
        us.sort_unstable();
        let mut gl = globales.remove(r).unwrap_or_default();
        gl.sort_unstable();
        let tablas: Vec<u64> = ts.iter().map(|t| tab[*t as usize].dir).collect();
        let es = |a: &Ancla| a.esta_en(&us, &gl, &tablas, propia.map(|p| p.id));
        let puesto = cor.nombres.iter().find(|n| es(&n.0)).map(|n| n.1.clone()).or_else(|| propia.map(|p| p.nombre.clone()));
        let nombre = match &puesto {
            Some(n) => unico(n.clone(), true),
            None => unico(real.map_or_else(|| if ts.is_empty() { format!("estructura_{}", k + 1) } else { format!("clase_{}", k + 1) }, |s| s.replace("::", "_")), false),
        };
        for (_, d, n) in cor.campos.iter().filter(|c| es(&c.0)) {
            if !campos.iter().any(|c| c.nombre == *n) && let Some(c) = campos.iter_mut().find(|c| c.desp == *d) { c.nombre = n.clone() }
        }
        let mut func: BTreeMap<u32, u32> = BTreeMap::new();
        c.values().flat_map(|v| &v.func).for_each(|f| *func.entry(*f).or_default() += 1);
        let mut ev = vec![];
        if puesto.is_some() { ev.push(Evidencia::de("su nombre lo ha puesto el usuario")) }
        if propia.is_some() { ev.push(Evidencia::de("la ha definido el usuario")) }
        if let Some(t) = jefe { ev.push(Evidencia::en(tab[t as usize].dir, match real { Some(s) => format!("tabla virtual con información de tipos «{s}»"), None => "tabla de punteros a función guardada al principio del objeto".into() })) }
        let mut fv: Vec<_> = func.iter().map(|x| (std::cmp::Reverse(*x.1), *x.0)).collect();
        fv.sort();
        ev.extend(fv.iter().take(3).map(|(n, f)| Evidencia::en(i.f[*f as usize].dir, format!("{} usa {} de sus campos", i.f[*f as usize].nombre, n.0))));
        let tr = tams.get(r).filter(|t| t.len() == 1).and_then(|t| t.first().copied()).filter(|t| *t >= tam_minimo).or_else(|| propia.map(|p| tam_minimo.max(p.tam)));
        if let Some(t) = tr.filter(|_| propia.is_none()) { ev.push(Evidencia::de(format!("se reservan {t} bytes para ella"))) }
        let certeza = if real.is_some() { Certeza::Hecho } else if func.len() > 1 { Certeza::Deducido } else { Certeza::Propuesto };
        conc.push(Conclusion { sujeto: Sujeto::Tipo(k as u32), tema: Tema::Tipo, texto: format!("{nombre}: {} campos vistos en {} funciones{}", campos.len(), func.len(), copias.get(r).map_or(String::new(), |n| format!("; {n} accesos en bloque sin interpretar"))), certeza, evidencia: ev });
        let metodos: BTreeSet<u64> = jefe.map_or(BTreeSet::new(), |t| tab[t as usize].metodos.iter().copied().collect());
        tipos.push(Tipo {
            unidad: i.n, nombre, clase: if let Some(p) = propia { ClaseTipo::Propia { id: p.id, tablas } } else if ts.is_empty() { ClaseTipo::Estructura } else { ClaseTipo::Clase { tablas: ts.iter().map(|t| tab[*t as usize].dir).collect() } },
            campos, tam_minimo, tam_reservado: tr, usos: us, globales: gl, metodos: metodos.into_iter().collect(), base: None, certeza,
        });
    }
    for (t, x) in tab.iter().enumerate() {
        if let (Some(k), Some(b)) = (de_tabla.get(&(t as u32)), x.bases.first().and_then(|b| por_info.get(b)).and_then(|b| de_tabla.get(b))) && k != b { tipos[*k as usize].base = Some(*b) }
    }
    // Enumeraciones.
    let mut es: Vec<_> = enums.into_iter().filter_map(|((r, d), (v, f))| Some((*num.get(&r)?, d, v, f))).filter(|x| x.1 >= 0).collect();
    es.sort();
    for (k, d, v, f) in es {
        let dueno = &tipos[k as usize].nombre;
        let nombre = unico(format!("valores_{dueno}_{d:x}"), false);
        let id = tipos.len() as u32;
        conc.push(Conclusion { sujeto: Sujeto::Tipo(id), tema: Tema::Tipo, texto: format!("el campo +{d:#x} de {dueno} toma valores de una lista"), certeza: Certeza::Propuesto, evidencia: vec![Evidencia::en(f, format!("se compara con {} constantes", v.len()))] });
        tipos.push(Tipo { unidad: i.n, nombre, clase: ClaseTipo::Enumeracion { valores: v.into_iter().collect() }, campos: vec![], tam_minimo: 0, tam_reservado: None, usos: vec![], globales: vec![], metodos: vec![], base: None, certeza: Certeza::Propuesto });
    }
    let mut quien: Vec<UsoCampo> = i.f.par_iter().enumerate().flat_map_iter(|(k, f)| {
        let mut v: Vec<UsoCampo> = f.accesos.iter().filter(|a| a.desp >= 0 && a.ancho.is_power_of_two() && a.ancho <= 8)
            .filter_map(|a| Some(UsoCampo { f: k as u32, tipo: *num.get(raices[k].get(a.v as usize)?)?, desp: a.desp as u64, escribe: a.escribe, n: 1 })).collect();
        v.sort_unstable();
        v.dedup_by(|a, b| { let si = (a.tipo, a.desp, a.escribe) == (b.tipo, b.desp, b.escribe); if si { b.n += a.n } si });
        v
    }).collect();
    quien.sort_unstable();
    (tipos, quien)
}

/// Los campos que ha declarado el usuario, con lo que se ha visto en cada uno, y detrás de ellos los que no ha dicho.
fn declarados(p: &Propia, vistos: Vec<Campo>, c: &BTreeMap<i64, Visto>, apunta: impl Fn(i64) -> Option<u32>) -> Vec<Campo> {
    let largo = |c: &CampoPropio| c.ancho as u64 * c.elementos.max(1) as u64;
    let mut r: Vec<Campo> = p.campos.iter().map(|x| {
        let (mut l, mut e, mut f, mut otros) = (0, 0, BTreeSet::<u32>::new(), BTreeSet::new());
        for v in c.range(x.desp as i64..(x.desp + largo(x)) as i64).map(|v| v.1) {
            v.anchos.values().for_each(|n| { l += n.0; e += n.1 });
            f.extend(&v.func);
            otros.extend(v.anchos.keys().copied().filter(|a| *a != x.ancho));
        }
        let tipo = match x.que {
            QueHay::Entero { con_signo } => TipoCampo::Entero { con_signo: Some(con_signo) },
            QueHay::Flotante => TipoCampo::Flotante,
            QueHay::Puntero(_) => TipoCampo::Puntero(if x.elementos == 1 { apunta(x.desp as i64) } else { None }),
        };
        Campo { desp: x.desp, ancho: x.ancho, tipo, serie: None, lecturas: l, escrituras: e, funciones: f.len() as u32, nombre: x.nombre.clone(), otros_anchos: otros.into_iter().collect(), elementos: x.elementos }
    }).collect();
    // Un campo visto a caballo de otro del usuario no entra: el código lo sigue leyendo por su desplazamiento.
    r.extend(vistos.into_iter().filter(|v| !p.campos.iter().any(|x| v.desp < x.desp + largo(x) && x.desp < v.desp + v.ancho as u64) && !p.campos.iter().any(|x| x.nombre == v.nombre)));
    r.sort_by_key(|c| c.desp);
    r
}

/// Elige un ancho por campo y resuelve los solapes.
fn campos(c: &BTreeMap<i64, Visto>, apunta: impl Fn(i64) -> Option<u32>, padre: &[u32], num: &FxHashMap<u32, u32>) -> (Vec<Campo>, u64) {
    let raiz = |mut a: u32| { while padre[a as usize] != a { a = padre[a as usize] } a };
    // (desplazamiento, ancho, accesos)
    let mut v: Vec<(i64, u8, u32)> = vec![];
    for (d, x) in c.iter().filter(|x| *x.0 >= 0) {
        let lee = x.anchos.iter().filter(|a| a.1.0 > 0).map(|a| *a.0).max();
        // Solo escrito: una escritura ancha puede cubrir dos campos, manda la estrecha si la hay.
        let w = lee.unwrap_or_else(|| *x.anchos.keys().next().unwrap_or(&1));
        let n = x.anchos.values().map(|n| n.0 + n.1).sum();
        while let Some((e, z, m)) = v.last().copied() {
            if e.saturating_add(z as i64) <= *d { break }
            // Solape: el anterior se estrecha si también se vio estrecho; si no, manda el más usado.
            let cabe = c[&e].anchos.keys().rev().find(|a| e.saturating_add(**a as i64) <= *d).copied();
            match cabe { Some(a) => { v.last_mut().unwrap().1 = a; break } None if m >= n => break, None => { v.pop(); } }
        }
        if v.last().is_none_or(|(e, z, _)| e.saturating_add(*z as i64) <= *d) { v.push((*d, w, n)) }
    }
    let fin = v.last().map_or(0, |x| x.0 as u64 + x.1 as u64);
    let r = v.into_iter().map(|(d, w, _)| {
        let x = &c[&d];
        let nat = |n: Naturaleza| x.nat.get(&n).copied().unwrap_or(0);
        let ap = apunta(d).map(raiz);
        let tipo = if w == 8 && (nat(Naturaleza::Puntero) > 0 || ap.is_some_and(|a| num.contains_key(&a))) { TipoCampo::Puntero(ap.and_then(|a| num.get(&a).copied())) }
            else if w >= 4 && nat(Naturaleza::Flotante) * 2 > x.nat.values().sum::<u32>() { TipoCampo::Flotante }
            else { TipoCampo::Entero { con_signo: match (nat(Naturaleza::ConSigno), nat(Naturaleza::SinSigno)) { (a, b) if a > b => Some(true), (a, b) if b > a => Some(false), _ => None } } };
        Campo {
            desp: d as u64, ancho: w, tipo, serie: x.escala, lecturas: x.anchos.values().map(|n| n.0).sum(), escrituras: x.anchos.values().map(|n| n.1).sum(),
            funciones: x.func.len() as u32, nombre: format!("campo_{d:x}"), otros_anchos: x.anchos.keys().copied().filter(|a| *a != w).collect(), elementos: 1,
        }
    }).collect();
    (r, fin)
}
