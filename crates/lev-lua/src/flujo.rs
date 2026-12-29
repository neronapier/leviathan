//! De registros a variables, y de saltos a bloques anidados.

use crate::eleva::{Crudo, R};
use crate::ir::*;
use crate::leer::Proto;
use std::collections::{HashMap, VecDeque};

#[derive(Clone, Debug, Default)]
pub struct Var {
    pub nombre: Option<String>,
    pub reg: u32,
    pub param: Option<u32>,
    /// Instrucción desde la que existe: antes, se está calculando su valor inicial. Sin nombre y sin capturar, nunca.
    pub ini: u32,
    pub capt: bool,
    /// Su valor pasa de una vuelta de algún bucle a la siguiente.
    pub lleva: bool,
}

pub struct Prog {
    pub cuerpo: Vec<S>,
    pub vars: Vec<Var>,
    pub etiquetas: u32,
}

/// Conjuntos disjuntos.
struct Union(Vec<u32>);
impl Union {
    fn nuevo(&mut self) -> u32 {
        self.0.push(self.0.len() as u32);
        self.0.len() as u32 - 1
    }
    fn raiz(&mut self, mut x: u32) -> u32 {
        while self.0[x as usize] != x {
            self.0[x as usize] = self.0[self.0[x as usize] as usize];
            x = self.0[x as usize];
        }
        x
    }
    fn une(&mut self, a: u32, b: u32) {
        let (a, b) = (self.raiz(a), self.raiz(b));
        self.0[a.max(b) as usize] = a.min(b);
    }
}

#[derive(Default, Clone)]
struct Paso {
    usos: Vec<u32>,
    defs: Vec<u32>,
    saltos: Vec<(u32, Vec<u32>)>,
    sigue: bool,
}

fn paso(v: &[S]) -> Paso {
    let mut p = Paso { sigue: true, ..Paso::default() };
    for s in v {
        // Una función que se captura a sí misma no lee el valor anterior.
        let suya = if let S::Pon(a, E::Fn(..), _) = s { Some(*a) } else { None };
        s.exs().into_iter().for_each(|e| e.vars(&mut |v| if Some(v) != suya { p.usos.push(v) }));
        match s {
            S::Salta(t) => {
                p.saltos.push((*t, vec![]));
                p.sigue = false;
            }
            S::Retorna(_) => p.sigue = false,
            S::Si(_, a, _) => {
                let q = paso(a);
                p.usos.extend(q.usos);
                p.saltos.extend(q.saltos.into_iter().map(|(t, _)| (t, q.defs.clone())));
            }
            S::Lista(t, ..) | S::PorCerrar(t) => p.usos.push(*t),
            s => p.defs.extend(s.pone()),
        }
    }
    p
}

struct Webs {
    pasos: Vec<Paso>,
    u: Union,
    /// Bloque de cada instrucción y primera instrucción de cada bloque.
    bloque: Vec<u32>,
    preds: Vec<Vec<(u32, Vec<u32>)>>,
    /// Fin de cada bucle `for` y su preparación.
    vueltas: HashMap<u32, u32>,
    /// Instrucciones que asignan un registro dentro de un bloque.
    defs: HashMap<(u32, u32), Vec<u32>>,
    nodo_def: HashMap<(u32, u32), u32>,
    entrada: HashMap<u32, u32>,
    fi: HashMap<(u32, u32), u32>,
    cola: VecDeque<(u32, u32, u32)>,
}

impl Webs {
    fn def(&mut self, pc: u32, r: u32) -> u32 {
        if let Some(n) = self.nodo_def.get(&(pc, r)) {
            return *n;
        }
        let n = self.u.nuevo();
        self.nodo_def.insert((pc, r), n);
        n
    }

    /// Nodo del valor de `r` antes de ejecutar `pc`.
    fn valor(&mut self, pc: u32, r: u32) -> u32 {
        let b = self.bloque[pc as usize];
        if let Some(v) = self.defs.get(&(b, r)) {
            let i = v.partition_point(|x| *x < pc);
            if i > 0 {
                let d = v[i - 1];
                return self.def(d, r);
            }
        }
        if let Some(n) = self.fi.get(&(b, r)) {
            return *n;
        }
        let n = self.u.nuevo();
        self.fi.insert((b, r), n);
        self.cola.push_back((b, r, n));
        n
    }

    fn vacia(&mut self) {
        while let Some((b, r, n)) = self.cola.pop_front() {
            if b == 0 {
                let e = self.entrada_de(r);
                self.u.une(e, n);
            }
            for (q, defs) in self.preds[b as usize].clone() {
                let x = if defs.contains(&r) {
                    // Las variables del bucle son de su preparación; el resto llega de donde se salta.
                    let d = self.vueltas.get(&q).copied().unwrap_or(q);
                    self.def(d, r)
                } else if self.defs.get(&(self.bloque[q as usize], r)).is_some_and(|v| v.contains(&q)) {
                    self.def(q, r)
                } else {
                    self.valor(q, r)
                };
                self.u.une(x, n);
            }
        }
    }

    fn entrada_de(&mut self, r: u32) -> u32 {
        if let Some(n) = self.entrada.get(&r) {
            return *n;
        }
        let n = self.u.nuevo();
        self.entrada.insert(r, n);
        n
    }
}

/// Registro de cada variable con nombre: las activas se numeran en orden.
fn registros(f: &Proto) -> Vec<Option<u32>> {
    let mut activas: Vec<(u32, u32)> = vec![];
    f.locales
        .iter()
        .map(|l| {
            activas.retain(|a| a.1 > l.ini);
            // Rangos vacíos: no ocupan registro para nadie más.
            let r = activas.len() as u32;
            activas.push((r, l.fin));
            (r < 256).then_some(r)
        })
        .collect()
}

/// Con `nombres` se siguen los rangos de la información de depuración; sin él solo cuenta el flujo.
pub fn programa(f: &Proto, mut c: Crudo, nombres: bool, muertas: &mut usize) -> R<Prog> {
    let n = c.ops.len();
    if n == 0 {
        return Err("función sin instrucciones".into());
    }
    let mut pasos: Vec<Paso> = c.ops.iter().map(|v| paso(v)).collect();
    for p in &c.paras {
        let mut usos = vec![];
        p.cabeza.iter().for_each(|e| e.vars(&mut |v| usos.push(v)));
        let saltos = vec![(p.prep + 1, p.vars.clone()), (p.salida, vec![])];
        // `defs` guarda aquí la instrucción de preparación, dueña de las variables.
        pasos[p.prep as usize] = Paso { usos, defs: vec![], saltos: saltos.clone(), sigue: false };
        pasos[p.fin as usize] = Paso { usos: vec![], defs: vec![p.prep], saltos, sigue: false };
    }
    let vueltas: HashMap<u32, u32> = c.paras.iter().map(|p| (p.fin, p.prep)).collect();
    // Alcanzables.
    let mut vivo = vec![false; n];
    let mut pila = vec![0u32];
    while let Some(i) = pila.pop() {
        if std::mem::replace(&mut vivo[i as usize], true) {
            continue;
        }
        let p = &pasos[i as usize];
        pila.extend(p.saltos.iter().map(|s| s.0));
        if p.sigue {
            if i as usize + 1 >= n {
                return Err("la función acaba sin retorno".into());
            }
            pila.push(i + 1);
        }
    }
    // Los saltos y retornos vacíos inalcanzables son relleno del compilador.
    *muertas = (0..n).filter(|i| !vivo[*i] && c.ops[*i].iter().any(|s| !matches!(s, S::Salta(_) | S::Cierra(_)) && !matches!(s, S::Pon(_, x, _) if x.cte()) && *s != S::Retorna(vec![]))).count();
    // Bloques.
    let mut lider = vec![false; n];
    lider[0] = true;
    for i in (0..n).filter(|i| vivo[*i]) {
        let p = &pasos[i];
        p.saltos.iter().for_each(|s| lider[s.0 as usize] = true);
        if (!p.sigue || !p.saltos.is_empty()) && i + 1 < n {
            lider[i + 1] = true;
        }
    }
    let mut bloque = vec![0u32; n];
    let mut inicio = vec![];
    for i in 0..n {
        if lider[i] {
            inicio.push(i as u32);
        }
        bloque[i] = inicio.len() as u32 - 1;
    }
    let mut w = Webs { u: Union(vec![]), preds: vec![vec![]; inicio.len()], vueltas: vueltas.clone(), bloque, defs: HashMap::new(), nodo_def: HashMap::new(), entrada: HashMap::new(), fi: HashMap::new(), cola: VecDeque::new(), pasos };
    for i in (0..n).filter(|i| vivo[*i]) {
        let b = w.bloque[i];
        let vuelta = vueltas.contains_key(&(i as u32));
        if !vuelta {
            for d in w.pasos[i].defs.clone() {
                let v = w.defs.entry((b, d)).or_default();
                if v.last() != Some(&(i as u32)) {
                    v.push(i as u32);
                }
            }
        }
        for (t, d) in w.pasos[i].saltos.clone() {
            let b = w.bloque[t as usize] as usize;
            w.preds[b].push((i as u32, d));
        }
        if w.pasos[i].sigue && i + 1 < n && lider[i + 1] {
            let b = w.bloque[i + 1] as usize;
            w.preds[b].push((i as u32, vec![]));
        }
    }
    // Marca de las vueltas: ya no hace falta.
    vueltas.keys().for_each(|i| w.pasos[*i as usize].defs.clear());

    // Variables con nombre.
    let regs = registros(f);
    let mut locales: Vec<(u32, u32, &str)> = f.locales.iter().filter(|_| nombres).map(|l| (l.ini, l.fin, &l.nombre[..])).collect();
    // Algunos compiladores abren las variables del bucle una instrucción antes de que existan.
    for (l, r) in locales.iter_mut().zip(&regs) {
        if let Some(p) = c.paras.iter().find(|p| p.prep == l.0 && r.is_some_and(|r| p.vars.contains(&r))) {
            *l = (p.prep + 1, l.1.min(p.fin), l.2);
        }
    }
    let nodos_l: Vec<u32> = locales.iter().map(|_| w.u.nuevo()).collect();
    let mut por_reg: HashMap<u32, Vec<usize>> = HashMap::new();
    for (i, l) in locales.iter().enumerate() {
        if let Some(r) = regs[i].filter(|_| !l.2.starts_with('(') && !l.2.is_empty() && l.1 > l.0) {
            por_reg.entry(r).or_default().push(i);
        }
    }
    let local = |r: u32, pc: u32| por_reg.get(&r).and_then(|v| v.iter().copied().find(|i| locales[*i].0 <= pc && pc < locales[*i].1));
    for r in 0..f.params as u32 + f.extra as u32 {
        let e = w.entrada_de(r);
        if let Some(l) = local(r, 0) {
            w.u.une(e, nodos_l[l]);
        }
    }
    for i in (0..n as u32).filter(|i| vivo[*i as usize]) {
        for r in w.pasos[i as usize].usos.clone() {
            let v = w.valor(i, r);
            if let Some(l) = local(r, i) {
                w.u.une(v, nodos_l[l]);
            }
        }
        let p = &w.pasos[i as usize];
        let defs: Vec<u32> = p.defs.iter().chain(p.saltos.iter().flat_map(|s| &s.1)).copied().collect();
        let i_def = vueltas.get(&i).copied().unwrap_or(i);
        for r in defs {
            let d = w.def(i_def, r);
            if let Some(l) = local(r, i_def + 1).or_else(|| local(r, i_def)) {
                w.u.une(d, nodos_l[l]);
            }
        }
    }
    // Lo que llega al nacimiento de una variable con nombre es su valor inicial, aunque nadie lo lea.
    for (r, v) in &por_reg {
        for i in v {
            let ini = locales[*i].0;
            if ini > 0 && (ini as usize) < n && vivo[ini as usize] && vivo[ini as usize - 1]
                // `local function`: hay compiladores que abren el ámbito antes de crearla.
                && !c.ops[ini as usize].iter().any(|s| matches!(s, S::Pon(a, E::Fn(..), _) if a == r))
            {
                let x = w.valor(ini, *r);
                w.u.une(x, nodos_l[*i]);
            }
        }
    }
    w.vacia();
    // Capturas: la función interior y el resto del ámbito comparten la variable hasta que se cierra.
    let mut capt: Vec<(u32, u32, std::collections::HashSet<u32>)> = vec![];
    for i in (0..n as u32).filter(|i| vivo[*i as usize]) {
        for s in &c.ops[i as usize] {
            let S::Pon(a, E::Fn(_, caps), _) = s else { continue };
            for r in caps.iter().filter_map(|c| if let Cap::Var(r) = c { Some(*r) } else { None }) {
                let nodo = if r == *a { w.def(i, r) } else { w.valor(i, r) };
                let (cuna, tope) = local(r, i + 1).map_or((0, n as u32), |l| (locales[l].0, locales[l].1));
                let mut visto = std::collections::HashSet::new();
                let mut pila = vec![i + 1];
                while let Some(j) = pila.pop() {
                    if !(cuna..tope).contains(&j) || !vivo.get(j as usize).copied().unwrap_or(false) || !visto.insert(j) {
                        continue;
                    }
                    if c.ops[j as usize].iter().any(|s| matches!(s, S::Cierra(k) if *k <= r)) {
                        continue;
                    }
                    let p = w.pasos[j as usize].clone();
                    if p.defs.contains(&r) || p.saltos.iter().any(|s| s.1.contains(&r)) && !c.paras.iter().any(|q| q.prep == j || q.fin == j) {
                        let d = w.def(j, r);
                        w.u.une(d, nodo);
                    }
                    pila.extend(p.saltos.iter().map(|s| s.0));
                    if p.sigue {
                        pila.push(j + 1);
                    }
                }
                capt.push((nodo, r, visto));
            }
        }
    }
    w.vacia();

    // Numeración de las variables.
    let mut vars: Vec<Var> = vec![];
    let mut ids: HashMap<u32, V> = HashMap::new();
    let mut extremos: Vec<u32> = vec![];
    let mut id = |w: &mut Webs, nodo: u32, r: u32, pc: u32, vars: &mut Vec<Var>| -> V {
        let z = w.u.raiz(nodo);
        let v = *ids.entry(z).or_insert_with(|| {
            vars.push(Var { reg: r, ini: u32::MAX, ..Var::default() });
            extremos.push(pc);
            vars.len() as u32 - 1
        });
        let e = &mut extremos[v as usize];
        *e = (*e).min(pc);
        v
    };
    for r in 0..f.params as u32 + f.extra as u32 {
        let e = w.entrada_de(r);
        let v = id(&mut w, e, r, 0, &mut vars);
        vars[v as usize].param = Some(r);
        vars[v as usize].ini = 0;
    }
    for (i, l) in locales.iter().enumerate() {
        let Some(r) = regs[i] else { continue };
        if !por_reg.get(&r).is_some_and(|v| v.contains(&i)) {
            continue;
        }
        let v = id(&mut w, nodos_l[i], r, l.0, &mut vars);
        let x = &mut vars[v as usize];
        x.nombre.get_or_insert_with(|| l.2.to_string());
        x.ini = x.ini.min(l.0);
    }
    for i in (0..n).filter(|i| vivo[*i]) {
        let mut ops = std::mem::take(&mut c.ops[i]);
        for s in &mut ops {
            renombra(s, &mut |r, uso, w: &mut Webs| {
                let nodo = if uso { w.valor(i as u32, r) } else { w.def(i as u32, r) };
                w.vacia();
                id(w, nodo, r, i as u32, &mut vars)
            }, &mut w);
        }
        c.ops[i] = ops;
    }
    for p in &mut c.paras {
        if !vivo[p.prep as usize] {
            continue;
        }
        for e in &mut p.cabeza {
            if let E::Var(r) = e {
                let nodo = w.valor(p.prep, *r);
                w.vacia();
                *r = id(&mut w, nodo, *r, p.prep, &mut vars);
            }
        }
        for r in &mut p.vars {
            let nodo = w.def(p.prep, *r);
            *r = id(&mut w, nodo, *r, p.prep, &mut vars);
        }
    }
    // Principio y última vuelta de cada bucle.
    let mut bucles: HashMap<u32, u32> = c.paras.iter().filter(|p| vivo[p.prep as usize]).map(|p| (p.prep + 1, p.fin)).collect();
    for (i, p) in w.pasos.iter().enumerate().filter(|(i, _)| vivo[*i] && !vueltas.contains_key(&(*i as u32))) {
        for (t, _) in p.saltos.iter().filter(|s| s.0 <= i as u32) {
            let f = bucles.entry(*t).or_default();
            *f = (*f).max(i as u32);
        }
    }
    let (mut comparte, mut llevan) = (vec![], vec![]);
    for (nodo, r, visto) in capt {
        let v = id(&mut w, nodo, r, u32::MAX, &mut vars);
        vars[v as usize].capt = true;
        llevan.push((v, nodo, r));
        comparte.push((v, visto));
    }
    if vars.len() > 1_000_000 {
        return Err("demasiadas variables".into());
    }
    for (v, nodo, r) in llevan {
        let e = extremos[v as usize];
        vars[v as usize].lleva |= bucles.iter().any(|(h, f)| *h <= e && e <= *f && w.fi.get(&(w.bloque[*h as usize], r)).is_some_and(|n| w.u.raiz(*n) == w.u.raiz(nodo)));
    }
    // Desde la captura se vuelve al primer valor sin haberla cerrado: es la misma variable en cada vuelta.
    let mut vuelve = vec![false; vars.len()];
    comparte.iter().for_each(|(v, visto)| vuelve[*v as usize] |= visto.contains(&extremos[*v as usize]));
    arbol(c, vars, extremos, &vuelve, &vivo)
}

fn renombra(s: &mut S, id: &mut dyn FnMut(u32, bool, &mut Webs) -> V, w: &mut Webs) {
    fn ex(e: &mut E, id: &mut dyn FnMut(u32, bool, &mut Webs) -> V, w: &mut Webs) {
        match e {
            E::Var(r) => *r = id(*r, true, w),
            E::Fn(_, c) => c.iter_mut().for_each(|c| if let Cap::Var(r) = c { *r = id(*r, true, w) }),
            _ => e.hijos_mut().into_iter().for_each(|h| ex(h, id, w)),
        }
    }
    // Una función que se captura a sí misma ve la variable a la que se asigna.
    if let S::Pon(a, E::Fn(_, caps), _) = s {
        let d = id(*a, false, w);
        for c in caps {
            if let Cap::Var(r) = c {
                *r = if *r == *a { d } else { id(*r, true, w) };
            }
        }
        *a = d;
        return;
    }
    s.exs_mut().into_iter().for_each(|e| ex(e, id, w));
    match s {
        S::Pon(v, ..) => *v = id(*v, false, w),
        S::PonV(v, _) => v.iter_mut().for_each(|v| *v = id(*v, false, w)),
        S::Metodo(a, b, ..) => {
            *a = id(*a, false, w);
            *b = id(*b, false, w);
        }
        S::Lista(t, ..) | S::PorCerrar(t) => *t = id(*t, true, w),
        S::Si(_, a, _) => a.iter_mut().for_each(|s| renombra(s, id, w)),
        _ => {}
    }
}

// ---------- Árbol ----------

struct Zona {
    ini: u32,
    fin: u32,
    /// Índice en `paras`; si no, bucle con salto atrás.
    para: Option<usize>,
    etiqueta: L,
    hijas: Vec<usize>,
    /// Destinos de saltos hacia delante propios de esta zona.
    metas: Vec<(u32, L)>,
    /// Variables que comparten las vueltas de un bucle interior.
    previas: Vec<S>,
}

fn arbol(mut c: Crudo, mut vars: Vec<Var>, extremos: Vec<u32>, vuelve: &[bool], vivo: &[bool]) -> R<Prog> {
    let n = c.ops.len() as u32;
    let mut etiquetas = 0;
    let mut nueva = || {
        etiquetas += 1;
        etiquetas - 1
    };
    let mut saltos: Vec<(u32, u32)> = vec![];
    for i in 0..n {
        for s in &c.ops[i as usize] {
            match s {
                S::Salta(t) => saltos.push((i, *t)),
                S::Si(_, a, _) => saltos.extend(a.iter().filter_map(|s| if let S::Salta(t) = s { Some((i, *t)) } else { None })),
                _ => {}
            }
        }
    }
    saltos.retain(|s| vivo[s.0 as usize]);
    let mut zonas = vec![Zona { ini: 0, fin: n, para: None, etiqueta: nueva(), hijas: vec![], metas: vec![], previas: vec![] }];
    let mut atras: HashMap<u32, u32> = HashMap::new();
    for (s, t) in &saltos {
        if t <= s {
            let e = atras.entry(*t).or_insert(*s);
            *e = (*e).max(*s);
        }
    }
    let mut lista: Vec<(u32, u32, Option<usize>)> = atras.into_iter().map(|(h, j)| (h, j + 1, None)).collect();
    lista.extend(c.paras.iter().enumerate().filter(|(_, p)| vivo[p.prep as usize]).map(|(i, p)| (p.prep, p.salida, Some(i))));
    // De fuera adentro; un bucle con salto atrás contiene al `for` que empieza donde él.
    lista.sort_by_key(|z| (z.0, std::cmp::Reverse(z.1), z.2.is_some()));
    // La salida de un bucle interior puede ir directa al principio del de fuera, que así parece acabar antes.
    for i in (0..lista.len()).rev() {
        let mut j = i + 1;
        while j < lista.len() && lista[j].0 < lista[i].1 {
            let f = lista[j].1;
            if f > lista[i].1 && lista[i].2.is_none() {
                lista[i].1 = f;
            }
            j = (j + 1).max(lista.partition_point(|z| z.0 < f));
        }
    }
    let mut pila = vec![0usize];
    for (ini, fin, para) in lista {
        while zonas[*pila.last().unwrap_or(&0)].fin <= ini && pila.len() > 1 {
            pila.pop();
        }
        let madre = *pila.last().unwrap_or(&0);
        let tope = zonas[madre].para.map_or(zonas[madre].fin, |p| c.paras[p].fin);
        if fin > tope {
            return Err("bucles entrecruzados".into());
        }
        zonas.push(Zona { ini, fin, para, etiqueta: nueva(), hijas: vec![], metas: vec![], previas: vec![] });
        let k = zonas.len() - 1;
        zonas[madre].hijas.push(k);
        pila.push(k);
    }
    // Zona más interior que contiene cada instrucción, y su cadena de madres.
    let mut madre = vec![0usize; zonas.len()];
    for (i, z) in zonas.iter().enumerate() {
        z.hijas.iter().for_each(|h| madre[*h] = i);
    }
    let mut de = vec![0usize; n as usize + 1];
    for (i, z) in zonas.iter().enumerate() {
        // El inicio de un bucle, como destino, pertenece a la zona de fuera.
        for x in z.ini + 1..z.fin {
            de[x as usize] = i;
        }
        if let Some(p) = z.para {
            // Pasado el cuerpo solo queda la vuelta.
            for x in c.paras[p].fin + 1..z.fin {
                de[x as usize] = usize::MAX;
            }
        }
    }
    let dentro = |z: usize, i: u32| zonas[z].ini <= i && i < zonas[z].fin;
    let mut metas: HashMap<u32, L> = HashMap::new();
    let mut propias: Vec<(usize, u32, L)> = vec![];
    for (s, t) in &saltos {
        if t <= s {
            continue;
        }
        let z = de[*t as usize];
        if z == usize::MAX || !dentro(z, *s) {
            return Err("salto al interior de un bucle".into());
        }
        metas.entry(*t).or_insert_with(|| {
            let l = nueva();
            propias.push((z, *t, l));
            l
        });
    }
    // Un bucle con salto atrás: las vueltas van a su etiqueta.
    let vuelta: HashMap<u32, L> = zonas[1..].iter().filter(|z| z.para.is_none()).map(|z| (z.ini, z.etiqueta)).collect();
    for i in 0..n {
        let cambia = |t: &mut u32| -> R<()> {
            *t = *(if *t > i { metas.get(t) } else { vuelta.get(t) }).ok_or("salto sin destino")?;
            Ok(())
        };
        if !vivo[i as usize] {
            c.ops[i as usize].clear();
        }
        for s in &mut c.ops[i as usize] {
            match s {
                S::Salta(t) => cambia(t)?,
                S::Si(_, a, _) => for s in a {
                    if let S::Salta(t) = s {
                        cambia(t)?;
                    }
                },
                _ => {}
            }
        }
    }
    for (z, t, l) in propias {
        zonas[z].metas.push((t, l));
    }
    zonas.iter_mut().for_each(|z| z.metas.sort_unstable());
    nacimientos(&c, &mut vars, &de);
    // Variables capturadas dentro de un bucle que nunca las cierra: son las mismas en cada vuelta y nacen fuera de él.
    for (j, (v, e)) in vars.iter().zip(&extremos).enumerate().filter(|(j, _)| vuelve[*j]) {
        if v.param.is_some() || *e == u32::MAX || c.paras.iter().any(|p| p.vars.contains(&(j as u32))) {
            continue;
        }
        let mut z = de.get(*e as usize).copied().filter(|z| *z != usize::MAX).ok_or("variable sin bucle")?;
        // Las zonas incluyen su principio, que `de` atribuye a la de fuera.
        z = zonas[z].hijas.iter().copied().find(|h| zonas[*h].ini == *e && zonas[*h].para.is_none()).unwrap_or(z);
        let mut sube = None;
        while z != 0 {
            let (a, b) = zonas[z].para.map_or((zonas[z].ini, zonas[z].fin), |p| (zonas[z].ini + 1, c.paras[p].fin));
            if (a..b).any(|i| c.ops[i as usize].iter().any(|s| cierra(s, v.reg))) {
                break;
            }
            z = madre[z];
            sube = Some(z);
        }
        if let Some(z) = sube {
            zonas[z].previas.push(S::Pon(j as u32, E::Nil, 0));
        }
    }
    let cuerpo = monta(&zonas, 0, &mut c)?;
    Ok(Prog { cuerpo, vars, etiquetas })
}

/// Una variable capturada sin nombre nace, como tarde, donde la capturan por primera vez,
/// si hasta ahí todo ocurre en el mismo bucle; si no, puede compartirse entre vueltas.
fn nacimientos(c: &Crudo, vars: &mut [Var], de: &[usize]) {
    let mut primera: HashMap<V, usize> = HashMap::new();
    let mut cap: HashMap<V, u32> = HashMap::new();
    let mut mal = vec![];
    for (i, s) in c.ops.iter().enumerate().flat_map(|(i, v)| v.iter().map(move |s| (i, s))) {
        for v in s.pone().into_iter().filter(|v| vars[*v as usize].capt) {
            if !cap.contains_key(&v) && *primera.entry(v).or_insert(de[i]) != de[i] {
                mal.push(v);
            }
        }
        if let S::Pon(_, E::Fn(_, caps), _) = s {
            for c in caps {
                if let Cap::Var(v) = c {
                    cap.entry(*v).or_insert(i as u32);
                }
            }
        }
    }
    for (v, i) in cap {
        if vars[v as usize].nombre.is_none() {
            vars[v as usize].ini = i;
        }
    }
    for v in mal {
        if vars[v as usize].nombre.is_none() {
            vars[v as usize].ini = 0;
        }
    }
}

fn cierra(s: &S, r: u32) -> bool {
    match s {
        S::Cierra(k) => *k <= r,
        S::Si(_, a, _) => a.iter().any(|s| cierra(s, r)),
        _ => false,
    }
}

fn monta(zonas: &[Zona], k: usize, c: &mut Crudo) -> R<Vec<S>> {
    let z = &zonas[k];
    let (ini, fin) = z.para.map_or((z.ini, z.fin), |p| (z.ini + 1, c.paras[p].fin));
    let mut v: Vec<S> = z.previas.clone();
    let (mut i, mut h, mut m) = (ini, z.hijas.iter().peekable(), z.metas.iter().peekable());
    let cierra = |v: &mut Vec<S>, i: u32, m: &mut std::iter::Peekable<std::slice::Iter<(u32, L)>>| {
        while let Some((_, l)) = m.next_if(|x| x.0 <= i) {
            *v = vec![S::Bloque(*l, std::mem::take(v))];
        }
    };
    while i < fin {
        cierra(&mut v, i, &mut m);
        if let Some(x) = h.next_if(|x| zonas[**x].ini == i) {
            let d = monta(zonas, *x, c)?;
            let y = &zonas[*x];
            v.push(match y.para {
                None => S::Bucle(y.etiqueta, d),
                Some(p) => {
                    let p = &mut c.paras[p];
                    let cab = std::mem::take(&mut p.cabeza);
                    if p.num { S::ParaN(y.etiqueta, p.vars[0], cab, d) } else { S::ParaG(y.etiqueta, p.vars.clone(), cab, d) }
                }
            });
            i = y.fin;
            continue;
        }
        v.append(&mut c.ops[i as usize]);
        i += 1;
    }
    if z.para.is_some() {
        cierra(&mut v, fin, &mut m);
    }
    Ok(v)
}
