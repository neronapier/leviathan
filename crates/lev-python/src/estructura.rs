//! De grafo de flujo a sentencias estructuradas.

use crate::ast::*;
use crate::exec::*;
use crate::grafo::*;
use crate::instr::*;
use crate::marshal::Valor;
use crate::patron;
use crate::verifica;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub enum T {
    Fin,
    Salta(B),
    Cond { e: E, si: bool, salto: B, cae: B },
    Para { asinc: bool, iter: E, cuerpo: B, salida: B },
    Intenta { cuerpo: B, man: B, r: usize, con: Option<(E, bool)> },
    /// Sujeto, casos (patrón, guarda, cuerpo) y continuación si ninguno coincide.
    Match { sujeto: E, casos: Vec<(Patron, Option<E>, B)>, resto: Option<B> },
}

impl T {
    pub fn sucs(&self) -> Vec<B> {
        match self {
            T::Fin => vec![],
            T::Salta(a) => vec![*a],
            T::Cond { salto, cae, .. } => vec![*cae, *salto],
            T::Para { cuerpo, salida, .. } => vec![*cuerpo, *salida],
            T::Intenta { cuerpo, man, .. } => vec![*cuerpo, *man],
            T::Match { casos, resto, .. } => casos.iter().map(|c| c.2).chain(*resto).collect(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Nodo {
    pub st: Vec<St>,
    pub t: T,
    pub linea: u32,
    /// Pasó por la ejecución simbólica.
    hecho: bool,
}

#[derive(Clone, Copy, Default)]
struct Ctx {
    sig: Option<B>,
    cont: Option<B>,
    romp: Option<B>,
    hondo: u32,
}

#[derive(Clone, Debug)]
enum Bucle_ {
    Para,
    /// Destino dentro del bucle y salida.
    Mientras(B, B),
    Infinito,
}

struct Lazo {
    tipo: Bucle_,
    dentro: HashSet<B>,
    sigue: Option<B>,
}

const HONDO: u32 = 1500;

pub struct Est<'a, 'g> {
    g: &'g mut Grafo<'a>,
    nodos: Vec<Nodo>,
    rupturas: Vec<(B, B)>,
    lazos: HashMap<B, Lazo>,
    hijos: Vec<Vec<B>>,
    fusion: Vec<bool>,
    rpo: Vec<usize>,
    avance: Vec<Vec<B>>,
    emitido: Vec<bool>,
    /// Algún camino cuenta con que este nodo vaya a continuación.
    pedido: Vec<bool>,
    salidas: HashSet<(B, B)>,
    /// Módulos y clases no admiten `return`.
    modulo: bool,
    /// Pares (try, else, continuación) en los que el cuerpo y los `except` siguen por sitios distintos.
    separados: HashMap<B, (B, B)>,
    separa: bool,
    /// Busca la salida de un bucle más allá de los cuerpos protegidos que no vuelven a él.
    protege: bool,
    /// Nodos que aún se pueden repetir cuando no hay otra forma de escribir un salto.
    dup: u32,
    copia: bool,
    /// Excepciones en curso al entrar en cada nodo.
    prof: Vec<u32>,
}

/// Analiza el grafo desde su entrada con la pila dada.
pub fn estructura(g: &mut Grafo, pila: Vec<V>, modulo: bool) -> R<Vec<St>> {
    let n = g.b.len();
    let mut e = Est {
        g,
        nodos: vec![Nodo { st: vec![], t: T::Fin, linea: 0, hecho: false }; n],
        rupturas: vec![],
        lazos: HashMap::new(),
        hijos: vec![],
        fusion: vec![],
        rpo: vec![],
        avance: vec![],
        emitido: vec![],
        pedido: vec![],
        salidas: HashSet::new(),
        modulo,
        separados: HashMap::new(),
        separa: true,
        protege: true,
        dup: 0,
        copia: false,
        prof: vec![],
    };
    e.ejecuta(pila)?;
    e.prof = verifica::profundidad(e.g, &e.nodos);
    let prof = e.prof.clone();
    e.salta_vacios();
    let copia = e.nodos.clone();
    // Cada estrategia resuelve ambigüedades del grafo de otra manera; vale la primera cuyo
    // resultado recorre las mismas sentencias que el original.
    let mut fallo = None;
    for (separa, protege, dup) in [(true, true, 0), (false, true, 0), (true, false, 0), (false, false, 0), (true, true, 24), (true, false, 24), (false, false, 24)] {
        (e.separa, e.protege, e.dup, e.copia) = (separa, protege, dup, dup > 0);
        let r = e.analiza().and_then(|_| e.todo()).and_then(|r| verifica::equivale(e.g, &copia, &prof, &r).map(|_| r));
        match r {
            Ok(r) => return Ok(r),
            Err(x) => fallo = fallo.or(Some(x)),
        }
        e.nodos.clone_from(&copia);
        e.lazos.clear();
        e.separados.clear();
    }
    Err(fallo.unwrap_or_default())
}

/// Recorrido en postorden inverso.
fn orden_inverso(entrada: B, n: usize, sucs: &dyn Fn(B) -> Vec<B>) -> Vec<B> {
    let mut visto = vec![false; n];
    let mut post = vec![];
    let mut pila: Vec<(B, Vec<B>)> = vec![(entrada, sucs(entrada))];
    visto[entrada] = true;
    while let Some((k, s)) = pila.last_mut() {
        // Se visita antes el último sucesor para que el primero quede delante en el orden.
        if let Some(x) = s.pop() {
            if !std::mem::replace(&mut visto[x], true) {
                pila.push((x, sucs(x)));
            }
        } else {
            post.push(*k);
            pila.pop();
        }
    }
    post.reverse();
    post
}

/// Dominadores inmediatos (Cooper, Harvey y Kennedy).
fn dominadores(orden: &[B], n: usize, sucs: &dyn Fn(B) -> Vec<B>) -> Vec<usize> {
    let mut num = vec![usize::MAX; n];
    for (i, &k) in orden.iter().enumerate() {
        num[k] = i;
    }
    let mut preds: Vec<Vec<B>> = vec![vec![]; n];
    for &k in orden {
        for s in sucs(k) {
            preds[s].push(k);
        }
    }
    let mut id = vec![usize::MAX; n];
    let Some(&raiz) = orden.first() else { return id };
    id[raiz] = raiz;
    let mut cambio = true;
    while cambio {
        cambio = false;
        for &k in &orden[1..] {
            let mut nuevo = usize::MAX;
            for &p in &preds[k] {
                if id[p] == usize::MAX {
                    continue;
                }
                if nuevo == usize::MAX {
                    nuevo = p;
                    continue;
                }
                let (mut a, mut b) = (p, nuevo);
                while a != b {
                    while num[a] > num[b] {
                        a = id[a];
                    }
                    while num[b] > num[a] {
                        b = id[b];
                    }
                }
                nuevo = a;
            }
            if nuevo != usize::MAX && id[k] != nuevo {
                id[k] = nuevo;
                cambio = true;
            }
        }
    }
    id
}

pub fn exc(k: u8) -> E {
    marca(Marca::Exc(k))
}

impl Est<'_, '_> {
    fn todo(&mut self) -> R<Vec<St>> {
        let r = self.emite(self.g.entrada, Ctx::default())?;
        for k in 0..self.nodos.len() {
            if self.nodos[k].hecho && !self.emitido[k] && self.rpo[k] != usize::MAX && !self.nodos[k].st.is_empty() {
                return Err("quedó código sin estructurar".into());
            }
        }
        Ok(r)
    }

    // ------------------------------------------------------------------
    // Ejecución simbólica de todos los bloques

    fn nuevo_nodo(&mut self, b: Bloque) -> B {
        self.g.b.push(b);
        self.nodos.push(Nodo { st: vec![], t: T::Fin, linea: 0, hecho: false });
        self.g.b.len() - 1
    }

    fn ejecuta(&mut self, pila: Vec<V>) -> R<()> {
        let mut pilas: HashMap<B, Vec<V>> = HashMap::new();
        pilas.insert(self.g.entrada, pila);
        let mut cola = vec![self.g.entrada];
        while let Some(k) = cola.pop() {
            if self.nodos[k].hecho {
                continue;
            }
            let Some(p) = pilas.remove(&k) else { continue };
            for (s, q) in self.ejecuta_nodo(k, p)?.into_iter().rev() {
                if !self.nodos[s].hecho {
                    pilas.entry(s).or_insert(q);
                    cola.push(s);
                }
            }
        }
        Ok(())
    }

    fn ejecuta_nodo(&mut self, k: B, pila: Vec<V>) -> R<Vec<(B, Vec<V>)>> {
        self.nodos[k].hecho = true;
        let ins = self.g.b[k].ins.clone();
        let t = self.g.b[k].t.clone();
        self.nodos[k].linea = ins.iter().map(|i| i.linea()).find(|l| *l != 0).unwrap_or(0);
        if let Some(i) = patron::empieza(self.g, &pila, &ins, &t) {
            return self.nodo_match(k, pila, i);
        }
        let mut ej = Ej::nuevo(self.g.codigos, self.g.ver, pila);
        ej.modo = self.g.modo;
        let mut rompe = 0u32;
        for i in 0..ins.len() {
            let bucle = ej.pila.last().filter(|v| matches!(&*v.e, Expr::Marca(Marca::Iter(..)))).map_or(0, |v| v.bucle);
            ej.corre(&ins[i..=i])?;
            if ins[i].op == Op::Pop && bucle != 0 {
                // Se abandona un bucle: `break`, salvo que solo se prepare un return.
                let resto = &ins[i + 1..];
                if resto.is_empty() {
                    rompe = bucle;
                    continue;
                }
                let gemelo = self.gemelo(resto, k);
                let retorno = resto.iter().all(|x| matches!(x.op, Op::Pop | Op::Swap(_) | Op::Rot(_) | Op::PopExcept | Op::Const(_) | Op::Ret | Op::PopFinally(_)))
                    && resto.last().is_some_and(|x| x.op == Op::Ret);
                if gemelo.is_none() && (retorno || matches!(resto[0].op, Op::Pop | Op::Swap(_))) {
                    continue;
                }
                let destino = match gemelo {
                    Some(g) => g,
                    None => {
                        let b = Bloque { ins: resto.to_vec(), t: t.clone(), ord: self.g.b[k].ord + i as u32, ..self.g.b[k].clone() };
                        self.nuevo_nodo(b)
                    }
                };
                ej.acabado()?;
                self.rupturas.push((bucle as usize - 1, destino));
                self.nodos[k].st = ej.sal;
                self.nodos[k].t = T::Salta(destino);
                return Ok(vec![(destino, ej.pila)]);
            }
        }
        let (t, sig) = match t {
            Term::Fin => (T::Fin, vec![]),
            Term::Salta(s) => {
                if rompe != 0 {
                    self.rupturas.push((rompe as usize - 1, s));
                }
                (T::Salta(s), vec![(s, ej.pila.clone())])
            }
            Term::Cond { si, salto, cae, ks, kc } => {
                if ks || kc {
                    return Err("cortocircuito no reconocido".into());
                }
                let v = ej.pila.pop().ok_or("condición sin valor")?;
                if v.cad {
                    return Err("comparación encadenada incompleta".into());
                }
                if ej.pila.iter().any(plana) || v.d != 0 {
                    return Err("bifurcación dentro de una expresión no reconocida".into());
                }
                let p = ej.pila.clone();
                if let Expr::Marca(Marca::Suprime) = &*v.e {
                    let d = if si { salto } else { cae };
                    (T::Salta(d), vec![(d, p)])
                } else {
                    if let Expr::Marca(m) = &*v.e {
                        if !matches!(m, Marca::CoincideExc(..)) {
                            return Err("condición sobre un valor interno".into());
                        }
                    }
                    (T::Cond { e: v.e, si, salto, cae }, vec![(cae, p.clone()), (salto, p)])
                }
            }
            Term::Para { asinc, cuerpo, salida } => {
                let mut v = ej.pila.pop().ok_or("bucle sin iterador")?;
                let iter = match &*v.e {
                    Expr::Marca(Marca::Iter(x, a)) if *a == asinc => x.clone(),
                    Expr::Marca(_) => return Err("bucle sobre un valor extraño".into()),
                    _ => v.e.clone(),
                };
                let fuera = ej.pila.clone();
                v.e = marca(Marca::Iter(iter.clone(), asinc));
                v.bucle = k as u32 + 1;
                ej.pila.push(v);
                ej.mete(marca(Marca::ElemFor));
                (T::Para { asinc, iter, cuerpo, salida }, vec![(cuerpo, ej.pila.clone()), (salida, fuera)])
            }
            Term::Intenta { cuerpo, man, r } => {
                let reg = self.g.reg[r].clone();
                let mut p = ej.pila.clone();
                let mut con = None;
                if reg.tipo == Tipo::Con {
                    con = p.iter().rev().find_map(|v| if let Expr::Marca(Marca::SalidaWith(x, a)) = &*v.e { Some((x.clone(), *a)) } else { None });
                    if con.is_none() || !matches!(p.last().map(|v| &*v.e), Some(Expr::Marca(Marca::ValorWith))) {
                        return Err("bloque with extraño".into());
                    }
                }
                if p.iter().any(plana) && !matches!(self.g.ver, 12..) {
                    return Err("bloque try dentro de una expresión".into());
                }
                let mut h = Ej::nuevo(self.g.codigos, self.g.ver, vec![]);
                match reg.prof {
                    Some(d) => {
                        if d as usize > p.len() {
                            return Err("profundidad de pila incoherente en un manejador".into());
                        }
                        p.truncate(d as usize);
                        h = Ej::nuevo(self.g.codigos, self.g.ver, p);
                        if reg.lasti {
                            h.mete(marca(Marca::Null));
                        }
                        h.mete(exc(0));
                    }
                    None => {
                        if reg.tipo == Tipo::Con {
                            p.pop();
                        }
                        h.pila = p;
                        h = Ej::nuevo(self.g.codigos, self.g.ver, h.pila);
                        for i in 0..6 {
                            h.mete(exc(i));
                        }
                    }
                }
                (T::Intenta { cuerpo, man, r, con }, vec![(cuerpo, ej.pila.clone()), (man, h.pila)])
            }
        };
        ej.acabado()?;
        self.nodos[k].st = ej.sal;
        self.nodos[k].t = t;
        Ok(sig)
    }

    /// Otro bloque con exactamente las mismas instrucciones y posiciones.
    fn gemelo(&self, ins: &[Ins], k: B) -> Option<B> {
        let igual = |b: &Bloque| b.t == Term::Fin && b.ins.len() == ins.len() && b.ins.iter().zip(ins).all(|(x, y)| x.op == y.op && (self.modulo || x.pos == y.pos && x.pos != 0));
        if self.g.b[k].t != Term::Fin {
            return None;
        }
        (0..self.g.b.len()).find(|&j| j != k && self.g.b[j].vivo && igual(&self.g.b[j]))
    }

    /// El bloque acaba un `except` y sigue tras él.
    fn sale(&self, k: B) -> bool {
        self.g.b[k].ins.last().is_some_and(|i| i.op == Op::PopExcept) && matches!(self.nodos[k].t, T::Salta(_))
    }

    /// Todos los finales implícitos de un mismo `finally` son el mismo punto.
    fn une_relanzos(&mut self) {
        for k in 0..self.nodos.len() {
            let T::Intenta { man, r, .. } = self.nodos[k].t else { continue };
            if self.g.reg[r].tipo != Tipo::Finalmente {
                continue;
            }
            let mut visto = HashSet::new();
            let mut cola = vec![man];
            let mut fin = None;
            while let Some(u) = cola.pop() {
                if !visto.insert(u) {
                    continue;
                }
                let sucs = match &self.nodos[u].t {
                    // El final de «ningún except coincide» no es el del finally.
                    T::Cond { e, si, salto, cae } if matches!(&**e, Expr::Marca(Marca::CoincideExc(..))) => {
                        let (va, no) = if *si { (*salto, *cae) } else { (*cae, *salto) };
                        if self.relanza(no) { vec![va] } else { vec![va, no] }
                    }
                    T::Intenta { cuerpo, r, .. } if self.g.reg[*r].tipo == Tipo::Finalmente => vec![*cuerpo],
                    t => t.sucs(),
                };
                let mut nuevo = self.nodos[u].t.clone();
                for s in sucs {
                    if !self.relanza(s) {
                        cola.push(s);
                        continue;
                    }
                    let f = *fin.get_or_insert(s);
                    let pon = |x: &mut B| {
                        if *x == s {
                            *x = f;
                        }
                    };
                    match &mut nuevo {
                        T::Fin => {}
                        T::Salta(a) => pon(a),
                        T::Cond { salto, cae, .. } => {
                            pon(salto);
                            pon(cae);
                        }
                        T::Para { cuerpo, salida, .. } => {
                            pon(cuerpo);
                            pon(salida);
                        }
                        T::Intenta { cuerpo, man, .. } => {
                            pon(cuerpo);
                            pon(man);
                        }
                        T::Match { casos, resto, .. } => {
                            casos.iter_mut().for_each(|c| pon(&mut c.2));
                            resto.iter_mut().for_each(pon);
                        }
                    }
                }
                self.nodos[u].t = nuevo;
            }
        }
    }

    /// Redirige las aristas a través de los nodos sin sentencias.
    fn salta_vacios(&mut self) {
        let n = self.nodos.len();
        // Cabezas de bucle: algún salto hacia atrás llega a ellas.
        let mut cabeza = vec![false; n];
        let orden = orden_inverso(self.g.entrada, n, &|k| self.nodos[k].t.sucs());
        let mut num = vec![0; n];
        orden.iter().enumerate().for_each(|(i, &k)| num[k] = i);
        for &k in &orden {
            for s in self.nodos[k].t.sucs() {
                cabeza[s] |= num[k] >= num[s];
            }
        }
        let dest: Vec<B> = (0..n)
            .map(|k| {
                let mut x = k;
                for _ in 0..n {
                    match self.nodos[x].t {
                        T::Salta(s) if self.nodos[x].hecho && self.nodos[x].st.is_empty() && !cabeza[x] => x = s,
                        _ => return x,
                    }
                }
                k
            })
            .collect();
        // Aristas que terminan un `except`.
        for k in (0..n).filter(|&k| self.nodos[k].hecho) {
            for mut a in self.nodos[k].t.sucs() {
                let d = dest[a];
                let mut sale = self.sale(k);
                while a != d && !sale {
                    sale = self.sale(a);
                    let T::Salta(s) = self.nodos[a].t else { break };
                    a = s;
                }
                if sale {
                    self.salidas.insert((k, d));
                }
            }
        }
        for k in 0..n {
            match &mut self.nodos[k].t {
                T::Fin => {}
                T::Salta(a) => *a = dest[*a],
                T::Cond { salto, cae, .. } => {
                    *salto = dest[*salto];
                    *cae = dest[*cae];
                }
                T::Para { cuerpo, salida, .. } => {
                    *cuerpo = dest[*cuerpo];
                    *salida = dest[*salida];
                }
                T::Intenta { cuerpo, man, r, .. } => {
                    *cuerpo = dest[*cuerpo];
                    if self.g.reg[*r].tipo == Tipo::Con {
                        *man = dest[*man];
                    }
                }
                T::Match { casos, resto, .. } => {
                    casos.iter_mut().for_each(|c| c.2 = dest[c.2]);
                    *resto = resto.map(|r| dest[r]);
                }
            }
        }
        self.une_relanzos();
        self.rupturas.iter_mut().for_each(|r| r.1 = dest[r.1]);
        self.g.entrada = dest[self.g.entrada];
    }

    fn nodo_match(&mut self, k: B, pila: Vec<V>, inicio: usize) -> R<Vec<(B, Vec<V>)>> {
        let ins = self.g.b[k].ins.clone();
        let mut ej = Ej::nuevo(self.g.codigos, self.g.ver, pila);
        ej.corre(&ins[..inicio])?;
        let s = ej.pila.pop().ok_or("match sin sujeto")?;
        if !plana(&s) || ej.pila.iter().any(plana) {
            return Err("match con sujeto extraño".into());
        }
        ej.acabado()?;
        self.nodos[k].st = ej.sal;
        let (casos, resto) = patron::casos(self.g, k, inicio)?;
        while self.nodos.len() < self.g.b.len() {
            self.nodos.push(Nodo { st: vec![], t: T::Fin, linea: 0, hecho: false });
        }
        let p = ej.pila;
        let sal = casos.iter().map(|c| (c.2, p.clone())).chain(resto.map(|r| (r, p.clone()))).collect();
        self.nodos[k].t = T::Match { sujeto: s.e, casos, resto };
        Ok(sal)
    }

    // ------------------------------------------------------------------
    // Bucles, continuaciones y árbol de dominadores

    fn analiza(&mut self) -> R<()> {
        let n = self.nodos.len();
        let mut suc: Vec<Vec<B>> = (0..n).map(|k| if self.nodos[k].hecho { self.nodos[k].t.sucs() } else { vec![] }).collect();
        let ent = self.g.entrada;
        let orden = orden_inverso(ent, n, &|k| suc[k].clone());
        let id = dominadores(&orden, n, &|k| suc[k].clone());
        let mut num = vec![usize::MAX; n];
        for (i, &k) in orden.iter().enumerate() {
            num[k] = i;
        }
        let domina = |a: B, mut b: B| {
            while num[b] > num[a] {
                b = id[b];
            }
            a == b
        };
        let mut preds: Vec<Vec<B>> = vec![vec![]; n];
        for &k in &orden {
            for &s in &suc[k] {
                preds[s].push(k);
            }
        }
        // Bucles naturales.
        for &h in &orden {
            let atras: Vec<B> = preds[h].iter().copied().filter(|&u| domina(h, u)).collect();
            let es_para = matches!(self.nodos[h].t, T::Para { .. });
            if atras.is_empty() && !es_para {
                continue;
            }
            let mut dentro = HashSet::from([h]);
            let mut cola = atras;
            while let Some(x) = cola.pop() {
                if dentro.insert(x) {
                    cola.extend(preds[x].iter().copied());
                }
            }
            let tipo = match &self.nodos[h].t {
                T::Para { .. } => Bucle_::Para,
                T::Cond { salto, cae, .. } if self.nodos[h].st.is_empty() && dentro.contains(salto) != dentro.contains(cae) && (self.g.b[h].mientras || self.g.b[h].nop == 0) => {
                    if dentro.contains(salto) {
                        Bucle_::Mientras(*salto, *cae)
                    } else {
                        Bucle_::Mientras(*cae, *salto)
                    }
                }
                _ => Bucle_::Infinito,
            };
            self.lazos.insert(h, Lazo { tipo, dentro, sigue: None });
        }
        // Código dominado por un manejador: su posición no refleja el orden del fuente.
        let mut frio = vec![false; n];
        let manes: Vec<B> = orden.iter().filter_map(|&k| match self.nodos[k].t {
            T::Intenta { man, r, .. } if self.g.reg[r].tipo != Tipo::Con => Some(man),
            _ => None,
        }).collect();
        for &k in &orden {
            frio[k] = k != ent && (frio[id[k]] || manes.contains(&k));
        }
        let alcanza = |a: B, b: B, suc: &[Vec<B>]| {
            let mut visto = HashSet::new();
            let mut cola = vec![a];
            while let Some(x) = cola.pop() {
                if x == b {
                    return true;
                }
                if visto.insert(x) {
                    cola.extend(suc[x].iter().copied().filter(|&s| num[s] > num[x]));
                }
            }
            false
        };
        // Nodos por los que se pasa después de `a`, sin entrar en el bucle `h`; las cabezas exteriores cortan.
        let tras = |a: B, h: B| {
            let mut visto = HashSet::new();
            let mut cola = vec![a];
            while let Some(x) = cola.pop() {
                if x != h && visto.insert(x) && !(domina(x, h)) {
                    cola.extend(suc[x].iter().copied());
                }
            }
            visto
        };
        // Dónde sigue la ejecución tras cada bucle.
        let cabezas: Vec<B> = orden.iter().copied().filter(|h| self.lazos.contains_key(h)).collect();
        for &h in &cabezas {
            let l = &self.lazos[&h];
            let sigue = match l.tipo {
                Bucle_::Para => {
                    let T::Para { salida, .. } = self.nodos[h].t else { continue };
                    let mut v: Vec<B> = self.rupturas.iter().filter(|r| r.0 == h && num[r.1] != usize::MAX).map(|r| r.1).collect();
                    v.sort();
                    v.dedup();
                    if v.is_empty() || v.contains(&salida) {
                        Some(salida)
                    } else {
                        // El destino común de los break; lo que queda en la salida es el else.
                        v.sort_by_key(|&x| (!alcanza(salida, x, &suc), std::cmp::Reverse(self.g.b[x].ord)));
                        Some(v[0])
                    }
                }
                _ => {
                    let mut v: Vec<B> = vec![];
                    // Los `break` de un manejador no forman parte del bucle natural.
                    let mut cola: Vec<B> = l.dentro.iter().filter_map(|&u| if let T::Intenta { man, .. } = self.nodos[u].t { Some(man) } else { None }).collect();
                    let propios = cola.clone();
                    // Un cuerpo protegido que solo sale del bucle tampoco: importa adónde va después.
                    let nivel = self.regiones(h);
                    let protegido = |s: B| self.protege && self.regiones(s) > nivel;
                    for &u in &l.dentro {
                        for &s in &suc[u] {
                            if l.dentro.contains(&s) || v.contains(&s) || manes.contains(&s) || self.relanza(s) {
                                continue;
                            }
                            if protegido(s) || !self.salidas.contains(&(u, s)) && propios.iter().any(|&m| domina(m, u)) {
                                cola.push(s);
                            } else {
                                v.push(s);
                            }
                        }
                    }
                    let mut visto = HashSet::new();
                    while let Some(u) = cola.pop() {
                        if l.dentro.contains(&u) || !visto.insert(u) {
                            continue;
                        }
                        for &s in &suc[u] {
                            let fuera = self.salidas.contains(&(u, s)) && self.prof[s] <= self.prof[h];
                            if protegido(s) || !(fuera || protegido(u)) {
                                cola.push(s);
                            } else if !l.dentro.contains(&s) && !v.contains(&s) && !(matches!(self.nodos[s].t, T::Fin) && preds[s].len() == 1 && preds[s][0] == u) {
                                v.push(s);
                            }
                        }
                    }
                    v.sort_by_key(|&s| (self.g.b[s].ord, s));
                    let tope = l.dentro.iter().filter(|&&x| !frio[x] || frio[h]).map(|&x| self.g.b[x].ord).max().unwrap_or(0);
                    // Desde dentro, saltar a la cabeza del bucle exterior es un `break`.
                    let exterior = v.iter().copied().find(|s| cabezas.contains(s) && domina(*s, h));
                    if exterior.is_some() {
                        exterior
                    } else if let Bucle_::Mientras(_, x) = l.tipo {
                        // Punto común de la salida normal y las demás: si no es la propia salida, esta es un else.
                        let otro = if v.iter().any(|&s| s != x && alcanza(s, x, &suc)) {
                            None
                        } else {
                            let sx = tras(x, h);
                            v.iter().filter(|&&s| s != x).find_map(|&s| tras(s, h).into_iter().filter(|j| sx.contains(j)).min_by_key(|&j| (num[j] < num[h], num[j])))
                        };
                        let lejos = || v.iter().copied().find(|&s| s != x && self.g.b[s].ord > self.g.b[x].ord && self.g.b[x].ord > tope && !(self.nodos[s].st.len() == 1 && matches!(self.nodos[s].t, T::Fin) && self.nodos[s].linea == 0));
                        Some(otro.or_else(lejos).unwrap_or(x))
                    } else if let Some(j) = {
                        // Varias salidas con código propio: el destino es donde se juntan.
                        let w: Vec<HashSet<B>> = v.iter().map(|&s| tras(s, h)).filter(|t| t.iter().any(|&j| t.len() > 1 && domina(j, h) || preds[j].iter().any(|p| !t.contains(p) && !l.dentro.contains(p)))).collect();
                        let mut c: Vec<B> = if w.len() > 1 { w[0].iter().copied().filter(|j| w.iter().all(|t| t.contains(j))).collect() } else { vec![] };
                        c.sort_by_key(|&j| (num[j] < num[h], num[j]));
                        c.first().copied()
                    } {
                        Some(j)
                    } else {
                        v.iter().copied().filter(|&s| self.g.b[s].ord > tope).max_by_key(|&s| (preds[s].iter().filter(|p| l.dentro.contains(p)).count(), std::cmp::Reverse(self.g.b[s].ord)))
                    }
                }
            };
            if let Some(l) = self.lazos.get_mut(&h) {
                l.sigue = sigue;
            }
        }
        let mut separados = HashMap::new();
        // Aristas virtuales: sitúan el código posterior fuera de los bucles y bloques protegidos.
        let mut virt: Vec<(B, B)> = cabezas.iter().filter_map(|h| self.lazos[h].sigue.map(|s| (*h, s))).collect();
        for &k in &orden {
            let T::Intenta { r, .. } = self.nodos[k].t else { continue };
            if self.g.reg[r].tipo == Tipo::Limpieza {
                continue;
            }
            let mut w: Vec<B> = vec![];
            for &u in &orden {
                if !self.g.contiene(self.g.b[u].ctx, r) || !domina(k, u) {
                    continue;
                }
                let ss = match self.nodos[u].t {
                    T::Intenta { cuerpo, .. } => vec![cuerpo],
                    ref t => t.sucs(),
                };
                for s in ss {
                    if self.g.contiene(self.g.b[s].ctx, r) || w.contains(&s) {
                        continue;
                    }
                    let ajeno = cabezas.iter().any(|&h| domina(h, k) && (h == s || self.lazos[&h].sigue == Some(s) && (self.lazos[&h].dentro.contains(&k) || self.rupturas.contains(&(h, s)))));
                    if !ajeno {
                        w.push(s);
                    }
                }
            }
            // El código que sigue a la salida de un `except` va detrás del try.
            if matches!(self.g.reg[r].tipo, Tipo::Excepto | Tipo::Grupo) && (w.is_empty() || self.separa && w.len() == 1) {
                let T::Intenta { man, .. } = self.nodos[k].t else { continue };
                let mut z: Vec<B> = vec![];
                for &u in &orden {
                    if !domina(man, u) {
                        continue;
                    }
                    for s in self.nodos[u].t.sucs().iter().filter(|s| self.salidas.contains(&(u, **s))) {
                        let interior = manes.iter().any(|&m| m != man && domina(man, m) && domina(m, u));
                        let ajeno = cabezas.iter().any(|&h| domina(h, k) && (h == *s || self.lazos[&h].sigue == Some(*s)));
                        if !interior && !ajeno && !z.contains(s) {
                            z.push(*s);
                        }
                    }
                }
                let cte = |s: B| matches!(self.nodos[s].t, T::Fin) && matches!(&self.nodos[s].st[..], [St { s: Sent::Return(Some(v)), .. }] if matches!(&**v, Expr::Const(_)));
                if z.len() == 1 && w.is_empty() {
                    virt.push((k, z[0]));
                } else if z.len() == 1 && !cte(z[0]) && !alcanza(w[0], z[0], &suc) && !alcanza(z[0], w[0], &suc) {
                    // Lo que hay tras POP_EXCEPT ya no está dentro del manejador: el cuerpo sigue en un else.
                    separados.insert(k, (w[0], z[0]));
                    virt.push((k, w[0]));
                    virt.push((k, z[0]));
                    continue;
                }
            }
            let corto = |s: B| matches!(self.nodos[s].t, T::Fin) && preds[s].len() == 1 && matches!(&self.nodos[s].st[..], [St { s: Sent::Return(Some(v)), .. }] if matches!(&**v, Expr::Const(_))) && !self.implicito(s, &orden);
            let largos = w.iter().filter(|&&s| !corto(s)).count();
            let con = self.g.reg[r].tipo == Tipo::Con;
            let total = w.len();
            // De varios `return` constantes, el último en el fuente puede ir detrás.
            for s in w {
                if corto(s) && (largos > 0 || total > 1 || con) {
                    continue;
                }
                virt.push((k, s));
            }
        }
        // Un `if` cuya otra rama no continúa: lo que hay tras ella va detrás del `if`.
        for &a in &orden {
            let T::Salta(b) = self.nodos[a].t else { continue };
            if !self.g.b[b].barrera || preds[b].len() != 1 || num[b] <= num[a] {
                continue;
            }
            let (oa, ob) = (self.g.b[a].ord, self.g.b[b].ord);
            let mut k = a;
            let mut mejor = None;
            while k != ent {
                let hijo = k;
                k = id[k];
                if self.lazos.contains_key(&hijo) || self.g.b[k].ctx != self.g.b[b].ctx {
                    break;
                }
                if let T::Cond { salto, cae, .. } = self.nodos[k].t {
                    let otra = if domina(salto, a) { cae } else { salto };
                    let o = self.g.b[otra].ord;
                    if o > oa && o < ob && !manes.contains(&k) {
                        mejor = Some(k);
                    }
                }
            }
            if let Some(k) = mejor {
                virt.push((k, b));
            }
        }
        self.separados = separados;
        for (a, b) in virt {
            suc[a].push(b);
        }
        let orden = orden_inverso(ent, n, &|k| suc[k].clone());
        let id = dominadores(&orden, n, &|k| suc[k].clone());
        self.rpo = vec![usize::MAX; n];
        for (i, &k) in orden.iter().enumerate() {
            self.rpo[k] = i;
        }
        let mut entradas = vec![0u32; n];
        for &k in &orden {
            for &s in &suc[k] {
                if self.rpo[s] > self.rpo[k] {
                    entradas[s] += 1;
                }
            }
        }
        self.fusion = entradas.iter().map(|&x| x > 1).collect();
        self.hijos = vec![vec![]; n];
        for &k in orden.iter().skip(1) {
            self.hijos[id[k]].push(k);
        }
        self.avance = suc;
        self.emitido = vec![false; n];
        self.pedido = vec![false; n];
        Ok(())
    }

    /// `return None` añadido por el compilador: lleva la posición de otra sentencia.
    fn implicito(&self, k: B, orden: &[B]) -> bool {
        let [Ins { op: Op::Const(c), pos, .. }, Ins { op: Op::Ret, pos: p2, .. }] = &self.g.b[k].ins[..] else { return false };
        if **c == Expr::Const(Valor::Nada) && self.g.ver < 11 {
            // Solo hay líneas: la salida de un `with` conserva la del propio `with`.
            return orden.iter().any(|&j| self.g.b[j].ins.last().is_some_and(|i| matches!(i.op, Op::AntesWith(_)) && i.pos == *pos));
        }
        **c == Expr::Const(Valor::Nada)
            && pos == p2
            && (*pos == 0 || orden.iter().any(|&j| self.g.b[j].ins.iter().any(|i| i.pos == *pos && !matches!(i.op, Op::Const(_) | Op::Ret))))
    }

    /// Bloques protegidos que rodean un nodo.
    fn regiones(&self, k: B) -> usize {
        let mut c = self.g.b[k].ctx;
        let mut n = 0;
        while c != 0 {
            n += usize::from(self.g.reg[self.g.ctxs[c].1].tipo != Tipo::Limpieza);
            c = self.g.ctxs[c].0;
        }
        n
    }

    /// Relanzamiento implícito cuando ningún `except` coincide.
    fn relanza(&self, k: B) -> bool {
        matches!(self.nodos[k].t, T::Fin) && self.nodos[k].st.is_empty()
    }

    fn alcanza(&self, a: B, b: B) -> bool {
        let mut visto = HashSet::new();
        let mut cola = vec![a];
        while let Some(x) = cola.pop() {
            if x == b {
                return true;
            }
            if self.rpo[x] <= self.rpo[b] && visto.insert(x) {
                cola.extend(self.avance[x].iter().copied().filter(|&s| self.rpo[s] > self.rpo[x]));
            }
        }
        false
    }

    // ------------------------------------------------------------------
    // Emisión

    /// Código al que lleva una arista.
    fn rama(&mut self, t: B, c: Ctx) -> R<Vec<St>> {
        if c.sig == Some(t) {
            self.pedido[t] = true;
            return Ok(vec![]);
        }
        if c.cont == Some(t) {
            return Ok(vec![st(0, Sent::Continue)]);
        }
        if c.romp == Some(t) {
            return Ok(vec![st(0, Sent::Break)]);
        }
        if !self.fusion[t] && !self.emitido[t] {
            return self.emite(t, c);
        }
        // Final breve compartido: se repite.
        if matches!(self.nodos[t].t, T::Fin) && self.nodos[t].st.len() <= 3 && !self.nodos[t].st.is_empty() {
            self.emitido[t] = true;
            return Ok(self.nodos[t].st.clone());
        }
        if self.dup > 0 {
            return self.emite(t, c);
        }
        Err("salto no estructurable".into())
    }

    fn emite(&mut self, x: B, mut c: Ctx) -> R<Vec<St>> {
        c.hondo += 1;
        if c.hondo > HONDO {
            return Err("anidamiento excesivo".into());
        }

        if std::mem::replace(&mut self.emitido[x], true) {
            if self.dup > 0 {
                self.dup -= 1;
            } else {
                return Err("salto no estructurable (código repetido)".into());
            }
        }
        let mut ys: Vec<B> = self.hijos[x].iter().copied().filter(|&h| self.fusion[h]).collect();
        ys.sort_by_key(|&h| self.rpo[h]);
        let lazo = self.lazos.get(&x).filter(|l| !matches!(l.tipo, Bucle_::Para)).map(|l| (l.tipo.clone(), l.sigue));
        let mut out;
        if let Some((tipo, sigue)) = lazo {
            // Lo que cuelga de la continuación va tras el bucle; el resto, dentro.
            let (fuera, dentro): (Vec<B>, Vec<B>) = ys.into_iter().partition(|&y| sigue.is_some_and(|s| y == s || self.rpo[s] > self.rpo[x] && self.alcanza(s, y)));
            let ci = Ctx { sig: Some(x), cont: Some(x), romp: sigue, hondo: c.hondo };
            let cf = Ctx { sig: fuera.first().copied().or(c.sig), ..c };
            let l = self.nodos[x].linea;
            out = match tipo {
                Bucle_::Mientras(cuerpo, salida) => {
                    let T::Cond { e, si, salto, .. } = self.nodos[x].t.clone() else { return Err("bucle while extraño".into()) };
                    if !dentro.is_empty() {
                        return Err("bucle while con ramas compartidas".into());
                    }
                    let prueba = if (salto == cuerpo) == si { e } else { niega(&e) };
                    let b = self.rama(cuerpo, ci)?;
                    let sino = if sigue != Some(salida) { self.rama(salida, Ctx { sig: sigue, ..c })? } else { vec![] };
                    vec![st(l, Sent::Mientras(prueba, b, sino))]
                }
                _ => {
                    let b = self.con_fusiones(x, &dentro, ci)?;
                    vec![st(l, Sent::Mientras(constante(Valor::Si), b, vec![]))]
                }
            };
            if let Some(s) = sigue {
                out.extend(self.rama(s, cf)?);
            }
            self.cola(&mut out, &fuera, c)?;
            return Ok(out);
        }
        out = self.con_fusiones(x, &ys, c)?;
        Ok(out)
    }

    /// Emite los nodos de fusión `ys` uno tras otro.
    fn cola(&mut self, out: &mut Vec<St>, ys: &[B], c: Ctx) -> R<()> {
        for (i, &y) in ys.iter().enumerate() {
            let sig = ys.get(i + 1).copied().or(c.sig);
            if self.emitido[y] && self.copia && !self.pedido[y] {
                continue;
            }
            if self.emitido[y] && matches!(self.nodos[y].t, T::Fin) {
                // Final breve ya repetido en cada rama que lo usa.
                if self.pedido[y] {
                    out.extend(self.nodos[y].st.clone());
                }
                continue;
            }
            out.extend(self.emite(y, Ctx { sig, ..c })?);
        }
        Ok(())
    }

    fn con_fusiones(&mut self, x: B, ys: &[B], c: Ctx) -> R<Vec<St>> {
        let mut ys = ys.to_vec();
        let mut sino = None;
        // Cláusula else de un try: solo se llega a ella desde el cuerpo.
        if let (T::Intenta { man, r, .. }, Some(&w)) = (&self.nodos[x].t, ys.first()) {
            let (man, r) = (*man, *r);
            if let Some(&(y, z)) = self.separados.get(&x) {
                if !ys.contains(&y) || !ys.contains(&z) {
                    return Err("else de un try fuera de lugar".into());
                }
                ys.retain(|&s| s != y);
                sino = Some(y);
            } else if matches!(self.g.reg[r].tipo, Tipo::Excepto | Tipo::Grupo) && !self.alcanza(man, w) {
                let sig = ys.get(1).copied().or(c.sig);
                let sigue = sig.is_some_and(|s| self.llega(man, s));
                let antes = (9..=10).contains(&self.g.ver) && self.g.ver == 10 && self.g.b[w].ord < self.g.b[man].ord;
                if sigue && (sig != c.cont || antes) || antes {
                    sino = Some(w);
                    ys.remove(0);
                }
            }
        }
        let ci = Ctx { sig: ys.first().copied().or(c.sig), ..c };
        let mut out = self.nodo(x, ci, sino)?;
        self.cola(&mut out, &ys, c)?;
        Ok(out)
    }

    /// ¿El flujo que sale de `a` llega a `b`, aunque sea por un salto hacia atrás?
    fn llega(&self, a: B, b: B) -> bool {
        let mut visto = HashSet::new();
        let mut cola = vec![a];
        while let Some(x) = cola.pop() {
            if visto.insert(x) {
                for &s in &self.avance[x] {
                    if s == b {
                        return true;
                    }
                    if self.rpo[s] > self.rpo[x] {
                        cola.push(s);
                    }
                }
            }
        }
        false
    }

    fn nodo(&mut self, x: B, c: Ctx, sino: Option<B>) -> R<Vec<St>> {
        let mut out = std::mem::take(&mut self.nodos[x].st);
        if self.copia || matches!(self.nodos[x].t, T::Fin) {
            self.nodos[x].st = out.clone();
        }
        let l = self.g.b[x].ins.last().map_or(0, |i| i.linea()).max(self.nodos[x].linea);
        match self.nodos[x].t.clone() {
            T::Fin => {}
            T::Salta(b) => out.extend(self.rama(b, c)?),
            T::Cond { e, si, salto, cae } => {
                if let Expr::Marca(_) = &*e {
                    return Err("comparación de excepción fuera de lugar".into());
                }
                let a = self.rama(cae, c)?;
                let b = self.rama(salto, c)?;
                self.condicional(&mut out, l, e, si, a, b, c.sig == Some(cae) && c.cont == Some(cae));
            }
            T::Para { asinc, iter, cuerpo, salida } => {
                let sigue = self.lazos.get(&x).and_then(|l| l.sigue).unwrap_or(salida);
                let mut b = self.rama(cuerpo, Ctx { sig: Some(x), cont: Some(x), romp: Some(sigue), hondo: c.hondo })?;
                if !matches!(b.first().map(|s| &s.s), Some(Sent::DestinoFor(_))) {
                    return Err("bucle for sin destino".into());
                }
                let Sent::DestinoFor(d) = b.remove(0).s else { return Err("bucle for sin destino".into()) };
                let otro = if sigue != salida { self.rama(salida, Ctx { sig: Some(sigue), ..c })? } else { vec![] };
                out.push(st(l, Sent::Para(asinc, d, iter, b, otro)));
                out.extend(self.rama(sigue, c)?);
            }
            T::Intenta { cuerpo, man, r, con } => match self.g.reg[r].tipo {
                Tipo::Limpieza => {
                    self.emitido[man] = true;
                    out.extend(self.rama(cuerpo, c)?);
                }
                Tipo::Con => {
                    // Tras el with se llega al mismo sitio que si se suprime la excepción.
                    let d = man;
                    let sig = if self.fusion[d] || c.sig == Some(d) || c.cont == Some(d) || c.romp == Some(d) { Some(d) } else { None };
                    let mut b = self.rama(cuerpo, Ctx { sig, ..c })?;
                    let mut v = None;
                    if let Some(St { s: Sent::DestinoWith(t), .. }) = b.first() {
                        v = Some(t.clone());
                        b.remove(0);
                    }
                    let Some((e, asinc)) = con else { return Err("with sin gestor".into()) };
                    out.push(st(l, Sent::Con(asinc, vec![(e, v)], b)));
                    out.extend(self.rama(man, c)?);
                }
                Tipo::Finalmente => {
                    let b = self.rama(cuerpo, c)?;
                    let f = self.emite(man, Ctx { sig: None, ..c })?;
                    out.push(st(l, Sent::Intenta { cuerpo: b, manejadores: vec![], grupo: false, sino: vec![], fin: f }));
                }
                Tipo::Excepto | Tipo::Grupo => {
                    let cb = Ctx { sig: sino.or(c.sig), ..c };
                    let b = self.rama(cuerpo, cb)?;
                    let m = self.manejadores(man, c)?;
                    let s = match sino {
                        Some(w) => self.emite(w, c)?,
                        None => vec![],
                    };
                    out.push(st(l, Sent::Intenta { cuerpo: b, manejadores: m, grupo: self.g.reg[r].tipo == Tipo::Grupo, sino: s, fin: vec![] }));
                }
            },
            T::Match { sujeto, casos, resto } => {
                let mut v = vec![];
                for (p, g, b) in casos {
                    let cuerpo = self.rama(b, c)?;
                    v.push(Caso { patron: p, guarda: g, cuerpo });
                }
                let mut cola = match resto {
                    Some(r) => self.rama(r, c)?,
                    None => vec![],
                };
                if !cola.is_empty() && !v.iter().all(|c| self.termina(&c.cuerpo)) {
                    v.push(Caso { patron: Patron::Todo, guarda: None, cuerpo: std::mem::take(&mut cola) });
                }
                out.push(st(l, Sent::Match(sujeto, v)));
                out.extend(cola);
            }
        }
        Ok(out)
    }

    fn manejadores(&mut self, man: B, c: Ctx) -> R<Vec<Manejador>> {
        let mut v = vec![];
        let mut h = man;
        loop {
            if v.len() > 10_000 {
                return Err("demasiados manejadores".into());
            }
            if self.fusion[h] {
                return Err("manejador compartido".into());
            }
            if let T::Cond { e, si, salto, cae } = self.nodos[h].t.clone() {
                if let (Expr::Marca(Marca::CoincideExc(t, _)), true) = (&*e, self.nodos[h].st.is_empty()) {
                    self.emitido[h] = true;
                    let (va, no) = if si { (salto, cae) } else { (cae, salto) };
                    let mut b = self.rama(va, c)?;
                    let mut nombre = None;
                    if let Some(St { s: Sent::NombreExc(t), .. }) = b.first() {
                        nombre = Some(t.clone());
                        b.remove(0);
                    }
                    v.push(Manejador { tipo: Some(t.clone()), nombre, cuerpo: b });
                    if matches!(self.nodos[no].t, T::Fin) && self.nodos[no].st.is_empty() {
                        self.emitido[no] = true;
                        return Ok(v);
                    }
                    h = no;
                    continue;
                }
            }
            let b = self.emite(h, c)?;
            v.push(Manejador { tipo: None, nombre: None, cuerpo: b });
            return Ok(v);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn condicional(&self, out: &mut Vec<St>, l: u32, e: E, si: bool, a: Vec<St>, b: Vec<St>, vuelve: bool) {
        let ca = if si { niega(&e) } else { e.clone() };
        if b.is_empty() {
            if let [St { s: Sent::Raise(Some(x), None), .. }] = &a[..] {
                let msg = match &**x {
                    Expr::ErrorAsercion => Some(None),
                    Expr::Llamada(f, v) if **f == Expr::ErrorAsercion => match &v[..] {
                        [Arg::Pos(m)] => Some(Some(m.clone())),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(m) = msg {
                    out.push(st(l, Sent::Assert(if si { e } else { niega(&e) }, m)));
                    return;
                }
            }
            out.push(st(l, Sent::Si(ca, a, vec![])));
            return;
        }
        if a.is_empty() {
            if si && vuelve {
                out.push(st(l, Sent::Si(e, b, vec![])));
            } else if vuelve {
                out.push(st(l, Sent::Si(e, vec![st(0, Sent::Continue)], vec![])));
                out.extend(b);
            } else {
                out.push(st(l, Sent::Si(ca, vec![], b)));
            }
            return;
        }
        if self.termina(&a) {
            let aser = matches!(&a[..], [St { s: Sent::Raise(Some(_), None), .. }]);
            if aser {
                // Puede ser un assert seguido de más código.
                let mut v = vec![];
                self.condicional(&mut v, l, e, si, a, vec![], vuelve);
                out.extend(v);
            } else {
                out.push(st(l, Sent::Si(ca, a, vec![])));
            }
            out.extend(b);
        } else {
            out.push(st(l, Sent::Si(ca, a, b)));
        }
    }

    fn termina(&self, v: &[St]) -> bool {
        match v.last().map(|s| &s.s) {
            Some(Sent::Return(Some(x))) => !self.modulo || !matches!(&**x, Expr::Const(Valor::Nada)),
            Some(Sent::Raise(..) | Sent::Continue | Sent::Break) => true,
            Some(Sent::Match(_, c)) => c.last().is_some_and(|k| k.patron == Patron::Todo && k.guarda.is_none()) && c.iter().all(|k| self.termina(&k.cuerpo)),
            Some(Sent::Si(_, a, b)) => !b.is_empty() && self.termina(a) && self.termina(b),
            _ => false,
        }
    }
}

// ----------------------------------------------------------------------
// Comprensiones

/// Convierte los bucles anidados del cuerpo de una comprensión.
pub fn comprension(tipo: TipoComp, sts: &[St]) -> R<Expr> {
    let mut bucles: Vec<Bucle> = vec![];
    let mut v: Vec<St> = sts.to_vec();
    loop {
        while v.len() > 1 && matches!(v.last().map(|s| &s.s), Some(Sent::Continue)) {
            v.pop();
        }
        let Some(primero) = v.first().cloned() else { return Err("comprensión vacía".into()) };
        match primero.s {
            Sent::Para(asinc, destino, iter, cuerpo, sino) if v.len() == 1 && sino.is_empty() => {
                bucles.push(Bucle { destino, iter, asinc, cond: vec![] });
                v = cuerpo;
            }
            Sent::Si(c, a, b) => {
                let u = bucles.last_mut().ok_or("comprensión con condición sin bucle")?;
                let salta = a.is_empty() || matches!(&a[..], [St { s: Sent::Continue, .. }]);
                if salta && (b.is_empty() != (v.len() == 1)) {
                    u.cond.push(niega(&c));
                    let mut r = b;
                    r.extend(v.drain(1..));
                    v = r;
                } else if b.is_empty() && v.len() == 1 {
                    u.cond.push(c);
                    v = a;
                } else {
                    return Err("comprensión con ramas".into());
                }
            }
            Sent::Agrega(a, b) if v.len() == 1 && !bucles.is_empty() && tipo != TipoComp::Gen => return Ok(Expr::Comp(tipo, a, b, bucles)),
            Sent::Expr(x) if v.len() == 1 && !bucles.is_empty() && tipo == TipoComp::Gen => match &*x {
                Expr::Yield(Some(a)) => return Ok(Expr::Comp(tipo, a.clone(), None, bucles)),
                _ => return Err("generador sin yield".into()),
            },
            _ => return Err("comprensión con sentencias".into()),
        }
    }
}

/// Sustituye los bucles de las comprensiones incrustadas (≥3.12) por su expresión.
pub fn incrustadas(g: &mut Grafo) -> R<()> {
    if g.ver < 12 {
        return Ok(());
    }
    loop {
        let mut cand: Option<(B, B, TipoComp)> = None;
        for p in g.vivos() {
            let l = g.b[p].ins.len();
            let Term::Salta(f) = g.b[p].t else { continue };
            if l < 2 || !matches!(g.b[f].t, Term::Para { .. }) || !g.b[f].ins.is_empty() || g.b[p].ins[l - 1].op != Op::Swap(2) {
                continue;
            }
            let t = match g.b[p].ins[l - 2].op {
                Op::Lista(0) => TipoComp::Lista,
                Op::Conj(0) => TipoComp::Conjunto,
                Op::Mapa(0) => TipoComp::Dicc,
                _ => continue,
            };
            // Primero las más interiores, que aparecen después.
            if cand.is_none_or(|c| g.b[c.1].ord < g.b[f].ord) {
                cand = Some((p, f, t));
            }
        }
        let Some((p, f, tipo)) = cand else { return Ok(()) };
        let Term::Para { salida, asinc, .. } = g.b[f].t else { return Ok(()) };
        let mut sub = g.recorta(f, salida);
        let mut ej = Ej::nuevo(g.codigos, g.ver, vec![]);
        ej.mete(marca(Marca::Acum(tipo)));
        ej.mete(marca(Marca::Iter(nombre(&".0".into()), asinc)));
        let sts = estructura(&mut sub, ej.pila, false)?;
        let c = comprension(tipo, &sts)?;
        let l = g.b[p].ins.len();
        g.b[p].ins.truncate(l - 2);
        let pos = g.b[p].ins.last().map_or(0, |i| i.pos);
        g.b[p].ins.push(Ins { op: Op::Comp(e(c)), pos, desp: 0, h: 0, vacia: false });
        g.b[p].t = Term::Salta(salida);
        g.poda();
        g.reduce();
    }
}

impl<'a> Grafo<'a> {
    /// Subgrafo alcanzable desde `f`, con `fin` convertido en un final vacío.
    pub fn recorta(&self, f: B, fin: B) -> Grafo<'a> {
        let mut mapa: HashMap<B, B> = HashMap::new();
        let mut orden = vec![];
        let mut cola = vec![f, fin];
        while let Some(k) = cola.pop() {
            if mapa.contains_key(&k) {
                continue;
            }
            mapa.insert(k, orden.len());
            orden.push(k);
            if k != fin {
                cola.extend(self.b[k].t.sucs());
            }
        }
        let mut b: Vec<Bloque> = orden.iter().map(|&k| self.b[k].clone()).collect();
        for (i, x) in b.iter_mut().enumerate() {
            if orden[i] == fin {
                x.ins.clear();
                x.t = Term::Fin;
            }
            x.t.cambia(&mut |s| mapa.get(&s).copied().unwrap_or(0));
        }
        let entrada = mapa.get(&f).copied().unwrap_or(0);
        Grafo { codigos: self.codigos, ver: self.ver, b, reg: self.reg.clone(), ctxs: self.ctxs.clone(), entrada, modo: self.modo, conserva: HashSet::new() }
    }
}
