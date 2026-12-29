//! Grafo de flujo de una función: construcción, regiones de excepción y reducción de expresiones.

use crate::ast::*;
use crate::exec::*;
use crate::instr::*;
use crate::marshal::{Codigo, Valor};
use std::collections::{HashMap, HashSet};

pub type B = usize;

#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    /// El bloque acaba en return, raise o relanzamiento.
    Fin,
    Salta(B),
    /// `si`: salta cuando es verdadero. `ks`/`kc`: el valor se conserva al saltar / al caer.
    Cond { si: bool, salto: B, cae: B, ks: bool, kc: bool },
    Para { asinc: bool, cuerpo: B, salida: B },
    Intenta { cuerpo: B, man: B, r: usize },
}

impl Term {
    pub fn sucs(&self) -> Vec<B> {
        match self {
            Term::Fin => vec![],
            Term::Salta(a) => vec![*a],
            Term::Cond { salto, cae, .. } => vec![*cae, *salto],
            Term::Para { cuerpo, salida, .. } => vec![*cuerpo, *salida],
            Term::Intenta { cuerpo, man, .. } => vec![*cuerpo, *man],
        }
    }
    pub fn cambia(&mut self, f: &mut dyn FnMut(B) -> B) {
        match self {
            Term::Fin => {}
            Term::Salta(a) => *a = f(*a),
            Term::Cond { salto, cae, .. } => {
                *salto = f(*salto);
                *cae = f(*cae);
            }
            Term::Para { cuerpo, salida, .. } => {
                *cuerpo = f(*cuerpo);
                *salida = f(*salida);
            }
            Term::Intenta { cuerpo, man, .. } => {
                *cuerpo = f(*cuerpo);
                *man = f(*man);
            }
        }
    }
    /// Destinos (verdadero, falso) de una condición.
    pub fn verdad(&self) -> Option<(B, B)> {
        match self {
            Term::Cond { si: true, salto, cae, .. } => Some((*salto, *cae)),
            Term::Cond { si: false, salto, cae, .. } => Some((*cae, *salto)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Bloque {
    pub ins: Vec<Ins>,
    pub t: Term,
    pub ctx: usize,
    /// Orden en el bytecode original.
    pub ord: u32,
    pub vivo: bool,
    /// Prueba de un `while` confirmada por su copia al final del bucle.
    pub mientras: bool,
    /// No se une a lo anterior: prueba de un `while` o código posterior a un `except`.
    pub barrera: bool,
    /// Termina en un salto escrito en el bytecode, no por caída.
    pub salto: bool,
    /// Línea propia de una instrucción vacía justo antes del bloque (`while True:`).
    pub nop: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tipo {
    Excepto,
    Grupo,
    Finalmente,
    Con,
    Limpieza,
}

#[derive(Clone, Debug)]
pub struct Region {
    pub man: B,
    pub prof: Option<u32>,
    pub lasti: bool,
    pub tipo: Tipo,
}

#[derive(Clone)]
pub struct Grafo<'a> {
    pub codigos: &'a [Codigo],
    pub ver: u8,
    pub b: Vec<Bloque>,
    pub reg: Vec<Region>,
    /// Contextos: (padre, región). El 0 es la raíz.
    pub ctxs: Vec<(usize, usize)>,
    pub entrada: B,
    pub modo: Modo,
    /// Bloques que reciben un valor conservado por un cortocircuito pendiente de reducir.
    pub conserva: HashSet<B>,
}

impl<'a> Grafo<'a> {
    pub fn construye(codigos: &'a [Codigo], ver: u8, p: Prog) -> R<Grafo<'a>> {
        let n = p.ins.len();
        let mut g = Grafo { codigos, ver, b: vec![], reg: vec![], ctxs: vec![(0, usize::MAX)], entrada: 0, modo: Modo::Normal, conserva: HashSet::new() };
        // Contexto de cada manejador (≥3.11).
        let mut ctx_h: Vec<usize> = vec![0; p.manej.len() + 1];
        if ver >= 11 {
            for k in 1..=p.manej.len() {
                let mut camino = vec![];
                let mut h = k;
                while h != 0 && ctx_h[h] == 0 {
                    if camino.contains(&h) {
                        return Err("tabla de excepciones circular".into());
                    }
                    camino.push(h);
                    h = p.ins[p.manej[h - 1].destino as usize].h as usize;
                }
                let mut c = ctx_h[h];
                for h in camino.into_iter().rev() {
                    g.ctxs.push((c, h - 1));
                    c = g.ctxs.len() - 1;
                    ctx_h[h] = c;
                }
            }
        }
        // Primera instrucción efectiva a partir de cada posición.
        let mut efec = vec![n; n + 1];
        for i in (0..n).rev() {
            efec[i] = if p.ins[i].op == Op::Nop { efec[i + 1] } else { i };
        }
        let mut nops = vec![0u32; n];
        for i in 1..n {
            let (a, b) = (&p.ins[i - 1], &p.ins[i]);
            if b.op != Op::Nop && a.op == Op::Nop && a.vacia && a.linea() != 0 && a.linea() != b.linea() {
                nops[i] = a.linea();
            }
        }
        let mut lider = vec![false; n + 1];
        let corta = |op: &Op| op.destino().is_some() || matches!(op, Op::Ret | Op::Raise(_) | Op::Reraise | Op::PopBlock);
        lider[efec[0]] = true;
        let mut previo = 0u32;
        for i in 0..n {
            let x = &p.ins[i];
            if x.op == Op::Nop {
                continue;
            }
            if let Some(d) = x.op.destino() {
                lider[efec[d as usize]] = true;
            }
            if corta(&x.op) {
                lider[efec[i + 1]] = true;
            }
            if x.op == Op::PopExcept && !matches!(p.ins.get(i + 1).map(|y| &y.op), Some(Op::Swap(_) | Op::Rot(_) | Op::Pop | Op::Ret | Op::PopExcept)) {
                lider[efec[i + 1]] = true;
            }
            if matches!(x.op, Op::ParaIter(..)) || x.h != previo {
                lider[i] = true;
            }
            previo = x.h;
        }
        for m in &p.manej {
            lider[efec[m.destino as usize]] = true;
        }
        let mut de: Vec<B> = vec![usize::MAX; n + 1];
        for i in 0..n {
            if lider[i] && p.ins[i].op != Op::Nop {
                de[i] = g.b.len();
                g.b.push(Bloque { ins: vec![], t: Term::Fin, ctx: ctx_h.get(p.ins[i].h as usize).copied().unwrap_or(0), ord: i as u32, vivo: true, mientras: false, barrera: false, salto: false, nop: nops[i] });
            }
        }
        let bl = |i: usize| -> R<B> { de.get(efec[i.min(n)]).copied().filter(|b| *b != usize::MAX).ok_or_else(|| "el código continúa tras su final".to_string()) };
        if g.b.is_empty() {
            return Err("función sin instrucciones".into());
        }
        g.entrada = bl(0)?;
        if ver >= 11 {
            for m in &p.manej {
                g.reg.push(Region { man: bl(m.destino as usize)?, prof: Some(m.prof), lasti: m.lasti, tipo: Tipo::Finalmente });
            }
        }
        // Contenido y final de cada bloque.
        let mut cierra = HashSet::new();
        let mut abre: HashMap<B, (B, bool)> = HashMap::new();
        for k in 0..g.b.len() {
            let ini = g.b[k].ord as usize;
            let mut i = ini;
            let mut v = vec![];
            let t = loop {
                if i >= n {
                    // Solo es un error si el bloque es alcanzable; se comprueba después.
                    v.push(Ins { op: Op::Raro("<fin del código>".into()), pos: 0, desp: 0, h: 0, vacia: false });
                    break Term::Fin;
                }
                let x = &p.ins[i];
                if i > ini && lider[i] && x.op != Op::Nop {
                    break Term::Salta(bl(i)?);
                }
                i += 1;
                match &x.op {
                    Op::Nop => {}
                    Op::Salta(d) => {
                        g.b[k].salto = true;
                        break Term::Salta(bl(*d as usize)?);
                    }
                    Op::PopSalta(d) => {
                        v.push(Ins { op: Op::Pop, ..x.clone() });
                        break Term::Salta(bl(*d as usize)?);
                    }
                    Op::SiSalta(si, d) => {
                        // COPY 1; POP_JUMP_IF_x: el valor sigue en la pila por ambos caminos.
                        let dup = ver >= 12 && v.last().is_some_and(|y: &Ins| y.op == Op::Dup(1));
                        if dup {
                            v.pop();
                        }
                        break Term::Cond { si: *si, salto: bl(*d as usize)?, cae: bl(i)?, ks: dup, kc: dup };
                    }
                    Op::SaltaConserva(si, d) => break Term::Cond { si: *si, salto: bl(*d as usize)?, cae: bl(i)?, ks: true, kc: false },
                    Op::ParaIter(a, d) => break Term::Para { asinc: *a, cuerpo: bl(i)?, salida: bl(*d as usize)? },
                    Op::SetupFin(d) | Op::SetupWith(d) => {
                        abre.insert(k, (bl(*d as usize)?, matches!(x.op, Op::SetupWith(_))));
                        break Term::Salta(bl(i)?);
                    }
                    Op::PopBlock => {
                        cierra.insert(k);
                        break Term::Salta(bl(i)?);
                    }
                    Op::Ret | Op::Raise(_) | Op::Reraise => {
                        v.push(x.clone());
                        break Term::Fin;
                    }
                    Op::Send(_) | Op::CallFinally(_) => {
                        v.push(Ins { op: Op::Raro("SEND".into()), ..x.clone() });
                        break Term::Fin;
                    }
                    _ => v.push(x.clone()),
                }
            };
            g.b[k].ins = v;
            g.b[k].t = t;
        }
        if ver <= 10 {
            g.contextos_bloques(&abre, &cierra)?;
        } else {
            // Los saltos sueltos quedan fuera de las tablas de excepciones: no cuentan como salida.
            g.poda();
            g.nodos_intenta()?;
        }
        g.poda();
        Ok(g)
    }

    /// ≤3.10: sigue la pila de bloques (SETUP_* / POP_BLOCK).
    fn contextos_bloques(&mut self, abre: &HashMap<B, (B, bool)>, cierra: &HashSet<B>) -> R<()> {
        let n = self.b.len();
        let mut visto = vec![false; n];
        let mut cola = vec![(self.entrada, 0usize)];
        while let Some((k, c)) = cola.pop() {
            if visto[k] {
                if self.b[k].ctx != c {
                    return Err("pila de bloques incoherente".into());
                }
                continue;
            }
            visto[k] = true;
            self.b[k].ctx = c;
            if let Some(&(man, _)) = abre.get(&k) {
                let r = self.reg.len();
                self.reg.push(Region { man, prof: None, lasti: false, tipo: Tipo::Finalmente });
                self.ctxs.push((c, r));
                let dentro = self.ctxs.len() - 1;
                let Term::Salta(cuerpo) = self.b[k].t else { return Err("bloque de excepciones extraño".into()) };
                self.b[k].t = Term::Intenta { cuerpo, man, r };
                cola.push((man, c));
                cola.push((cuerpo, dentro));
                // Cuerpo compartido con otro contexto: se detectará como incoherente.
            } else {
                let sal = if cierra.contains(&k) {
                    if c == 0 {
                        return Err("POP_BLOCK sin bloque".into());
                    }
                    self.ctxs[c].0
                } else {
                    c
                };
                for s in self.b[k].t.sucs().into_iter().rev() {
                    cola.push((s, sal));
                }
            }
        }
        Ok(())
    }

    pub fn contiene(&self, mut c: usize, r: usize) -> bool {
        while c != 0 {
            if self.ctxs[c].1 == r {
                return true;
            }
            c = self.ctxs[c].0;
        }
        false
    }
    fn cadena(&self, mut c: usize) -> Vec<usize> {
        let mut v = vec![];
        while c != 0 {
            v.push(c);
            c = self.ctxs[c].0;
        }
        v.reverse();
        v
    }

    /// ≥3.11: inserta un nodo explícito donde el flujo entra en cada región protegida.
    fn nodos_intenta(&mut self) -> R<()> {
        let mut nodo: HashMap<(usize, B), B> = HashMap::new();
        let mut cola = vec![];
        let e = self.entrada;
        self.entrada = self.entra(0, e, &mut nodo, &mut cola);
        let mut visto = HashSet::new();
        cola.push(self.entrada);
        cola.push(e);
        while let Some(k) = cola.pop() {
            if !visto.insert(k) {
                continue;
            }
            let c = self.b[k].ctx;
            let mut t = self.b[k].t.clone();
            if let Term::Intenta { cuerpo, man, .. } = &mut t {
                cola.push(*cuerpo);
                let m = *man;
                *man = self.entra(c, m, &mut nodo, &mut cola);
                cola.push(m);
                cola.push(*man);
            } else {
                t.cambia(&mut |s| {
                    let d = self.entra(c, s, &mut nodo, &mut cola);
                    cola.push(s);
                    cola.push(d);
                    d
                });
            }
            self.b[k].t = t;
            if self.b.len() > 4_000_000 {
                return Err("demasiadas regiones de excepción".into());
            }
        }
        Ok(())
    }

    fn entra(&mut self, desde: usize, v: B, nodo: &mut HashMap<(usize, B), B>, cola: &mut Vec<B>) -> B {
        let origen: HashSet<usize> = self.cadena(desde).into_iter().collect();
        let mut dest = v;
        for c in self.cadena(self.b[v].ctx).into_iter().rev() {
            if origen.contains(&c) {
                break;
            }
            let (padre, r) = self.ctxs[c];
            dest = match nodo.get(&(c, dest)) {
                Some(&x) => x,
                None => {
                    let man = self.reg[r].man;
                    let ord = self.b[v].ord;
                    self.b.push(Bloque { ins: vec![], t: Term::Intenta { cuerpo: dest, man, r }, ctx: padre, ord, vivo: true, mientras: false, barrera: false, salto: false, nop: 0 });
                    nodo.insert((c, dest), self.b.len() - 1);
                    cola.push(self.b.len() - 1);
                    self.b.len() - 1
                }
            };
        }
        dest
    }

    /// Marca los bloques inalcanzables y salta los vacíos.
    pub fn poda(&mut self) {
        let n = self.b.len();
        let mut dest: Vec<B> = (0..n).collect();
        for k in 0..n {
            let mut x = k;
            let mut pasos = 0;
            while self.b[x].ins.is_empty() && !self.b[x].mientras {
                match self.b[x].t {
                    Term::Salta(s) if s != x && pasos < n => x = s,
                    _ => break,
                }
                pasos += 1;
            }
            // Ciclo de bloques vacíos (`while True: pass`): se deja como está.
            dest[k] = if pasos >= n { k } else { x };
        }
        for k in 0..n {
            let mut t = self.b[k].t.clone();
            t.cambia(&mut |s| dest[s]);
            self.b[k].t = t;
        }
        self.entrada = dest[self.entrada];
        let mut visto = vec![false; n];
        let mut cola = vec![self.entrada];
        while let Some(k) = cola.pop() {
            if !std::mem::replace(&mut visto[k], true) {
                cola.extend(self.b[k].t.sucs());
            }
        }
        for k in 0..n {
            self.b[k].vivo = visto[k];
        }
    }

    pub fn entradas(&self) -> Vec<u32> {
        let mut v = vec![0; self.b.len()];
        v[self.entrada] += 1;
        for b in self.b.iter().filter(|b| b.vivo) {
            for s in b.t.sucs() {
                v[s] += 1;
            }
        }
        v
    }

    pub fn vivos(&self) -> Vec<B> {
        let mut v: Vec<B> = (0..self.b.len()).filter(|&k| self.b[k].vivo).collect();
        v.sort_by_key(|&k| (self.b[k].ord, k));
        v
    }

    fn op(&self, b: B, i: usize) -> Option<&Op> {
        self.b[b].ins.get(i).map(|x| &x.op)
    }

    pub fn clasifica(&mut self) -> R<()> {
        for r in 0..self.reg.len() {
            let h = self.reg[r].man;
            if !self.b.iter().any(|b| b.vivo && matches!(b.t, Term::Intenta { r: q, .. } if q == r)) {
                continue;
            }
            // El manejador puede empezar dentro de otra región.
            let mut h0 = h;
            while let (true, Term::Intenta { cuerpo, .. }) = (self.b[h0].ins.is_empty(), &self.b[h0].t) {
                h0 = *cuerpo;
            }
            let v11 = self.ver >= 11;
            let k = usize::from(v11);
            let limpia = |s: &Self| {
                matches!((s.op(h0, 0), s.op(h0, 1), s.op(h0, 2), s.op(h0, 3)), (Some(Op::Const(c)), Some(Op::Guarda(_, a)), Some(Op::Borra(_, b)), Some(Op::Reraise)) if a == b && **c == Expr::Const(Valor::Nada))
            };
            self.reg[r].tipo = if (!v11 || self.op(h0, 0) != Some(&Op::PushExc)) && limpia(self) {
                Tipo::Limpieza
            } else if v11 && self.op(h0, 0) != Some(&Op::PushExc) {
                return Err("manejador de excepciones desconocido".into());
            } else if self.op(h0, k) == Some(&Op::WithExcept) {
                Tipo::Con
            } else if self.op(h0, k) == Some(&Op::Pop) && (v11 || self.op(h0, 1) == Some(&Op::Pop) && self.op(h0, 2) == Some(&Op::Pop)) {
                Tipo::Excepto
            } else {
                // Busca la comparación con el tipo sin entrar en otros manejadores.
                let mut visto = HashSet::new();
                let mut cola = vec![h0];
                let mut t = Tipo::Finalmente;
                while let Some(x) = cola.pop() {
                    if !visto.insert(x) {
                        continue;
                    }
                    if self.b[x].ins.iter().any(|i| i.op == Op::ExcCoincide) {
                        t = Tipo::Excepto;
                        break;
                    }
                    if self.b[x].ins.iter().any(|i| i.op == Op::EgCoincide) {
                        t = Tipo::Grupo;
                        break;
                    }
                    match self.b[x].t {
                        Term::Intenta { cuerpo, .. } => cola.push(cuerpo),
                        ref t => cola.extend(t.sucs()),
                    }
                }
                t
            };
        }
        Ok(())
    }

    // ------------------------------------------------------------------
    // Copias de los bloques finally

    pub fn quita_finally(&mut self) -> R<()> {
        if self.ver == 8 {
            return Ok(());
        }
        let hondo = |g: &Self, r: usize| g.ctxs.iter().position(|c| c.1 == r).map_or(0, |c| g.cadena(c).len());
        let mut orden: Vec<usize> = (0..self.reg.len()).filter(|&r| matches!(self.reg[r].tipo, Tipo::Finalmente | Tipo::Limpieza)).collect();
        orden.sort_by_key(|&r| std::cmp::Reverse(hondo(self, r)));
        for r in orden {
            // Aristas que salen de la región.
            let mut salidas: Vec<B> = vec![];
            for k in 0..self.b.len() {
                if self.b[k].vivo && self.contiene(self.b[k].ctx, r) {
                    let normales = match self.b[k].t {
                        Term::Intenta { cuerpo, .. } => vec![cuerpo],
                        ref t => t.sucs(),
                    };
                    for s in normales {
                        if !self.contiene(self.b[s].ctx, r) && !salidas.contains(&s) {
                            salidas.push(s);
                        }
                    }
                }
            }
            for v in salidas {
                let nuevo = if self.reg[r].tipo == Tipo::Limpieza { self.sin_limpieza(v) } else { self.tras_copia(v, r)? };
                let Some(nuevo) = nuevo else { continue };
                for k in 0..self.b.len() {
                    if self.b[k].vivo && self.contiene(self.b[k].ctx, r) {
                        let mut t = self.b[k].t.clone();
                        match &mut t {
                            Term::Intenta { cuerpo, .. } => {
                                if *cuerpo == v {
                                    *cuerpo = nuevo;
                                }
                            }
                            t => t.cambia(&mut |s| if s == v { nuevo } else { s }),
                        }
                        self.b[k].t = t;
                    }
                }
            }
            self.poda();
        }
        Ok(())
    }

    /// Quita `e = None; del e` a la salida de un `except … as e`.
    fn sin_limpieza(&mut self, v: B) -> Option<B> {
        let ins = &self.b[v].ins;
        let mut i = 0;
        while matches!(ins.get(i).map(|x| &x.op), Some(Op::Swap(_) | Op::Rot(_) | Op::PopExcept)) {
            i += 1;
        }
        match (self.op(v, i), self.op(v, i + 1), self.op(v, i + 2)) {
            (Some(Op::Const(_)), Some(Op::Guarda(_, a)), Some(Op::Borra(_, b))) if a == b => {}
            // La limpieza puede ocupar un bloque propio tras POP_EXCEPT.
            _ => {
                if let Term::Salta(s) = self.b[v].t {
                    if i == ins.len() && i > 0 {
                        let s2 = self.sin_limpieza(s)?;
                        let mut c = self.b[v].clone();
                        c.t = Term::Salta(s2);
                        self.b.push(c);
                        return Some(self.b.len() - 1);
                    }
                }
                return None;
            }
        }
        let mut c = self.b[v].clone();
        c.ins.drain(i..i + 3);
        self.b.push(c);
        Some(self.b.len() - 1)
    }

    /// Empareja la copia normal de un `finally` con la del manejador y devuelve dónde continúa.
    fn tras_copia(&mut self, v: B, r: usize) -> R<Option<B>> {
        let h = self.reg[r].man;
        let mut cola = vec![(v, 0usize, h, 0usize, false)];
        let mut visto = HashSet::new();
        let mut conts: Vec<(B, usize)> = vec![];
        let limite = 200_000;
        let mut pasos = 0;
        while let Some((mut nb, mut ni, mut hb, mut hi, interno)) = cola.pop() {
            loop {
                pasos += 1;
                if pasos > limite {
                    return Err("bloque finally demasiado complejo".into());
                }
                let hop = self.op(hb, hi).cloned();
                if hop == Some(Op::PushExc) {
                    hi += 1;
                    if self.op(nb, ni) == Some(&Op::PushExc) {
                        ni += 1;
                    }
                    continue;
                }
                if hop == Some(Op::Reraise) {
                    // Final de un manejador anidado dentro del propio finally.
                    if interno && self.op(nb, ni) == Some(&Op::Reraise) {
                        break;
                    }
                    if !conts.contains(&(nb, ni)) {
                        conts.push((nb, ni));
                    }
                    break;
                }
                if hi >= self.b[hb].ins.len() {
                    if let Term::Salta(x) = self.b[hb].t {
                        hb = x;
                        hi = 0;
                        if !visto.insert((nb, ni, hb, hi)) {
                            break;
                        }
                        continue;
                    }
                }
                if ni >= self.b[nb].ins.len() {
                    if let Term::Salta(x) = self.b[nb].t {
                        nb = x;
                        ni = 0;
                        if !visto.insert((nb, ni, hb, hi)) {
                            break;
                        }
                        continue;
                    }
                }
                let nop = self.op(nb, ni).cloned();
                let libre = |o: &Option<Op>| matches!(o, Some(Op::Swap(_) | Op::Rot(_) | Op::PopExcept | Op::Pop | Op::PopFinally(_)));
                match (&nop, &hop) {
                    (Some(a), Some(b)) if a == b => {
                        ni += 1;
                        hi += 1;
                    }
                    (None, None) => {
                        let (tn, th) = (self.b[nb].t.clone(), self.b[hb].t.clone());
                        let pares = match (&tn, &th) {
                            (Term::Fin, Term::Fin) => vec![],
                            (Term::Cond { ks, kc, .. }, Term::Cond { ks: k2, kc: c2, .. }) if ks == k2 && kc == c2 => {
                                let (Some(a), Some(b)) = (tn.verdad(), th.verdad()) else { break };
                                vec![(a.0, b.0, interno), (a.1, b.1, interno)]
                            }
                            (Term::Para { asinc: a, cuerpo: c, salida: s }, Term::Para { asinc: a2, cuerpo: c2, salida: s2 }) if a == a2 => vec![(*c, *c2, interno), (*s, *s2, interno)],
                            (Term::Intenta { cuerpo: c, man: m, .. }, Term::Intenta { cuerpo: c2, man: m2, .. }) => vec![(*c, *c2, interno), (*m, *m2, true)],
                            _ => return Err("copia de un bloque finally no reconocida".into()),
                        };
                        for (a, b, k) in pares {
                            if visto.insert((a, 0, b, 0)) {
                                cola.push((a, 0, b, 0, k));
                            }
                        }
                        break;
                    }
                    _ if libre(&hop) => hi += 1,
                    _ if libre(&nop) => ni += 1,
                    _ => return Err("copia de un bloque finally no reconocida".into()),
                }
            }
        }
        // Todas las continuaciones deben ser la misma, o copias del mismo final.
        let mut norm: Vec<(B, usize)> = vec![];
        for (mut b, mut i) in conts {
            while i >= self.b[b].ins.len() {
                match self.b[b].t {
                    Term::Salta(x) if x != b => {
                        b = x;
                        i = 0;
                    }
                    _ => break,
                }
            }
            if !norm.contains(&(b, i)) {
                norm.push((b, i));
            }
        }
        let Some(&(b, i)) = norm.first() else {
            // El finally nunca termina con normalidad: la salida queda cortada.
            self.b.push(Bloque { ins: vec![], t: Term::Fin, ctx: self.ctx_padre(r), ord: self.b[v].ord, vivo: true, mientras: false, barrera: false, salto: false, nop: 0 });
            return Ok(Some(self.b.len() - 1));
        };
        let igual = |a: (B, usize), c: (B, usize)| {
            let (x, y) = (&self.b[a.0], &self.b[c.0]);
            x.t == Term::Fin && y.t == Term::Fin && x.ins[a.1..].iter().map(|k| &k.op).eq(y.ins[c.1..].iter().map(|k| &k.op))
        };
        if norm.iter().any(|&c| c != (b, i) && !igual((b, i), c)) {
            return Err("un bloque finally tiene varias continuaciones".into());
        }
        if i == 0 {
            return Ok(Some(b));
        }
        let mut resto = self.b[b].clone();
        resto.ins.drain(..i);
        self.b.push(resto);
        Ok(Some(self.b.len() - 1))
    }

    fn ctx_padre(&self, r: usize) -> usize {
        self.ctxs.iter().find(|c| c.1 == r).map_or(0, |c| c.0)
    }

    // ------------------------------------------------------------------

    /// Une las copias de un mismo final (mismas instrucciones y posición en el fuente) que duplica el
    /// compilador, aunque estén pegadas tras otro código. En módulos y clases (`sin_return`) todos los
    /// finales vacíos son el mismo.
    pub fn une_copias(&mut self, sin_return: bool) {
        let mut grupos: HashMap<(u64, usize), Vec<B>> = HashMap::new();
        for k in self.vivos() {
            let x = &self.b[k];
            let Some(u) = x.ins.last().filter(|u| matches!(u.op, Op::Ret | Op::Raise(_)) && x.t == Term::Fin) else { continue };
            let sin_return = sin_return && u.op == Op::Ret;
            if u.pos == 0 && !sin_return {
                continue;
            }
            let ctx = x.ctx;
            let l = grupos.entry((if sin_return { 0 } else { u.pos }, ctx)).or_default();
            let mut mejor = (0, 0);
            for (i, &r) in l.iter().enumerate() {
                let (p, q) = (&self.b[k].ins, &self.b[r].ins);
                let com = p.iter().rev().zip(q.iter().rev()).take(64).take_while(|(a, b)| a.op == b.op && (sin_return || a.pos == b.pos && a.pos != 0)).count();
                let c = (1..=com).rev().find(|&c| c > mejor.0 && self.completa(&p[p.len() - c..]));
                if let Some(c) = c {
                    mejor = (c, i);
                }
            }
            let (c, i) = mejor;
            if c == 0 {
                l.push(k);
                continue;
            }
            let r = l[i];
            let n = self.b[r].ins.len();
            let comun = if n == c {
                r
            } else {
                let mut b = self.b[r].clone();
                b.ord += (n - c) as u32;
                b.ins.drain(..n - c);
                self.b.push(b);
                let nuevo = self.b.len() - 1;
                self.b[r].ins.truncate(n - c);
                self.b[r].t = Term::Salta(nuevo);
                l[i] = nuevo;
                nuevo
            };
            let n = self.b[k].ins.len();
            self.b[k].ins.truncate(n - c);
            self.b[k].t = Term::Salta(comun);
        }
        self.poda();
    }

    /// Sentencias completas: se ejecutan sin nada previo en la pila.
    fn completa(&self, ins: &[Ins]) -> bool {
        let mut e = Ej::nuevo(self.codigos, self.ver, vec![]);
        e.modo = self.modo;
        e.corre(ins).is_ok() && e.acabado().is_ok() && e.pila.is_empty()
    }

    /// `any(…)`, `all(…)` y `tuple(…)` de un generador: 3.14 añade un camino rápido equivalente.
    pub fn quita_atajos(&mut self) {
        for k in 0..self.b.len() {
            let l = self.b[k].ins.len();
            if !self.b[k].vivo || l < 3 {
                continue;
            }
            let c = &self.b[k].ins[l - 3..];
            if c[0].op == Op::Dup(1) && c[2].op == Op::Cmp(OpCmp::Es) && matches!(&c[1].op, Op::Valor(v) if matches!(&**v, Expr::Interno(..))) {
                if let Some((_, f)) = self.b[k].t.verdad() {
                    self.b[k].ins.truncate(l - 3);
                    self.b[k].t = Term::Salta(f);
                }
            }
        }
        self.poda();
    }

    /// Un destino que solo se alcanza conservando el valor y empieza retirándolo equivale a no conservarlo.
    pub fn normaliza_conserva(&mut self) {
        let n = self.b.len();
        let mut con = vec![0u32; n];
        let mut tot = self.entradas();
        for b in self.b.iter().filter(|b| b.vivo) {
            if let Term::Cond { salto, cae, ks, kc, .. } = b.t {
                con[salto] += u32::from(ks);
                con[cae] += u32::from(kc);
            }
        }
        let mut quita = vec![false; n];
        // Destinos mixtos: una copia sin el POP para las aristas que conservan.
        let mut copia: HashMap<B, B> = HashMap::new();
        for k in 0..n {
            if con[k] > 0 && self.op(k, 0) == Some(&Op::Pop) {
                if tot[k] == con[k] {
                    quita[k] = true;
                } else {
                    let mut c = self.b[k].clone();
                    c.ins.remove(0);
                    self.b.push(c);
                    copia.insert(k, self.b.len() - 1);
                }
            }
        }
        tot.clear();
        for k in 0..n {
            if let Term::Cond { salto, cae, ks, kc, .. } = &mut self.b[k].t {
                for (d, c) in [(salto, ks), (cae, kc)] {
                    if *c && quita[*d] {
                        *c = false;
                    } else if let (true, Some(&x)) = (*c, copia.get(d)) {
                        *d = x;
                        *c = false;
                    }
                }
            }
        }
        for k in 0..n {
            if quita[k] {
                self.b[k].ins.remove(0);
            }
        }
        self.poda();
    }

    // ------------------------------------------------------------------
    // Reducción de expresiones con flujo interno

    fn pura(&self, b: B) -> Option<E> {
        self.pura_ins(&self.b[b].ins)
    }
    pub fn pura_ins(&self, ins: &[Ins]) -> Option<E> {
        if let [x] = ins {
            if let Op::Valor(e) | Op::Const(e) = &x.op {
                return Some(e.clone());
            }
        }
        let mut e = Ej::nuevo(self.codigos, self.ver, vec![]);
        e.pura = true;
        e.modo = self.modo;
        e.corre(ins).ok()?;
        e.acabado().ok()?;
        match &e.pila[..] {
            [v] if plana(v) && !v.cad && v.d == 0 => Some(v.e.clone()),
            _ => None,
        }
    }

    fn vuelve_none(&self, b: B) -> bool {
        let x = &self.b[b];
        x.t == Term::Fin && x.ins.len() == 2 && x.ins[1].op == Op::Ret && matches!(&x.ins[0].op, Op::Const(c) if **c == Expr::Const(Valor::Nada))
    }

    fn mata(&mut self, b: B, np: &mut [u32]) {
        let mut cola = vec![b];
        while let Some(b) = cola.pop() {
            if !std::mem::replace(&mut self.b[b].vivo, false) {
                continue;
            }
            for s in self.b[b].t.sucs() {
                np[s] = np[s].saturating_sub(1);
                if np[s] == 0 && self.b[s].vivo {
                    cola.push(s);
                }
            }
        }
    }

    /// Sustituye el final de `a` manteniendo la cuenta de entradas.
    fn pon_term(&mut self, a: B, t: Term, np: &mut [u32]) {
        for s in t.sucs() {
            np[s] += 1;
        }
        let v = std::mem::replace(&mut self.b[a].t, t);
        for s in v.sucs() {
            np[s] = np[s].saturating_sub(1);
            if np[s] == 0 && self.b[s].vivo {
                self.mata(s, np);
            }
        }
    }

    pub fn reduce(&mut self) {
        let mut np = self.entradas();
        // Un salto hacia delante a un bloque sin más entradas pasa por encima de otra rama.
        for a in 0..self.b.len() {
            if let (true, true, Term::Salta(b)) = (self.b[a].vivo, self.b[a].salto, &self.b[a].t) {
                let b = *b;
                if np[b] == 1 && self.b[b].ord > self.b[a].ord && self.b[a].ctx == self.b[b].ctx && !self.solo_devuelve(b) {
                    self.b[b].barrera = true;
                }
            }
        }
        let mut orden = self.vivos();
        orden.reverse();
        loop {
            let mut cambio = false;
            self.conserva.clear();
            for &a in &orden {
                if let Term::Cond { salto, cae, ks, kc, .. } = self.b[a].t {
                    if ks {
                        self.conserva.insert(salto);
                    }
                    if kc {
                        self.conserva.insert(cae);
                    }
                }
            }
            for &a in &orden {
                while self.b[a].vivo && self.paso_reduce(a, &mut np) {
                    cambio = true;
                }
            }
            if !cambio {
                break;
            }
            orden.retain(|&a| self.b[a].vivo);
        }
    }

    /// Bloque que solo reacomoda la pila y termina devolviendo un valor pendiente.
    fn solo_devuelve(&self, b: B) -> bool {
        let x = &self.b[b];
        let l = x.ins.len();
        x.t == Term::Fin
            && l > 0
            && x.ins[l - 1].op == Op::Ret
            && !(l > 1 && matches!(x.ins[l - 2].op, Op::Const(_)))
            && x.ins.iter().all(|i| {
                matches!(
                    i.op,
                    Op::Swap(_) | Op::Rot(_) | Op::PopExcept | Op::Pop | Op::Const(_) | Op::Dup(_) | Op::DupDos | Op::Null | Op::LlamaSimple(3) | Op::Llama(2 | 3) | Op::GetAwait | Op::YieldFrom | Op::PopFinally(_) | Op::Ret
                )
            })
    }

    /// `return` de una constante.
    fn devuelve_cte(&self, b: B) -> bool {
        matches!(&self.b[b].ins[..], [Ins { op: Op::Const(_), .. }, Ins { op: Op::Ret, .. }])
    }

    fn paso_reduce(&mut self, a: B, np: &mut Vec<u32>) -> bool {
        match self.b[a].t.clone() {
            Term::Salta(b) if b != a && b != self.entrada => {
                let sale = self.b[a].ins.last().is_some_and(|i| i.op == Op::PopExcept) && !self.solo_devuelve(b) && !self.devuelve_cte(b);
                let junta = np[b] == 1 && !sale && !self.b[b].barrera && !self.b[b].mientras && !self.b[a].mientras && (self.b[a].ctx == self.b[b].ctx || self.solo_devuelve(b));
                // Un `return` del valor pendiente en otro contexto se copia a cada origen.
                let copia = np[b] > 1 && !self.conserva.contains(&b) && self.b[a].ctx != self.b[b].ctx && self.solo_devuelve(b);
                if !junta && !copia {
                    return false;
                }
                let ins = if copia { self.b[b].ins.clone() } else { std::mem::take(&mut self.b[b].ins) };
                let t = self.b[b].t.clone();
                self.b[a].ins.extend(ins);
                self.pon_term(a, t, np);
                true
            }
            Term::Cond { ks, kc, .. } if ks && kc => false,
            Term::Cond { si, salto, cae, ks, kc } => {
                if salto == cae || self.b[a].mientras {
                    return false;
                }
                self.cadena_cmp(a, np) || if ks || kc { self.con_valor(a, si, if ks { (salto, cae) } else { (cae, salto) }, ks, np) } else { self.condicion(a, np) }
            }
            _ => false,
        }
    }

    fn sirve(&self, a: B, b: B, np: &[u32]) -> bool {
        b != a && np[b] == 1 && b != self.entrada && self.b[a].ctx == self.b[b].ctx && !self.b[b].mientras && !self.b[b].barrera
    }

    /// `x and …` / `x or …` como valor.
    fn con_valor(&mut self, a: B, si: bool, (j, b): (B, B), ks: bool, np: &mut [u32]) -> bool {
        let salta = if ks { si } else { !si };
        if !self.sirve(a, b, np) {
            return false;
        }
        let ok = match self.b[b].t {
            Term::Salta(x) => x == j,
            Term::Cond { si: s2, salto, ks: true, kc: false, .. } => salto == j && s2 == salta,
            _ => false,
        };
        if !ok {
            return false;
        }
        let Some(e) = self.pura(b) else { return false };
        let pos = self.b[b].ins[0].pos;
        let t = self.b[b].t.clone();
        self.b[a].ins.push(Ins { op: Op::ConBool(!salta, e, false), pos, desp: 0, h: 0, vacia: false });
        self.pon_term(a, t, np);
        true
    }

    fn condicion(&mut self, a: B, np: &mut Vec<u32>) -> bool {
        let ta = self.b[a].t.clone();
        let (Some((va, fa)), Term::Cond { si, salto, cae, .. }) = (ta.verdad(), &ta) else { return false };
        let (si, salto, cae) = (*si, *salto, *cae);
        let pseudo = |op: Op, pos: u64| Ins { op, pos, desp: 0, h: 0, vacia: false };
        // Cortocircuitos: uno de los destinos es la prueba siguiente.
        for (b, o, por_salto) in [(cae, salto, true), (salto, cae, false)] {
            if !self.sirve(a, b, np) {
                continue;
            }
            let tb = self.b[b].t.clone();
            let Term::Cond { si: sb, salto: jb, cae: cb, ks, kc } = tb else { continue };
            if jb == cb || kc {
                continue;
            }
            let en_verdad = va == b;
            if ks {
                // La segunda prueba conserva su valor al saltar.
                if o != cb {
                    continue;
                }
                let Some(e) = self.pura(b) else { continue };
                let y = sb;
                let neg = en_verdad != y;
                self.b[a].ins.push(pseudo(Op::ConBool(y, e, neg), 0));
                self.pon_term(a, tb, np);
                return true;
            }
            let Some((vb, fb)) = tb.verdad() else { continue };
            if !por_salto {
                // Se llega a la segunda prueba saltando: solo ocurre al invertir saltos hacia atrás (≥3.12).
                if self.ver < 12 || cb != o || self.b[o].ord > self.b[a].ord {
                    continue;
                }
                let Some(eb) = self.pura(b) else { continue };
                if !si && self.plegable(a) || !sb && plegable(&eb) {
                    continue;
                }
                let eb = if sb { eb } else { niega(&eb) };
                self.b[a].ins.push(pseudo(Op::ConBool(true, eb, !si), 0));
                self.pon_term(a, Term::Cond { si: true, salto: jb, cae: cb, ks: false, kc: false }, np);
                return true;
            }
            let nones = o != jb && self.vuelve_none(o) && self.vuelve_none(jb);
            let igual = |x: B| x == o || nones && x == jb;
            let (y, neg) = match (en_verdad, igual(fb), igual(vb)) {
                (true, true, _) => (true, false),
                (true, _, true) => (false, true),
                (false, _, true) => (false, false),
                (false, true, _) => (true, true),
                _ => continue,
            };
            let Some(e) = self.pura(b) else { continue };
            self.b[a].ins.push(pseudo(Op::ConBool(y, e, neg), 0));
            self.pon_term(a, tb, np);
            return true;
        }
        // Expresión condicional.
        if self.sirve(a, va, np) && self.sirve(a, fa, np) {
            let (tv, tf) = (self.b[va].t.clone(), self.b[fa].t.clone());
            match (&tv, &tf) {
                (Term::Salta(x), Term::Salta(y)) if x == y => {
                    if let (Some(p), Some(q)) = (self.pura(va), self.pura(fa)) {
                        self.b[a].ins.push(pseudo(Op::Ternario(p, q, si), 0));
                        self.pon_term(a, tv, np);
                        return true;
                    }
                }
                (Term::Cond { ks: false, kc: false, .. }, Term::Cond { ks: false, kc: false, .. }) if tv.verdad() == tf.verdad() => {
                    let l = |b: B| self.b[b].ins.first().map_or(0, |i| i.linea());
                    let la = self.b[a].ins.last().map_or(0, |i| i.linea());
                    if la != 0 && l(va) == la && l(fa) == la {
                        if let (Some(p), Some(q)) = (self.pura(va), self.pura(fa)) {
                            let t = self.b[salto].t.clone();
                            self.b[a].ins.push(pseudo(Op::Ternario(p, q, si), 0));
                            self.pon_term(a, t, np);
                            return true;
                        }
                    }
                }
                _ => {}
            }
            if tv == tf && matches!(tv, Term::Fin | Term::Salta(_)) {
                // El resto de la sentencia se duplicó en ambas ramas.
                let (x, y) = (&self.b[va].ins, &self.b[fa].ins);
                let com = x.iter().rev().zip(y.iter().rev()).take(200).take_while(|(p, q)| p.op == q.op && p.pos == q.pos && p.pos != 0).count();
                for c in (1..=com).rev() {
                    let (x, y) = (&self.b[va].ins, &self.b[fa].ins);
                    if c >= x.len() || c >= y.len() {
                        continue;
                    }
                    if let (Some(p), Some(q)) = (self.pura_ins(&x[..x.len() - c]), self.pura_ins(&y[..y.len() - c])) {
                        let cola = x[x.len() - c..].to_vec();
                        self.b[a].ins.push(pseudo(Op::Ternario(p, q, si), 0));
                        self.b[a].ins.extend(cola);
                        self.pon_term(a, tv, np);
                        return true;
                    }
                }
            }
        }
        false
    }

    /// La última operación de `a` es una comparación que el compilador plegaría al negarla.
    fn plegable(&self, a: B) -> bool {
        matches!(self.b[a].ins.last().map(|i| &i.op), Some(Op::Cmp(OpCmp::En | OpCmp::NoEn | OpCmp::Es | OpCmp::NoEs) | Op::EsNone(_)))
    }

    /// Comparaciones encadenadas: `a < b < c`.
    fn cadena_cmp(&mut self, a: B, np: &mut [u32]) -> bool {
        let l = self.b[a].ins.len();
        if l < 3 {
            return false;
        }
        let c = &self.b[a].ins[l - 3..];
        let Op::Cmp(o) = c[2].op else { return false };
        if !(c[0].op == Op::Dup(1) && c[1].op == Op::Rot(3) || c[0].op == Op::Swap(2) && c[1].op == Op::Dup(2)) {
            return false;
        }
        let pos = c[2].pos;
        let Term::Cond { ks, .. } = self.b[a].t else { return false };
        let Some((b, z)) = self.b[a].t.verdad() else { return false };
        if !self.sirve(a, b, np) {
            return false;
        }
        if let ([Ins { op: Op::EsNone(true), .. }], Term::Cond { si, salto, cae, ks: false, kc: false }) = (&self.b[b].ins[..], self.b[b].t.clone()) {
            self.b[b].ins[0].op = Op::EsNone(false);
            self.b[b].t = Term::Cond { si: !si, salto, cae, ks: false, kc: false };
        }
        let (tb, tz) = (self.b[b].t.clone(), self.b[z].t.clone());
        let zi = &self.b[z].ins;
        let bi = &self.b[b].ins;
        let ops = |v: &[Ins]| v.iter().map(|i| i.op.clone()).collect::<Vec<_>>();
        // Final común copiado tras la última comparación y alcanzado con un salto desde la primera.
        let mut corta = None;
        if let (true, Term::Fin, Term::Salta(y)) = (ks, &tb, &tz) {
            let r = &self.b[*y].ins;
            if self.b[*y].t == Term::Fin && zi.len() == 2 && zi[0].op == Op::Swap(2) && zi[1].op == Op::Pop && bi.len() > r.len() && ops(&bi[bi.len() - r.len()..]) == ops(r) {
                corta = Some(bi.len() - r.len());
            }
        }
        let ok = if corta.is_some() {
            true
        } else if ks {
            zi.len() >= 2 && zi[0].op == Op::Swap(2) && zi[1].op == Op::Pop && {
                let r = &zi[2..];
                match (&tb, &tz) {
                    (Term::Salta(x), Term::Salta(y)) => r.is_empty() && x == y,
                    (Term::Fin, Term::Fin) => bi.len() > r.len() && ops(&bi[bi.len() - r.len()..]) == ops(r),
                    // El resto de la expresión sigue en un bloque común.
                    (t, Term::Cond { .. }) => *t == tz && bi.len() > r.len() && ops(&bi[bi.len() - r.len()..]) == ops(r),
                    _ => false,
                }
            }
        } else {
            let Some((_, fb)) = tb.verdad() else { return false };
            zi.first().map(|i| &i.op) == Some(&Op::Pop) && {
                let r = &zi[1..];
                r.is_empty() && tz == Term::Salta(fb) || !r.is_empty() && self.b[fb].t == tz && ops(&self.b[fb].ins) == ops(r)
            }
        };
        if !ok {
            return false;
        }
        let mut bi = self.b[b].ins.clone();
        let tb = match corta {
            Some(k) => {
                bi.truncate(k);
                tz
            }
            None => tb,
        };
        self.b[a].ins.truncate(l - 3);
        self.b[a].ins.push(Ins { op: Op::CadenaIni(o), pos, desp: 0, h: 0, vacia: false });
        self.b[a].ins.extend(bi);
        self.pon_term(a, tb, np);
        true
    }

    // ------------------------------------------------------------------
    // Bucles while con la prueba repetida al final (3.10 a 3.13)

    /// Aísla las dos copias de la prueba de cada `while` para que no se mezclen con lo anterior.
    pub fn separa_mientras(&mut self) {
        if !(10..=13).contains(&self.ver) {
            return;
        }
        let mut por_pos: HashMap<u64, Vec<B>> = HashMap::new();
        for k in self.vivos() {
            if let (Term::Cond { .. }, Some(u)) = (&self.b[k].t, self.b[k].ins.last()) {
                if u.pos != 0 {
                    por_pos.entry(u.pos).or_default().push(k);
                }
            }
        }
        let mut pares: Vec<(B, B, usize)> = vec![];
        for v in por_pos.values() {
            for (i, &p) in v.iter().enumerate() {
                for &l in v[i + 1..].iter().take(8) {
                    let c = self.b[p].ins.iter().rev().zip(self.b[l].ins.iter().rev()).take_while(|(a, b)| a.op == b.op && a.pos == b.pos && a.pos != 0).count();
                    if c > 0 {
                        pares.push((p, l, c));
                    }
                }
            }
        }
        // Pruebas parecidas en la misma línea: solo cuenta la pareja que más coincide.
        let mut tope: HashMap<B, usize> = HashMap::new();
        for x in &pares {
            for k in [x.0, x.1] {
                let m = tope.entry(k).or_insert(0);
                *m = x.2.max(*m);
            }
        }
        pares.retain(|x| tope[&x.0] == x.2 && tope[&x.1] == x.2);
        pares.sort_unstable();
        // La copia final vuelve al cuerpo, directamente o a través de otra prueba de la condición.
        let mut juntos: HashSet<(B, B)> = HashSet::new();
        for _ in 0..64 {
            let antes = juntos.len();
            for &(p, l, _) in pares.iter().rev() {
                let (a, b) = (self.b[p].t.sucs(), self.b[l].t.sucs());
                if a.iter().any(|x| b.contains(x) && self.b[*x].ord > self.b[p].ord && self.b[*x].ord <= self.b[l].ord) || a.iter().any(|x| b.iter().any(|y| juntos.contains(&(*x, *y)))) {
                    juntos.insert((p, l));
                }
            }
            if juntos.len() == antes {
                break;
            }
        }
        pares.retain(|x| juntos.contains(&(x.0, x.1)));
        let previos: HashMap<B, Vec<B>> = pares.iter().fold(HashMap::new(), |mut m, x| {
            for k in [x.0, x.1] {
                for s in self.b[k].t.sucs() {
                    m.entry(s).or_insert_with(Vec::new).push(k);
                }
            }
            m
        });
        let vacio = vec![];
        let mut hecho: HashMap<B, usize> = HashMap::new();
        for (p, l, c) in pares {
            // Solo la primera prueba de una condición compuesta.
            let (a, b) = (previos.get(&p).unwrap_or(&vacio), previos.get(&l).unwrap_or(&vacio));
            if a.iter().take(16).any(|x| b.iter().take(16).any(|y| juntos.contains(&(*x, *y)))) {
                continue;
            }
            for k in [p, l] {
                let n = self.b[k].ins.len();
                if hecho.contains_key(&k) || c > n {
                    continue;
                }
                hecho.insert(k, c);
                if n == c {
                    self.b[k].barrera = true;
                    continue;
                }
                let mut t = self.b[k].clone();
                t.ins.drain(..n - c);
                t.ord += (n - c) as u32;
                t.barrera = true;
                t.nop = 0;
                self.b.push(t);
                let nuevo = self.b.len() - 1;
                self.b[k].ins.truncate(n - c);
                self.b[k].t = Term::Salta(nuevo);
            }
        }
    }

    pub fn une_mientras(&mut self) -> bool {
        if !(10..=13).contains(&self.ver) {
            return false;
        }
        let mut hubo = false;
        let vivos = self.vivos();
        for &l in &vivos {
            let Some((v, f)) = self.b[l].t.verdad() else { continue };
            for (cab, sal, lado) in [(v, f, true), (f, v, false)] {
                if self.b[cab].ord > self.b[l].ord || !self.b[l].vivo {
                    continue;
                }
                let kl = self.inicio(l);
                let prueba = &self.b[l].ins[kl..];
                if prueba.is_empty() {
                    continue;
                }
                let encontrado = vivos.iter().copied().find(|&p| {
                    if p == l || !self.b[p].vivo || self.b[p].ord >= self.b[l].ord {
                        return false;
                    }
                    let Some((pv, pf)) = self.b[p].t.verdad() else { return false };
                    let (pc, ps) = if lado { (pv, pf) } else { (pf, pv) };
                    let pi = &self.b[p].ins;
                    pc == cab
                        && pi.len() >= prueba.len()
                        && pi[pi.len() - prueba.len()..].iter().zip(prueba).all(|(x, y)| x.op == y.op && (x.pos == y.pos))
                        && (ps == sal || self.b[ps].t == Term::Fin && self.b[sal].t == Term::Fin && self.b[ps].ins.iter().map(|i| &i.op).eq(self.b[sal].ins.iter().map(|i| &i.op)))
                });
                let Some(p) = encontrado else { continue };
                let kp = self.b[p].ins.len() - prueba.len();
                let pt = if kp == 0 {
                    p
                } else {
                    let mut t = self.b[p].clone();
                    t.ins.drain(..kp);
                    self.b.push(t);
                    let pt = self.b.len() - 1;
                    self.b[p].ins.truncate(kp);
                    self.b[p].t = Term::Salta(pt);
                    pt
                };
                self.b[pt].mientras = true;
                self.b[l].ins.truncate(kl);
                self.b[l].t = Term::Salta(pt);
                hubo = true;
                break;
            }
        }
        if hubo {
            self.poda();
        }
        hubo
    }

    /// Primera instrucción de la última expresión del bloque.
    fn inicio(&self, b: B) -> usize {
        // Pila de entrada ficticia: marcas suficientes para que nada falte.
        let ins = &self.b[b].ins;
        let mut mejor = ins.len();
        // La expresión final es el sufijo más corto que por sí solo deja un valor.
        for k in (0..ins.len()).rev() {
            if self.pura_ins(&ins[k..]).is_some() {
                mejor = k;
                break;
            }
            if ins.len() - k > 400 {
                break;
            }
        }
        mejor
    }
}

fn plegable(e: &E) -> bool {
    matches!(&**e, Expr::Cmp(_, l) if l.len() == 1 && matches!(l[0].0, OpCmp::En | OpCmp::NoEn | OpCmp::Es | OpCmp::NoEs))
}
