//! Qué define y qué nombra cada función. Una tabla que recibe funciones hace de clase o de módulo.
use crate::imprimir::{sups_raiz, Funcion, Ref};
use crate::ir::*;
use crate::leer::Trozo;
use lev_comun::grafo::dinamico::{resolver, situar, Ambito, Camino, Guion, Hecho, Que, Reglas};
use lev_comun::grafo::Obra;
use std::collections::{HashMap, HashSet};

const MAX_HONDO: u32 = 200;

struct Visor<'a> {
    t: &'a Trozo,
    f: &'a [Funcion],
    /// Nombre de cada variable, distinto en todo el programa.
    nombres: Vec<Vec<String>>,
    v: Vec<Ambito>,
    /// Tablas que reciben funciones, con su ámbito cuando ya se ha creado.
    tablas: HashMap<String, Option<usize>>,
    entrega: Option<String>,
    /// Variables que solo guardan la función a la que se va a llamar: su valor no se cita, se llama.
    para_llamar: HashSet<String>,
    perdidas: usize,
}
fn txt(s: &Texto) -> String {
    String::from_utf8_lossy(s).into_owned()
}
fn sups(f: u32, de: &[Ref], caps: &[Cap]) -> Vec<Ref> {
    caps.iter().map(|c| match c { Cap::Var(v) => Ref::Var(f, *v), Cap::Sup(u) => de.get(*u as usize).cloned().unwrap_or(Ref::Suelto(*u)) }).collect()
}
/// Todas las expresiones de una función, incluidas las interiores a otras, sin entrar en otras funciones.
fn cada<'a>(c: &'a [S], ver: &mut dyn FnMut(&'a S, Option<&'a E>)) {
    fn hondo<'a>(s: &'a S, e: &'a E, ver: &mut dyn FnMut(&'a S, Option<&'a E>)) { ver(s, Some(e)); e.hijos().into_iter().for_each(|h| hondo(s, h, ver)) }
    for s in c {
        ver(s, None);
        s.exs().into_iter().for_each(|e| hondo(s, e, ver));
        s.cuerpos().into_iter().for_each(|c| cada(c, ver));
    }
}

impl<'a> Visor<'a> {
    fn camino(&self, f: u32, su: &[Ref], e: &E) -> Option<Camino> {
        Some(match e {
            E::Var(v) => vec![self.nombres[f as usize].get(*v as usize)?.clone()],
            E::Sup(u) => match su.get(*u as usize)? { Ref::Var(g, v) => vec![self.nombres[*g as usize].get(*v as usize)?.clone()], _ => return None },
            E::Glob(s) => vec![txt(s)],
            E::Ind(a, b) => {
                let E::Str(s) = &**b else { return None };
                let mut c = self.camino(f, su, a).unwrap_or_else(|| vec![String::new()]);
                c.push(txt(s));
                c
            }
            _ => return None,
        })
    }
    fn uno(&self, f: u32, su: &[Ref], e: &E) -> Option<String> {
        self.camino(f, su, e).filter(|c| c.len() == 1).map(|mut c| c.remove(0))
    }
    /// Destinos con nombre de una asignación y lo que reciben.
    fn asigna(&self, f: u32, su: &[Ref], s: &'a S) -> Option<(Camino, &'a E)> {
        let var = |v: &V| self.nombres[f as usize].get(*v as usize).cloned();
        Some(match s {
            S::Pon(v, e, _) => (vec![var(v)?], e),
            S::Local(v, e) if v.len() == 1 && e.len() == 1 => (vec![var(&v[0])?], &e[0]),
            S::PonGlob(n, e) | S::NoDefinida(n, e) => (vec![txt(n)], e),
            S::PonSup(u, e) => (vec![self.uno(f, su, &E::Sup(*u))?], e),
            S::PonInd(t, k, e, _) => { let E::Str(k) = k else { return None }; let mut c = self.camino(f, su, t)?; c.push(txt(k)); (c, e) }
            _ => return None,
        })
    }
    /// Primera pasada: qué tablas reciben funciones donde se crean.
    fn tablas(&self, f: u32, su: Vec<Ref>, creadas: &mut HashMap<String, (u32, u32)>, reciben: &mut HashSet<(String, u32)>, hondo: u32) {
        let (Some(Ok(h)), true) = (self.f.get(f as usize), hondo < MAX_HONDO) else { return };
        cada(&h.cuerpo, &mut |s, e| match e {
            None => if let Some((c, x)) = self.asigna(f, &su, s) {
                match &c[..] {
                    [t] => {
                        let y = creadas.entry(t.clone()).or_insert((f, 0));
                        y.1 += 1;
                        if !matches!(x, E::Tab(_) | E::Llama(..) | E::Met(..)) || y.0 != f { y.1 += 1 }
                        if let E::Tab(v) = x && v.iter().any(|i| matches!(i, Item::Par(E::Str(_), E::Fn(..)))) { reciben.insert((t.clone(), f)); }
                    }
                    [t, _] if matches!(x, E::Fn(..)) => { reciben.insert((t.clone(), f)); }
                    _ => {}
                }
            },
            Some(E::Fn(g, caps)) => self.tablas(*g, sups(f, &su, caps), creadas, reciben, hondo + 1),
            _ => {}
        });
    }
    fn pon(&mut self, k: usize, h: Hecho) {
        self.v[k].hechos.push(h)
    }
    fn funcion(&mut self, que: Que, nombre: &str, padre: usize, g: u32, su: Vec<Ref>, h: u32) {
        let f = self.f;
        let Some(Ok(x)) = f.get(g as usize) else { self.perdidas += 1; return };
        if h > MAX_HONDO { self.perdidas += 1; return }
        let locales = self.nombres[g as usize].iter().filter(|n| !n.is_empty()).cloned().collect();
        let primero = x.vars.iter().position(|v| v.param == Some(0)).map(|i| (&x.nombres[i], &self.nombres[g as usize][i]));
        // `function T:f()` se escribe igual que `function T.f(self)`.
        let yo = primero.filter(|p| p.0 == "self" && self.v[padre].que == Que::Clase).map(|p| p.1.clone());
        let k = self.v.len();
        self.v.push(Ambito { que, nombre: nombre.into(), padre, yo, locales, ..Default::default() });
        let (mut usos, mut llamadas) = (HashMap::<V, u32>::new(), HashMap::<V, u32>::new());
        cada(&x.cuerpo, &mut |_, e| match e {
            Some(E::Var(v)) => *usos.entry(*v).or_default() += 1,
            Some(E::Fn(_, c)) => for c in c { if let Cap::Var(v) = c { *usos.entry(*v).or_default() += 1 } },
            Some(E::Llama(f, _)) => if let E::Var(v) = **f { *llamadas.entry(v).or_default() += 1 },
            _ => {}
        });
        for (v, n) in llamadas { if usos.get(&v) == Some(&n) && let Some(s) = self.nombres[g as usize].get(v as usize) { self.para_llamar.insert(s.clone()); } }
        self.bloque(k, g, &su, &x.cuerpo, h + 1);
    }
    fn bloque(&mut self, k: usize, f: u32, su: &[Ref], c: &'a [S], h: u32) {
        for s in c {
            self.sentencia(k, f, su, s, h);
            s.cuerpos().into_iter().for_each(|c| self.bloque(k, f, su, c, h));
        }
    }
    fn sentencia(&mut self, k: usize, f: u32, su: &[Ref], s: &'a S, h: u32) {
        let Some((c, x)) = self.asigna(f, su, s) else {
            s.exs().into_iter().for_each(|e| self.exp(k, f, su, e, h));
            if let S::Local(v, _) | S::PonV(v, _) = s { for v in v { if let Some(n) = self.uno(f, su, &E::Var(*v)) { self.pon(k, Hecho::Escribe(vec![n])) } } }
            // `return M` al final del módulo es lo que recibe quien lo pide.
            if let (S::Retorna(v), 0) = (s, k) && let [e] = &v[..] { self.entrega = self.uno(f, su, e) }
            return;
        };
        if let S::PonInd(t, ..) = s && !matches!(t, E::Var(_) | E::Sup(_) | E::Glob(_)) { self.dentro(k, f, su, t, h) }
        if let E::Fn(g, caps) = x {
            let z = sups(f, su, caps);
            let tabla = if c.len() == 2 { self.tablas.get(&c[0]).copied().flatten().filter(|t| self.v[*t].padre == k) } else { None };
            return match (&c[..], tabla) {
                ([n], _) => self.funcion(Que::Funcion, n, k, *g, z, h),
                ([_, n], Some(t)) => self.funcion(Que::Funcion, n, t, *g, z, h),
                // En una tabla de fuera: `function love.update()`.
                (v, _) if k == 0 && v.iter().all(|x| !x.is_empty()) => { let n = v.join("."); self.funcion(Que::Funcion, &n, k, *g, z, h) }
                _ => { self.pon(k, Hecho::Escribe(c)); self.funcion(Que::Anonima, "", k, *g, z, h) }
            };
        }
        if let ([n], true) = (&c[..], self.tablas.contains_key(&c[0])) && self.tablas[n].is_none() {
            let t = self.v.len();
            let mut bases = vec![];
            // `Base:extend()` y `setmetatable({}, {__index = Base})`.
            match x {
                E::Met(b, m, _) if [&b"extend"[..], b"subclass", b"derive", b"inherit"].contains(&&m[..]) => bases.extend(self.camino(f, su, b)),
                E::Llama(g, a) if matches!(&**g, E::Glob(s) if &s[..] == b"setmetatable") => bases.extend(a.get(1).and_then(|m| self.base(f, su, m))),
                _ => {}
            }
            self.v.push(Ambito { que: Que::Clase, nombre: n.clone(), padre: k, bases, ..Default::default() });
            self.tablas.insert(n.clone(), Some(t));
            let campos: &'a [Item] = match x { E::Tab(v) => &v[..], E::Llama(_, a) => match a.first() { Some(E::Tab(v)) => v, _ => &[] }, _ => &[] };
            if !matches!(x, E::Tab(_)) { self.exp(k, f, su, x, h) }
            for i in campos {
                match i {
                    Item::Par(E::Str(m), E::Fn(g, caps)) => self.funcion(Que::Funcion, &txt(m), t, *g, sups(f, su, caps), h),
                    Item::Par(E::Str(m), e) => { self.pon(k, Hecho::Escribe(vec![n.clone(), txt(m)])); if matches!(x, E::Tab(_)) { self.exp(k, f, su, e, h) } }
                    Item::Par(a, b) if matches!(x, E::Tab(_)) => { self.exp(k, f, su, a, h); self.exp(k, f, su, b, h) }
                    Item::Pos(a, _) if matches!(x, E::Tab(_)) => self.exp(k, f, su, a, h),
                    _ => {}
                }
            }
            return;
        }
        // `require "a.b"` da nombre a otro módulo.
        if let (Some(m), [n]) = (pide(x), &c[..]) { return self.pon(k, Hecho::Importa { modulo: m, nombre: None, como: Some(n.clone()) }) }
        if !(matches!(&c[..], [n] if self.para_llamar.contains(n)) && matches!(x, E::Var(_) | E::Sup(_) | E::Glob(_))) { self.exp(k, f, su, x, h) }
        let clase = match x { E::Llama(g, a) if matches!(&**g, E::Glob(s) if &s[..] == b"setmetatable") => a.get(1).and_then(|m| self.camino(f, su, m).or_else(|| self.base(f, su, m))).map(|c| (c, true)), _ => self.camino(f, su, x).map(|c| (c, false)) };
        self.pon(k, match clase { Some((v, l)) if c.len() == 1 && c != v => Hecho::Ata(c, v, l), _ => Hecho::Escribe(c) })
    }
    /// `{__index = Base}`
    fn base(&self, f: u32, su: &[Ref], m: &E) -> Option<Camino> {
        let E::Tab(v) = m else { return None };
        v.iter().find_map(|i| if let Item::Par(E::Str(s), e) = i && &s[..] == b"__index" { self.camino(f, su, e) } else { None })
    }
    /// Lo que se evalúa por debajo de un camino.
    fn dentro(&mut self, k: usize, f: u32, su: &[Ref], e: &'a E, h: u32) {
        match e {
            E::Ind(a, b) if matches!(**b, E::Str(_)) => self.dentro(k, f, su, a, h),
            E::Var(_) | E::Sup(_) | E::Glob(_) => {}
            e => self.exp(k, f, su, e, h),
        }
    }
    fn exp(&mut self, k: usize, f: u32, su: &[Ref], e: &'a E, h: u32) {
        match e {
            E::Str(s) => if let Ok(s) = std::str::from_utf8(s) { self.pon(k, Hecho::Texto(s.into())) },
            E::Var(_) | E::Sup(_) | E::Glob(_) => if let Some(c) = self.camino(f, su, e) { self.pon(k, Hecho::Lee(c)) },
            E::Ind(a, b) if matches!(**b, E::Str(_)) => { if let Some(c) = self.camino(f, su, e) { self.pon(k, Hecho::Lee(c)) } self.dentro(k, f, su, a, h) }
            E::Fn(g, caps) => self.funcion(Que::Anonima, "", k, *g, sups(f, su, caps), h),
            E::Llama(g, a) => {
                if let Some(m) = pide(e) { return self.pon(k, Hecho::Importa { modulo: m, nombre: None, como: None }) }
                match self.camino(f, su, g) { Some(c) => { self.pon(k, Hecho::Llama(c)); self.dentro(k, f, su, g, h) } None => self.exp(k, f, su, g, h) }
                a.iter().for_each(|x| self.exp(k, f, su, x, h))
            }
            E::Met(o, m, a) => {
                let mut c = self.camino(f, su, o).unwrap_or_else(|| vec![String::new()]);
                c.push(txt(m));
                self.pon(k, Hecho::Llama(c));
                self.dentro(k, f, su, o, h);
                a.iter().for_each(|x| self.exp(k, f, su, x, h))
            }
            // El nombre de un campo no es un texto del programa.
            E::Tab(v) => for i in v { match i { Item::Pos(a, _) => self.exp(k, f, su, a, h), Item::Par(a, b) => { if !matches!(a, E::Str(_)) { self.exp(k, f, su, a, h) } self.exp(k, f, su, b, h) } } },
            e => e.hijos().into_iter().for_each(|x| self.exp(k, f, su, x, h)),
        }
    }
}
fn pide(e: &E) -> Option<String> {
    match e { E::Llama(g, a) => match (&**g, &a[..]) { (E::Glob(r), [E::Str(m)]) if &r[..] == b"require" => Some(txt(m)), _ => None }, E::Todos(e) => pide(e), _ => None }
}

pub fn grafo(t: &Trozo, f: &[Funcion], ruta: &str, texto: &str) -> Obra {
    let mut globales: HashSet<String> = HashSet::new();
    for h in f.iter().flatten() {
        cada(&h.cuerpo, &mut |s, e| match (s, e) {
            (S::PonGlob(n, _) | S::NoDefinida(n, _), None) => { globales.insert(txt(n)); }
            (_, Some(E::Glob(n))) => { globales.insert(txt(n)); }
            _ => {}
        });
    }
    // Las de la función principal, que es la última, se quedan el nombre tal cual.
    let mut nombres = vec![vec![]; f.len()];
    for (i, h) in f.iter().enumerate().rev() {
        let Ok(h) = h else { continue };
        nombres[i] = h.nombres.iter().enumerate().map(|(v, n)| if n.is_empty() || globales.insert(n.clone()) { n.clone() } else { format!("{n}#{i}.{v}") }).collect();
    }
    let mut v = Visor { t, f, nombres, v: vec![], tablas: HashMap::new(), entrega: None, para_llamar: HashSet::new(), perdidas: 0 };
    let (mut creadas, mut reciben) = (HashMap::new(), HashSet::new());
    v.tablas(t.raiz, sups_raiz(t), &mut creadas, &mut reciben, 0);
    v.tablas = reciben.into_iter().filter(|(n, f)| creadas.get(n) == Some(&(*f, 1))).map(|(n, _)| (n, None)).collect();
    v.funcion(Que::Modulo, "", 0, v.t.raiz, sups_raiz(t), 0);
    if v.v.is_empty() { v.v.push(Ambito::default()) }
    let modulo = ruta.strip_suffix(".lua").unwrap_or(ruta).to_string();
    let mut g = Guion { modulo, archivo: ruta.into(), ambitos: v.v, reglas: Reglas { constructor: "", miembros_a_la_vista: false, yo_supuesto: true, por_texto: false }, entrega: v.entrega, publica: vec![] };
    situar(&mut g, texto, |l| {
        let l = l.trim_start();
        let l = l.strip_prefix("local ").unwrap_or(l);
        let n = match l.strip_prefix("function ") { Some(r) => &r[..r.find('(')?], None => l.split_once(" = function(")?.0 };
        Some(n.rsplit(['.', ':']).next().unwrap_or(n).trim())
    });
    let mut o = resolver(&g);
    if v.perdidas > 0 { o.notas.push(format!("{ruta}: {} funciones sin reconstruir, sin sus relaciones", v.perdidas)) }
    o
}
