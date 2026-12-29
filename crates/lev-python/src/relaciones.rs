//! Qué define y qué nombra cada parte del módulo, a partir del árbol ya reconstruido.
use crate::ast::*;
use crate::imprimir::Cuerpo;
use crate::marshal::{Modulo, Valor};
use lev_comun::grafo::dinamico::{resolver, situar, Ambito, Camino, Guion, Hecho, Que, Reglas, SUPER};
use lev_comun::grafo::Obra;
use std::collections::HashSet;

const MAX_HONDO: u32 = 200;
const DEL_MODULO: &[&str] = &["__doc__", "__annotations__", "__conditional_annotations__"];
const DE_LA_CLASE: &[&str] = &["__doc__", "__module__", "__qualname__", "__firstlineno__", "__static_attributes__", "__classdict__", "__classdictcell__", "__classcell__", "__class__", "__annotations__"];

struct Visor<'a> {
    m: &'a Modulo,
    c: &'a [Cuerpo],
    v: Vec<Ambito>,
    vistos: HashSet<usize>,
    perdidos: usize,
}
impl Visor<'_> {
    fn pon(&mut self, k: usize, h: Hecho) {
        // Lo que el compilador guarda por su cuenta en el módulo y en las clases no lo ha escrito nadie.
        if let Hecho::Escribe(c) | Hecho::Ata(c, ..) | Hecho::Lee(c) = &h && let [n] = &c[..] {
            let suyo = match self.v[k].que { Que::Modulo => DEL_MODULO, Que::Clase => DE_LA_CLASE, _ => &[] };
            if suyo.contains(&n.as_str()) { return }
        }
        self.v[k].hechos.push(h)
    }
    fn ambito(&mut self, que: Que, nombre: &str, padre: usize, codigo: usize, hondo: u32) -> usize {
        let k = self.v.len();
        // Cada código se escribe una vez; repetido, solo lo trae un archivo dañado.
        if hondo > MAX_HONDO || !self.vistos.insert(codigo) { return padre }
        let Some(c) = self.m.codigos.get(codigo) else { return padre };
        let mut locales: Vec<String> = vec![];
        if c.flags & 2 != 0 {
            let propio = |i: usize| c.clases.get(i).is_none_or(|x| x & 0x80 == 0);
            locales.extend(c.locales.iter().enumerate().filter(|(i, _)| propio(*i)).map(|x| x.1.to_string()).chain(c.celdas.iter().map(|x| x.to_string())));
        }
        // El primer parámetro de un método es el objeto.
        let yo = (que == Que::Funcion && self.v[padre].que == Que::Clase && c.args > 0).then(|| c.locales.first().map(|x| x.to_string())).flatten();
        self.v.push(Ambito { que, nombre: nombre.into(), padre, yo, locales, ..Default::default() });
        self.cuerpo(k, codigo, hondo + 1);
        k
    }
    fn cuerpo(&mut self, k: usize, codigo: usize, hondo: u32) {
        let c = self.c;
        match c.get(codigo).map(|c| &c.sts) { Some(Ok(v)) => self.bloque(k, v, hondo), _ => self.perdidos += 1 }
    }
    fn bloque(&mut self, k: usize, v: &[St], hondo: u32) {
        v.iter().for_each(|s| self.sentencia(k, s, hondo))
    }
    fn camino(e: &E) -> Option<Camino> {
        let (mut v, mut e) = (vec![], e);
        loop {
            match &**e {
                Expr::Attr(b, n) => { v.push(n.to_string()); e = b }
                Expr::Nombre(n) => { v.push(n.to_string()); break }
                Expr::Llamada(f, _) if matches!(&**f, Expr::Nombre(n) if &**n == "super") => { v.push(SUPER.into()); break }
                _ if v.is_empty() => return None,
                _ => { v.push(String::new()); break }
            }
        }
        v.reverse();
        Some(v)
    }
    /// Lo que se evalúa por debajo de un camino: en `f(x).y`, `f(x)`.
    fn raiz(e: &E) -> Option<&E> {
        match &**e {
            Expr::Attr(b, _) => Self::raiz(b),
            Expr::Nombre(_) => None,
            Expr::Llamada(f, _) if matches!(&**f, Expr::Nombre(n) if &**n == "super") => None,
            _ => Some(e),
        }
    }
    fn valor(&mut self, k: usize, v: &Valor) {
        match v {
            Valor::Txt(s) => self.pon(k, Hecho::Texto(s.to_string())),
            Valor::Tupla(c) | Valor::Lista(c) | Valor::Congelado(c) => for v in c.v.iter().filter(|v| matches!(v, Valor::Txt(_))).take(1000) { self.valor(k, v) },
            _ => {}
        }
    }
    fn destino(&mut self, k: usize, d: &E, h: u32) {
        match &**d {
            Expr::Nombre(_) | Expr::Attr(..) => {
                if let Some(c) = Self::camino(d) { self.pon(k, Hecho::Escribe(c)) }
                if let Some(r) = Self::raiz(d) { self.exp(k, r, h + 1) }
            }
            Expr::Tupla(v) | Expr::Lista(v) => v.iter().for_each(|d| self.destino(k, d, h + 1)),
            Expr::Estrella(d) => self.destino(k, d, h + 1),
            _ => self.exp(k, d, h + 1),
        }
    }
    fn args(&mut self, k: usize, v: &[Arg], h: u32) {
        for a in v { match a { Arg::Pos(e) | Arg::Estrella(e) | Arg::Clave(_, e) | Arg::Doble(e) => self.exp(k, e, h) } }
    }
    /// Lo que se evalúa donde se define una función, y su cuerpo aparte.
    fn funcion(&mut self, k: usize, f: &Func, nombre: Option<&str>, h: u32) -> usize {
        f.defs.iter().for_each(|e| self.exp(k, e, h + 1));
        f.defs_clave.iter().for_each(|e| self.exp(k, &e.1, h + 1));
        if let Some(Anot::Pares(v)) = &f.anot { v.iter().for_each(|e| self.exp(k, &e.1, h + 1)) }
        self.ambito(if nombre.is_some() { Que::Funcion } else { Que::Anonima }, nombre.unwrap_or(""), k, f.codigo, h)
    }
    fn exp(&mut self, k: usize, e: &E, h: u32) {
        if h > 20_000 { return }
        let h = h + 1;
        match &**e {
            Expr::Const(v) => self.valor(k, v),
            Expr::Nombre(_) | Expr::Attr(..) => {
                if let Some(c) = Self::camino(e) { self.pon(k, Hecho::Lee(c)) }
                if let Some(r) = Self::raiz(e) { self.exp(k, r, h) }
            }
            Expr::Llamada(f, a) => {
                match Self::camino(f) {
                    Some(c) => {
                        if c.last().is_some_and(|x| x != SUPER) { self.pon(k, Hecho::Llama(c)) }
                        if let Some(r) = Self::raiz(f) { self.exp(k, r, h) }
                    }
                    None => self.exp(k, f, h),
                }
                self.args(k, a, h)
            }
            Expr::Sub(a, b) | Expr::Bin(_, a, b, _) => { self.exp(k, a, h); self.exp(k, b, h) }
            Expr::Un(_, a) | Expr::Estrella(a) | Expr::YieldDe(a) | Expr::Await(a) => self.exp(k, a, h),
            Expr::Cmp(a, v) => { self.exp(k, a, h); v.iter().for_each(|x| self.exp(k, &x.1, h)) }
            Expr::Bool(_, v) | Expr::Tupla(v) | Expr::Lista(v) | Expr::Conj(v) | Expr::Interno(_, v) => v.iter().for_each(|x| self.exp(k, x, h)),
            Expr::Si(a, b, c) => [a, b, c].into_iter().for_each(|x| self.exp(k, x, h)),
            Expr::Dicc(v) => v.iter().for_each(|(a, b)| { if let Some(a) = a { self.exp(k, a, h) } self.exp(k, b, h) }),
            Expr::Rebanada(a, b, c) => [a, b, c].into_iter().flatten().for_each(|x| self.exp(k, x, h)),
            Expr::FTexto(v) | Expr::TTexto(v) => for t in v { match t { Trozo::Texto(e) => self.exp(k, e, h), Trozo::Valor(e, _, f, _) => { self.exp(k, e, h); if let Some(f) = f { self.exp(k, f, h) } } } },
            Expr::Formato(a, _, b) | Expr::Interpol(a, _, b, _) => { self.exp(k, a, h); if let Some(b) = b { self.exp(k, b, h) } }
            Expr::Funcion(f) => { self.funcion(k, f, None, h.min(MAX_HONDO)); }
            Expr::Clase(c, n, a, _) => { self.args(k, a, h); self.ambito(Que::Clase, n, k, *c, h.min(MAX_HONDO)); }
            Expr::Comp(_, a, b, v) => {
                for x in v { self.exp(k, &x.iter, h); self.destino(k, &x.destino, h); x.cond.iter().for_each(|x| self.exp(k, x, h)) }
                self.exp(k, a, h);
                if let Some(b) = b { self.exp(k, b, h) }
            }
            Expr::Yield(a) => if let Some(a) = a { self.exp(k, a, h) },
            Expr::Asigna(d, a) => { self.exp(k, a, h); d.iter().for_each(|d| self.destino(k, d, h)) }
            Expr::ErrorAsercion | Expr::ConstruyeClase | Expr::Marca(_) => {}
        }
    }
    fn patron(&mut self, k: usize, p: &Patron, h: u32) {
        if h > 2000 { return }
        match p {
            Patron::Valor(e) => self.exp(k, e, h),
            Patron::Sec(v) | Patron::O(v) => v.iter().for_each(|p| self.patron(k, p, h + 1)),
            Patron::Mapa(v, _) => v.iter().for_each(|(e, p)| { self.exp(k, e, h); self.patron(k, p, h + 1) }),
            Patron::Clase(e, v, w) => { self.exp(k, e, h); v.iter().chain(w.iter().map(|x| &x.1)).for_each(|p| self.patron(k, p, h + 1)) }
            Patron::Como(p, _) => self.patron(k, p, h + 1),
            Patron::Todo | Patron::Captura(_) | Patron::Resto(_) => {}
        }
    }
    fn define(&mut self, k: usize, e: &E, n: &str, h: u32) {
        match &**e {
            Expr::Funcion(f) => { self.funcion(k, f, Some(n), h); }
            Expr::Clase(c, _, a, _) => {
                let bases = a.iter().filter_map(|a| if let Arg::Pos(e) = a { Self::camino(e) } else { None }).collect();
                for a in a { match a { Arg::Pos(e) if Self::camino(e).is_some() => {} a => self.args(k, std::slice::from_ref(a), h) } }
                let x = self.ambito(Que::Clase, n, k, *c, h);
                if x != k { self.v[x].bases = bases }
            }
            // Los parámetros de tipo envuelven la definición en otra función.
            Expr::Interno(_, v) => v.iter().for_each(|e| self.define(k, e, n, h + 1)),
            _ => self.exp(k, e, h),
        }
    }
    fn sentencia(&mut self, k: usize, s: &St, h: u32) {
        if h > MAX_HONDO * 4 { return }
        let h = h + 1;
        match &s.s {
            // La documentación no la usa nadie.
            Sent::Expr(e) if matches!(&**e, Expr::Const(_)) => {}
            Sent::Expr(e) => self.exp(k, e, h),
            Sent::Asigna(d, e) => {
                let nombre = match (&**e, &d[..]) { (Expr::Funcion(_), [x]) => Self::camino(x).filter(|c| c.len() == 1).map(|mut c| c.remove(0)), _ => None };
                if let Some(n) = nombre { return self.define(k, e, &n, h) }
                self.exp(k, e, h);
                // `x = Clase(…)` y `x = otra` dicen qué es `x`.
                let v = match &**e { Expr::Llamada(f, _) => Self::camino(f).map(|c| (c, true)), Expr::Nombre(_) | Expr::Attr(..) => Self::camino(e).map(|c| (c, false)), _ => None };
                match (&d[..], v) {
                    ([x], Some((v, l))) if matches!(&**x, Expr::Nombre(_)) => if let Some(c) = Self::camino(x) { self.pon(k, Hecho::Ata(c, v, l)) },
                    _ => d.iter().for_each(|d| self.destino(k, d, h)),
                }
            }
            Sent::AsignaOp(_, d, e) => { self.exp(k, e, h); self.exp(k, d, h); self.destino(k, d, h) }
            Sent::Anota(d, t, e) => { self.exp(k, t, h); if let Some(e) = e { self.exp(k, e, h); self.destino(k, d, h) } }
            Sent::Borra(v) => v.iter().for_each(|e| self.exp(k, e, h)),
            Sent::Return(e) => if let Some(e) = e { self.exp(k, e, h) },
            Sent::Raise(a, b) => [a, b].into_iter().flatten().for_each(|e| self.exp(k, e, h)),
            Sent::Assert(a, b) => { self.exp(k, a, h); if let Some(b) = b { self.exp(k, b, h) } }
            Sent::Importa(m, como) => {
                // `import a.b` deja a la vista `a`.
                let corto = m.split('.').next().unwrap_or(m).to_string();
                self.pon(k, Hecho::Importa { modulo: if como.is_some() { m.to_string() } else { corto.clone() }, nombre: None, como: Some(como.as_ref().map_or(corto, |c| c.to_string())) });
                if como.is_none() && m.contains('.') { self.pon(k, Hecho::Importa { modulo: m.to_string(), nombre: None, como: None }) }
            }
            Sent::ImportaDe(n, m, v) => {
                let de = relativo(*n, m);
                for (x, como) in v { self.pon(k, Hecho::Importa { modulo: de.clone(), nombre: Some(x.to_string()), como: Some(como.as_ref().unwrap_or(x).to_string()) }) }
            }
            Sent::ImportaTodo(n, m) => self.pon(k, Hecho::Importa { modulo: relativo(*n, m), nombre: None, como: None }),
            Sent::Break | Sent::Continue => {}
            Sent::Si(e, a, b) | Sent::Mientras(e, a, b) => { self.exp(k, e, h); self.bloque(k, a, h); self.bloque(k, b, h) }
            Sent::Para(_, d, e, a, b) => { self.exp(k, e, h); self.destino(k, d, h); self.bloque(k, a, h); self.bloque(k, b, h) }
            Sent::Intenta { cuerpo, manejadores, sino, fin, .. } => {
                self.bloque(k, cuerpo, h);
                for m in manejadores { if let Some(t) = &m.tipo { self.exp(k, t, h) } self.bloque(k, &m.cuerpo, h) }
                self.bloque(k, sino, h);
                self.bloque(k, fin, h)
            }
            Sent::Con(_, v, a) => { for (e, d) in v { self.exp(k, e, h); if let Some(d) = d { self.destino(k, d, h) } } self.bloque(k, a, h) }
            Sent::Match(e, v) => { self.exp(k, e, h); for c in v { self.patron(k, &c.patron, h); if let Some(g) = &c.guarda { self.exp(k, g, h) } self.bloque(k, &c.cuerpo, h) } }
            Sent::Define(d, e, n) => { d.iter().for_each(|d| self.exp(k, d, h)); self.define(k, e, n, h) }
            Sent::AliasTipo(_, _, e) => self.exp(k, e, h),
            Sent::DestinoFor(e) | Sent::DestinoWith(e) | Sent::NombreExc(e) => self.destino(k, e, h),
            Sent::Agrega(a, b) => { self.exp(k, a, h); if let Some(b) = b { self.exp(k, b, h) } }
        }
    }
}
/// `from ..x import y` se cuenta desde la carpeta del módulo.
fn relativo(nivel: u32, m: &str) -> String {
    let m = |s: &str| if nivel > 0 { m.replace('.', "/") + s } else { m.to_string() };
    match nivel { 0 => m(""), 1 => format!("./{}", m("")), n => format!("{}{}", "../".repeat(n.min(50) as usize - 1), m("")) }.trim_end_matches('/').to_string()
}

pub fn grafo(m: &Modulo, c: &[Cuerpo], ruta: &str, texto: &str) -> Obra {
    let mut v = Visor { m, c, v: vec![Ambito::default()], vistos: HashSet::from([m.raiz]), perdidos: 0 };
    v.cuerpo(0, m.raiz, 0);
    let perdidos = v.perdidos;
    let modulo = ruta.strip_suffix(".py").unwrap_or(ruta).to_string();
    let mut g = Guion { modulo, archivo: ruta.into(), ambitos: v.v, reglas: Reglas { constructor: "__init__", miembros_a_la_vista: false, yo_supuesto: false, por_texto: false }, entrega: None, publica: vec![] };
    situar(&mut g, texto, |l| {
        let l = l.trim_start();
        let r = l.strip_prefix("async ").unwrap_or(l);
        let r = r.strip_prefix("def ").or_else(|| r.strip_prefix("class "))?;
        Some(r[..r.find(['(', ':', '['])?].trim())
    });
    let mut o = resolver(&g);
    if perdidos > 0 { o.notas.push(format!("{ruta}: {perdidos} funciones sin reconstruir, sin sus relaciones")) }
    o
}
