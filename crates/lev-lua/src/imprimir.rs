//! Escritura del código Lua y resolución de nombres.

use crate::flujo::Var;
use crate::ir::*;
use crate::leer::{Trozo, Ver};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;

pub struct Hecha {
    pub cuerpo: Vec<S>,
    pub vars: Vec<Var>,
    pub nombres: Vec<String>,
    /// Funciones que se escriben `local f = function` para no taparse a sí mismas.
    pub como_valor: HashSet<V>,
}

pub type Funcion = Result<Hecha, String>;

/// A qué se refiere un valor superior.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ref {
    Var(u32, V),
    Env,
    /// Valor superior de la función principal: no hay quien lo defina.
    Suelto(u32),
    /// Dentro de una función sin reconstruir.
    Libre(String),
}

const RESERVADAS: &[&str] = &[
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in", "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while", "global",
];

fn reservada(s: &str, ver: Ver) -> bool {
    RESERVADAS.contains(&s) && !(s == "goto" && ver == Ver::L51) && !(s == "global" && ver != Ver::L55)
}

pub fn identificador(s: &[u8], ver: Ver) -> Option<&str> {
    let t = std::str::from_utf8(s).ok()?;
    let bien = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c >= 0x80 && matches!(ver, Ver::Jit(..));
    (!t.is_empty() && !s[0].is_ascii_digit() && s.iter().all(|c| bien(*c)) && !t.contains(char::is_control) && !reservada(t, ver)).then_some(t)
}

pub fn cadena(s: &[u8]) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    let mut resto = s;
    while !resto.is_empty() {
        let (bien, malos) = match std::str::from_utf8(resto) {
            Ok(t) => (t, 0),
            Err(e) => (std::str::from_utf8(&resto[..e.valid_up_to()]).unwrap_or(""), e.error_len().unwrap_or(resto.len() - e.valid_up_to())),
        };
        let mut it = bien.chars().peekable();
        while let Some(c) = it.next() {
            match c {
                '"' => o.push_str("\\\""),
                '\\' => o.push_str("\\\\"),
                '\n' => o.push_str("\\n"),
                '\r' => o.push_str("\\r"),
                '\t' => o.push_str("\\t"),
                // Los controles y las marcas de dirección no se verían o engañarían.
                c if c.is_control() || matches!(c, '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}' | '\u{feff}') => {
                    let corto = it.peek().is_none_or(|c| !c.is_ascii_digit()) && !(it.peek().is_none() && malos > 0);
                    let mut b = [0; 4];
                    for x in c.encode_utf8(&mut b).bytes() {
                        let _ = if corto { write!(o, "\\{x}") } else { write!(o, "\\{x:03}") };
                    }
                }
                c => o.push(c),
            }
        }
        let fin = bien.len() + malos;
        for x in &resto[bien.len()..fin] {
            let _ = write!(o, "\\{x:03}");
        }
        resto = &resto[fin..];
    }
    o.push('"');
    o
}

fn numero(x: f64, ver: Ver) -> String {
    if x.is_nan() {
        return if x.is_sign_negative() { "(0/0)".into() } else { "(-(0/0))".into() };
    }
    if x.is_infinite() {
        return if x > 0.0 { "1e999".into() } else { "-1e999".into() };
    }
    let a = x.abs();
    let mut t = if a != 0.0 && !(1e-5..1e16).contains(&a) { format!("{x:e}") } else { format!("{x}") };
    if ver.enteros() && !t.contains(['.', 'e']) {
        t.push_str(".0");
    }
    t
}

pub fn constante(e: &E, ver: Ver) -> String {
    match e {
        E::Nil => "nil".into(),
        E::Bool(b) => b.to_string(),
        // Su valor absoluto no cabe en un entero.
        E::Int(i64::MIN) if ver.enteros() => "0x8000000000000000".into(),
        E::Int(i) => i.to_string(),
        E::Num(n) => numero(f64::from_bits(*n), ver),
        E::Cdata(s) => s.clone(),
        E::Str(s) => cadena(s),
        _ => "?".into(),
    }
}

fn prio(o: Bo) -> u8 {
    match o {
        Bo::Ig | Bo::Dis | Bo::Me | Bo::MeI | Bo::Ma | Bo::MaI => 3,
        Bo::O => 4,
        Bo::X => 5,
        Bo::Y => 6,
        Bo::Izq | Bo::Der | Bo::DerS => 7,
        Bo::Mas | Bo::Menos => 10,
        Bo::Por | Bo::Div | Bo::DivE | Bo::Mod => 11,
        Bo::Pot => 14,
    }
}

fn signo(o: Bo) -> &'static str {
    match o {
        Bo::Mas => "+",
        Bo::Menos => "-",
        Bo::Por => "*",
        Bo::Div => "/",
        Bo::DivE => "//",
        Bo::Mod => "%",
        Bo::Pot => "^",
        Bo::Y => "&",
        Bo::O => "|",
        Bo::X => "~",
        Bo::Izq => "<<",
        Bo::Der => ">>",
        Bo::DerS => "~>>",
        Bo::Ig => "==",
        Bo::Dis => "~=",
        Bo::Me => "<",
        Bo::MeI => "<=",
        Bo::Ma => ">",
        Bo::MaI => ">=",
    }
}

pub struct Imp<'a> {
    pub t: &'a Trozo,
    pub f: &'a [Funcion],
}

/// Función que se está escribiendo.
struct Aqui<'a> {
    f: u32,
    h: &'a Hecha,
    sups: Vec<Ref>,
}

fn sangra(o: &mut String, n: usize) {
    (0..n).for_each(|_| o.push_str("    "));
}

impl Imp<'_> {
    pub fn raiz(&self) -> String {
        let r = self.t.raiz;
        let p = &self.t.protos[r as usize];
        let mut o = String::new();
        let sups = sups_raiz(self.t);
        let sueltos: Vec<String> = sups.iter().filter(|s| matches!(s, Ref::Suelto(_))).map(|s| self.nombre(s)).collect();
        if !sueltos.is_empty() {
            let _ = writeln!(o, "-- Valores de la función que contenía a esta; el archivo no los guarda.");
            sueltos.chunks(50).for_each(|c| {
                let _ = writeln!(o, "local {}", c.join(", "));
            });
        }
        if let Ok(h) = &self.f[r as usize] {
            let v: Vec<String> = (0..p.params as u32).filter_map(|i| param(h, i)).map(|v| h.nombres[v as usize].clone()).collect();
            if !v.is_empty() {
                let _ = writeln!(o, "local {} = ...", v.join(", "));
            }
        }
        self.cuerpo(r, sups, 0, &mut o);
        o
    }

    fn nombre(&self, r: &Ref) -> String {
        match r {
            Ref::Var(f, v) => match &self.f[*f as usize] {
                Ok(h) => h.nombres[*v as usize].clone(),
                Err(_) => format!("r{v}"),
            },
            Ref::Env => "_ENV".into(),
            Ref::Suelto(i) => format!("superior{i}"),
            Ref::Libre(s) => s.clone(),
        }
    }

    /// Sentencias de la función, o su listado si no se pudo reconstruir.
    fn cuerpo(&self, f: u32, sups: Vec<Ref>, n: usize, o: &mut String) {
        match &self.f[f as usize] {
            Ok(h) => self.bloque(&Aqui { f, h, sups }, &h.cuerpo, n, o),
            Err(e) => {
                let p = &self.t.protos[f as usize];
                sangra(o, n);
                let _ = writeln!(o, "do error({}) end", cadena(format!("función sin reconstruir: {e}").as_bytes()));
                for l in crate::eleva::desensambla(self.t, p) {
                    sangra(o, n);
                    let _ = writeln!(o, "-- {}", l.replace(['\n', '\r'], " "));
                }
                for h in p.hijos.iter().filter(|h| **h != u32::MAX) {
                    let q = &self.t.protos[*h as usize];
                    let sups = (0..q.sup.len()).map(|i| match (q.sup[i], self.t.ver) {
                        ((false, u), v) if v != Ver::L51 => sups.get(u as usize).cloned().unwrap_or(Ref::Libre(format!("superior{i}"))),
                        _ => Ref::Libre(q.nombres_sup.get(i).and_then(|s| identificador(s.as_bytes(), self.t.ver)).map_or(format!("superior{i}"), str::to_string)),
                    });
                    let sups = sups.collect();
                    sangra(o, n);
                    let _ = write!(o, "local function interior{h}");
                    self.funcion(*h, sups, n, false, o);
                    o.push('\n');
                }
            }
        }
    }

    /// Desde los parámetros hasta `end`.
    fn funcion(&self, f: u32, sups: Vec<Ref>, n: usize, metodo: bool, o: &mut String) {
        let p = &self.t.protos[f as usize];
        let mut v: Vec<String> = match &self.f[f as usize] {
            Ok(h) => (0..p.params as u32).filter_map(|i| param(h, i)).map(|v| h.nombres[v as usize].clone()).collect(),
            Err(_) => (0..p.params).map(|i| format!("r{i}")).collect(),
        };
        if metodo {
            v.remove(0);
        }
        if p.vararg {
            let tabla = match &self.f[f as usize] {
                Ok(h) if self.t.ver == Ver::L55 && p.extra => param(h, p.params as u32).filter(|v| usada(&h.cuerpo, *v)).map(|v| h.nombres[v as usize].clone()),
                _ => None,
            };
            v.push(format!("...{}", tabla.unwrap_or_default()));
        }
        let _ = write!(o, "({})", v.join(", "));
        let antes = o.len();
        o.push('\n');
        self.cuerpo(f, sups, n + 1, o);
        if o.len() == antes + 1 {
            o.truncate(antes);
            o.push_str(" end");
        } else {
            sangra(o, n);
            o.push_str("end");
        }
    }

    fn sups_de(&self, a: &Aqui, caps: &[Cap]) -> Vec<Ref> {
        caps.iter()
            .map(|c| match c {
                Cap::Var(v) => Ref::Var(a.f, *v),
                Cap::Sup(u) => a.sups.get(*u as usize).cloned().unwrap_or(Ref::Libre(format!("superior{u}"))),
            })
            .collect()
    }

    fn sup(&self, a: &Aqui, u: u32) -> String {
        a.sups.get(u as usize).map_or_else(|| format!("superior{u}"), |r| self.nombre(r))
    }

    fn global(&self, s: &[u8]) -> String {
        match identificador(s, self.t.ver) {
            Some(t) => t.into(),
            None if matches!(self.t.ver, Ver::L51 | Ver::Jit(..)) => format!("_G[{}]", cadena(s)),
            None => format!("_ENV[{}]", cadena(s)),
        }
    }

    fn bloque(&self, a: &Aqui, v: &[S], n: usize, o: &mut String) {
        let mut i = 0;
        while i < v.len() {
            let s = &v[i];
            i += 1;
            sangra(o, n);
            let ultimo = i == v.len();
            match s {
                S::Local(vs, _) if matches!(v.get(i), Some(S::PorCerrar(_))) => {
                    i += 1;
                    let S::Local(_, e) = s else { continue };
                    let _ = write!(o, "local {} <close> = ", self.vars(a, vs));
                    self.exp(a, &e[0], 0, n, o);
                }
                S::Declara(vs) => {
                    let _ = write!(o, "local {}", self.vars(a, vs));
                }
                S::Local(vs, e) => match (&vs[..], &e[..]) {
                    ([v], [E::Fn(f, caps)]) if !a.h.como_valor.contains(v) => {
                        let _ = write!(o, "local function {}", a.h.nombres[*v as usize]);
                        self.funcion(*f, self.sups_de(a, caps), n, false, o);
                    }
                    (_, [E::Nil]) => {
                        // Declaraciones seguidas, en una sola.
                        let mut t = self.vars(a, vs);
                        while let Some(S::Local(ws, e)) = v.get(i)
                            && e[..] == [E::Nil]
                            && !matches!(v.get(i + 1), Some(S::PorCerrar(_)))
                            && t.len() < 100
                        {
                            t = t + ", " + &self.vars(a, ws);
                            i += 1;
                        }
                        let _ = write!(o, "local {t}");
                    }
                    _ => {
                        let _ = write!(o, "local {} = ", self.vars(a, vs));
                        self.exp(a, &e[0], 0, n, o);
                    }
                },
                S::Pon(v, x, _) => self.asigna(a, a.h.nombres[*v as usize].clone(), x, n, o),
                S::PonSup(u, x) => self.asigna(a, self.sup(a, *u), x, n, o),
                S::PonGlob(s, x) => self.asigna(a, self.global(s), x, n, o),
                S::PonV(vs, x) => {
                    let _ = write!(o, "{} = ", self.vars(a, vs));
                    self.exp(a, x, 0, n, o);
                }
                S::PonInd(t, k, x, _) => {
                    let mut d = String::new();
                    self.indice(a, t, k, n, &mut d);
                    if let (E::Fn(f, caps), E::Str(m)) = (x, k)
                        && let (Some(c), Some(m)) = (self.camino(a, t), identificador(m, self.t.ver))
                    {
                        let yo = matches!(&self.f[*f as usize], Ok(h) if self.t.protos[*f as usize].params > 0 && param(h, 0).is_some_and(|v| h.nombres[v as usize] == "self"));
                        let _ = write!(o, "function {c}{}{m}", if yo { ':' } else { '.' });
                        self.funcion(*f, self.sups_de(a, caps), n, yo, o);
                    } else {
                        if d.starts_with('(') {
                            o.push(';');
                        }
                        let _ = write!(o, "{d} = ");
                        self.exp(a, x, 0, n, o);
                    }
                }
                S::Abierta(v, i, x) => {
                    let _ = write!(o, ";(function(t, n, ...) for i = 1, select(\"#\", ...) do t[n + i] = (select(i, ...)) end end)({}, {}, ", a.h.nombres[*v as usize], i - 1);
                    self.exp(a, x, 0, n, o);
                    o.push(')');
                }
                S::Haz(x) => {
                    let mut d = String::new();
                    self.exp(a, x, 0, n, &mut d);
                    if d.starts_with('(') {
                        o.push(';');
                    }
                    o.push_str(&d);
                }
                S::Si(..) => self.si(a, s, n, o),
                S::ParaN(_, v, e, b) => {
                    let _ = write!(o, "for {} = ", a.h.nombres[*v as usize]);
                    let uno = matches!(e.get(2), Some(E::Int(1))) || matches!(e.get(2), Some(E::Num(x)) if f64::from_bits(*x) == 1.0 && !self.t.ver.enteros());
                    self.lista(a, &e[..e.len() - uno as usize], n, o);
                    o.push_str(" do\n");
                    self.bloque(a, b, n + 1, o);
                    sangra(o, n);
                    o.push_str("end");
                }
                S::ParaG(_, vs, e, b) => {
                    let _ = write!(o, "for {} in ", self.vars(a, vs));
                    let mut m = e.len();
                    while m > 1 && e[m - 1] == E::Nil {
                        m -= 1;
                    }
                    self.lista(a, &e[..m], n, o);
                    o.push_str(" do\n");
                    self.bloque(a, b, n + 1, o);
                    sangra(o, n);
                    o.push_str("end");
                }
                S::Siempre(b) | S::Mientras(_, b) => {
                    o.push_str("while ");
                    if let S::Mientras(k, _) = s { self.exp(a, k, 0, n, o) } else { o.push_str("true") }
                    o.push_str(" do\n");
                    self.bloque(a, b, n + 1, o);
                    sangra(o, n);
                    o.push_str("end");
                }
                S::Hasta(b, k) => {
                    o.push_str("repeat\n");
                    self.bloque(a, b, n + 1, o);
                    sangra(o, n);
                    o.push_str("until ");
                    self.exp(a, k, 0, n, o);
                }
                S::Ambito(b) => {
                    o.push_str("do\n");
                    self.bloque(a, b, n + 1, o);
                    sangra(o, n);
                    o.push_str("end");
                }
                S::Retorna(e) => {
                    o.push_str(if ultimo { "return" } else { "do return" });
                    if !e.is_empty() {
                        o.push(' ');
                        self.lista(a, e, n, o);
                    }
                    if !ultimo {
                        o.push_str(" end");
                    }
                }
                S::Rompe => o.push_str(if ultimo { "break" } else { "do break end" }),
                S::Salta(l) => {
                    let _ = write!(o, "goto salto_{l}");
                }
                S::Etiqueta(l) => {
                    let _ = write!(o, "::salto_{l}::");
                }
                S::NoDefinida(s, x) => {
                    o.push_str("if ");
                    self.exp(a, x, 4, n, o);
                    let _ = write!(o, " ~= nil then error({}, 0) end", cadena(format!("global '{}' already defined", String::from_utf8_lossy(s)).as_bytes()));
                }
                // Ninguna otra llega hasta aquí: `limpia` y `declara` las quitan o fallan.
                _ => o.push_str("error(\"sentencia interna sin traducir\")"),
            }
            o.push('\n');
        }
    }

    fn si(&self, a: &Aqui, s: &S, n: usize, o: &mut String) {
        let mut s = s;
        o.push_str("if ");
        while let S::Si(k, x, y) = s {
            self.exp(a, k, 0, n, o);
            o.push_str(" then\n");
            self.bloque(a, x, n + 1, o);
            sangra(o, n);
            match &y[..] {
                [] => {}
                [e @ S::Si(..)] => {
                    o.push_str("elseif ");
                    s = e;
                    continue;
                }
                y => {
                    o.push_str("else\n");
                    self.bloque(a, y, n + 1, o);
                    sangra(o, n);
                }
            }
            break;
        }
        o.push_str("end");
    }

    fn asigna(&self, a: &Aqui, d: String, x: &E, n: usize, o: &mut String) {
        if let E::Fn(f, caps) = x
            && identificador(d.as_bytes(), self.t.ver).is_some()
        {
            let _ = write!(o, "function {d}");
            self.funcion(*f, self.sups_de(a, caps), n, false, o);
            return;
        }
        let _ = write!(o, "{d} = ");
        self.exp(a, x, 0, n, o);
    }

    /// `a.b.c`, si la expresión tiene esa forma.
    fn camino(&self, a: &Aqui, e: &E) -> Option<String> {
        match e {
            E::Var(v) => Some(a.h.nombres[*v as usize].clone()),
            E::Sup(u) => Some(self.sup(a, *u)),
            E::Glob(s) => identificador(s, self.t.ver).map(str::to_string),
            E::Ind(t, k) => match &**k {
                E::Str(s) => Some(self.camino(a, t)? + "." + identificador(s, self.t.ver)?),
                _ => None,
            },
            _ => None,
        }
    }

    fn vars(&self, a: &Aqui, v: &[V]) -> String {
        v.iter().map(|v| &a.h.nombres[*v as usize][..]).collect::<Vec<_>>().join(", ")
    }

    /// Lista en la que la última expresión puede dar varios valores.
    fn lista(&self, a: &Aqui, v: &[E], n: usize, o: &mut String) {
        for (i, e) in v.iter().enumerate() {
            if i > 0 {
                o.push_str(", ");
            }
            self.elemento(a, e, i + 1 == v.len(), n, o);
        }
    }

    fn elemento(&self, a: &Aqui, e: &E, ultimo: bool, n: usize, o: &mut String) {
        if ultimo && matches!(e, E::Llama(..) | E::Met(..) | E::Puntos) {
            // Los paréntesis la dejan en un solo valor.
            o.push('(');
            self.exp(a, e, 0, n, o);
            o.push(')');
        } else {
            self.exp(a, e, 0, n, o);
        }
    }

    fn indice(&self, a: &Aqui, t: &E, k: &E, n: usize, o: &mut String) {
        self.prefijo(a, t, n, o);
        if let E::Str(s) = k
            && let Some(s) = identificador(s, self.t.ver)
        {
            o.push('.');
            o.push_str(s);
            return;
        }
        o.push('[');
        self.exp(a, k, 0, n, o);
        o.push(']');
    }

    fn prefijo(&self, a: &Aqui, e: &E, n: usize, o: &mut String) {
        if matches!(e, E::Var(_) | E::Sup(_) | E::Glob(_) | E::Ind(..) | E::Llama(..) | E::Met(..)) {
            self.exp(a, e, 0, n, o);
        } else {
            o.push('(');
            self.exp(a, e, 0, n, o);
            o.push(')');
        }
    }

    fn exp(&self, a: &Aqui, e: &E, min: u8, n: usize, o: &mut String) {
        let p = match e {
            E::Olog(..) => 1,
            E::Ylog(..) => 2,
            // LuaJIT da a estos operadores otras precedencias.
            E::Bin(Bo::Y | Bo::O | Bo::X | Bo::Izq | Bo::Der | Bo::DerS, ..) if matches!(self.t.ver, Ver::Jit(..)) => 0,
            E::Bin(o, ..) => prio(*o),
            E::Junta(_) => 9,
            E::Un(..) | E::No(_) => 12,
            E::Int(i) if *i < 0 && *i != i64::MIN => 12,
            E::Num(x) if f64::from_bits(*x).is_sign_negative() => 12,
            E::Cdata(s) if s.starts_with('-') => 12,
            _ => 20,
        };
        if p < min {
            o.push('(');
            self.exp(a, e, 0, n, o);
            o.push(')');
            return;
        }
        match e {
            E::Var(v) => o.push_str(&a.h.nombres[*v as usize]),
            E::Sup(u) => o.push_str(&self.sup(a, *u)),
            E::Glob(s) => o.push_str(&self.global(s)),
            E::Ind(t, k) => self.indice(a, t, k, n, o),
            E::Llama(f, v) => {
                self.prefijo(a, f, n, o);
                o.push('(');
                self.lista(a, v, n, o);
                o.push(')');
            }
            E::Met(t, m, v) => {
                self.prefijo(a, t, n, o);
                let _ = write!(o, ":{}(", String::from_utf8_lossy(m));
                self.lista(a, v, n, o);
                o.push(')');
            }
            E::Todos(x) => self.exp(a, x, 0, n, o),
            E::Puntos => o.push_str("..."),
            E::Fn(f, caps) => {
                o.push_str("function");
                self.funcion(*f, self.sups_de(a, caps), n, false, o);
            }
            E::Tab(v) => self.tabla(a, v, n, o),
            E::Bin(s, x, y) => {
                let (i, d) = if p == 0 { (15, 15) } else if *s == Bo::Pot { (15, 12) } else { (p, p + 1) };
                self.exp(a, x, i, n, o);
                let _ = write!(o, " {} ", signo(*s));
                self.exp(a, y, d, n, o);
            }
            E::Junta(v) => {
                for (i, x) in v.iter().enumerate() {
                    if i > 0 {
                        o.push_str(" .. ");
                    }
                    self.exp(a, x, 10, n, o);
                }
            }
            E::Un(s, x) => {
                let mut d = String::new();
                self.exp(a, x, 12, n, &mut d);
                o.push(match s {
                    Uo::Menos => '-',
                    Uo::Largo => '#',
                    Uo::NoBit => '~',
                });
                // `--` empezaría un comentario.
                if d.starts_with('-') {
                    o.push(' ');
                }
                o.push_str(&d);
            }
            E::No(x) => {
                o.push_str("not ");
                self.exp(a, x, 12, n, o);
            }
            // Asociativas: no hacen falta paréntesis a la derecha.
            E::Ylog(x, y) | E::Olog(x, y) => {
                self.exp(a, x, p, n, o);
                o.push_str(if p == 1 { " or " } else { " and " });
                self.exp(a, y, p, n, o);
            }
            E::Asig(_, x, _) => self.exp(a, x, min, n, o),
            e => o.push_str(&constante(e, self.t.ver)),
        }
    }

    fn tabla(&self, a: &Aqui, v: &[Item], n: usize, o: &mut String) {
        if v.is_empty() {
            o.push_str("{}");
            return;
        }
        let ts: Vec<String> = v
            .iter()
            .enumerate()
            .map(|(i, x)| {
                let mut t = String::new();
                match x {
                    Item::Pos(e, _) => self.elemento(a, e, i + 1 == v.len(), n + 1, &mut t),
                    Item::Par(k, e) => {
                        match k {
                            E::Str(s) if identificador(s, self.t.ver).is_some() => t.push_str(&String::from_utf8_lossy(s)),
                            k => {
                                t.push('[');
                                self.exp(a, k, 0, n + 1, &mut t);
                                t.push(']');
                            }
                        }
                        t.push_str(" = ");
                        self.exp(a, e, 0, n + 1, &mut t);
                    }
                }
                t
            })
            .collect();
        if ts.iter().map(|t| t.len() + 2).sum::<usize>() <= 100 && !ts.iter().any(|t| t.contains('\n')) {
            let _ = write!(o, "{{ {} }}", ts.join(", "));
            return;
        }
        o.push_str("{\n");
        let llano = v.iter().all(|x| matches!(x, Item::Pos(e, _) if e.cte()));
        let mut ancho = 0;
        for t in &ts {
            // Las listas de constantes van seguidas.
            if ancho > 0 && llano && ancho + t.len() < 100 {
                o.push(' ');
            } else {
                if ancho > 0 {
                    o.push('\n');
                }
                sangra(o, n + 1);
                ancho = 0;
            }
            ancho += t.len() + 2;
            o.push_str(t);
            o.push(',');
        }
        o.push('\n');
        sangra(o, n);
        o.push('}');
    }
}

fn param(h: &Hecha, i: u32) -> Option<V> {
    h.vars.iter().position(|v| v.param == Some(i)).map(|v| v as V)
}

fn usada(c: &[S], v: V) -> bool {
    c.iter().any(|s| s.exs().iter().any(|e| e.usa(v)) || s.pone().contains(&v) || s.cuerpos().into_iter().any(|c| usada(c, v)))
}

pub fn sups_raiz(t: &Trozo) -> Vec<Ref> {
    let env = !matches!(t.ver, Ver::L51 | Ver::Jit(..));
    (0..t.protos[t.raiz as usize].sup.len() as u32).map(|i| if env && i == 0 { Ref::Env } else { Ref::Suelto(i) }).collect()
}

// ---------- Nombres ----------

/// Da nombre a todo y comprueba que cada referencia encuentra lo suyo. Devuelve las funciones que no lo cumplen.
pub fn nombra(t: &Trozo, f: &mut [Funcion]) -> Vec<u32> {
    let mut usados: HashSet<String> = HashSet::new();
    for p in &t.protos {
        p.locales.iter().map(|l| &l.nombre).chain(&p.nombres_sup).for_each(|n| {
            usados.insert(n.clone());
        });
        for k in &p.k {
            if let E::Str(s) = k
                && let Ok(s) = std::str::from_utf8(s)
            {
                usados.insert(s.into());
            }
        }
    }
    let mut n = 0;
    // Los parámetros se numeran a continuación de los de las funciones que contienen a esta.
    let mut base = vec![0u32; t.protos.len()];
    for i in (0..t.protos.len()).rev() {
        for h in t.protos[i].hijos.iter().filter(|h| **h != u32::MAX) {
            base[*h as usize] = base[i] + t.protos[i].params as u32 + 1;
        }
    }
    for (i, h) in f.iter_mut().enumerate().filter_map(|(i, h)| Some((i, h.as_mut().ok()?))) {
        let libre = |base: &str, n: &mut u32| loop {
            *n += 1;
            let s = format!("{base}{n}");
            if !usados.contains(&s) {
                return s;
            }
        };
        let mut a = base[i];
        h.nombres = h.vars.iter().map(|v| match &v.nombre {
            Some(s) if s != "_ENV" && identificador(s.as_bytes(), t.ver).is_some() => s.clone(),
            _ if t.ver == Ver::L51 && v.param == Some(t.protos[i].params as u32) => "arg".into(),
            _ if v.param.is_some() => libre("a", &mut a),
            _ => String::new(),
        }).collect();
        // Solo cuentan las que se escriben.
        let mut vivas = vec![];
        escritas(&h.cuerpo, &mut vivas);
        for v in vivas {
            if h.nombres[v as usize].is_empty() {
                h.nombres[v as usize] = libre("v", &mut n);
            }
        }
    }
    let mut fresco: HashMap<String, u32> = HashMap::new();
    loop {
        let mut p = Repasa { f, ambito: HashMap::new(), choques: BTreeMap::new(), perdidas: vec![] };
        p.funcion(t.raiz, sups_raiz(t));
        let (choques, perdidas) = (p.choques, p.perdidas);
        if !perdidas.is_empty() || choques.is_empty() {
            return perdidas;
        }
        for ((g, v), valor) in choques {
            let Ok(h) = &mut f[g as usize] else { continue };
            if valor && h.como_valor.insert(v) {
                continue;
            }
            if h.vars[v as usize].param == Some(t.protos[g as usize].params as u32) && t.ver == Ver::L51 {
                return vec![g];
            }
            let base = h.nombres[v as usize].clone();
            let k = fresco.entry(base.clone()).or_insert(1);
            h.nombres[v as usize] = loop {
                *k += 1;
                let s = format!("{base}_{k}");
                if usados.insert(s.clone()) {
                    break s;
                }
            };
        }
    }
}

/// Variables en el orden en que aparecen.
fn escritas(c: &[S], o: &mut Vec<V>) {
    for s in c {
        match s {
            S::Declara(v) | S::Local(v, _) | S::ParaG(_, v, ..) => o.extend(v),
            S::ParaN(_, v, ..) => o.push(*v),
            _ => {}
        }
        s.cuerpos().into_iter().for_each(|c| escritas(c, o));
    }
}

struct Repasa<'a> {
    f: &'a [Funcion],
    ambito: HashMap<&'a str, Vec<(u32, V)>>,
    /// Variable que tapa a otra; cierto si basta con escribir su función como valor.
    choques: BTreeMap<(u32, V), bool>,
    perdidas: Vec<u32>,
}

impl<'a> Repasa<'a> {
    fn mete(&mut self, f: u32, h: &'a Hecha, v: V, puestas: &mut Vec<&'a str>) {
        let n = &h.nombres[v as usize][..];
        self.ambito.entry(n).or_default().push((f, v));
        puestas.push(n);
    }

    fn saca(&mut self, puestas: Vec<&'a str>) {
        for n in puestas {
            self.ambito.get_mut(n).and_then(Vec::pop);
        }
    }

    fn refiere(&mut self, de: u32, r: &Ref) {
        match r {
            Ref::Var(f, v) => {
                let Ok(h) = &self.f[*f as usize] else { return };
                let pila = self.ambito.get(&h.nombres[*v as usize][..]).map_or(&[][..], |p| p);
                if !pila.contains(&(*f, *v)) {
                    self.perdidas.push(de);
                } else if let Some(u) = pila.last()
                    && *u != (*f, *v)
                {
                    self.choques.insert(*u, false);
                }
            }
            Ref::Env => self.global("_ENV"),
            Ref::Suelto(i) => self.global(&format!("superior{i}")),
            Ref::Libre(_) => {}
        }
    }

    fn global(&mut self, n: &str) {
        if let Some(u) = self.ambito.get(n).and_then(|p| p.last()) {
            self.choques.insert(*u, false);
        }
    }

    fn funcion(&mut self, f: u32, sups: Vec<Ref>) {
        let fs = self.f;
        let Ok(h) = &fs[f as usize] else { return };
        let mut puestas = vec![];
        for v in (0..h.vars.len()).filter(|v| h.vars[*v].param.is_some()) {
            self.mete(f, h, v as V, &mut puestas);
        }
        self.bloque(f, h, &sups, &h.cuerpo, None);
        self.saca(puestas);
    }

    fn bloque(&mut self, f: u32, h: &'a Hecha, sups: &[Ref], c: &'a [S], hasta: Option<&'a E>) {
        let mut puestas = vec![];
        for s in c {
            match s {
                S::Declara(v) => v.iter().for_each(|v| self.mete(f, h, *v, &mut puestas)),
                S::Local(v, e) => {
                    let propia = matches!(e[..], [E::Fn(..)]) && !h.como_valor.contains(&v[0]);
                    if propia {
                        self.mete(f, h, v[0], &mut puestas);
                        let antes = self.choques.contains_key(&(f, v[0]));
                        self.exp(f, sups, &e[0]);
                        if !antes && !e[0].usa(v[0]) && let Some(c) = self.choques.get_mut(&(f, v[0])) {
                            *c = true;
                        }
                    } else {
                        e.iter().for_each(|e| self.exp(f, sups, e));
                        v.iter().for_each(|v| self.mete(f, h, *v, &mut puestas));
                    }
                }
                S::ParaN(_, _, e, b) | S::ParaG(_, _, e, b) => {
                    e.iter().for_each(|e| self.exp(f, sups, e));
                    let mut suyas = vec![];
                    match s {
                        S::ParaN(_, v, ..) => self.mete(f, h, *v, &mut suyas),
                        S::ParaG(_, v, ..) => v.iter().for_each(|v| self.mete(f, h, *v, &mut suyas)),
                        _ => {}
                    }
                    self.bloque(f, h, sups, b, None);
                    self.saca(suyas);
                }
                S::Hasta(b, x) => self.bloque(f, h, sups, b, Some(x)),
                s => {
                    s.exs().into_iter().for_each(|e| self.exp(f, sups, e));
                    s.pone().into_iter().for_each(|v| self.refiere(f, &Ref::Var(f, v)));
                    match s {
                        S::PonSup(u, _) => if let Some(r) = sups.get(*u as usize) {
                            self.refiere(f, r);
                        },
                        S::PonGlob(s, _) => self.global(&String::from_utf8_lossy(s)),
                        S::NoDefinida(..) => self.global("error"),
                        S::Abierta(v, ..) => {
                            self.global("select");
                            self.refiere(f, &Ref::Var(f, *v));
                        }
                        _ => {}
                    }
                    s.cuerpos().into_iter().for_each(|b| self.bloque(f, h, sups, b, None));
                }
            }
        }
        if let Some(x) = hasta {
            self.exp(f, sups, x);
        }
        self.saca(puestas);
    }

    fn exp(&mut self, f: u32, sups: &[Ref], e: &'a E) {
        match e {
            E::Var(v) => self.refiere(f, &Ref::Var(f, *v)),
            E::Sup(u) => if let Some(r) = sups.get(*u as usize) {
                self.refiere(f, r);
            },
            E::Glob(s) => {
                self.global(&String::from_utf8_lossy(s));
                // Si el nombre no se puede escribir, se escribe a través de la tabla.
                self.global("_ENV");
            }
            E::Fn(g, caps) => {
                let s = caps.iter().map(|c| match c {
                    Cap::Var(v) => Ref::Var(f, *v),
                    Cap::Sup(u) => sups.get(*u as usize).cloned().unwrap_or(Ref::Libre(String::new())),
                });
                self.funcion(*g, s.collect());
            }
            e => e.hijos().into_iter().for_each(|h| self.exp(f, sups, h)),
        }
    }
}
