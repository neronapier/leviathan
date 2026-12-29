//! Relaciones de los guiones que llegan escritos (GDScript, GML, Ren'Py, Ruby, Squirrel, Lua, Python, C#).
//!
//! No es un analizador de cada lenguaje: mira nombres, llamadas, asignaciones y bloques. Por eso todo lo que dice, salvo
//! qué contiene a qué, queda como deducido.
use crate::dinamico::{resolver, Ambito, Camino, Guion, Hecho, Que, Reglas, SUPER};
use crate::lugares::{declaraciones, Buscado};
use crate::*;

#[derive(Clone, Copy, PartialEq, Debug)]
enum L {
    Godot,
    Python,
    Renpy,
    Ruby,
    Lua,
    Gml,
    Nut,
}
fn lengua(ruta: &str) -> Option<L> {
    Some(match ruta.rsplit_once('.')?.1 { "gd" => L::Godot, "py" => L::Python, "rpy" => L::Renpy, "rb" => L::Ruby, "lua" => L::Lua, "gml" => L::Gml, "nut" => L::Nut, _ => return None })
}
pub fn sabe(ruta: &str) -> bool {
    lengua(ruta).is_some() || ruta.ends_with(".cs") || ruta.ends_with(".java")
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum T<'a> {
    Id(&'a str),
    /// Contenido de una cadena, sin comillas.
    Txt(&'a str),
    P(&'a str),
}
#[derive(Clone, Copy, Debug)]
struct Tz<'a> {
    t: T<'a>,
    linea: u32,
    /// Sangría, si es lo primero de una línea que no continúa la anterior.
    abre: Option<u32>,
}

fn trozos(t: &str, l: L) -> Vec<Tz<'_>> {
    let b = t.as_bytes();
    let (mut v, mut i, mut linea, mut sangra, mut nueva, mut hondo): (Vec<Tz>, _, _, _, _, _) = (vec![], 0, 1u32, 0u32, true, 0i32);
    let sangria = matches!(l, L::Godot | L::Python | L::Renpy);
    let salto = |k: usize| b.get(k..).and_then(|r| r.iter().position(|c| *c == b'\n')).map_or(b.len(), |x| k + x);
    let hasta = |k: usize, f: &[u8]| b.get(k..).and_then(|r| r.windows(f.len()).position(|w| w == f)).map_or(b.len(), |x| k + x);
    while i < b.len() {
        let (c, ini) = (b[i], i);
        let otro = b.get(i + 1).copied().unwrap_or(0);
        // Lo que empieza aquí, a falta de saber hasta dónde llega.
        let pon = |nueva: &mut bool, v: &mut Vec<Tz>| {
            v.push(Tz { t: T::P(""), linea, abre: (*nueva && (hondo <= 0 || !sangria)).then_some(sangra) });
            *nueva = false;
        };
        match c {
            b'\n' => { nueva = true; sangra = 0; i += 1 }
            b' ' | b'\t' | b'\r' => { if nueva { sangra += if c == b'\t' { 4 } else { 1 } } i += 1 }
            b'\\' if otro == b'\n' || otro == b'\r' => { i = salto(i) + 1; linea += 1; continue }
            b'#' if !matches!(l, L::Lua | L::Gml) => i = salto(i),
            b'/' if otro == b'/' && matches!(l, L::Gml | L::Nut) => i = salto(i),
            b'/' if otro == b'*' && matches!(l, L::Gml | L::Nut) => i = hasta(i + 2, b"*/") + 2,
            b'-' if otro == b'-' && l == L::Lua => i = if b[i..].starts_with(b"--[[") { hasta(i, b"]]") + 2 } else { salto(i) },
            b'=' if l == L::Ruby && nueva && b[i..].starts_with(b"=begin") => i = salto(hasta(i, b"\n=end") + 1),
            b'"' | b'\'' => {
                let tres = [c; 3];
                pon(&mut nueva, &mut v);
                let (a, z);
                if sangria && b[i..].starts_with(&tres) {
                    a = i + 3;
                    z = hasta(a, &tres);
                    i = z + 3;
                } else {
                    i += 1;
                    a = i;
                    while i < b.len() && b[i] != c && b[i] != b'\n' { i += 1 + (b[i] == b'\\') as usize }
                    z = i.min(b.len());
                    i = z + 1;
                }
                if let Some(u) = v.last_mut() { u.t = T::Txt(t.get(a..z).unwrap_or("")) }
            }
            b'[' if l == L::Lua && otro == b'[' => { pon(&mut nueva, &mut v); let z = hasta(i, b"]]"); if let Some(u) = v.last_mut() { u.t = T::Txt(t.get(i + 2..z).unwrap_or("")) } i = z + 2 }
            c if c.is_ascii_alphabetic() || c == b'_' || c >= 0x80 || l == L::Ruby && matches!(c, b'@' | b'$') => {
                i += 1;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] >= 0x80 || l == L::Ruby && c == b'@' && b[i] == b'@') { i += 1 }
                if l == L::Ruby && i < b.len() && matches!(b[i], b'?' | b'!') && b.get(i + 1) != Some(&b'=') { i += 1 }
                pon(&mut nueva, &mut v);
                if let Some(u) = v.last_mut() { u.t = T::Id(t.get(ini..i).unwrap_or("")) }
            }
            c if c.is_ascii_digit() => {
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b'.' && b.get(i + 1).is_some_and(|x| x.is_ascii_digit())) { i += 1 }
                pon(&mut nueva, &mut v);
                if let Some(u) = v.last_mut() { u.t = T::P("0") }
            }
            _ => {
                let n = [&b"=="[..], b"!=", b"~=", b"<=", b">=", b"=>", b"->", b"<-", b"::", b"+=", b"-=", b"*=", b"/=", b"%=", b"|=", b"&=", b"&&", b"||", b":=", b".."].iter().find(|s| b[i..].starts_with(s)).map_or(1, |s| s.len());
                pon(&mut nueva, &mut v);
                match c { b'(' | b'[' | b'{' => hondo += 1, b')' | b']' | b'}' => hondo = (hondo - 1).max(0), _ => {} }
                i += n;
                if let Some(u) = v.last_mut() { u.t = T::P(t.get(ini..i).unwrap_or("?")) }
            }
        }
        i = i.min(b.len());
        linea += b[ini..i].iter().filter(|c| **c == b'\n').count() as u32;
    }
    v
}

const PALABRAS: &[&str] = &[
    "if", "elif", "else", "elsif", "elseif", "for", "while", "until", "in", "is", "not", "and", "or", "return", "break", "continue", "pass", "match", "case", "when", "then", "do", "end", "try", "except", "finally", "raise",
    "with", "as", "assert", "del", "lambda", "yield", "await", "async", "import", "from", "global", "nonlocal", "class", "def", "func", "function", "var", "const", "local", "static", "signal", "enum", "extends", "class_name",
    "onready", "export", "tool", "remote", "master", "puppet", "setget", "null", "nil", "None", "True", "False", "true", "false", "new", "delete", "begin", "rescue", "ensure", "module", "unless", "loop", "next", "redo",
    "repeat", "goto", "switch", "default", "foreach", "typeof", "instanceof", "constructor", "exit", "mod", "div", "xor", "other", "all", "noone", "undefined", "throw", "catch", "resume", "clone", "base", "void", "defined", "alias", "undef", "attr_accessor", "attr_reader", "attr_writer",
];

struct Abierto {
    ambito: usize,
    /// Sangría de su cabecera, llaves abiertas al empezar, o bloques por cerrar.
    nivel: i64,
}
struct Lee<'a> {
    l: L,
    v: Vec<Tz<'a>>,
    a: Vec<Ambito>,
    pila: Vec<Abierto>,
    publica: Vec<(String, Camino)>,
    /// Sangría del bloque de Python abierto en un guion de Ren'Py.
    python: Option<u32>,
    entrega: Option<String>,
}
impl<'a> Lee<'a> {
    fn t(&self, k: usize) -> Option<T<'a>> {
        self.v.get(k).map(|x| x.t)
    }
    fn id(&self, k: usize) -> Option<&'a str> {
        match self.t(k) { Some(T::Id(s)) => Some(s), _ => None }
    }
    fn es(&self, k: usize, s: &str) -> bool {
        matches!(self.t(k), Some(T::P(x)) if x == s)
    }
    fn aqui(&self) -> usize {
        self.pila.last().map_or(0, |x| x.ambito)
    }
    fn pon(&mut self, h: Hecho) {
        let k = self.aqui();
        self.a[k].hechos.push(h)
    }
    fn local(&mut self, n: &str) {
        let k = self.aqui();
        if self.a[k].que == Que::Funcion && !self.a[k].locales.iter().any(|x| x == n) { self.a[k].locales.push(n.into()) }
    }
    fn abre(&mut self, que: Que, nombre: &str, linea: u32, nivel: i64, padre: usize) -> usize {
        let k = self.a.len();
        let yo = if self.l == L::Nut { "this" } else { "self" };
        let yo = (que == Que::Funcion && self.a[padre].que == Que::Clase).then(|| yo.to_string());
        self.a.push(Ambito { que, nombre: nombre.into(), linea, padre, yo, ..Default::default() });
        self.pila.push(Abierto { ambito: k, nivel });
        k
    }
    /// Parámetros desde el paréntesis; devuelve lo que sigue.
    fn params(&mut self, mut k: usize) -> usize {
        if !self.es(k, "(") { return k }
        let (mut n, mut toca) = (0, false);
        while let Some(x) = self.t(k) {
            match x {
                T::P("(" | "[" | "{") => { n += 1; toca = n == 1 }
                T::P(")" | "]" | "}") => { n -= 1; if n <= 0 { return k + 1 } }
                T::P(",") if n == 1 => toca = true,
                T::Id(s) if toca && n == 1 => { self.local(s); toca = false }
                T::P("*" | "&") => {}
                _ => toca = false,
            }
            k += 1;
        }
        k
    }
    /// `a.b.c` desde un nombre; devuelve lo que sigue.
    fn camino(&self, mut k: usize) -> (Camino, usize) {
        let mut c = vec![];
        if let Some(s) = self.id(k) {
            if self.l == L::Ruby && s.starts_with('@') { c.push("self".into()) }
            c.push(if matches!((self.l, s), (L::Python | L::Renpy, "super") | (L::Nut, "base")) || self.l == L::Godot && s == "super" { SUPER.to_string() } else { s.to_string() });
            k += 1;
            // `super().m`
            if c[0] == SUPER && self.es(k, "(") && self.es(k + 1, ")") && self.es(k + 2, ".") { k += 2 }
        }
        while c.len() < 40 {
            let sep = self.es(k, ".") || self.es(k, "::") && self.l == L::Ruby || self.es(k, ":") && self.l == L::Lua && self.es(k + 2, "(");
            match self.id(k + 1) { Some(s) if sep => { c.push(s.into()); k += 2 } _ => break }
        }
        (c, k)
    }
    fn cierra_sangria(&mut self, s: u32) {
        while self.pila.last().is_some_and(|x| x.nivel >= s as i64) { self.pila.pop(); }
        if self.python.is_some_and(|p| s <= p) { self.python = None }
    }
    fn todo(&mut self) {
        let sangria = matches!(self.l, L::Godot | L::Python | L::Renpy);
        let (mut k, mut nivel, mut bucle) = (0, 0i64, 0u32);
        while k < self.v.len() {
            let z = self.v[k];
            if let (Some(s), true) = (z.abre, sangria) { self.cierra_sangria(s) }
            let base = if sangria { self.v[..=k].iter().rev().take(4000).find_map(|x| x.abre).unwrap_or(0) as i64 } else { nivel };
            let inicio = z.abre.is_some() || k > 0 && self.es(k - 1, ";");
            match z.t {
                T::P("{") if !sangria => { nivel += 1; k += 1; continue }
                T::P("}") if !sangria => {
                    nivel -= 1;
                    if matches!(self.l, L::Gml | L::Nut) { while self.pila.last().is_some_and(|x| x.nivel >= nivel) { self.pila.pop(); } }
                    k += 1;
                    continue
                }
                _ => {}
            }
            if self.l == L::Renpy && self.python.is_none() && inicio && !self.pila.iter().any(|p| self.a[p.ambito].que == Que::Clase || self.a[p.ambito].linea == u32::MAX) {
                let fin = (k + 1..self.v.len()).find(|x| self.v[*x].abre.is_some()).unwrap_or(self.v.len());
                if self.renpy(k, fin, base) { k = fin; continue }
            }
            let T::Id(s) = z.t else {
                if let T::Txt(t) = z.t {
                    // Un texto suelto al empezar una línea es documentación.
                    if !(inicio && sangria && self.l != L::Renpy) { self.pon(Hecho::Texto(t.into())) }
                }
                if self.es(k, ".") && self.id(k + 1).is_some() && k > 0 && matches!(self.t(k - 1), Some(T::P(")" | "]" | "}") | T::Txt(_))) {
                    // Miembro de un valor sin nombre.
                    let (mut c, q) = self.camino(k + 1);
                    c.insert(0, String::new());
                    self.usa(c, q);
                    k = q;
                    continue;
                }
                if self.l == L::Ruby && self.es(k, "|") && k > 0 && (self.id(k - 1) == Some("do") || self.es(k - 1, "{")) {
                    k += 1;
                    while k < self.v.len() && !self.es(k, "|") && self.v[k].linea == z.linea { if let Some(n) = self.id(k) { self.local(n) } k += 1 }
                }
                // `:nombre` y `nombre:` no se refieren a nada.
                if self.l == L::Ruby && self.es(k, ":") && self.id(k + 1).is_some() && !(k > 0 && self.es(k - 1, "?")) { k += 1 }
                k += 1;
                continue;
            };
            // ---------- Bloques que acaban en `end` ----------
            if matches!(self.l, L::Ruby | L::Lua) {
                let abre = match (self.l, s) {
                    (L::Lua, "if" | "function" | "repeat" | "do") => true,
                    (L::Ruby, "begin" | "case" | "class" | "module" | "def") => k == 0 || !self.es(k - 1, ".") && !self.es(k - 1, ":"),
                    (L::Ruby, "if" | "unless") => inicio || k > 0 && self.es(k - 1, "="),
                    (L::Ruby, "while" | "until" | "for") => { if inicio { bucle = z.linea } inicio }
                    (L::Ruby, "do") => bucle != z.linea,
                    _ => false,
                };
                if s == "end" || self.l == L::Lua && s == "until" {
                    nivel -= 1;
                    while self.pila.last().is_some_and(|x| x.nivel >= nivel) { self.pila.pop(); }
                    k += 1;
                    continue;
                }
                if abre { nivel += 1 }
            }
            if let Some(q) = self.declara(k, s, base, inicio, z.linea) { k = q; continue }
            // `return M` al final de un archivo de Lua es lo que recibe quien lo pide.
            if self.l == L::Lua && s == "return" && self.aqui() == 0 && nivel == 0 && let Some(n) = self.id(k + 1) && k + 2 >= self.v.len() { self.entrega = Some(n.into()) }
            if PALABRAS.contains(&s) && !matches!((self.l, s), (L::Nut, "base")) && !(self.l == L::Gml && s == "global" && self.es(k + 1, ".")) { k += 1; continue }
            let (c, q) = self.camino(k);
            // `clave: valor` y `clave = valor` dentro de una llamada.
            if c.len() == 1 && self.l == L::Ruby && self.es(q, ":") && !self.es(q + 1, ":") { k = q + 1; continue }
            self.usa(c, q);
            k = q;
        }
    }
    fn usa(&mut self, mut c: Camino, q: usize) {
        let asigna = self.es(q, "=") || self.es(q, "<-") || self.es(q, ":=");
        let ademas = matches!(self.t(q), Some(T::P("+=" | "-=" | "*=" | "/=" | "%=" | "|=" | "&=")));
        // En Python, `f(nombre=valor)`.
        if asigna && matches!(self.l, L::Python | L::Renpy) && q >= 2 && c.len() == 1 && matches!(self.t(q - 2), Some(T::P("(" | ","))) && self.v[q - 1].abre.is_none() { return }
        if asigna || ademas {
            if c.len() == 1 && matches!(self.l, L::Python | L::Renpy | L::Ruby) && !c[0].starts_with('$') {
                let k = self.aqui();
                let global = self.a[k].bases.iter().any(|b| b.len() == 2 && b[0] == "global" && b[1] == c[0]);
                if !global { self.local(&c[0].clone()) }
            }
            if ademas { self.pon(Hecho::Lee(c.clone())) }
            // `X = preload("…")`, `x = require("…")`, `x = Clase.new(…)`.
            if asigna && c.len() == 1 && let Some(m) = self.pide(q + 1) { return self.pon(Hecho::Importa { modulo: m, nombre: None, como: Some(c.remove(0)) }) }
            if asigna && c.len() == 1 && self.id(q + 1).is_some_and(|s| !PALABRAS.contains(&s)) {
                let (mut v, z) = self.camino(q + 1);
                if v.len() > 1 && v.last().is_some_and(|x| x == "new") && matches!(self.l, L::Godot | L::Ruby) { v.pop(); return self.pon(Hecho::Ata(c, v, true)) }
                if self.es(z, "(") && matches!(self.l, L::Python | L::Renpy | L::Nut) && v != c { return self.pon(Hecho::Ata(c, v, true)) }
            }
            return self.pon(Hecho::Escribe(c));
        }
        // Solo cuenta como llamada con el paréntesis pegado a la misma línea.
        let llama = self.es(q, "(") && self.v[q].linea == self.v[q - 1].linea || self.l == L::Lua && matches!(self.t(q), Some(T::Txt(_))) && self.v[q].linea == self.v[q - 1].linea;
        if llama && c.len() == 1 && matches!(&c[0][..], "preload" | "load" | "require" | "import" | "dofile" | "include" | "IncludeScript" | "require_relative") {
            if let Some(m) = self.pide(q - 1) { return self.pon(Hecho::Importa { modulo: m, nombre: None, como: None }) }
        }
        if matches!(self.l, L::Ruby | L::Godot) && c.len() > 1 && c.last().is_some_and(|x| x == "new") { c.pop(); return self.pon(Hecho::Llama(c)) }
        if c == [SUPER] { let f = self.aqui(); c.push(self.a[f].nombre.clone()) }
        // En Ruby se llama también sin paréntesis.
        self.pon(if llama || self.l == L::Ruby && !c.last().is_some_and(|x| x.starts_with(['@', '$']) || x.starts_with(|c: char| c.is_uppercase())) { Hecho::Llama(c) } else { Hecho::Lee(c) })
    }
    /// `preload("res://a/b.gd")` → `a/b`.
    fn pide(&self, k: usize) -> Option<String> {
        if !matches!(self.id(k), Some("preload" | "load" | "require" | "import" | "dofile" | "include" | "IncludeScript" | "require_relative")) { return None }
        let t = match (self.t(k + 1), self.t(k + 2)) { (Some(T::P("(")), Some(T::Txt(t))) | (Some(T::Txt(t)), _) => t, _ => return None };
        let t = t.strip_prefix("res://").or(t.strip_prefix("scripts/vscripts/")).unwrap_or(t);
        Some([".gd", ".lua", ".nut", ".rb"].iter().find_map(|e| t.strip_suffix(e)).unwrap_or(t).to_string())
    }
    /// Lo que declara una línea; devuelve por dónde seguir.
    fn declara(&mut self, k: usize, s: &str, base: i64, inicio: bool, linea: u32) -> Option<usize> {
        let l = self.l;
        let aqui = self.aqui();
        match (l, s) {
            (L::Godot, "func") | (L::Python | L::Renpy, "def") => {
                let Some(n) = self.id(k + 1) else { let q = self.params(k + 1); return Some(q) };
                let padre = if self.a[aqui].que == Que::Funcion && l == L::Godot { 1 } else { aqui };
                self.abre(Que::Funcion, n, linea, base, padre);
                let q = self.params(k + 2);
                Some(self.tipos(q))
            }
            (L::Ruby, "def") => {
                let (mut n, mut q) = (self.id(k + 1)?, k + 2);
                if n == "self" && self.es(q, ".") { n = self.id(q + 1)?; q += 2 }
                self.abre(Que::Funcion, n, linea, base, aqui);
                if self.es(q, "(") { return Some(self.params(q)) }
                while q < self.v.len() && self.v[q].linea == linea && !self.es(q, ";") { if let Some(p) = self.id(q) { self.local(p) } q += 1 }
                Some(q)
            }
            (L::Lua | L::Gml | L::Nut, "function") => {
                let Some(n) = self.id(k + 1).filter(|n| *n != "constructor" || l == L::Nut) else {
                    // `x = function (…)`: lo suyo es de quien la contiene, salvo si se le da nombre.
                    let nombre = (k >= 2 && (self.es(k - 1, "=") || self.es(k - 1, "<-") || self.es(k - 1, ":")) && self.a[aqui].que != Que::Funcion).then(|| self.id(k - 2)).flatten();
                    let Some(n) = nombre else { if l == L::Lua { self.abre(Que::Anonima, "", linea, base, aqui); } let q = self.params(k + 1); return Some(q) };
                    self.abre(Que::Funcion, n, linea, base, aqui);
                    return Some(self.params(k + 1));
                };
                let (mut dentro, mut n, mut q) = (aqui, n, k + 2);
                // `function Clase::metodo`, `function Tabla.f`, `function Tabla:f`.
                while matches!(self.t(q), Some(T::P("::" | "." | ":"))) && let Some(m) = self.id(q + 1) {
                    dentro = match self.a.iter().position(|x| x.que == Que::Clase && x.nombre == n && x.padre == dentro) {
                        Some(x) => x,
                        None => { self.a.push(Ambito { que: Que::Clase, nombre: n.into(), linea, padre: dentro, ..Default::default() }); if dentro == 0 { self.publica.push((n.into(), vec![n.into()])) } self.a.len() - 1 }
                    };
                    n = m;
                    q += 2;
                }
                self.abre(Que::Funcion, n, linea, base, dentro);
                if dentro == 0 { self.publica.push((n.into(), vec![n.into()])) }
                Some(self.params(q))
            }
            (L::Nut, "constructor") if self.a[aqui].que == Que::Clase && self.es(k + 1, "(") => { self.abre(Que::Funcion, "constructor", linea, base, aqui); Some(self.params(k + 1)) }
            (_, "class" | "module") if (s == "class" || l == L::Ruby) && inicio && !matches!(l, L::Lua | L::Gml) => {
                let (c, mut q) = self.camino(k + 1);
                let n = c.last()?.clone();
                // En Ruby una clase se puede abrir otra vez.
                let x = match self.a.iter().position(|x| l == L::Ruby && x.que == Que::Clase && x.nombre == n && x.padre == aqui) {
                    Some(x) => { self.pila.push(Abierto { ambito: x, nivel: base }); x }
                    None => { if aqui == 0 { self.publica.push((n.clone(), vec![n.clone()])) } self.abre(Que::Clase, &n, linea, base, aqui) }
                };
                if self.es(q, "<") || self.id(q) == Some("extends") { let (b, z) = self.camino(q + 1); if !b.is_empty() { self.a[x].bases.push(b) } q = z }
                else if self.es(q, "(") { q += 1; while self.id(q).is_some() { let (b, z) = self.camino(q); if !self.es(z, "=") { self.a[x].bases.push(b) } q = if self.es(z, ",") { z + 1 } else { z } } }
                Some(q)
            }
            (L::Godot, "extends") if inicio => {
                if let Some(T::Txt(t)) = self.t(k + 1) {
                    let m = t.trim_start_matches("res://").trim_end_matches(".gd").to_string();
                    self.a[1].bases = vec![m.split('.').map(String::from).collect()];
                    self.a[0].hechos.push(Hecho::Importa { modulo: m, nombre: None, como: None });
                    return Some(k + 2);
                }
                let (b, q) = self.camino(k + 1);
                self.a[1].bases = vec![b];
                Some(q)
            }
            (L::Godot, "class_name") if inicio => { let n = self.id(k + 1)?; self.a[1].nombre = n.into(); Some(k + 2) }
            (L::Godot, "var" | "const" | "signal") | (L::Gml, "var" | "globalvar") | (L::Nut, "local" | "const") | (L::Lua, "local") => {
                if self.id(k + 1) == Some("function") { return Some(k + 1) }
                let mut q = k + 1;
                while let Some(n) = self.id(q) {
                    // Con `= valor` detrás se vuelve a mirar entero, y entonces se sabe qué recibe.
                    if self.a[aqui].que == Que::Funcion { self.local(n) } else if !(q == k + 1 && self.es(q + 1, "=")) { self.pon(Hecho::Escribe(vec![n.into()])) }
                    if !self.es(q + 1, ",") { break }
                    q += 2;
                }
                // El tipo declarado se usa.
                if l == L::Godot && self.es(q + 1, ":") && self.id(q + 2).is_some() { let (c, z) = self.camino(q + 2); self.pon(Hecho::Lee(c)); if self.es(z, "=") { return Some(z + 1) } return Some(z) }
                // El nombre se vuelve a leer con su valor.
                Some(if q == k + 1 { q } else { q + 1 })
            }
            // `x: T = 1`: declara la variable o el campo.
            (L::Python, n) if inicio && self.es(k + 1, ":") && !PALABRAS.contains(&n) && self.id(k + 2).is_some() && self.v[k + 2].abre.is_none() => {
                if self.a[aqui].que == Que::Funcion { self.local(n) } else { self.pon(Hecho::Escribe(vec![n.into()])) }
                let (c, mut q) = self.camino(k + 2);
                self.pon(Hecho::Lee(c));
                while q < self.v.len() && self.v[q].abre.is_none() && !self.es(q, "=") { q += 1 }
                Some(if self.es(q, "=") { q + 1 } else { q })
            }
            (L::Python | L::Renpy, "import") if inicio => {
                let (c, q) = self.camino(k + 1);
                let como = if self.id(q) == Some("as") { self.id(q + 1).map(String::from) } else { c.first().cloned() };
                self.pon(Hecho::Importa { modulo: c.join("."), nombre: None, como });
                Some(if self.id(q) == Some("as") { q + 2 } else { q })
            }
            (L::Python | L::Renpy, "from") if inicio => {
                let mut q = k + 1;
                while self.es(q, ".") || self.es(q, "..") { q += 1 }
                let (c, mut q) = self.camino(q);
                if self.id(q) != Some("import") { return None }
                q += 1;
                while q < self.v.len() && self.v[q].linea == linea {
                    if let Some(n) = self.id(q) {
                        let como = if self.id(q + 1) == Some("as") { q += 2; self.id(q).unwrap_or(n) } else { n };
                        self.pon(Hecho::Importa { modulo: c.join("."), nombre: Some(n.into()), como: Some(como.into()) });
                    }
                    q += 1;
                }
                Some(q)
            }
            (L::Python | L::Renpy, "global") if inicio => {
                let mut q = k + 1;
                while q < self.v.len() && self.v[q].linea == linea { if let Some(n) = self.id(q) { self.a[aqui].bases.push(vec!["global".into(), n.into()]) } q += 1 }
                Some(q)
            }
            (L::Python | L::Renpy | L::Godot | L::Ruby | L::Lua, "for") => { let mut q = k + 1; while q < self.v.len() && self.id(q) != Some("in") && !self.es(q, "=") && self.v[q].linea == linea { if let Some(n) = self.id(q) { self.local(n) } q += 1 } Some(q) }
            _ => None,
        }
    }
    /// `-> Tipo:` detrás de los parámetros.
    fn tipos(&mut self, q: usize) -> usize {
        if self.es(q, "->") && self.id(q + 1).is_some() { let (c, z) = self.camino(q + 1); if c != ["void"] { self.pon(Hecho::Lee(c)) } return z }
        q
    }
    /// Órdenes propias de Ren'Py. Falso si la línea es Python.
    fn renpy(&mut self, k: usize, fin: usize, base: i64) -> bool {
        let linea = self.v[k].linea;
        let python = (k..fin).any(|x| self.id(x) == Some("python")) && self.es(fin - 1, ":");
        match self.id(k) {
            _ if python => { self.python = Some(base as u32); true }
            Some("label" | "screen") => {
                let Some(n) = self.id(k + 1) else { return true };
                self.publica.push((n.into(), vec![n.into()]));
                let padre = 0;
                self.abre(Que::Funcion, n, linea, base, padre);
                self.params(k + 2);
                true
            }
            Some("call" | "jump") => {
                let q = if self.id(k + 1) == Some("screen") { k + 2 } else { k + 1 };
                if let Some(n) = self.id(q).filter(|n| *n != "expression") { self.pon(Hecho::Llama(vec![n.into()])) }
                true
            }
            Some("def" | "class" | "import" | "from" | "return" | "if" | "elif" | "while" | "for") => false,
            Some("define" | "default") => { let (c, q) = self.camino(k + 1); self.a[0].hechos.push(Hecho::Escribe(c)); let mut j = q; while j < fin { if let Some(T::Txt(t)) = self.t(j) { self.pon(Hecho::Texto(t.into())) } j += 1 } true }
            _ if self.es(k, "$") => false,
            x => {
                // `personaje "Lo que dice"`.
                if let (Some(n), Some(T::Txt(_))) = (x, self.t(k + 1)) { self.pon(Hecho::Lee(vec![n.into()])) }
                for j in k..fin { if let Some(T::Txt(t)) = self.t(j) { self.pon(Hecho::Texto(t.into())) } }
                true
            }
        }
    }
}

/// El grafo de unos guiones escritos, enlazados entre sí. Lo que no conoce lo deja como archivo sin más.
pub fn grafo<'a>(v: impl Iterator<Item = (&'a str, &'a str)>) -> Obra {
    let mut o = Obra::default();
    for (ruta, texto) in v {
        let Some(l) = lengua(ruta) else {
            if ruta.ends_with(".cs") || ruta.ends_with(".java") { o.sumar(llaves(ruta, texto)) } else { o.archivo(ruta); }
            continue;
        };
        let modulo = ruta.rsplit_once('.').map_or(ruta, |x| x.0).to_string();
        let corto = modulo.rsplit('/').next().unwrap_or(&modulo).to_string();
        let mut a = vec![Ambito::default()];
        // En Godot cada archivo es una clase.
        if l == L::Godot { a.push(Ambito { que: Que::Clase, nombre: corto.clone(), linea: 1, ..Default::default() }) }
        let mut x = Lee { l, v: trozos(texto, l), pila: if l == L::Godot { vec![Abierto { ambito: 1, nivel: -1 }] } else { vec![] }, a, publica: vec![], python: None, entrega: None };
        x.todo();
        for a in &mut x.a { a.bases.retain(|b| b.first().is_none_or(|x| x != "global")) }
        let clase = if l == L::Godot { Some(x.a[1].nombre.clone()) } else { None };
        let constructor = match l { L::Godot => "_init", L::Ruby => "initialize", L::Nut => "constructor", _ => "__init__" };
        if let Some(c) = &clase { x.publica.push((String::new(), vec![c.clone()])) }
        let globales: Vec<String> = x.publica.iter().filter(|p| !p.0.is_empty()).map(|p| p.0.clone()).chain(clase.clone().filter(|c| *c != corto)).collect();
        let g = Guion { modulo: modulo.clone(), archivo: ruta.into(), ambitos: x.a, reglas: Reglas { constructor, miembros_a_la_vista: matches!(l, L::Godot | L::Nut | L::Ruby), yo_supuesto: true, por_texto: true }, entrega: clase.clone().or(x.entrega), publica: x.publica };
        let mut p = resolver(&g);
        // Salvo en Python, lo que un archivo define arriba del todo lo ven los demás por su nombre.
        if l != L::Python { for n in globales { if let Some((_, k)) = p.publica.iter().find(|q| q.0 == format!("{modulo}.{n}") || clase.as_ref() == Some(&n) && q.0 == modulo).cloned() { p.publica.push((n, k)) } } }
        // Un guion de GameMaker sin funciones es él mismo la función.
        let suelto = corto.trim_start_matches("gml_Script_").trim_start_matches("gml_GlobalScript_");
        if l == L::Gml && !p.publica.iter().any(|x| x.0 == suelto) && let Some(k) = p.hay(&format!("m@{modulo}")) { p.publica.push((suelto.into(), k)) }
        o.sumar(p);
    }
    o.unir_archivos();
    o
}

/// Clases, métodos y campos de un archivo de C# o Java del que no hay más que el texto.
fn llaves(ruta: &str, texto: &str) -> Obra {
    let mut o = Obra::default();
    let a = o.archivo(ruta);
    let v = declaraciones(texto);
    let de = ruta.rsplit_once('.').map_or(ruta, |x| x.0).to_string();
    let mut clases: FxHashMap<String, u32> = FxHashMap::default();
    let mut b = vec![];
    for l in &v {
        let ruta = if l.clase.is_empty() { l.nombre.clone() } else { format!("{}.{}", l.clase, l.nombre) };
        // Los miembros de una clase y las clases de dentro se distinguen por si algo cuelga de ellas.
        let es_clase = l.clase.is_empty() || v.iter().any(|x| x.clase == ruta);
        let (c, letra) = if es_clase { (Clase::Clase, 't') } else if l.params != NADA { (Clase::Funcion, 'f') } else { (Clase::Campo, 'k') };
        let id = format!("{letra}@{de}:{ruta}{}", if c == Clase::Funcion { format!("({})", l.params) } else { String::new() });
        if o.hay(&id).is_some() { continue }
        let k = o.nodo(c, &id, &ruta);
        if let Some(p) = clases.get(&l.clase) { o.contiene(*p, k, Fuente::Sintaxis) } else { o.contiene(a, k, Fuente::Sintaxis) }
        if es_clase { clases.insert(ruta, k); }
        b.push(Buscado { clase: l.clase.clone(), nombre: l.nombre.clone(), params: l.params, nodo: k });
    }
    o.situar_en(a, &v, &b);
    o
}
