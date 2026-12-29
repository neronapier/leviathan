//! Escritura en C.

use crate::ir::*;
use crate::limpia::Usos;
use crate::modulo::*;
use crate::traduce::Cuerpo;
use std::collections::{BTreeSet, HashSet};
use std::fmt::Write;
use wasmparser::ExternalKind;

pub fn c_ty(t: Ty) -> &'static str {
    match t {
        Ty::I32 => "int32_t",
        Ty::I64 => "int64_t",
        Ty::F32 => "float",
        Ty::F64 => "double",
        Ty::V128 => "v128",
        Ty::Ref => "ref",
    }
}

/// Tipo que C da a la expresión escrita.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum N {
    I32,
    U32,
    I64,
    U64,
    Otro,
}

struct T {
    s: String,
    /// Precedencia de C: 15 primaria, 14 unaria, 13 `*`, 12 `+`, 11 `<<`, 10 `<`, 9 `==`, 8 `&`, 7 `^`, 6 `|`, 5 `&&`, 4 `||`, 3 `?:`.
    p: u8,
    n: N,
}

pub struct Func<'m, 'a> {
    m: &'m Modulo<'a>,
    locales: Vec<String>,
    params: usize,
    out: String,
    usos: Usos,
    tipos_l: &'m [Ty],
    tipos_t: &'m [Ty],
    /// Funciones sin definición en el preludio que usa esta función.
    pub ajenas: BTreeSet<String>,
    tipo: u32,
}

pub fn nombres_locales(m: &Modulo, f: u32, params: usize, total: usize) -> Vec<String> {
    let mut usados = HashSet::new();
    let vacio = Default::default();
    let n = m.nom_local.get(&f).unwrap_or(&vacio);
    (0..total)
        .map(|i| {
            let b = match n.get(&(i as u32)) {
                Some(s) if !s.is_empty() => identificador(s),
                _ if i < params => format!("p{i}"),
                _ => format!("l{i}"),
            };
            let de_temp = b.strip_prefix('t').is_some_and(|x| !x.is_empty() && x.bytes().all(|c| c.is_ascii_digit()));
            let mut r = if m.globales.contains(&b) || de_temp { format!("{b}_") } else { b.clone() };
            let mut k = 1;
            while m.globales.contains(&r) || !usados.insert(r.clone()) {
                k += 1;
                r = format!("{b}_{k}");
            }
            r
        })
        .collect()
}

pub fn retorno(m: &Modulo, t: u32) -> String {
    let r = m.tipo_func(t).map_or(&[][..], |f| f.results());
    match r {
        [] => "void".into(),
        [a] => c_ty(ty(*a)).into(),
        _ => format!("R{}", m.canon(t)),
    }
}

pub fn cabecera(m: &Modulo, f: u32, con: Option<&[String]>) -> String {
    let t = m.funcs[f as usize];
    let ps: Vec<String> = m
        .tipo_func(t)
        .map_or(&[][..], |f| f.params())
        .iter()
        .enumerate()
        .map(|(i, t)| match con {
            Some(n) => format!("{} {}", c_ty(ty(*t)), n[i]),
            None => c_ty(ty(*t)).to_string(),
        })
        .collect();
    format!("{} {}({})", retorno(m, t), m.c_func[f as usize], if ps.is_empty() { "void".into() } else { ps.join(", ") })
}

/// Texto de la función y nombres sin definición que necesita.
pub fn funcion(m: &Modulo, f: &Funcion, c: &Cuerpo) -> (String, BTreeSet<String>) {
    let locales = nombres_locales(m, f.indice, c.params.len(), c.locales.len());
    let mut p = Func {
        m,
        params: c.params.len(),
        out: String::new(),
        usos: Usos::de(&c.s),
        tipos_l: &c.locales,
        tipos_t: &c.temps,
        ajenas: BTreeSet::new(),
        tipo: m.funcs[f.indice as usize],
        locales,
    };
    let cab = cabecera(m, f.indice, Some(&p.locales));
    let mut r = format!("static {cab} {{\n");
    // Las variables que no pueden declararse donde se asignan.
    let vars = (0..c.locales.len() as u32).map(V::Local).skip(p.params).chain((0..c.temps.len() as u32).map(V::Temp));
    let mut por_tipo: Vec<(Ty, Vec<String>)> = vec![];
    for v in vars {
        if p.usos.ve(v).is_none_or(|u| u.usos + u.defs == 0) || p.usos.declarable(v, p.params) {
            continue;
        }
        let t = p.tipo_de(v);
        let n = match (v, t) {
            (V::Temp(_), _) | (_, Ty::V128 | Ty::Ref) => p.var(v),
            _ => format!("{} = 0", p.var(v)),
        };
        match por_tipo.iter_mut().find(|x| x.0 == t) {
            Some(x) => x.1.push(n),
            None => por_tipo.push((t, vec![n])),
        }
    }
    for (t, ns) in &por_tipo {
        for g in ns.chunks(12) {
            let ini = if matches!(t, Ty::V128 | Ty::Ref) { g.iter().map(|n| format!("{n} = {{0}}")).collect::<Vec<_>>().join(", ") } else { g.join(", ") };
            let _ = writeln!(r, "    {} {ini};", c_ty(*t));
        }
    }
    if !por_tipo.is_empty() {
        r.push('\n');
    }
    p.lista(&c.s, 1);
    r.push_str(&p.out);
    r.push_str("}\n");
    (r, p.ajenas)
}

fn doble(x: f64) -> String {
    format!("{x:?}")
}

impl Func<'_, '_> {
    fn tipo_de(&self, v: V) -> Ty {
        match v {
            V::Local(i) => self.tipos_l[i as usize],
            V::Temp(i) => self.tipos_t[i as usize],
        }
    }

    fn var(&self, v: V) -> String {
        match v {
            V::Local(i) => self.locales[i as usize].clone(),
            V::Temp(i) => format!("t{i}"),
        }
    }

    fn sangra(&mut self, h: usize) {
        for _ in 0..h.min(40) {
            self.out.push_str("    ");
        }
    }

    fn linea(&mut self, h: usize, s: &str) {
        self.sangra(h);
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn lista(&mut self, v: &[S], h: usize) {
        for (i, s) in v.iter().enumerate() {
            self.sent(s, h, i + 1 == v.len());
        }
    }

    fn valor(&mut self, x: &Ex) -> String {
        // En una asignación C ya convierte el ancho y el signo.
        match x {
            Ex::Conv(Conv::ExtS, a) => self.con_signo(a, true, 0),
            Ex::Conv(Conv::ExtU, a) => self.con_signo(a, false, 0),
            Ex::Conv(Conv::Recorta, a) => self.ex(a).s,
            Ex::I32(k) => format!("{}{}", self.ex(x).s, self.nota_cadena(*k)),
            _ => self.ex(x).s,
        }
    }

    fn nota_cadena(&self, k: i32) -> String {
        self.m.cadena(k as u32).map_or(String::new(), |s| format!(" /* \"{s}\" */"))
    }

    fn cond(&mut self, x: &Ex) -> String {
        self.ex(x).s
    }

    fn sent(&mut self, s: &S, h: usize, ultima: bool) {
        match s {
            S::Pon(v, x) => {
                let n = self.var(*v);
                if self.usos.declarable(*v, self.params) {
                    let e = self.valor(x);
                    let t = c_ty(self.tipo_de(*v));
                    return self.linea(h, &format!("{t} {n} = {e};"));
                }
                // x = x + y → x += y
                if let Ex::Bin(o, Ty::I32 | Ty::I64 | Ty::F32 | Ty::F64, a, b) = x
                    && matches!(**a, Ex::Var(w, _) if w == *v)
                    && let Some(op) = match o {
                        Bo::Mas => Some("+"),
                        Bo::Menos => Some("-"),
                        Bo::Por => Some("*"),
                        Bo::Y => Some("&"),
                        Bo::O => Some("|"),
                        Bo::X => Some("^"),
                        Bo::Div => Some("/"),
                        _ => None,
                    }
                {
                    let e = match (&**b, op) {
                        (Ex::I32(k), "+") if *k < 0 && *k != i32::MIN => return self.linea(h, &format!("{n} -= {};", -k)),
                        (Ex::I64(k), "+") if *k < 0 && *k != i64::MIN => return self.linea(h, &format!("{n} -= {};", self.i64(-k))),
                        _ => self.ex(b).s,
                    };
                    return self.linea(h, &format!("{n} {op}= {e};"));
                }
                let e = self.valor(x);
                self.linea(h, &format!("{n} = {e};"));
            }
            S::PonGlob(g, x) => {
                let e = self.valor(x);
                let n = self.m.c_glob[*g as usize].clone();
                self.linea(h, &format!("{n} = {e};"));
            }
            S::Guarda(m, p, d, x) => {
                let (p, x) = (self.dir(p), self.valor(x));
                self.linea(h, &format!("{m}({p}, {d}) = {x};"));
            }
            S::Ex(x) => {
                let e = self.ex(x).s;
                let e = if matches!(x, Ex::Llama(..) | Ex::Indirecta(..) | Ex::Fn(..)) { e } else { format!("(void)({e})") };
                self.linea(h, &format!("{e};"));
            }
            S::Varios(ts, x, t) => {
                let e = self.ex(x).s;
                self.linea(h, "{");
                self.linea(h + 1, &format!("R{} r = {e};", self.m.canon(*t)));
                for (i, (v, _)) in ts.iter().enumerate() {
                    let n = self.var(*v);
                    self.linea(h + 1, &format!("{n} = r.r{i};"));
                }
                self.linea(h, "}");
            }
            S::Si(c, a, b) => {
                let c = self.cond(c);
                self.linea(h, &format!("if ({c}) {{"));
                self.lista(a, h + 1);
                let mut b = b;
                loop {
                    match &b[..] {
                        [] => break,
                        [S::Si(c, x, y)] => {
                            let c = self.cond(c);
                            self.linea(h, &format!("}} else if ({c}) {{"));
                            self.lista(x, h + 1);
                            b = y;
                        }
                        _ => {
                            self.linea(h, "} else {");
                            self.lista(b, h + 1);
                            break;
                        }
                    }
                }
                self.linea(h, "}");
            }
            S::Mientras(c, b) => {
                let c = self.cond(c);
                self.linea(h, &format!("while ({c}) {{"));
                self.lista(b, h + 1);
                self.linea(h, "}");
            }
            S::Hasta(b, c) => {
                self.linea(h, "do {");
                self.lista(b, h + 1);
                let c = self.cond(c);
                self.linea(h, &format!("}} while ({c});"));
            }
            S::Siempre(b) => {
                self.linea(h, "for (;;) {");
                self.lista(b, h + 1);
                self.linea(h, "}");
            }
            S::Conmuta(x, casos) => {
                let x = self.sin_signo(x, 0);
                self.linea(h, &format!("switch ({x}) {{"));
                for c in casos {
                    for g in c.vals.chunks(16) {
                        let l: Vec<String> = g.iter().map(|v| format!("case {v}:")).collect();
                        self.linea(h, &l.join(" "));
                    }
                    if c.defecto {
                        self.linea(h, "default:");
                    }
                    let llaves = c.cuerpo.iter().any(|s| matches!(s, S::Pon(v, _) if self.usos.declarable(*v, self.params)));
                    if llaves {
                        self.linea(h, "{");
                    }
                    self.lista(&c.cuerpo, h + 1);
                    if c.cae {
                        self.linea(h + 1, "/* sigue en el caso siguiente */");
                    } else if !matches!(c.cuerpo.last(), Some(S::Retorna(_) | S::Trampa | S::Rompe | S::Continua | S::Salta(_))) {
                        self.linea(h + 1, "break;");
                    }
                    if llaves {
                        self.linea(h, "}");
                    }
                }
                self.linea(h, "}");
            }
            S::Retorna(v) => match &v[..] {
                [] if ultima && h == 1 => {}
                [] => self.linea(h, "return;"),
                [x] => {
                    let e = self.valor(x);
                    self.linea(h, &format!("return {e};"));
                }
                v => {
                    let e: Vec<String> = v.iter().map(|x| self.valor(x)).collect();
                    let t = self.m.canon(self.tipo);
                    self.linea(h, &format!("return (R{t}){{{}}};", e.join(", ")));
                }
            },
            S::Trampa => self.linea(h, "trampa();"),
            S::Rompe => self.linea(h, "break;"),
            S::Continua => self.linea(h, "continue;"),
            S::Salta(l) => self.linea(h, &format!("goto etiqueta_{l};")),
            S::Etiqueta(l) => self.linea(h.saturating_sub(1), &format!("etiqueta_{l}:;")),
            // `limpia` no deja ninguno; si quedara, se ve.
            S::Bloque(l, b) | S::Bucle(l, b) => {
                self.linea(h, &format!("/* bloque {l} sin estructurar */"));
                self.lista(b, h + 1);
            }
        }
    }

    fn i64(&self, k: i64) -> String {
        if k == i64::MIN {
            "INT64_MIN".into()
        } else if k > 0xffff && (k & 0xfff == 0 || k & 0xfff == 0xfff) {
            format!("0x{k:x}LL")
        } else {
            format!("{k}LL")
        }
    }

    fn sub(&mut self, x: &Ex, p: u8) -> (String, N) {
        let t = self.ex(x);
        (if t.p < p { format!("({})", t.s) } else { t.s }, t.n)
    }

    /// Escribe la expresión con el signo pedido y, si hace falta, un molde.
    fn con_signo(&mut self, x: &Ex, signo: bool, p: u8) -> String {
        let ancho = x.ty();
        match x {
            Ex::I32(k) if !signo => return if *k >= 0 { format!("{k}u") } else { format!("0x{k:x}u") },
            Ex::I64(k) if !signo => return if *k >= 0 { format!("{k}ULL") } else { format!("0x{k:x}ULL") },
            _ => {}
        }
        let t = self.ex(x);
        let quiere = match (ancho, signo) {
            (Ty::I32, true) => N::I32,
            (Ty::I32, false) => N::U32,
            (Ty::I64, true) => N::I64,
            _ => N::U64,
        };
        if t.n == quiere {
            return if t.p < p { format!("({})", t.s) } else { t.s };
        }
        let c = match quiere {
            N::I32 => "int32_t",
            N::U32 => "uint32_t",
            N::I64 => "int64_t",
            _ => "uint64_t",
        };
        let r = if t.p < 14 { format!("({c})({})", t.s) } else { format!("({c}){}", t.s) };
        if p > 14 { format!("({r})") } else { r }
    }

    fn sin_signo(&mut self, x: &Ex, p: u8) -> String {
        self.con_signo(x, false, p)
    }

    fn dir(&mut self, x: &Ex) -> String {
        match x {
            Ex::I32(k) => format!("{}", *k as u32),
            _ => self.ex(x).s,
        }
    }

    fn args(&mut self, v: &[Ex]) -> String {
        let a: Vec<String> = v.iter().map(|x| self.valor(x)).collect();
        a.join(", ")
    }

    fn ex(&mut self, x: &Ex) -> T {
        let nat = |t: Ty| match t {
            Ty::I32 => N::I32,
            Ty::I64 => N::I64,
            _ => N::Otro,
        };
        let n = nat(x.ty());
        match x {
            Ex::I32(k) => {
                let k = *k;
                let s = if k == i32::MIN {
                    "INT32_MIN".into()
                } else if k > 0xffff && (k.count_ones() == 1 || (k as u32).wrapping_add(1).count_ones() <= 1) {
                    format!("0x{k:x}")
                } else {
                    k.to_string()
                };
                T { s, p: if k < 0 { 14 } else { 15 }, n }
            }
            Ex::I64(k) => T { s: self.i64(*k), p: if *k < 0 { 14 } else { 15 }, n },
            Ex::F32(b) => {
                let f = f32::from_bits(*b);
                let s = if f.is_nan() { format!("w_f32_bits(0x{b:08x})") } else if f.is_infinite() { if f > 0.0 { "INFINITY".into() } else { "-INFINITY".into() } } else { format!("{f:?}f") };
                T { p: if s.starts_with('-') { 14 } else { 15 }, s, n }
            }
            Ex::F64(b) => {
                let f = f64::from_bits(*b);
                let s = if f.is_nan() { format!("w_f64_bits(0x{b:016x})") } else if f.is_infinite() { if f > 0.0 { "(double)INFINITY".into() } else { "(double)-INFINITY".into() } } else { doble(f) };
                T { p: if s.starts_with(['-', '(']) { 14 } else { 15 }, s, n }
            }
            Ex::Var(v, _) => T { s: self.var(*v), p: 15, n },
            Ex::Glob(g, _) => T { s: self.m.c_glob[*g as usize].clone(), p: 15, n },
            Ex::Bin(o, t, a, b) => self.bin(*o, *t, a, b),
            Ex::No(a) => {
                let s = self.sub(a, 14).0;
                T { s: format!("!{s}"), p: 14, n: N::I32 }
            }
            Ex::Neg(a) => {
                let (s, _) = self.sub(a, 14);
                T { s: if s.starts_with('-') { format!("-({s})") } else { format!("-{s}") }, p: 14, n }
            }
            Ex::Conv(c, a) => {
                let (m, s, n) = match c {
                    Conv::Recorta => ("int32_t", self.sub(a, 14).0, N::I32),
                    Conv::ExtS => ("int64_t", self.con_signo(a, true, 14), N::I64),
                    Conv::ExtU => ("uint64_t", self.con_signo(a, false, 14), N::U64),
                    Conv::AFlotaS(t) => (c_ty(*t), self.con_signo(a, true, 14), N::Otro),
                    Conv::AFlotaU(t) => (c_ty(*t), self.con_signo(a, false, 14), N::Otro),
                    Conv::Flota(t) => (c_ty(*t), self.sub(a, 14).0, N::Otro),
                };
                T { s: format!("({m}){s}"), p: 14, n }
            }
            Ex::Fn(f, v, t) => {
                if f.starts_with('(') {
                    let s = self.sub(&v[0], 14).0;
                    return if *t == Ty::I64 { T { s: format!("(int64_t){f}{s}"), p: 14, n } } else { T { s: format!("{f}{s}"), p: 14, n } };
                }
                if f.ends_with(')') {
                    return T { s: f.to_string(), p: 15, n };
                }
                if !f.starts_with("w_") && !crate::es_de_c(f) {
                    let ps: Vec<&str> = v.iter().map(|x| c_ty(x.ty())).collect();
                    self.ajenas.insert(format!("{} {f}({})", if *t == Ty::I32 && f.contains("_store") { "void" } else { c_ty(*t) }, if ps.is_empty() { "void".into() } else { ps.join(", ") }));
                }
                let a = self.args(v);
                // Las que devuelven un entero sin signo.
                let n = if f.starts_with("w_u32_") { N::U32 } else if f.starts_with("w_u64_") { N::U64 } else if matches!(&**f, "w_paginas" | "w_crece") { if *t == Ty::I32 { N::U32 } else { N::U64 } } else { n };
                T { s: format!("{f}({a})"), p: 15, n }
            }
            Ex::Llama(f, v, _) => {
                let a = self.args(v);
                T { s: format!("{}({a})", self.m.c_func[*f as usize]), p: 15, n }
            }
            Ex::Indirecta(k, t, i, v, _) => {
                let i = self.valor(i);
                let a = self.args(v);
                let t = self.m.canon(*t);
                T { s: format!("((T{t})w_func(&tabla{k}, {i}, {t}))({a})"), p: 15, n }
            }
            Ex::Carga(m, p, d, t) => {
                let s = format!("{m}({}, {d})", self.dir(p));
                // En C el acceso estrecho es `int`.
                match (*t, *m) {
                    (Ty::I64, "M_I64") => T { s, p: 15, n: N::I64 },
                    (Ty::I64, _) => T { s: format!("(int64_t){s}"), p: 14, n: N::I64 },
                    _ => T { s, p: 15, n },
                }
            }
            Ex::Sel(c, a, b) => {
                let c = self.sub(c, 4).0;
                let ((a, x), (b, y)) = (self.sub(a, 4), self.sub(b, 4));
                T { s: format!("{c} ? {a} : {b}"), p: 3, n: une(x, y) }
            }
            Ex::YLog(a, b) => {
                let (a, b) = (self.sub(a, 5).0, self.sub(b, 5).0);
                T { s: format!("{a} && {b}"), p: 5, n: N::I32 }
            }
            Ex::OLog(a, b) => {
                let mut f = |x: &Ex| {
                    let t = self.ex(x);
                    if t.p < 4 || t.p == 5 { format!("({})", t.s) } else { t.s }
                };
                T { s: format!("{} || {}", f(a), f(b)), p: 4, n: N::I32 }
            }
        }
    }

    fn bin(&mut self, o: Bo, t: Ty, a: &Ex, b: &Ex) -> T {
        let flota = matches!(t, Ty::F32 | Ty::F64);
        let bits = if t == Ty::I64 { 64 } else { 32 };
        // Restas escritas como suma de una constante negativa.
        if o == Bo::Mas {
            let k = match b {
                Ex::I32(k) if *k < 0 && *k != i32::MIN => Some((-k).to_string()),
                Ex::I64(k) if *k < 0 && *k != i64::MIN => Some(self.i64(-k)),
                _ => None,
            };
            if let Some(k) = k {
                let (a, n) = self.sub(a, 12);
                return T { s: format!("{a} - {k}"), p: 12, n };
            }
        }
        let (op, p) = match o {
            Bo::Mas => ("+", 12),
            Bo::Menos => ("-", 12),
            Bo::Por => ("*", 13),
            Bo::Div | Bo::DivS | Bo::DivU => ("/", 13),
            Bo::RemS | Bo::RemU => ("%", 13),
            Bo::Y => ("&", 8),
            Bo::X => ("^", 7),
            Bo::O => ("|", 6),
            Bo::Shl => ("<<", 11),
            Bo::ShrS | Bo::ShrU => (">>", 11),
            Bo::Ig => ("==", 9),
            Bo::Dis => ("!=", 9),
            Bo::MeS | Bo::MeU => ("<", 10),
            Bo::MaS | Bo::MaU => (">", 10),
            Bo::MeIS | Bo::MeIU => ("<=", 10),
            Bo::MaIS | Bo::MaIU => (">=", 10),
        };
        // gcc avisa si se mezclan estos operadores sin paréntesis.
        let q = if p <= 8 || p == 11 { 13 } else { p };
        match o {
            Bo::DivS | Bo::DivU | Bo::RemS | Bo::RemU => {
                let s = matches!(o, Bo::DivS | Bo::RemS);
                let n = match (bits, s) {
                    (32, true) => N::I32,
                    (32, false) => N::U32,
                    (_, true) => N::I64,
                    _ => N::U64,
                };
                if matches!(b, Ex::I32(k) if *k != 0 && *k != -1) || matches!(b, Ex::I64(k) if *k != 0 && *k != -1) {
                    let (a, b) = (self.con_signo(a, s, 13), self.con_signo(b, s, 14));
                    return T { s: format!("{a} {op} {b}"), p: 13, n };
                }
                let f = if matches!(o, Bo::DivS | Bo::DivU) { "div" } else { "rem" };
                let (a, b) = (self.ex(a).s, self.ex(b).s);
                T { s: format!("w_{f}_{}{bits}({a}, {b})", if s { "s" } else { "u" }), p: 15, n }
            }
            Bo::Shl | Bo::ShrS | Bo::ShrU => {
                let (x, n) = match o {
                    Bo::Shl => self.sub(a, 12),
                    _ => {
                        let s = o == Bo::ShrS;
                        let n = match (bits, s) {
                            (32, true) => N::I32,
                            (32, false) => N::U32,
                            (_, true) => N::I64,
                            _ => N::U64,
                        };
                        (self.con_signo(a, s, 12), n)
                    }
                };
                let k = match b {
                    Ex::I32(k) => (k & 31).to_string(),
                    Ex::I64(k) => (k & 63).to_string(),
                    _ => format!("({} & {})", self.sub(b, 9).0, bits - 1),
                };
                T { s: format!("{x} {op} {k}"), p: 11, n }
            }
            _ if o.compara() && !flota => {
                let u = match o {
                    Bo::MeS | Bo::MaS | Bo::MeIS | Bo::MaIS => Some(true),
                    Bo::MeU | Bo::MaU | Bo::MeIU | Bo::MaIU => Some(false),
                    _ => None,
                };
                let (a, b) = match u {
                    Some(s) => (self.con_signo(a, s, p + 1), self.con_signo(b, s, p + 1)),
                    None => (self.sub(a, p + 1).0, self.sub(b, p + 1).0),
                };
                T { s: format!("{a} {op} {b}"), p, n: N::I32 }
            }
            _ => {
                let (a, x) = self.sub(a, q);
                let (b, y) = self.sub(b, if p <= 8 { q } else { p + 1 });
                let n = if o.compara() { N::I32 } else { une(x, y) };
                T { s: format!("{a} {op} {b}"), p, n }
            }
        }
    }
}

fn une(a: N, b: N) -> N {
    match (a, b) {
        (N::U32, _) | (_, N::U32) => N::U32,
        (N::U64, _) | (_, N::U64) => N::U64,
        _ => a,
    }
}

// ---------- Módulo ----------

fn cte(m: &Modulo, c: &Cte) -> String {
    match c {
        Cte::I32(k) if *k == i32::MIN => "INT32_MIN".into(),
        Cte::I32(k) => k.to_string(),
        Cte::I64(k) if *k == i64::MIN => "INT64_MIN".into(),
        Cte::I64(k) => format!("{k}LL"),
        Cte::F32(b) => {
            let f = f32::from_bits(*b);
            if f.is_finite() { format!("{f:?}f") } else { format!("w_f32_bits(0x{b:08x})") }
        }
        Cte::F64(b) => {
            let f = f64::from_bits(*b);
            if f.is_finite() { doble(f) } else { format!("w_f64_bits(0x{b:016x})") }
        }
        Cte::Glob(g) => m.c_glob.get(*g as usize).cloned().unwrap_or_else(|| "0 /* global desconocido */".into()),
        Cte::Func(f) => match (m.c_func.get(*f as usize), m.funcs.get(*f as usize)) {
            (Some(n), Some(t)) => format!("w_ref({}, {n})", m.canon(*t)),
            _ => "w_nula() /* función desconocida */".into(),
        },
        Cte::Nula => "w_nula()".into(),
        Cte::Bin(o, a, b) => format!("({} {o} {})", cte(m, a), cte(m, b)),
        Cte::Rara(s) => format!("0 /* inicialización no traducida: {} */", s.replace("*/", "* /")),
    }
}

fn rara(c: &Cte) -> bool {
    match c {
        Cte::Rara(_) => true,
        Cte::Bin(_, a, b) => rara(a) || rara(b),
        _ => false,
    }
}

fn comentario(s: &str) -> String {
    s.chars().take(300).map(|c| if c.is_control() { ' ' } else { c }).collect::<String>().replace("*/", "* /").replace("/*", "/ *")
}

/// Nombres de la biblioteca de C que un módulo suele definir por su cuenta.
const DE_LIBC: &[&str] = &[
    "abort", "abs", "acos", "acosf", "acosh", "aligned_alloc", "asin", "asinf", "asinh", "at_quick_exit", "atan", "atan2", "atan2f", "atanf", "atanh", "atexit", "atof", "atoi", "atol", "atoll", "bcmp", "bcopy",
    "bsearch", "bzero", "calloc", "cbrt", "cos", "cosf", "cosh", "div", "erf", "erfc", "exit", "exp", "exp2", "expf", "expm1", "fdim", "fma", "fmax", "fmaxf", "fmin", "fminf", "fmod", "fmodf", "free", "frexp",
    "frexpf", "getenv", "hypot", "ilogb", "index", "labs", "ldexp", "ldexpf", "ldiv", "lgamma", "llabs", "lldiv", "llrint", "llround", "log", "log10", "log1p", "log2", "logb", "logf", "lrint", "lround", "malloc",
    "mblen", "mbstowcs", "mbtowc", "memchr", "memcmp", "memcpy", "memmove", "memset", "mempcpy", "modf", "modff", "nan", "nearbyint", "nextafter", "pow", "powf", "qsort", "quick_exit", "rand", "realloc", "remainder",
    "remquo", "rindex", "round", "roundf", "scalbln", "scalbn", "scalbnf", "sin", "sinf", "sinh", "srand", "strcat", "strchr", "strcmp", "strcoll", "strcpy", "strcspn", "strdup", "strerror", "strlen", "strncat",
    "strncmp", "strncpy", "strndup", "strnlen", "strpbrk", "strrchr", "strspn", "strstr", "strtod", "strtof", "strtok", "strtol", "strtold", "strtoll", "strtoul", "strtoull", "strxfrm", "system", "tan", "tanf", "tanh",
    "tgamma", "wcstombs", "wctomb", "printf", "puts", "putchar", "sprintf", "snprintf", "fprintf", "vprintf", "vsnprintf", "fputs", "fputc", "fwrite", "fread", "fopen", "fclose", "fflush", "write", "read", "open", "close",
    "signbit", "isnan", "isinf", "isfinite", "isnormal", "fpclassify",
];

pub struct Partes {
    pub apoyo: String,
    pub datos: String,
    pub codigo: String,
}

pub fn modulo(m: &mut Modulo, funcs: Vec<(String, BTreeSet<String>)>) -> Partes {
    let mut notas = vec![];
    let mut o = String::new();
    let nom = m.nombre.clone().map_or(String::new(), |n| format!(" «{}»", comentario(&n)));
    let _ = writeln!(o, "/* Módulo WebAssembly{nom}: {} funciones, {} importadas. */", m.funcs.len(), m.imp_funcs.len());
    o.push_str("#include \"wasm.h\"\n\n");
    let choca: Vec<&String> = m.c_func.iter().chain(&m.c_glob).filter(|n| DE_LIBC.contains(&n.as_str())).collect();
    if !choca.is_empty() {
        o.push_str("/* Nombres propios del módulo que ya existen en la biblioteca de C. */\n");
        for n in choca {
            let _ = writeln!(o, "#undef {n}\n#define {n} wasm_{n}");
        }
        o.push('\n');
    }
    // Firmas.
    let mut n = 0;
    for i in 0..m.tipos.len() as u32 {
        let (Some(f), true) = (m.tipo_func(i), m.canon(i) == i) else { continue };
        if f.results().len() > 1 {
            let c: Vec<String> = f.results().iter().enumerate().map(|(k, t)| format!("{} r{k};", c_ty(ty(*t)))).collect();
            let _ = writeln!(o, "typedef struct {{ {} }} R{i};", c.join(" "));
        }
        let ps: Vec<&str> = f.params().iter().map(|t| c_ty(ty(*t))).collect();
        let _ = writeln!(o, "typedef {} (*T{i})({});", retorno(m, i), if ps.is_empty() { "void".into() } else { ps.join(", ") });
        n += 1;
    }
    if n > 0 {
        o.push('\n');
    }
    // Importaciones.
    if !m.imp_funcs.is_empty() {
        o.push_str("/* Funciones importadas. */\n");
        for (i, x) in m.imp_funcs.iter().enumerate() {
            let _ = writeln!(o, "extern {}; /* {}.{} */", cabecera(m, i as u32, None), comentario(&x.modulo), comentario(&x.campo));
        }
        o.push('\n');
    }
    let ajenas: BTreeSet<&String> = funcs.iter().flat_map(|f| &f.1).collect();
    if !ajenas.is_empty() {
        o.push_str("/* Instrucciones sin equivalente en C estándar, con su nombre de WebAssembly. */\n");
        for a in &ajenas {
            let _ = writeln!(o, "extern {a};");
        }
        o.push('\n');
        notas.push(format!("{} instrucciones distintas (SIMD, atómicas u otras) se escriben como llamadas con su nombre", ajenas.len()));
    }
    // Memorias, tablas y globales.
    let expo = |k: ExternalKind, i: usize| -> String {
        let e: Vec<String> = m.exportes.iter().filter(|e| e.1 == k && e.2 as usize == i).map(|e| format!("«{}»", comentario(&e.0))).collect();
        if e.is_empty() { String::new() } else { format!("; exportada como {}", e.join(", ")) }
    };
    for (i, t) in m.mems.iter().enumerate() {
        let imp = m.imp_mems.get(i).map_or(String::new(), |x| format!("; importada de {}.{}", comentario(&x.modulo), comentario(&x.campo)));
        let max = t.maximum.map_or(String::new(), |x| format!(", máximo {x}"));
        let _ = writeln!(o, "/* Memoria {i}: {} páginas{max}{imp}{}. */", t.initial, expo(ExternalKind::Memory, i));
    }
    for (i, t) in m.tablas.iter().enumerate() {
        let imp = m.imp_tablas.get(i).map_or(String::new(), |x| format!("; importada de {}.{}", comentario(&x.modulo), comentario(&x.campo)));
        let _ = writeln!(o, "static w_tabla tabla{i}; /* {} elementos{imp}{} */", t.initial, expo(ExternalKind::Table, i));
    }
    let nimp = m.imp_globs.len();
    let mut tarde = String::new();
    for (i, g) in m.globs.iter().enumerate() {
        let t = ty(g.content_type);
        let n = &m.c_glob[i];
        if let Some(x) = m.imp_globs.get(i) {
            let _ = writeln!(o, "extern {} {n}; /* {}.{} */", c_ty(t), comentario(&x.modulo), comentario(&x.campo));
            continue;
        }
        let e = expo(ExternalKind::Global, i);
        let e = if e.is_empty() { e } else { format!(" /* {} */", &e[2..]) };
        let ini = m.ini_globs.get(i - nimp);
        match ini {
            Some(c @ (Cte::I32(_) | Cte::I64(_))) => {
                let _ = writeln!(o, "static {} {n} = {};{e}", c_ty(t), cte(m, c));
            }
            Some(Cte::F32(b)) if f32::from_bits(*b).is_finite() => {
                let _ = writeln!(o, "static float {n} = {:?}f;{e}", f32::from_bits(*b));
            }
            Some(Cte::F64(b)) if f64::from_bits(*b).is_finite() => {
                let _ = writeln!(o, "static double {n} = {:?};{e}", f64::from_bits(*b));
            }
            c => {
                let _ = writeln!(o, "static {} {n};{e}", c_ty(t));
                if let Some(c) = c {
                    if rara(c) {
                        notas.push(format!("valor inicial de la global {n} sin traducir"));
                        let _ = writeln!(tarde, "    /* {n} = {} */", cte(m, c).replace("/*", "").replace("*/", ""));
                    } else {
                        let _ = writeln!(tarde, "    {n} = {};", cte(m, c));
                    }
                }
            }
        }
    }
    o.push('\n');
    for f in &m.codigo {
        let _ = writeln!(o, "static {};", cabecera(m, f.indice, None));
    }
    o.push_str("\n#include \"datos.h\"\n\n");
    let mut expo_f: std::collections::HashMap<u32, Vec<String>> = Default::default();
    for e in m.exportes.iter().filter(|e| matches!(e.1, ExternalKind::Func | ExternalKind::FuncExact)) {
        expo_f.entry(e.2).or_default().push(format!("«{}»", comentario(&e.0)));
    }
    for (f, (t, _)) in m.codigo.iter().zip(&funcs) {
        let orig = m.nom_func.get(&f.indice).filter(|n| **n != m.c_func[f.indice as usize]);
        let mut c = vec![];
        if let Some(n) = orig {
            c.push(comentario(n));
        }
        if let Some(e) = expo_f.get(&f.indice) {
            c.push(format!("exportada como {}", e.join(", ")));
        }
        if !c.is_empty() {
            let _ = writeln!(o, "/* {} */", c.join("; "));
        }
        o.push_str(t);
        o.push('\n');
    }
    // Datos y puesta en marcha.
    let mut d = String::from("/* Segmentos de datos. */\n");
    let mut ini = String::from("/* Puesta en marcha del módulo: memoria, globales, tablas, datos y función inicial. */\nstatic void inicia(void) {\n");
    if let Some(t) = m.mems.first() {
        let _ = writeln!(ini, "    w_max_paginas = {};", t.maximum.unwrap_or(if t.memory64 { 1 << 32 } else { 1 << (32 - t.page_size_log2.unwrap_or(16).min(32)) }));
        if t.initial > 0 {
            let _ = writeln!(ini, "    w_crece({});", t.initial);
        }
    }
    ini.push_str(&tarde);
    for (i, t) in m.tablas.iter().enumerate() {
        let _ = writeln!(ini, "    tabla{i} = w_nueva_tabla({});", t.initial);
        if let Some(Some(c)) = m.ini_tablas.get(i) {
            let _ = writeln!(ini, "    for (uint32_t i = 0; i < tabla{i}.n; i++) tabla{i}.v[i] = {};", cte(m, c));
        }
    }
    for (i, e) in m.elems.iter().enumerate() {
        let Some((t, pos)) = &e.donde else {
            if !e.declarado {
                let v: Vec<String> = e.items.iter().map(|x| cte(m, x)).collect();
                let _ = writeln!(ini, "    /* elementos pasivos {i}: {} */", comentario(&v.join(", ")));
            }
            continue;
        };
        if e.items.is_empty() {
            continue;
        }
        if rara(pos) || e.items.iter().any(rara) {
            notas.push(format!("segmento de elementos {i} con inicialización sin traducir"));
        }
        let _ = writeln!(ini, "    {{\n        uint32_t b = {};\n        w_elem(&tabla{t}, b + {});", cte(m, pos), e.items.len() - 1);
        for (k, x) in e.items.iter().enumerate() {
            let _ = writeln!(ini, "        tabla{t}.v[b + {k}] = {};", cte(m, x));
        }
        ini.push_str("    }\n");
    }
    for (i, s) in m.datos.iter().enumerate() {
        let _ = write!(d, "static const char dato{i}[{}] =", s.bytes.len() + 1);
        literal(s.bytes, &mut d);
        d.push_str(";\n");
        if let Some((mem, pos)) = &s.donde {
            if *mem != 0 {
                notas.push(format!("segmento de datos {i} de la memoria {mem}: solo se conserva su contenido"));
                continue;
            }
            if rara(pos) {
                notas.push(format!("posición del segmento de datos {i} sin traducir"));
            }
            let _ = writeln!(ini, "    w_copia_segmento(dato{i}, {}, (w_dir_t){}, 0, {});", s.bytes.len(), cte(m, pos), s.bytes.len());
        } else {
            let _ = writeln!(
                d,
                "static uint32_t dato{i}_tam = {};\nstatic inline void w_copia_dato_{i}(w_dir_t d, uint32_t o, uint32_t n) {{ w_copia_segmento(dato{i}, dato{i}_tam, d, o, n); }}\nstatic inline void w_suelta_dato_{i}(void) {{ dato{i}_tam = 0; }}",
                s.bytes.len()
            );
        }
    }
    if let Some(f) = m.arranque.and_then(|f| m.c_func.get(f as usize)) {
        let _ = writeln!(ini, "    {f}();");
    }
    ini.push_str("}\n");
    o.push_str(&ini);
    let (m64, pag) = m.mems.first().map_or((false, 16), |t| (t.memory64, t.page_size_log2.unwrap_or(16)));
    let apoyo = include_str!("preludio.h").replacen(
        "#include <string.h>\n",
        &format!("#include <string.h>\n\ntypedef uint{}_t w_dir_t; /* direcciones de la memoria */\n#define W_PAGINA {pag} /* log2 del tamaño de página */\n", if m64 { 64 } else { 32 }),
        1,
    );
    m.notas.extend(notas);
    Partes { apoyo, datos: d, codigo: o }
}

/// Bytes como cadena de C, en líneas cortas.
fn literal(b: &[u8], o: &mut String) {
    if b.is_empty() {
        o.push_str(" \"\"");
        return;
    }
    let mut ancho = 0;
    let mut abierta = false;
    for (i, &c) in b.iter().enumerate() {
        if !abierta {
            o.push_str("\n    \"");
            abierta = true;
            ancho = 0;
        }
        let antes = o.len();
        match c {
            b'\n' => o.push_str("\\n"),
            b'"' => o.push_str("\\\""),
            b'\\' => o.push_str("\\\\"),
            // `??` podría formar un trígrafo.
            b'?' => o.push_str("\\?"),
            32..=126 => o.push(c as char),
            _ if b.get(i + 1).is_some_and(|n| n.is_ascii_digit()) => {
                let _ = write!(o, "\\{c:03o}");
            }
            _ => {
                let _ = write!(o, "\\{c:o}");
            }
        }
        ancho += o.len() - antes;
        if ancho > 110 || c == b'\n' {
            o.push('"');
            abierta = false;
        }
    }
    if abierta {
        o.push('"');
    }
}
