//! Árbol de C que emite Leviathan, su escritura y su significado exacto.
//! Los enteros con signo desbordan dando la vuelta (como `-fwrapv`).
use crate::emular::{self, Memoria};
use crate::f80::X;
use crate::ir::{masc, signo, B, U};
use rustc_hash::FxHashMap;
use std::fmt::Write;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Ty {
    Bool,
    I(u8),
    N(u8),
    F(u8),
}
impl Ty {
    pub fn bits(self) -> u8 {
        match self {
            Ty::Bool => 1,
            Ty::I(w) | Ty::N(w) | Ty::F(w) => w,
        }
    }
    pub fn nombre(self) -> &'static str {
        match self {
            Ty::Bool => "bool",
            Ty::I(8) => "int8_t",
            Ty::I(16) => "int16_t",
            Ty::I(32) => "int",
            Ty::I(_) => "int64_t",
            Ty::N(8) => "uint8_t",
            Ty::N(16) => "uint16_t",
            Ty::N(32) => "unsigned",
            Ty::N(_) => "uint64_t",
            Ty::F(32) => "float",
            Ty::F(_) => "double",
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum E {
    Var(String, Ty),
    Num(u64, Ty),
    /// Conversión de valor de C.
    Cast(Ty, Box<E>),
    /// Mismos bits vistos como otro tipo.
    Bits(Ty, Box<E>),
    Un(U, Ty, Box<E>),
    /// Operación entre operandos del mismo tipo, que se indica.
    Bin(B, Ty, Box<E>, Box<E>),
    Div { resto: bool, t: Ty, a: Box<E>, b: Box<E> },
    /// Dividendo de doble ancho.
    DivLarga { resto: bool, t: Ty, hi: Box<E>, lo: Box<E>, b: Box<E> },
    Si(Box<E>, Box<E>, Box<E>),
    /// a * b + c con un solo redondeo.
    Fma(Ty, Box<[E; 3]>),
    /// Operación de x87 sobre dos valores de 80 bits, cada uno como (significando, signo y exponente).
    /// El segundo campo dice qué parte del resultado se toma.
    X87(X, u8, Ty, Box<[E; 4]>),
    Mem(Ty, Box<E>),
    /// Dirección dentro del marco de pila propio.
    Marco(i64),
    /// Dirección por encima del marco: a partir de la pila que había al entrar.
    Entrada(i64),
    /// Dirección de un dato del programa, con el texto que la representa.
    Dato(u64, String),
    Rotl(Ty, Box<E>, Box<E>),
    /// Dirección de un campo: `&((tipo *)base)->campo`, que está en `desp` y se declara con `t`.
    /// Con `t` vacío el campo se declara como puntero.
    Campo { base: Box<E>, tipo: Arc<str>, campo: Arc<str>, desp: u64, t: Option<Ty> },
    /// Dirección de un elemento: `&((t *)base)[i]`. El índice se extiende según su tipo.
    Indice { base: Box<E>, t: Ty, i: Box<E> },
    /// El mismo valor, que en el C tiene tipo puntero (`struct x *`).
    Apunta(Box<E>, Arc<str>),
}
impl E {
    /// Lo mismo, dicho sin campos, índices ni punteros.
    pub fn bajar(&self) -> E {
        let mas = |a: &E, b: E| E::Bin(B::Add, Ty::N(64), Box::new(a.clone()), Box::new(b));
        match self {
            E::Campo { base, desp, .. } => mas(base, E::Num(*desp, Ty::N(64))),
            E::Indice { base, t, i } => mas(base, E::Bin(B::Mul, Ty::N(64), Box::new(if tipo(i) == Ty::N(64) { (**i).clone() } else { E::Cast(Ty::N(64), i.clone()) }), Box::new(E::Num(t.bits() as u64 / 8, Ty::N(64))))),
            E::Apunta(x, _) => (**x).clone(),
            x => x.clone(),
        }
    }
}
#[derive(Clone, PartialEq, Debug)]
pub enum Dest {
    Func(u64, String),
    Ranura(u64, String),
    Puntero(E),
}
#[derive(Clone, PartialEq, Debug)]
pub enum S {
    /// El último dato de estas tres es la instrucción de la que salen (0 si no hay una sola).
    Asigna(String, Ty, E, u64),
    Guarda(Ty, E, E, u64),
    /// `r2` recibe la segunda mitad cuando la función devuelve dos registros.
    /// `mas`: los que se recogen cuando devuelve varios: posición entre todos los registros de resultados del convenio, variable y tipo.
    Llama { r: Option<(String, Ty)>, r2: Option<String>, mas: Vec<(usize, String, Ty)>, a: Dest, args: Vec<E>, dir: u64,
        /// Lo que la función llamada declara devolver.
        ret: crate::func::Ret },
    Si(E, Vec<S>, Vec<S>),
    Mientras(E, Vec<S>),
    Hasta(Vec<S>, E),
    Bucle(Vec<S>),
    /// `for (inicio; condición; paso)`: inicio y paso son asignaciones, y `continue` ejecuta el paso.
    Para(Box<S>, E, Box<S>, Vec<S>),
    Conmuta(E, Vec<(Vec<u64>, Vec<S>)>, Vec<S>),
    Rompe,
    Continua,
    Ve(usize),
    Etiqueta(usize),
    Retorna(Option<E>),
    RetornaPar(E, E),
    /// Varios resultados, primero los enteros.
    RetornaVarios(Vec<E>),
    Trampa,
}
#[derive(Clone, Debug)]
pub struct FuncionC {
    pub nombre: String,
    pub ret: Option<Ty>,
    pub par: bool,
    /// Devuelve dos `double`.
    pub par_doble: bool,
    /// Devuelve varios resultados: cuántos enteros y cuántos de coma flotante.
    pub varios: Option<(u8, u8)>,
    /// Devuelve un `long double`.
    pub largo: bool,
    pub variadica: bool,
    pub params: Vec<(String, Ty)>,
    pub vars: Vec<(String, Ty)>,
    pub marco: Option<(i64, u64)>,
    /// Registros cuyo valor al entrar usa la función sin que sean parámetros.
    pub registros: Vec<(String, crate::ir::Reg)>,
    /// Expresión de C que da la base de los datos propios de cada hilo (FS en Linux), si se conoce.
    pub base_hilo: Option<String>,
    pub cuerpo: Vec<S>,
    /// Parámetros y variables de 64 bits que se declaran como punteros: (nombre, tipo de C).
    pub punteros: Vec<(String, Arc<str>)>,
}

// ---- Escritura ----

/// Tipos y ayudas que usa el texto generado (C17 con extensiones de GNU). Las cuentas con signo dan
/// la vuelta al desbordar: se compila con `-fwrapv -fno-strict-aliasing`.
pub const PRELUDIO: &str = include_str!("preludio.h");

fn numero(v: u64, t: Ty) -> String {
    match t {
        Ty::Bool => if v != 0 { "true" } else { "false" }.into(),
        Ty::F(32) => flot(f32::from_bits(v as u32) as f64, format!("{:?}f", f32::from_bits(v as u32)), v, t),
        Ty::F(_) => flot(f64::from_bits(v), format!("{:?}", f64::from_bits(v)), v, t),
        Ty::I(w) => {
            let s = signo(v, w);
            let suf = if w == 64 && s as i32 as i64 != s { "LL" } else { "" };
            if s == i64::MIN { "INT64_MIN".into() } else if s == i32::MIN as i64 { "INT32_MIN".into() } else if s.abs() < 65536 { format!("{s}") } else if s < 0 { format!("-0x{:x}{suf}", -s) } else { format!("0x{s:x}{suf}") }
        }
        Ty::N(w) => {
            let _ = w;
            let suf = if v > u32::MAX as u64 { "ULL" } else if v > i32::MAX as u64 { "u" } else { "" };
            if v < 65536 { format!("{v}{suf}") } else { format!("0x{v:x}{suf}") }
        }
    }
}
fn flot(x: f64, s: String, v: u64, t: Ty) -> String {
    if x.is_finite() { s } else { format!("{}(0x{v:x})", reinterpreta(t)) }
}
fn reinterpreta(t: Ty) -> &'static str {
    match t {
        Ty::F(32) => "bits_float",
        Ty::F(_) => "bits_double",
        Ty::I(32) | Ty::N(32) => "float_bits",
        _ => "double_bits",
    }
}
fn oper(op: B) -> (&'static str, u8) {
    match op {
        B::Mul | B::FMul => ("*", 12),
        B::FDiv => ("/", 12),
        B::Add | B::FAdd => ("+", 11),
        B::Sub | B::FSub => ("-", 11),
        B::Shl => ("<<", 10),
        B::Shr | B::Sar => (">>", 10),
        B::Ult | B::Slt | B::FLt => ("<", 9),
        B::Eq | B::FEq => ("==", 8),
        B::And => ("&", 7),
        B::Xor => ("^", 6),
        B::Or => ("|", 5),
        _ => ("?", 0),
    }
}
/// Cómo declara un parámetro la función a la que se llama.
pub enum Param {
    /// Sin prototipo: admite cualquier cosa.
    Libre,
    Entero,
    Puntero(Arc<str>),
}
pub type Firmas<'a> = dyn Fn(&Dest, usize) -> Param + 'a;
/// Lo que hace falta saber de fuera para escribir una sentencia.
struct Cx<'a> {
    f: &'a FuncionC,
    firmas: &'a Firmas<'a>,
}
impl Cx<'_> {
    fn puntero(&self, n: &str) -> Option<&Arc<str>> {
        self.f.punteros.iter().find(|p| p.0 == n).map(|p| &p.1)
    }
}
/// Una expresión que se guarda donde C espera un puntero `t`.
fn a_puntero(e: &E, t: &str) -> String {
    let entero = |t: Ty| t.bits() == 64 && matches!(t, Ty::I(_) | Ty::N(_));
    match e {
        E::Cast(c, x) if entero(*c) && entero(tipo(x)) => a_puntero(x, t),
        E::Apunta(..) | E::Campo { .. } | E::Indice { .. } => suelto(e, 0),
        E::Dato(_, s) => s.clone(),
        E::Num(0, _) => "0".into(),
        _ => format!("({t}){}", esc(e, 14)),
    }
}
/// Una expresión que ya es un puntero, sin convertirla a entero.
fn suelto(e: &E, p: u8) -> String {
    match e {
        E::Apunta(x, _) => match &**x {
            E::Mem(_, d) => lugar(Ty::N(64), d, p),
            x => esc(x, p),
        },
        E::Campo { .. } | E::Indice { .. } => { let s = format!("&{}", objeto(e)); if p > 14 { format!("({s})") } else { s } }
        _ => esc(e, p),
    }
}
/// Lo que hay en la dirección de un campo o de un elemento: `p->campo`, `v[i]`.
fn objeto(e: &E) -> String {
    match e {
        E::Campo { base, tipo, campo, .. } => match &**base {
            E::Apunta(_, t) if t.strip_suffix(" *") == Some(tipo) => format!("{}->{campo}", suelto(base, 20)),
            b => format!("(({tipo} *){})->{campo}", suelto(b, 14)),
        },
        E::Indice { base, t, i } => {
            let igual = match &**base {
                E::Apunta(_, x) => x.strip_suffix(" *") == Some(t.nombre()),
                E::Indice { t: x, .. } => x == t,
                E::Campo { t: x, .. } => *x == Some(*t),
                _ => false,
            };
            let b = if igual { suelto(base, 20) } else { format!("(({} *){})", t.nombre(), suelto(base, 14)) };
            format!("{b}[{}]", esc(i, 0))
        }
        _ => unreachable!("no es un campo ni un elemento"),
    }
}
/// El objeto de tipo `t` que está en la dirección `d`, a la izquierda o a la derecha de una asignación.
fn lugar(t: Ty, d: &E, p: u8) -> String {
    let entero = |t: Ty| matches!(t, Ty::I(_) | Ty::N(_));
    let (s, q) = match d {
        E::Dato(_, s) => (format!("*({} *){s}", t.nombre()), 14),
        E::Campo { t: x, .. } if x.is_none_or(|x| x == t || entero(x) && entero(t) && x.bits() == t.bits()) && t.bits() == x.map_or(64, |x| x.bits()) && (x.is_some() || entero(t)) => (objeto(d), 20),
        E::Indice { t: x, .. } if *x == t => (objeto(d), 20),
        E::Apunta(b, x) if x.strip_suffix(" *") == Some(t.nombre()) => (format!("*{}", suelto(&E::Apunta(b.clone(), x.clone()), 14)), 14),
        d => (format!("*({} *){}", t.nombre(), if matches!(d, E::Apunta(..) | E::Campo { .. } | E::Indice { .. }) { suelto(d, 14) } else { format!("({})", esc(d, 0)) }), 14),
    };
    if q < p { format!("({s})") } else { s }
}
fn redondeo80(m: u8) -> &'static str {
    ["roundevenl", "floorl", "ceill", "truncl"][m as usize & 3]
}
/// Un valor de 80 bits como `long double`. Si las dos partes salen de la misma operación, se escribe esta.
fn largo(m: &E, se: &E, p: u8) -> String {
    match (m, se) {
        (E::X87(a, 0, _, x), E::X87(b, 1, _, y)) if a == b && x == y => operacion80(*a, x, p),
        // Las dos partes de una misma variable `partes80`.
        (E::Var(a, _), E::Var(b, _)) if a.strip_suffix(".p.m").is_some_and(|x| b.strip_suffix(".p.se") == Some(x)) => format!("{}.x", &a[..a.len() - 4]),
        _ => format!("real80({}, {})", esc(m, 0), esc(se, 0)),
    }
}
fn operacion80(op: X, v: &[E; 4], p: u8) -> String {
    let bin = |s: &str, q: u8| (format!("{} {s} {}", largo(&v[0], &v[1], q), largo(&v[2], &v[3], q + 1)), q);
    let (s, q) = match op {
        X::Suma => bin("+", 11),
        X::Resta => bin("-", 11),
        X::Mul => bin("*", 12),
        X::Div => bin("/", 12),
        X::Raiz => (format!("sqrtl({})", largo(&v[0], &v[1], 0)), 20),
        X::Escala => (format!("escala80({}, {})", largo(&v[0], &v[1], 0), largo(&v[2], &v[3], 0)), 20),
        X::Resto => (format!("fmodl({}, {})", largo(&v[0], &v[1], 0), largo(&v[2], &v[3], 0)), 20),
        X::Redondeo(m) => (format!("{}({})", redondeo80(m), largo(&v[0], &v[1], 0)), 20),
        // El operando ya trae su tipo: int64_t, float o double.
        _ => (format!("(long double){}", esc(&v[0], 14)), 14),
    };
    if q < p { format!("({s})") } else { s }
}
/// Escribe una expresión; `p` es la precedencia mínima que no necesita paréntesis.
pub fn esc(e: &E, p: u8) -> String {
    let (s, q) = match e {
        E::Apunta(..) | E::Campo { .. } | E::Indice { .. } => (format!("(uint64_t){}", suelto(e, 14)), 14),
        // Dos punteros del mismo tipo, o uno y cero, se comparan sin convertir.
        E::Bin(B::Eq, Ty::N(64), a, b) if sin_convertir(a, b) => (format!("{} == {}", suelto(a, 8), suelto(b, 9)), 8),
        E::Un(U::Not, Ty::Bool, x) if matches!(&**x, E::Bin(B::Eq, Ty::N(64), a, b) if sin_convertir(a, b)) => {
            let E::Bin(_, _, a, b) = &**x else { unreachable!() };
            (format!("{} != {}", suelto(a, 8), suelto(b, 9)), 8)
        }
        E::Var(n, _) => (n.clone(), 20),
        E::Num(v, t) => { let s = numero(*v, *t); let q = if s.starts_with('-') { 14 } else { 20 }; (s, q) }
        E::Cast(t, a) => (format!("({}){}", t.nombre(), esc(a, 14)), 14),
        E::Bits(t, a) => (format!("{}({})", reinterpreta(*t), esc(a, 0)), 20),
        E::Un(op, t, a) => match op {
            U::Not if *t == Ty::Bool => match &**a {
                E::Bin(B::Eq | B::FEq, _, x, y) => (format!("{} != {}", esc(x, 8), esc(y, 9)), 8),
                E::Bin(B::Ult | B::Slt, _, x, y) => match &**y {
                    // !(x < k) se lee mejor como x > k - 1 solo si k es constante; se usa >=.
                    _ => match &**x {
                        E::Num(..) => (format!("{} <= {}", esc(y, 9), esc(x, 10)), 9),
                        _ => (format!("{} >= {}", esc(x, 9), esc(y, 10)), 9),
                    },
                },
                _ => (format!("!{}", esc(a, 14)), 14),
            },
            U::Not => (format!("~{}", esc(a, 14)), 14),
            U::Neg => { let s = esc(a, 14); (if s.starts_with('-') { format!("-({s})") } else { format!("-{s}") }, 14) }
            U::Popcnt => (format!("popcount{}({})", t.bits(), esc(a, 0)), 20),
            U::Clz => (format!("clz{}({})", t.bits(), esc(a, 0)), 20),
            U::Ctz => (format!("ctz{}({})", t.bits(), esc(a, 0)), 20),
            U::Bswap => (format!("bswap{}({})", t.bits(), esc(a, 0)), 20),
            // El tipo de estas es flotante: el argumento ya llega como tal.
            U::FSqrt => (format!("{}({})", if t.bits() == 32 { "sqrtf" } else { "sqrt" }, esc(a, 0)), 20),
            U::AInt => (format!("truncar{}({})", t.bits(), esc(a, 0)), 20),
            U::AIntRedondeo => (format!("redondear{}({})", t.bits(), esc(a, 0)), 20),
            U::FSuelo | U::FTecho | U::FTrunca | U::FLejos | U::FPar => {
                let n = match op { U::FSuelo => "floor", U::FTecho => "ceil", U::FTrunca => "trunc", U::FLejos => "round", _ => "roundeven" };
                (format!("{n}{}({})", if t.bits() == 32 { "f" } else { "" }, esc(a, 0)), 20)
            }
            _ => (format!("{op:?}({})", esc(a, 0)), 20),
        },
        E::Bin(op, t, a, b) => {
            if *t == Ty::Bool {
                let (s, q) = match op {
                    B::And => ("&&", 4),
                    B::Or => ("||", 3),
                    B::Xor => ("!=", 8),
                    _ => ("==", 8),
                };
                (format!("{} {s} {}", esc(a, if *op == B::Or { 5 } else { q }), esc(b, if *op == B::Or { 5 } else { q + 1 })), q)
            } else {
                match op {
                    B::MulHU | B::MulHS => (format!("mul_alta_{}{}({}, {})", if *op == B::MulHU { 'u' } else { 'i' }, t.bits(), esc(a, 0), esc(b, 0)), 20),
                    B::FMin => (format!("fp_min({}, {})", esc(a, 0), esc(b, 0)), 20),
                    B::FMax => (format!("fp_max({}, {})", esc(a, 0), esc(b, 0)), 20),
                    B::FDesord => (format!("isunordered({}, {})", esc(a, 0), esc(b, 0)), 20),
                    // Una constante a la izquierda se lee mejor a la derecha.
                    B::Slt | B::Ult if matches!(**a, E::Num(..)) => (format!("{} > {}", esc(b, 9), esc(a, 10)), 9),
                    B::Add if matches!(&**b, E::Num(v, Ty::I(w)) if signo(*v, *w) < 0 && signo(*v, *w) != i64::MIN && signo(*v, *w) != i32::MIN as i64) => {
                        let E::Num(v, t) = &**b else { unreachable!() };
                        (format!("{} - {}", esc(a, 11), numero(v.wrapping_neg() & masc(t.bits()), *t)), 11)
                    }
                    _ => {
                        let (s, q) = oper(*op);
                        // Mezclar bits y aritmética sin paréntesis confunde.
                        let m = if matches!(op, B::And | B::Or | B::Xor | B::Shl | B::Shr | B::Sar) { 13 } else { q };
                        // La base de un desplazamiento fija su ancho.
                        let a = &match &**a { E::Num(v, t) if matches!(op, B::Shl | B::Shr | B::Sar) => E::Cast(*t, Box::new(E::Num(*v, *t))), x => x.clone() };
                        (format!("{} {s} {}", esc(a, m), esc(b, if m == 13 { 13 } else { q + 1 })), q)
                    }
                }
            }
        }
        E::Div { resto, a, b, .. } => (format!("{} {} {}", esc(a, 12), if *resto { "%" } else { "/" }, esc(b, 13)), 12),
        E::DivLarga { resto, t, hi, lo, b } => (format!("{}_larg{}({}, {}, {})", if *resto { "resto" } else { "division" }, if matches!(t, Ty::I(_)) { format!("a_i{}", t.bits()) } else { format!("a_u{}", t.bits()) }, esc(hi, 0), esc(lo, 0), esc(b, 0)), 20),
        E::Si(c, a, b) => (format!("{} ? {} : {}", esc(c, 3), esc(a, 2), esc(b, 2)), 2),
        E::Mem(t, d) => match &**d {
            // El campo se declara con otro signo, o como puntero: se lee y se convierte.
            E::Campo { t: x, .. } if *x != Some(*t) && matches!(t, Ty::I(_) | Ty::N(_)) && x.is_none_or(|x| matches!(x, Ty::I(_) | Ty::N(_))) && x.map_or(64, |x| x.bits()) == t.bits() => (format!("({}){}", t.nombre(), objeto(d)), 14),
            d => { let s = lugar(*t, d, 0); let q = if s.starts_with('*') { 14 } else { 20 }; (s, q) }
        },
        E::Marco(d) => (format!("(uint64_t)&marco[{d}]"), 14),
        E::Entrada(0) => ("pila_al_entrar".into(), 20),
        E::Entrada(d) => (format!("pila_al_entrar + {d}"), 12),
        E::Dato(_, s) => (format!("(uint64_t){s}"), 14),
        E::Fma(t, v) => (format!("{}({}, {}, {})", if t.bits() == 32 { "fmaf" } else { "fma" }, esc(&v[0], 0), esc(&v[1], 0), esc(&v[2], 0)), 20),
        E::X87(op, parte, t, v) => match op {
            X::Igual => (format!("{} == {}", largo(&v[0], &v[1], 8), largo(&v[2], &v[3], 9)), 8),
            X::Menor => (format!("{} < {}", largo(&v[0], &v[1], 9), largo(&v[2], &v[3], 10)), 9),
            X::Desord => (format!("isunordered({}, {})", largo(&v[0], &v[1], 0), largo(&v[2], &v[3], 0)), 20),
            X::AF32 | X::AF64 => (format!("({}){}", t.nombre(), largo(&v[0], &v[1], 14)), 14),
            X::AEntero(m) => (format!("real80_a_int{}({}({}))", t.bits(), redondeo80(*m), largo(&v[0], &v[1], 0)), 20),
            _ => (format!("{}({})", if *parte == 0 { "real80_m" } else { "real80_se" }, operacion80(*op, v, 0)), 20),
        },
        E::Rotl(t, a, n) => (format!("rotl{}({}, {})", t.bits(), esc(a, 0), esc(n, 0)), 20),
    };
    if q < p { format!("({s})") } else { s }
}

fn suelto_o_dato(e: &E) -> String {
    match e { E::Dato(_, s) => s.clone(), _ => suelto(e, 0) }
}
fn sin_convertir(a: &E, b: &E) -> bool {
    match (a, b) {
        (E::Apunta(_, x), E::Apunta(_, y)) => x == y,
        (E::Apunta(..), E::Num(0, _)) => true,
        _ => false,
    }
}

impl FuncionC {
    /// Tipo con el que se declara un parámetro o una variable, con el espacio que lo separa del nombre.
    fn declarado(&self, n: &str, t: Ty) -> String {
        self.punteros.iter().find(|p| p.0 == n).map_or_else(|| format!("{} ", t.nombre()), |p| p.1.to_string())
    }
    /// Declaración para usar la función antes de definirla.
    pub fn prototipo(&self) -> String {
        let ps: Vec<_> = self.params.iter().map(|(n, t)| self.declarado(n, *t).trim_end().to_string()).collect();
        // Los argumentos variables se recogen de los registros: la lista de parámetros no compromete a quien llama.
        let ps = if self.variadica { String::new() } else if ps.is_empty() { "void".into() } else { ps.join(", ") };
        format!("{} {}({ps});", self.tipo_ret(), self.nombre)
    }
    /// La primera línea de su definición, con los parámetros por su nombre. Una variádica no dice cuántos recibe.
    pub fn definicion(&self) -> String {
        let ps: Vec<_> = self.params.iter().map(|(n, t)| format!("{}{n}", self.declarado(n, *t))).collect();
        let ps = if self.variadica { String::new() } else if ps.is_empty() { "void".into() } else { ps.join(", ") };
        format!("{} {}({ps})", self.tipo_ret(), self.nombre)
    }
    fn tipo_ret(&self) -> String {
        if let Some(v) = self.varios { return tipo_varios(v) }
        if self.par { "par64" } else if self.par_doble { "par_doble" } else if self.largo { "long double" } else { self.ret.map_or("void", |t| t.nombre()) }.into()
    }
    pub fn escribir(&self) -> String {
        self.escribir_con_origen(&|_, _| Param::Entero).0
    }
    /// Texto y, para las líneas que salen de una instrucción concreta, (línea desde 1, dirección).
    /// `firmas`: cómo se declara lo que se llama; las conversiones entre punteros y enteros se escriben siempre.
    pub fn escribir_con_origen(&self, firmas: &Firmas) -> (String, Vec<(usize, u64)>) {
        let mut sitios = vec![];
        let s = self.texto(&mut sitios, firmas);
        let (mut linea, mut i) = (1, 0);
        let origen = sitios.into_iter().map(|(p, d)| {
            linea += s.as_bytes()[i..p].iter().filter(|c| **c == b'\n').count();
            i = p;
            (linea, d)
        }).collect();
        (s, origen)
    }
    fn texto(&self, sitios: &mut Vec<(usize, u64)>, firmas: &Firmas) -> String {
        let mut s = String::new();
        let ps: Vec<_> = self.params.iter().map(|(n, t)| format!("{}{n}", self.declarado(n, *t))).collect();
        // Con argumentos variables cada llamada pasa los que quiere: la forma antigua no fija cuántos.
        let lista = if ps.is_empty() { "void".into() } else if self.variadica {
            format!("{}) {}", self.params.iter().map(|p| p.0.as_str()).collect::<Vec<_>>().join(", "), ps.iter().map(|p| format!("{p};")).collect::<Vec<_>>().join(" "))
        } else { ps.join(", ") + ")" };
        let lista = if ps.is_empty() { lista + ")" } else { lista };
        let _ = writeln!(s, "{} {}({}\n{{", self.tipo_ret(), self.nombre, lista);
        let mut pares = std::collections::BTreeSet::new();
        for (n, t) in &self.vars {
            // `r1.a` y `r1.b` son las mitades de una misma variable.
            if let Some((b, m)) = n.split_once('.') {
                if pares.insert(b) {
                    let _ = writeln!(s, "    {} {b};", if let Some(v) = de_varios(b) { v } else if m.starts_with("p.") { "partes80".into() } else if b.ends_with('d') { "par_doble".into() } else { "par64".into() });
                }
                continue;
            }
            let _ = writeln!(s, "    {}{n};", self.declarado(n, *t));
        }
        for (n, r) in &self.registros {
            // En una función variádica, AL acota los registros vectoriales ocupados: guardarlos todos no cambia nada.
            let _ = writeln!(s, "    uint64_t {n}{}; /* registro {} al entrar */", if self.variadica && r.0 == 0 { " = 8".into() } else if let (crate::ir::Reg::FS, Some(b)) = (*r, &self.base_hilo) { format!(" = {b}") } else { String::new() }, r.0);
        }
        if let Some((_, n)) = self.marco {
            let _ = writeln!(s, "    _Alignas(16) uint8_t marco[{n}];");
        }
        if !self.vars.is_empty() || self.marco.is_some() {
            s.push('\n');
        }
        bloque(&mut s, &self.cuerpo, 1, sitios, &Cx { f: self, firmas });
        s.push_str("}\n");
        s
    }
}
/// Una asignación, sin el punto y coma.
fn asigna(v: &str, e: &E, cx: &Cx) -> String {
    // p = &p[k] se escribe p += k.
    if let E::Indice { base, i, t: w } = e && matches!(&**base, E::Apunta(x, y) if matches!(&**x, E::Var(n, _) if n == v) && y.strip_suffix(" *") == Some(w.nombre())) {
        return match &**i {
            E::Num(1, _) => format!("{v}++"),
            E::Num(k, t) if signo(*k, t.bits()) == -1 => format!("{v}--"),
            E::Num(k, t) if signo(*k, t.bits()) < 0 => format!("{v} -= {}", numero(k.wrapping_neg() & masc(t.bits()), *t)),
            i => format!("{v} += {}", esc(i, 0)),
        };
    }
    // x = x + k se escribe x += k.
    let corto = match e {
        E::Bin(op, tb, a, b) if *tb != Ty::Bool && matches!(&**a, E::Var(n, _) if n == v) && !matches!(op, B::Ult | B::Slt | B::Eq | B::FEq | B::FLt | B::FDesord | B::MulHU | B::MulHS | B::FMin | B::FMax) => {
            let t = esc(e, 0);
            t.strip_prefix(&format!("{v} ")).and_then(|r| r.split_once(' ').map(|(o, _)| (o.to_string(), esc(b, 0)))).map(|(o, r)| (o.clone(), if o == "-" { r.trim_start_matches('-').to_string() } else { r })).filter(|(o, r)| !(o == "-" && matches!(op, B::Add) && r.contains(' ')))
        }
        _ => None,
    };
    match corto {
        Some((o, r)) if r == "1" && (o == "+" || o == "-") => format!("{v}{o}{o}"),
        Some((o, r)) => format!("{v} {o}= {r}"),
        None => format!("{v} = {}", cx.puntero(v).map_or_else(|| esc(e, 0), |t| a_puntero(e, t))),
    }
}
fn bloque(s: &mut String, v: &[S], n: usize, sitios: &mut Vec<(usize, u64)>, cx: &Cx) {
    let sg = "    ".repeat(n);
    for x in v {
        if let S::Asigna(.., d) | S::Guarda(.., d) | S::Llama { dir: d, .. } = x {
            if *d != 0 {
                sitios.push((s.len(), *d));
            }
        }
        match x {
            S::Asigna(v, _, e, _) => {
                let _ = writeln!(s, "{sg}{};", asigna(v, e, cx));
            }
            S::Guarda(t, d, e, _) => { let _ = writeln!(s, "{sg}{} = {};", lugar(*t, d, 0), if matches!(d, E::Campo { t: None, .. }) && t.bits() == 64 && !matches!(t, Ty::F(_)) { a_puntero(e, "void *") } else { esc(e, 0) }); }
            S::Llama { mas, a, args, ret, .. } if !mas.is_empty() => {
                let base = mas[0].1.split('.').next().unwrap_or_default();
                let t = de_varios(base).unwrap_or_default();
                let quien = match a { Dest::Func(_, n) | Dest::Ranura(_, n) => n.clone(), Dest::Puntero(e) => esc(e, 0) };
                let ps = || args.iter().map(|x| tipo(x).nombre()).collect::<Vec<_>>().join(", ");
                // Si no es lo que declara la función, se recogen los registros tal como quedan.
                let igual = matches!(ret, crate::func::Ret::Varios(..)) && tipo_varios(ret.cuenta()) == t;
                let (f, con_tipo) = match a { Dest::Func(..) | Dest::Ranura(..) if igual => (quien, false), _ => (format!("(({t} (*)({}))({quien}))", ps()), true) };
                let a: Vec<_> = args.iter().enumerate().map(|(k, x)| match (cx.firmas)(a, k) {
                    _ if con_tipo => esc(x, 0),
                    Param::Libre => suelto_o_dato(x),
                    Param::Entero => esc(x, 0),
                    Param::Puntero(t) => a_puntero(x, &t),
                }).collect();
                let _ = writeln!(s, "{sg}{base} = {f}({});", a.join(", "));
            }
            S::Llama { r, r2, a, args, ret, .. } => {
                let largo = r2.as_ref().is_some_and(|n| n.ends_with(".p.se"));
                let doble = if largo { "long double" } else if r2.as_ref().is_some_and(|n| n.ends_with("d.b")) { "par_doble" } else { "par64" };
                // Lo que se recoge no es lo que la función declara: se lee del registro en que está, sin convertir su valor.
                let otro = {
                    use crate::func::Ret;
                    match (r, ret) {
                        _ if r2.is_some() => !matches!((ret, largo), (Ret::Par | Ret::ParFlot, false) | (Ret::Real80, true)),
                        (Some((_, Ty::F(_))), Ret::Flotante(_) | Ret::ParFlot) => false,
                        (Some((_, Ty::F(_))), _) => true,
                        (Some(_), ret) => matches!(ret, Ret::Nada | Ret::Flotante(_) | Ret::ParFlot | Ret::Real80 | Ret::Varios(..)),
                        (None, _) => false,
                    }
                };
                let f = match a {
                    Dest::Func(_, n) | Dest::Ranura(_, n) if otro => {
                        let ret = if r2.is_some() { doble } else if matches!(r, Some((_, Ty::F(_)))) { "double" } else { "uint64_t" };
                        // Sin prototipo, un `float` viajaría como `double`.
                        let ps = if args.iter().any(|x| tipo(x) == Ty::F(32)) { args.iter().map(|x| tipo(x).nombre()).collect::<Vec<_>>().join(", ") } else { String::new() };
                        if ret == "uint64_t" && ps.is_empty() { format!("((funcion *){n})") } else { format!("(({ret} (*)({ps})){n})") }
                    }
                    Dest::Func(_, n) | Dest::Ranura(_, n) => n.clone(),
                    // Con flotantes hace falta el tipo completo: sin él, C los pasaría y recogería de otra forma.
                    Dest::Puntero(e) if matches!(r, Some((_, Ty::F(_)))) || r2.is_some() || args.iter().any(|x| matches!(tipo(x), Ty::F(_))) => {
                        let ret = if r2.is_some() { doble } else { r.as_ref().map_or("void", |r| r.1.nombre()) };
                        format!("(({ret} (*)({}))({}))", args.iter().map(|x| tipo(x).nombre()).collect::<Vec<_>>().join(", "), esc(e, 0))
                    }
                    Dest::Puntero(e) => format!("(*(funcion *)({}))", esc(e, 0)),
                };
                let con_tipo = f.starts_with("((") && f.contains("_t");
                let a: Vec<_> = args.iter().enumerate().map(|(k, x)| match (cx.firmas)(a, k) {
                    // La conversión de la propia llamada borra su prototipo, o da otro con enteros.
                    _ if con_tipo => esc(x, 0),
                    _ if f.starts_with('(') => suelto_o_dato(x),
                    Param::Libre => suelto_o_dato(x),
                    Param::Entero => esc(x, 0),
                    Param::Puntero(t) => a_puntero(x, &t),
                }).collect();
                let pt = r.as_ref().filter(|_| r2.is_none()).and_then(|r| cx.puntero(&r.0)).map_or(String::new(), |t| format!("({t})"));
                let r = r.as_ref().map(|r| &r.0).or(r2.as_ref()).map_or(String::new(), |n| format!("{} = ", if r2.is_some() { n.split('.').next().unwrap().to_string() + if largo { ".x" } else { "" } } else { n.clone() }));
                let _ = writeln!(s, "{sg}{r}{pt}{f}({}){};", a.join(", "), if !otro && matches!(ret, crate::func::Ret::Par | crate::func::Ret::ParFlot) && r2.is_none() && !r.is_empty() { ".a" } else { "" });
            }
            S::Si(c, a, b) => {
                let _ = writeln!(s, "{sg}if ({}) {{", esc(c, 0));
                bloque(s, a, n + 1, sitios, cx);
                let mut b = b;
                while let [S::Si(c, x, y)] = &b[..] {
                    let _ = writeln!(s, "{sg}}} else if ({}) {{", esc(c, 0));
                    bloque(s, x, n + 1, sitios, cx);
                    b = y;
                }
                if !b.is_empty() {
                    let _ = writeln!(s, "{sg}}} else {{");
                    bloque(s, b, n + 1, sitios, cx);
                }
                let _ = writeln!(s, "{sg}}}");
            }
            S::Mientras(c, b) => {
                let _ = writeln!(s, "{sg}while ({}) {{", esc(c, 0));
                bloque(s, b, n + 1, sitios, cx);
                let _ = writeln!(s, "{sg}}}");
            }
            S::Hasta(b, c) => {
                let _ = writeln!(s, "{sg}do {{");
                bloque(s, b, n + 1, sitios, cx);
                let _ = writeln!(s, "{sg}}} while ({});", esc(c, 0));
            }
            S::Bucle(b) => {
                let _ = writeln!(s, "{sg}while (true) {{");
                bloque(s, b, n + 1, sitios, cx);
                let _ = writeln!(s, "{sg}}}");
            }
            S::Para(i, c, p, b) => {
                for x in [i, p] {
                    if let S::Asigna(_, _, _, d) = &**x && *d != 0 { sitios.push((s.len(), *d)); }
                }
                let t = |x: &S| if let S::Asigna(v, _, e, _) = x { asigna(v, e, cx) } else { String::new() };
                let _ = writeln!(s, "{sg}for ({};{}; {}) {{", t(i), if matches!(c, E::Num(1, _)) { String::new() } else { format!(" {}", esc(c, 0)) }, t(p));
                bloque(s, b, n + 1, sitios, cx);
                let _ = writeln!(s, "{sg}}}");
            }
            S::Conmuta(e, cs, d) => {
                let _ = writeln!(s, "{sg}switch ({}) {{", esc(e, 0));
                for (ks, b) in cs {
                    for k in ks {
                        let _ = writeln!(s, "{sg}case {}:", numero(*k, Ty::I(tipo(e).bits())));
                    }
                    bloque(s, b, n + 1, sitios, cx);
                }
                if !d.is_empty() {
                    let _ = writeln!(s, "{sg}default:");
                    bloque(s, d, n + 1, sitios, cx);
                }
                let _ = writeln!(s, "{sg}}}");
            }
            S::Rompe => { let _ = writeln!(s, "{sg}break;"); }
            S::Continua => { let _ = writeln!(s, "{sg}continue;"); }
            S::Ve(l) => { let _ = writeln!(s, "{sg}goto L{l};"); }
            S::Etiqueta(l) => { let _ = writeln!(s, "{}L{l}:;", "    ".repeat(n - 1)); }
            S::Retorna(None) => { let _ = writeln!(s, "{sg}return;"); }
            S::Retorna(Some(e)) => { let _ = writeln!(s, "{sg}return {};", esc(e, 0)); }
            S::RetornaVarios(v) => {
                let (e, f) = cx.f.varios.unwrap_or_default();
                let l = |v: &[E]| v.iter().map(|x| esc(x, 0)).collect::<Vec<_>>().join(", ");
                let (a, b) = v.split_at(e as usize);
                let c = match (e, f) { (_, 0) => format!("{{{}}}", l(a)), (0, _) => format!(".f = {{{}}}", l(b)), _ => format!("{{{}}}, {{{}}}", l(a), l(b)) };
                let _ = writeln!(s, "{sg}return ({}){{{c}}};", tipo_varios((e, f)));
            }
            S::RetornaPar(a, b) if tipo(b) == Ty::N(16) => { let _ = writeln!(s, "{sg}return {};", largo(a, b, 0)); }
            S::RetornaPar(a, b) if tipo(a) == Ty::F(64) => { let _ = writeln!(s, "{sg}return (par_doble){{{}, {}}};", esc(a, 0), esc(b, 0)); }
            S::RetornaPar(a, b) => { let _ = writeln!(s, "{sg}return (par64){{{}, {}}};", esc(a, 0), esc(b, 0)); }
            S::Trampa => { let _ = writeln!(s, "{sg}__builtin_trap();"); }
        }
    }
}

/// Estructura con la que se devuelven varios resultados.
pub fn tipo_varios((e, f): (u8, u8)) -> String {
    format!("varios_{e}_{f}")
}
/// La de una variable `r5v2_1`, que recoge dos enteros y uno de coma flotante.
fn de_varios(b: &str) -> Option<String> {
    let (n, t) = b.strip_prefix('r')?.split_once('v')?;
    (n.bytes().all(|c| c.is_ascii_digit()) && t.contains('_')).then(|| format!("varios_{t}"))
}
/// Tipo de C de una expresión, tras las promociones.
pub fn tipo(e: &E) -> Ty {
    match e {
        E::Var(_, t) | E::Num(_, t) | E::Cast(t, _) | E::Bits(t, _) | E::Mem(t, _) | E::Rotl(t, ..) | E::Div { t, .. } | E::DivLarga { t, .. } | E::Fma(t, _) | E::X87(_, _, t, _) => *t,
        E::Un(op, t, _) => match op { U::Neg | U::Not if t.bits() < 32 && *t != Ty::Bool => Ty::I(32), _ => *t },
        E::Bin(op, t, ..) => match op {
            B::Eq | B::Ult | B::Slt | B::FEq | B::FLt | B::FDesord => Ty::Bool,
            // Es una función del preludio: devuelve el tipo de sus operandos.
            B::MulHU | B::MulHS => *t,
            _ if t.bits() < 32 && *t != Ty::Bool => Ty::I(32),
            _ => *t,
        },
        E::Si(_, a, _) => tipo(a),
        E::Marco(_) | E::Entrada(_) | E::Dato(..) | E::Campo { .. } | E::Indice { .. } | E::Apunta(..) => Ty::N(64),
    }
}

// ---- Significado ----

pub fn convierte(v: u64, de: Ty, a: Ty) -> u64 {
    match (de, a) {
        // Sin cambio de tipo no hay conversión: hasta un NaN señalizador conserva sus bits.
        (Ty::F(x), Ty::F(y)) if x == y => v,
        (Ty::F(x), Ty::F(y)) => emular::un(U::FConv, v, x, y),
        (Ty::F(_), _) => unreachable!("la conversión de flotante a entero usa AInt"),
        (Ty::I(w), Ty::F(y)) => emular::un(U::DeInt, v, w, y),
        (Ty::Bool | Ty::N(_), Ty::F(y)) => if y == 32 { (v as f32).to_bits() as u64 } else { (v as f64).to_bits() },
        (_, Ty::Bool) => (v != 0) as u64,
        (Ty::I(w), t) => signo(v, w) as u64 & masc(t.bits()),
        (_, t) => v & masc(t.bits()),
    }
}

pub trait Mundo: Memoria {
    /// Dirección que tenía RSP al entrar.
    fn base_marco(&self) -> u64;
    fn llamar(&mut self, a: &Dest, dir: u64, args: &[(u64, Ty)]) -> Option<Option<(u64, u64, u64)>>;
    /// Lo que quedó en el registro de resultados `k` del convenio tras la última llamada.
    fn resultado(&self, _k: usize) -> u64 {
        0
    }
}
#[derive(PartialEq, Debug)]
pub enum FinC {
    Retorna(Option<u64>),
    RetornaPar(u64, u64),
    RetornaVarios(Vec<u64>),
    /// El original también debe detenerse aquí.
    Trampa,
    Limite,
}
enum Sale {
    Sigue,
    Rompe,
    Continua,
    Ve(usize),
    Fin(FinC),
}
pub struct Maquina<'a, M: Mundo> {
    pub m: &'a mut M,
    vars: FxHashMap<&'a str, u64>,
    pasos: u64,
    marco: i64,
    ret: Option<Ty>,
}

pub fn ejecutar<'a, M: Mundo>(f: &'a FuncionC, args: &[u64], registros: &dyn Fn(crate::ir::Reg) -> u64, m: &'a mut M, limite: u64) -> FinC {
    let mut q = Maquina { m, vars: FxHashMap::default(), pasos: limite, marco: f.marco.map_or(0, |x| x.0), ret: f.ret };
    for ((n, t), v) in f.params.iter().zip(args) {
        q.vars.insert(n, *v & masc(t.bits()));
    }
    for (n, r) in &f.registros {
        q.vars.insert(n, registros(*r));
    }
    match q.lista(&f.cuerpo) {
        Some(Sale::Fin(x)) => x,
        Some(_) => FinC::Retorna(None),
        None => if q.pasos == 0 { FinC::Limite } else { FinC::Trampa },
    }
}

impl<'a, M: Mundo> Maquina<'a, M> {
    fn exp(&mut self, e: &'a E) -> Option<u64> {
        Some(match e {
            E::Var(n, _) => self.vars.get(n.as_str()).copied().unwrap_or(0xa5a5_a5a5_a5a5_a5a5 & masc(tipo(e).bits())),
            E::Num(v, _) => *v,
            E::Cast(t, a) => convierte(self.exp(a)?, tipo(a), *t),
            E::Bits(_, a) => self.exp(a)?,
            E::Un(op, t, a) => {
                let v = self.exp(a)?;
                let r = emular::un(*op, v, tipo(a).bits(), t.bits());
                self.promueve(r, *t, tipo(e))
            }
            E::Bin(op, t, a, b) => {
                let x = self.exp(a)?;
                if *t == Ty::Bool && *op == B::And && x == 0 || *t == Ty::Bool && *op == B::Or && x != 0 {
                    return Some(x);
                }
                let y = self.exp(b)?;
                let r = tipo(e);
                // Los tipos cortos se promueven a int antes de operar.
                if r == Ty::I(32) && t.bits() < 32 {
                    emular::bin(*op, convierte(x, *t, r), convierte(y, *t, r), 32)
                } else {
                    emular::bin(*op, x, y, t.bits())
                }
            }
            E::Div { resto, t, a, b } => {
                let (x, y, w, s) = (self.exp(a)?, self.exp(b)?, t.bits(), matches!(t, Ty::I(_)));
                let hi = if s && signo(x, w) < 0 { masc(w) } else { 0 };
                let (q, r) = emular::dividir(hi, x, y, w, s)?;
                if *resto { r } else { q }
            }
            E::DivLarga { resto, t, hi, lo, b } => {
                let (h, l, b) = (self.exp(hi)?, self.exp(lo)?, self.exp(b)?);
                let (q, r) = emular::dividir(h, l, b, t.bits(), matches!(t, Ty::I(_)))?;
                if *resto { r } else { q }
            }
            E::Si(c, a, b) => if self.exp(c)? != 0 { self.exp(a)? } else { self.exp(b)? },
            E::Mem(t, d) => { let d = self.exp(d)?; self.m.leer(d, t.bits() / 8)? }
            E::Marco(d) => self.m.base_marco().wrapping_add_signed(self.marco + d),
            E::Entrada(d) => self.m.base_marco().wrapping_add_signed(*d),
            E::Dato(d, _) => *d,
            E::Campo { base, desp, .. } => self.exp(base)?.wrapping_add(*desp),
            E::Indice { base, t, i } => { let b = self.exp(base)?; b.wrapping_add(convierte(self.exp(i)?, tipo(i), Ty::N(64)).wrapping_mul(t.bits() as u64 / 8)) }
            E::Apunta(x, _) => self.exp(x)?,
            E::Fma(t, v) => emular::fma(self.exp(&v[0])?, self.exp(&v[1])?, self.exp(&v[2])?, t.bits()),
            E::X87(op, parte, t, v) => crate::f80::opera(*op, *parte, [self.exp(&v[0])?, self.exp(&v[1])?, self.exp(&v[2])?, self.exp(&v[3])?], t.bits()),
            E::Rotl(t, a, n) => {
                let (x, n, w) = (self.exp(a)?, self.exp(n)? as u32 % t.bits() as u32, t.bits() as u32);
                if n == 0 { x } else { (x << n | x >> (w - n)) & masc(w as u8) }
            }
        })
    }
    fn promueve(&self, r: u64, t: Ty, a: Ty) -> u64 {
        // -x y ~x sobre un tipo corto se calculan en int; aquí basta con extender el resultado corto.
        if a.bits() > t.bits() { convierte(r, t, a) } else { r }
    }
    fn lista(&mut self, v: &'a [S]) -> Option<Sale> {
        self.desde(v, 0)
    }
    fn desde(&mut self, v: &'a [S], mut i: usize) -> Option<Sale> {
        while i < v.len() {
            match self.uno(&v[i])? {
                Sale::Sigue => i += 1,
                Sale::Ve(l) => match busca(v, l) {
                    Some(k) => i = self.entra(v, k, l, &mut i)?,
                    None => return Some(Sale::Ve(l)),
                },
                s => return Some(s),
            }
        }
        Some(Sale::Sigue)
    }
    /// Las etiquetas se emiten siempre en la lista donde están: basta con seguir desde ahí.
    fn entra(&mut self, _: &'a [S], k: usize, _: usize, _: &mut usize) -> Option<usize> {
        Some(k)
    }
    fn uno(&mut self, s: &'a S) -> Option<Sale> {
        if self.pasos == 0 {
            return None;
        }
        self.pasos -= 1;
        Some(match s {
            S::Asigna(n, t, e, _) => {
                let v = self.exp(e)?;
                self.vars.insert(n, convierte(v, tipo(e), *t));
                Sale::Sigue
            }
            S::Guarda(t, d, e, _) => {
                let d = self.exp(d)?;
                let v = self.exp(e)?;
                self.m.escribir(d, t.bits() / 8, convierte(v, tipo(e), *t))?;
                Sale::Sigue
            }
            S::Llama { r, r2, mas, a, args, .. } => {
                let d = match a {
                    Dest::Func(d, _) => *d,
                    Dest::Ranura(d, _) => self.m.leer(*d, 8)?,
                    Dest::Puntero(e) => self.exp(e)?,
                };
                let v: Option<Vec<_>> = args.iter().map(|x| Some((self.exp(x)?, tipo(x)))).collect();
                match self.m.llamar(a, d, &v?)? {
                    None => return Some(Sale::Fin(FinC::Trampa)),
                    Some((en, fl, sg)) => {
                        // Lo que llega por ST(0) es, en la prueba, un `double` ampliado.
                        let largo = r2.as_ref().is_some_and(|n| n.ends_with(".p.se"));
                        let (en, sg) = if largo { [0, 1].map(|p| crate::f80::opera(X::DeF64, p, [fl, 0, 0, 0], 64)).into() } else { (en, sg) };
                        if let Some(n) = r2 {
                            self.vars.insert(n, sg);
                        }
                        for (k, n, t) in mas {
                            let v = self.m.resultado(*k);
                            self.vars.insert(n, v & masc(t.bits()));
                        }
                        if let Some((n, t)) = r {
                            self.vars.insert(n, (if matches!(t, Ty::F(_)) { fl } else { en }) & masc(t.bits()));
                        }
                    }
                }
                Sale::Sigue
            }
            S::Si(c, a, b) => { let c = self.exp(c)?; return self.lista(if c != 0 { a } else { b }) }
            S::Mientras(..) | S::Hasta(..) | S::Bucle(..) => {
                let (antes, cuerpo, despues) = match s {
                    S::Mientras(c, b) => (Some(c), b, None),
                    S::Hasta(b, c) => (None, b, Some(c)),
                    S::Bucle(b) => (None, b, None),
                    _ => unreachable!(),
                };
                loop {
                    if self.pasos == 0 {
                        return None;
                    }
                    self.pasos -= 1;
                    if let Some(c) = antes {
                        if self.exp(c)? == 0 {
                            break;
                        }
                    }
                    match self.lista(cuerpo)? {
                        Sale::Sigue | Sale::Continua => {}
                        Sale::Rompe => break,
                        x => return Some(x),
                    }
                    if let Some(c) = despues {
                        if self.exp(c)? == 0 {
                            break;
                        }
                    }
                }
                Sale::Sigue
            }
            S::Para(ini, c, paso, b) => {
                self.uno(ini)?;
                loop {
                    if self.pasos == 0 {
                        return None;
                    }
                    self.pasos -= 1;
                    if self.exp(c)? == 0 {
                        break;
                    }
                    match self.lista(b)? {
                        Sale::Sigue | Sale::Continua => {}
                        Sale::Rompe => break,
                        x => return Some(x),
                    }
                    self.uno(paso)?;
                }
                Sale::Sigue
            }
            S::Conmuta(e, cs, d) => {
                let v = self.exp(e)?;
                let mut k = cs.iter().position(|c| c.0.contains(&v)).unwrap_or(cs.len());
                loop {
                    let b = if k < cs.len() { &cs[k].1 } else { d };
                    match self.lista(b)? {
                        Sale::Sigue if k < cs.len() => k += 1,
                        Sale::Sigue | Sale::Rompe => break Sale::Sigue,
                        x => break x,
                    }
                }
            }
            S::Rompe => Sale::Rompe,
            S::Continua => Sale::Continua,
            S::Ve(l) => Sale::Ve(*l),
            S::Etiqueta(_) => Sale::Sigue,
            S::Retorna(e) => Sale::Fin(FinC::Retorna(match e { Some(e) => Some(convierte(self.exp(e)?, tipo(e), self.ret.unwrap_or(tipo(e)))), None => None })),
            S::RetornaVarios(v) => {
                let v: Option<Vec<u64>> = v.iter().map(|x| Some(match tipo(x) { Ty::F(_) => self.exp(x)?, t => convierte(self.exp(x)?, t, Ty::N(64)) })).collect();
                Sale::Fin(FinC::RetornaVarios(v?))
            }
            S::RetornaPar(a, b) if tipo(a) == Ty::F(64) => Sale::Fin(FinC::RetornaPar(self.exp(a)?, self.exp(b)?)),
            S::RetornaPar(a, b) => Sale::Fin(FinC::RetornaPar(convierte(self.exp(a)?, tipo(a), Ty::N(64)), convierte(self.exp(b)?, tipo(b), Ty::N(64)))),
            S::Trampa => return None,
        })
    }
}
fn busca(v: &[S], l: usize) -> Option<usize> {
    v.iter().position(|s| *s == S::Etiqueta(l))
}
