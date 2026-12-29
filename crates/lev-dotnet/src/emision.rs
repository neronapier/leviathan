//! Escritura de expresiones y sentencias en C#.

use crate::ajuste::literal_menor;
use crate::api::{Clase, Modo};
use crate::ir::*;
use crate::meta::t;
use crate::modulo::{Accesor, RefCampo, RefMetodo};
use crate::nombres::{Tipador, id, sanear};
use crate::tipos::*;
use std::collections::HashSet;
use std::sync::Arc;

/// Precedencias de C#, de menor a mayor.
const ASIG: u8 = 1;
const COND: u8 = 2;
const COAL: u8 = 3;
const OLOG: u8 = 4;
const YLOG: u8 = 5;
const OBIT: u8 = 6;
const XBIT: u8 = 7;
const YBIT: u8 = 8;
const IGUAL: u8 = 9;
const REL: u8 = 10;
const DESP: u8 = 11;
const SUMA: u8 = 12;
const MULT: u8 = 13;
const CAMBIO: u8 = 14;
const UNARIO: u8 = 16;
const PRIM: u8 = 17;

pub struct Emi<'x, 'a> {
    pub t: &'x Tipador<'x, 'a>,
    pub vars: &'x [Var],
    pub nombres: Vec<String>,
    /// Nombres de locales y parámetros, para saber cuándo hace falta `this.`.
    pub ocupados: HashSet<String>,
    /// Variables que se declaran al pasarlas por primera vez como `out`.
    pub estreno: HashSet<V>,
    pub tipo_actual: u32,
    pub metodo_actual: u32,
    pub sangria: usize,
    pub error: Option<String>,
    /// Refs declaradas de solo lectura.
    pub en_ctor: bool,
    /// Propiedades `init` asignadas fuera de un inicializador.
    pub init_sueltos: Vec<u32>,
    /// Nivel de comprobación: dentro de `checked(...)`.
    chk: bool,
    pub desconocidos: Vec<String>,
    /// Argumentos de dependencias desconocidas que solo pueden ser `out`.
    pub fuera: std::collections::HashSet<String>,
}

fn signo(op: Op) -> (&'static str, u8) {
    match op {
        Op::Mas => ("+", SUMA),
        Op::Menos => ("-", SUMA),
        Op::Por => ("*", MULT),
        Op::Div => ("/", MULT),
        Op::Resto => ("%", MULT),
        Op::Y => ("&", YBIT),
        Op::O => ("|", OBIT),
        Op::Xor => ("^", XBIT),
        Op::Izq => ("<<", DESP),
        Op::Der => (">>", DESP),
        Op::DerU => (">>>", DESP),
    }
}

/// Identifica el parámetro `i` de un método desconocido dentro de un cuerpo.
pub fn clave_arg(m: &RefMetodo, i: usize) -> String {
    let s = format!("{}.{}/{}/{i}", m.decl.nom().map_or(String::new(), |n| n.completo()), m.nombre, m.params.len());
    s.replace(char::is_control, "_")
}

fn operador(n: &str) -> Option<(&'static str, u8, usize)> {
    Some(match n {
        "op_Addition" | "op_CheckedAddition" => ("+", SUMA, 2),
        "op_Subtraction" | "op_CheckedSubtraction" => ("-", SUMA, 2),
        "op_Multiply" | "op_CheckedMultiply" => ("*", MULT, 2),
        "op_Division" | "op_CheckedDivision" => ("/", MULT, 2),
        "op_Modulus" => ("%", MULT, 2),
        "op_BitwiseAnd" => ("&", YBIT, 2),
        "op_BitwiseOr" => ("|", OBIT, 2),
        "op_ExclusiveOr" => ("^", XBIT, 2),
        "op_LeftShift" => ("<<", DESP, 2),
        "op_RightShift" => (">>", DESP, 2),
        "op_UnsignedRightShift" => (">>>", DESP, 2),
        "op_Equality" => ("==", IGUAL, 2),
        "op_Inequality" => ("!=", IGUAL, 2),
        "op_LessThan" => ("<", REL, 2),
        "op_GreaterThan" => (">", REL, 2),
        "op_LessThanOrEqual" => ("<=", REL, 2),
        "op_GreaterThanOrEqual" => (">=", REL, 2),
        "op_UnaryNegation" | "op_CheckedUnaryNegation" => ("-", UNARIO, 1),
        "op_UnaryPlus" => ("+", UNARIO, 1),
        "op_LogicalNot" => ("!", UNARIO, 1),
        "op_OnesComplement" => ("~", UNARIO, 1),
        _ => return None,
    })
}

pub fn cadena(u: &[u16]) -> String {
    let mut s = String::from("\"");
    escapar(u, '"', &mut s);
    s.push('"');
    s
}
fn escapar(u: &[u16], fin: char, s: &mut String) {
    for c in char::decode_utf16(u.iter().copied()) {
        match c {
            Ok('\n') => s.push_str("\\n"),
            Ok('\r') => s.push_str("\\r"),
            Ok('\t') => s.push_str("\\t"),
            Ok('\0') => s.push_str("\\0"),
            Ok('\\') => s.push_str("\\\\"),
            Ok(c) if c == fin => {
                s.push('\\');
                s.push(c)
            }
            Ok(c) if c.is_control() || matches!(c as u32, 0x200b..=0x200f | 0x2028..=0x202e | 0x2060..=0x206f | 0xfeff | 0xe000..=0xf8ff | 0xfff0..=0xffff) || (!c.is_alphanumeric() && c as u32 > 0x3000 && c as u32 <= 0xffff && c.is_whitespace()) => {
                s.push_str(&format!("\\u{:04x}", c as u32))
            }
            Ok(c) if c as u32 >= 0xe0000 => s.push_str(&format!("\\U{:08x}", c as u32)),
            Ok(c) => s.push(c),
            Err(e) => s.push_str(&format!("\\u{:04x}", e.unpaired_surrogate())),
        }
    }
}

pub fn r4(v: f32) -> String {
    if v.is_nan() {
        "float.NaN".into()
    } else if v.is_infinite() {
        if v > 0.0 { "float.PositiveInfinity".into() } else { "float.NegativeInfinity".into() }
    } else {
        format!("{}f", format!("{v:?}").trim_end_matches(".0"))
    }
}
pub fn r8(v: f64) -> String {
    if v.is_nan() {
        "double.NaN".into()
    } else if v.is_infinite() {
        if v > 0.0 { "double.PositiveInfinity".into() } else { "double.NegativeInfinity".into() }
    } else {
        format!("{v:?}")
    }
}

impl Emi<'_, '_> {
    pub fn nuevo<'x, 'a>(tp: &'x Tipador<'x, 'a>, vars: &'x [Var], nombres: Vec<String>, tipo_actual: u32, metodo_actual: u32) -> Emi<'x, 'a> {
        let ocupados = nombres.iter().filter(|s| !s.is_empty()).cloned().collect();
        Emi { t: tp, vars, nombres, ocupados, estreno: HashSet::new(), tipo_actual, metodo_actual, sangria: 0, error: None, en_ctor: false, init_sueltos: vec![], chk: false, desconocidos: vec![], fuera: Default::default() }
    }

    fn falla(&mut self, s: &str) {
        self.error.get_or_insert_with(|| s.to_string());
    }
    fn var(&self, v: V) -> String {
        if self.vars[v as usize].clase == ClaseVar::This { "this".into() } else { id(&self.nombres[v as usize]) }
    }

    /// Una variable ya declarada: si aún espera su `out`, se leería sin existir.
    fn leida(&mut self, v: V) -> String {
        if self.estreno.contains(&v) {
            self.falla("la llamada al constructor base lee una variable intermedia");
        }
        self.var(v)
    }

    // ---- Literales ----

    /// Entero escrito con el tipo `ti`. `exacto`: el contexto no convierte literales pequeños.
    pub fn entero(&mut self, v: i64, ti: &Tipo) -> (String, u8) {
        let neg = |s: String| {
            let p = if s.starts_with('-') { UNARIO } else { PRIM };
            (s, p)
        };
        match ti {
            Tipo::Bool => ((if v != 0 { "true" } else { "false" }).into(), PRIM),
            Tipo::Char => {
                let mut s = String::from("'");
                escapar(&[v as u16], '\'', &mut s);
                s.push('\'');
                (s, PRIM)
            }
            Tipo::U4 => (format!("{}u", v as u32), PRIM),
            Tipo::I8 if v == i64::MIN => ("long.MinValue".into(), PRIM),
            Tipo::I8 => neg(format!("{v}L")),
            Tipo::U8 => (format!("{}uL", v as u64), PRIM),
            Tipo::I4 if v == i32::MIN as i64 => ("int.MinValue".into(), PRIM),
            Tipo::N(..) => self.enumerado(v, ti),
            _ => neg(v.to_string()),
        }
    }

    fn enumerado(&mut self, v: i64, ti: &Tipo) -> (String, u8) {
        let n = self.t.tipo(ti);
        let Some(i) = self.t.m.info(ti) else {
            // Si el tipo subyacente desconocido no tiene signo, la constante negativa exige `unchecked`.
            let r = self.enum_num(v, &n, &Tipo::I4);
            return if v < 0 { (format!("unchecked({})", r.0), PRIM) } else { r };
        };
        let nombre = |s: &str| id(s);
        if let Some(x) = i.valores.iter().find(|x| x.1 == v) {
            return (format!("{n}.{}", nombre(&x.0)), PRIM);
        }
        if i.banderas && v != 0 {
            let mut resto = v;
            let mut partes = Vec::new();
            let mut vals: Vec<&(Arc<str>, i64)> = i.valores.iter().filter(|x| x.1 != 0).collect();
            vals.sort_by_key(|x| std::cmp::Reverse((x.1 as u64).count_ones()));
            for x in vals {
                if resto & x.1 == x.1 {
                    partes.push(x);
                    resto &= !x.1;
                }
            }
            if resto == 0 {
                partes.sort_by_key(|x| x.1 as u64);
                return (partes.iter().map(|x| format!("{n}.{}", nombre(&x.0))).collect::<Vec<_>>().join(" | "), OBIT);
            }
        }
        let s = i.subyacente.clone();
        self.enum_num(v, &n, &s)
    }
    fn enum_num(&mut self, v: i64, n: &str, s: &Tipo) -> (String, u8) {
        let (x, p) = if s.tam() == Some(8) || *s == Tipo::U4 { self.entero(v, s) } else { (v.to_string(), if v < 0 { UNARIO } else { PRIM }) };
        (if p == PRIM { format!("({n}){x}") } else { format!("({n})({x})") }, UNARIO)
    }

    // ---- Expresiones ----

    pub fn expr(&mut self, e: &Expr) -> String {
        self.e(e, 0)
    }

    /// Condición de `if` y bucles, donde `operator true` se aplica solo.
    fn condicion(&mut self, e: &Expr) -> String {
        match &e.k {
            K::Llamar { m, args, .. } if &*m.nombre == "op_True" && args.len() == 1 && !m.con_this() => self.e(&args[0], 0),
            _ => self.e(e, 0),
        }
    }

    /// Escribe `e`; entre paréntesis si su precedencia es menor que `min`.
    fn e(&mut self, e: &Expr, min: u8) -> String {
        let (s, p) = self.ex(e);
        if matches!(e.k, K::Lambda(_)) && min > ASIG && !e.t.alguno(&mut |x| crate::ajuste::es_anonimo(self.t.m, x)) {
            // Sin destino que le dé tipo, la lambda necesita su delegado.
            let s = format!("({})({s})", self.t.tipo(&e.t));
            return if min > UNARIO { format!("({s})") } else { s };
        }
        if p < min { format!("({s})") } else { s }
    }

    /// Expresión en una posición que espera una referencia: `ref x`.
    fn refe(&mut self, e: &Expr) -> String {
        match &e.k {
            K::Cond(c, a, b) => {
                let (c, a, b) = (self.e(c, COAL), self.refe(a), self.refe(b));
                format!("ref ({c} ? {a} : {b})")
            }
            K::Var(v) if self.vars[*v as usize].clase == ClaseVar::This => {
                if self.t.m.es_valor(&self.t.m.tipo_propio(self.tipo_actual)) != Some(true) {
                    self.falla("dirección de «this» en una clase");
                }
                "ref this".into()
            }
            _ => format!("ref {}", self.lugar(e, 0)),
        }
    }

    /// El lugar al que apunta una expresión de tipo referencia.
    fn lugar(&mut self, e: &Expr, min: u8) -> String {
        match &e.k {
            K::Var(v) | K::DirVar(v) => self.leida(*v),
            K::DirCampo(o, f) => self.campo(o.as_deref(), f),
            K::DirElem(a, i) => self.elem(a, i),
            K::DirTemp(x) => self.e(x, PRIM.max(min)),
            K::Cond(c, a, b) => {
                let (c, a, b) = (self.e(c, COAL), self.refe(a), self.refe(b));
                format!("({c} ? {a} : {b})")
            }
            K::Asig(l, r) if l.t.es_ref() => {
                let (l, r) = (self.lugar(l, PRIM), self.refe(r));
                format!("({l} = {r})")
            }
            _ => self.e(e, min),
        }
    }

    fn receptor(&mut self, o: &Expr) -> String {
        if o.t.es_ref() {
            return format!("{}.", self.lugar(o, PRIM));
        }
        if matches!(o.t, Tipo::Ptr(_)) {
            if let K::DirVar(v) = o.k {
                return format!("{}.", self.var(v));
            }
            return format!("{}->", self.e(o, PRIM));
        }
        if let K::Hueco = o.k {
            return ".".into();
        }
        if let K::Int(_) = o.k {
            if literal_menor(o) {
                let s = self.e(o, UNARIO);
                return format!("(({}){s}).", self.t.tipo(&o.t));
            }
        }
        if let K::CondAcc(..) = o.k {
            // `a?.b.M()` no llama a M si a es nulo; `(a?.b).M()` sí.
            return format!("({}).", self.e(o, 0));
        }
        format!("{}.", self.e(o, PRIM))
    }

    fn es_this(&self, o: &Expr) -> bool {
        matches!(o.k, K::Var(v) if self.vars[v as usize].clase == ClaseVar::This)
    }

    /// ¿Una variable del método tapa al miembro? El nombre puede venir con la «@» de las palabras reservadas.
    fn tapado(&self, n: &str) -> bool {
        self.ocupados.contains(n) || n.strip_prefix('@').is_some_and(|x| self.ocupados.contains(x))
    }

    /// Prefijo de un miembro estático.
    fn estatico(&self, decl: &Tipo, nombre: &str) -> String {
        if *decl == Tipo::Nulo {
            return String::new();
        }
        let propio = self.t.m.tipo_propio(self.tipo_actual);
        if *decl == propio && !self.tapado(nombre) { String::new() } else { format!("{}.", self.t.tipo(decl)) }
    }

    pub fn nombre_campo(&self, f: &RefCampo) -> String {
        if f.def != 0 {
            if let Some(p) = crate::clases::propiedad_auto(self.t.m, f.def) {
                return id(self.t.m.meta.texto(t::PROPERTY, p, 1));
            }
            return id(&self.t.n.campo[f.def as usize]);
        }
        id(&f.nombre)
    }

    fn campo(&mut self, o: Option<&Expr>, f: &RefCampo) -> String {
        // Búfer de tamaño fijo: su único campo es el primer elemento.
        if let (Some(o), "FixedElementField") = (o, &*f.nombre) {
            return format!("{}[0]", self.lugar(o, PRIM));
        }
        let n = self.nombre_campo(f);
        if let Some(o) = o.filter(|o| o.t != f.decl && !o.t.es_ref() && matches!(o.t, Tipo::N(..))) {
            let m = self.t.m;
            let corto = n.trim_start_matches('@');
            let tapa = |i: &crate::api::InfoTipo, _: &[Tipo]| crate::modulo::Modulo::declara(i, corto);
            if m.es_valor(&f.decl) == Some(false) && m.tapado(&o.t, &f.decl, &tapa) {
                let base = m.supertipos(&o.t).and_then(|v| v.into_iter().next());
                if self.es_this(o) && base.is_some_and(|b| !m.tapado(&b, &f.decl, &tapa)) {
                    return format!("base.{n}");
                }
                if matches!(o.k, K::Hueco) {
                    self.falla("campo heredado tapado por otro miembro tras «?.»");
                }
                return format!("(({}){}).{n}", self.t.tipo(&f.decl), self.e(o, UNARIO));
            }
        }
        match o {
            None => format!("{}{n}", self.estatico(&f.decl, &n)),
            Some(o) if self.es_this(o) && !self.tapado(&n) => n,
            Some(o) => format!("{}{n}", self.receptor(o)),
        }
    }

    fn elem(&mut self, a: &Expr, i: &[Expr]) -> String {
        let a = if let K::Hueco = a.k { String::new() } else { self.e(a, PRIM) };
        let i: Vec<String> = i.iter().map(|x| self.e(x, 0)).collect();
        // `new int[3][0]` se leería como matriz de matrices.
        let a = if a.starts_with("new ") && a.ends_with(']') { format!("({a})") } else { a };
        format!("{a}[{}]", i.join(", "))
    }

    pub fn argumentos(&mut self, m: &RefMetodo, args: &[Expr], desde: usize) -> String {
        let info = self.t.m.info_metodo(m);
        let mut v = Vec::new();
        for (i, a) in args.iter().enumerate().skip(desde) {
            let modo = info.as_ref().and_then(|x| x.modos.get(i).copied());
            let modo = modo.or_else(|| self.fuera.contains(&clave_arg(m, i)).then_some(Modo::Out));
            v.push(self.argumento(m, a, modo, i));
        }
        v.join(", ")
    }

    fn argumento(&mut self, m: &RefMetodo, a: &Expr, modo: Option<Modo>, i: usize) -> String {
        if !a.t.es_ref() {
            return self.e(a, 0);
        }
        match modo {
            Some(Modo::In | Modo::RefLectura) if self.es_this(a) || matches!(a.k, K::DirVar(v) if self.vars[v as usize].clase == ClaseVar::This) => "this".into(),
            Some(Modo::In | Modo::RefLectura) => match &a.k {
                K::DirTemp(x) => self.e(x, 0),
                _ => format!("in {}", self.lugar(a, 0)),
            },
            Some(Modo::Out) => {
                if let K::DirVar(v) = a.k {
                    if self.estreno.remove(&v) {
                        return format!("out {} {}", self.tipo_var(v), self.var(v));
                    }
                }
                format!("out {}", self.lugar(a, 0))
            }
            Some(Modo::Ref | Modo::Normal | Modo::Params) | None if self.solo_lectura(a) => {
                let l = self.lugar(a, 0);
                format!("ref {}.AsRef(in {l})", self.t.tipo(&crate::modulo::tipo_ext("System.Runtime.CompilerServices", "Unsafe")))
            }
            Some(_) => self.refe(a),
            None => {
                // Sin la dependencia no se distingue `ref` de `out`; una variable aún sin asignar solo puede ser `out`.
                let nota = format!("{}.{}", m.decl.nom().map_or(String::new(), |n| n.completo()), m.nombre);
                if !m.decl.es("System.Runtime.CompilerServices", "Unsafe") && !matches!(m.decl, Tipo::Mat(..)) && !self.desconocidos.contains(&nota) {
                    self.desconocidos.push(nota);
                }
                let de_salida = |v: V| matches!(self.vars[v as usize].clase, ClaseVar::Param(i) if self.t.m.firma_metodo(self.metodo_actual).is_some_and(|s| self.t.m.modos_def(self.metodo_actual, &s).0.get(i as usize) == Some(&Modo::Out)));
                if m.nombre.starts_with("Try") && (matches!(a.k, K::DirVar(_)) || matches!(a.k, K::Var(v) if de_salida(v))) { format!("out {}", self.lugar(a, 0)) } else {
                    // Otro método puede revelar que es `out`: se decide al cerrar el proyecto.
                    format!("\u{3}{}\u{4}{}", clave_arg(m, i), self.refe(a))
                }
            }
        }
    }

    fn args_tipo(&self, m: &RefMetodo, forma: u8) -> String {
        if m.gen_args.is_empty() || forma & 2 != 0 {
            return String::new();
        }
        format!("<{}>", m.gen_args.iter().map(|x| self.t.tipo(x)).collect::<Vec<_>>().join(", "))
    }

    pub fn nombre_metodo(&self, m: &RefMetodo) -> String {
        if m.decl == Tipo::Nulo { id(&m.nombre) } else if m.def != 0 { id(&self.t.n.metodo[m.def as usize]) } else { id(&m.nombre) }
    }

    /// Prefijo del receptor de una llamada de instancia (`base.`, nada, o `x.`).
    fn prefijo(&mut self, m: &RefMetodo, virt: bool, o: &Expr, nombre: &str) -> String {
        if self.es_this(o) {
            let propio = self.t.m.nom_def(self.tipo_actual);
            let mismo = m.decl.nom().is_some_and(|n| n == propio) || self.t.m.es_valor(&self.t.m.tipo_propio(self.tipo_actual)) == Some(true);
            if !virt && !mismo {
                return "base.".into();
            }
            return if self.tapado(nombre) || m.def == 0 { "this.".into() } else { String::new() };
        }
        self.receptor(o)
    }

    fn llamar(&mut self, m: &Arc<RefMetodo>, virt: bool, args: &[Expr], forma: u8, constr: Option<&Tipo>) -> (String, u8) {
        if (m.con_this() || &*m.nombre == ".ctor") && args.is_empty() {
            self.falla("llamada de instancia sin receptor");
            return ("default".into(), PRIM);
        }
        if let Some((op, p, n)) = operador(&m.nombre) {
            if args.len() == n && !m.con_this() {
                let chk = m.nombre.starts_with("op_Checked");
                let r = if n == 1 {
                    let x = self.e(&args[0], UNARIO);
                    (format!("{op}{}{x}", if x.starts_with(op) { " " } else { "" }), UNARIO)
                } else {
                    let a = self.operando_op(&args[0], &m.params[0], p);
                    let b = self.operando_op(&args[1], &m.params[1], p + 1);
                    (format!("{a} {op} {b}"), p)
                };
                return if chk { (format!("checked({})", r.0), PRIM) } else { r };
            }
        }
        if matches!(&*m.nombre, "op_Implicit" | "op_Explicit" | "op_CheckedExplicit") && args.len() == 1 && !m.con_this() {
            let x = if args[0].t == m.params[0].limpio() || args[0].t.es_ref() {
                if args[0].t.es_ref() { self.lugar(&args[0], UNARIO) } else { self.e(&args[0], UNARIO) }
            } else {
                format!("({}){}", self.t.tipo(&m.params[0].limpio()), self.e(&args[0], UNARIO))
            };
            let x = if x.starts_with('-') { format!("({x})") } else { x };
            let s = format!("({}){x}", self.t.tipo(&m.ret.limpio()));
            return if &*m.nombre == "op_CheckedExplicit" { (format!("checked({s})"), PRIM) } else { (s, UNARIO) };
        }
        if &*m.nombre == "<Clone>$" && args.len() == 1 {
            return (format!("{} with {{ }}", self.e(&args[0], CAMBIO)), CAMBIO);
        }
        if &*m.nombre == "op_True" && args.len() == 1 && !m.con_this() {
            // El condicional de C# llama a `operator true`.
            let x = self.e(&args[0], COND + 1);
            return (format!("{x} ? true : false"), COND);
        }
        if &*m.nombre == "op_Increment" && args.len() == 1 && m.decl.es("System", "Decimal") {
            return (format!("{} + 1m", self.e(&args[0], SUMA)), SUMA);
        }
        if &*m.nombre == "op_Decrement" && args.len() == 1 && m.decl.es("System", "Decimal") {
            return (format!("{} - 1m", self.e(&args[0], SUMA)), SUMA);
        }
        if m.nombre.starts_with("op_") && !m.con_this() && self.t.m.info_metodo(m).is_none_or(|i| i.especial) {
            if crate::clases::operador(&m.nombre).is_some() {
                self.falla(&format!("operador «{}» sin forma de llamada en C#", m.nombre));
            }
        }
        // Eventos.
        let ev = if let Some((k @ (Accesor::Add | Accesor::Remove), n)) = self.t.m.sueltos().get(&m.def) {
            Some((*k == Accesor::Add, n.clone()))
        } else if m.def != 0 {
            self.t.m.accesores.get(&m.def).filter(|a| a.1 == t::EVENT && matches!(a.0, Accesor::Add | Accesor::Remove)).map(|a| (a.0 == Accesor::Add, self.t.m.meta.texto(t::EVENT, a.2, 1).to_string()))
        } else if m.ret == Tipo::Void && m.params.len() == 1 && self.t.m.info_metodo(m).is_none_or(|i| i.especial) {
            m.nombre.strip_prefix("add_").map(|n| (true, n)).or(m.nombre.strip_prefix("remove_").map(|n| (false, n))).map(|x| (x.0, x.1.to_string()))
        } else {
            None
        };
        if let Some((mas, n)) = ev {
            if !n.contains('.') {
                let n = id(&n);
                let pre = if m.con_this() { self.prefijo(m, virt, &args[0], &n) } else { self.estatico(constr.unwrap_or(&m.decl), &n) };
                let v = self.e(args.last().unwrap(), ASIG);
                return (format!("{pre}{n} {} {v}", if mas { "+=" } else { "-=" }), ASIG);
            }
        }
        let info = self.t.m.info(&m.decl);
        if &*m.nombre == "Invoke" && m.con_this() && info.is_some_and(|i| i.clase == Clase::Delegado) {
            let a = self.argumentos_inst(m, args);
            if let K::Hueco = args[0].k {
                return (format!(".Invoke({a})"), PRIM);
            }
            let f = self.e(&args[0], PRIM);
            return (format!("{f}({a})"), PRIM);
        }
        let n = self.nombre_metodo(m);
        let g = self.args_tipo(m, forma);
        if &*m.nombre == ".ctor" {
            // Asignación completa de una estructura en su sitio: x = new S(...).
            let a = self.argumentos_inst(m, args);
            let l = self.lugar(&args[0], UNARIO);
            return (format!("{l} = new {}({a})", self.t.tipo(&m.decl)), ASIG);
        }
        if m.con_this() && m.def != 0 && !virt || m.con_this() && m.def != 0 && m.nombre.contains('.') {
            // Implementación explícita llamada por su nombre: solo se alcanza a través de la interfaz.
            if let Some((i, n)) = self.t.m.explicita(m.def) {
                let n = if let Some(d) = i.nom().and_then(|_| self.t.m.metodo_explicito(m.def)) { self.t.n.metodo[d as usize].clone() } else { n };
                let a = self.argumentos_inst(m, args);
                let r = if self.es_this(&args[0]) { "this".into() } else { self.lugar(&args[0], UNARIO) };
                let t = self.t.tipo(&i);
                return (match n.strip_prefix("get_") {
                    Some(p) if args.len() == 1 => format!("(({t}){r}).{}", id(p)),
                    _ => format!("(({t}){r}).{}{g}({a})", id(&n)),
                }, PRIM);
            }
        }
        if m.con_this() {
            let pre = self.prefijo(m, virt, &args[0], &n);
            let a = self.argumentos_inst(m, args);
            return (format!("{pre}{n}{g}({a})"), PRIM);
        }
        if forma & 1 != 0 {
            if let Some(ns) = m.decl.nom().map(|x| x.raiz().ns.clone()) {
                self.t.arch.usos.lock().unwrap_or_else(|e| e.into_inner()).insert(ns);
            }
            let r = self.receptor(&args[0]);
            let a = self.argumentos(m, args, 1);
            return (format!("{r}{n}{g}({a})"), PRIM);
        }
        let a = self.argumentos(m, args, 0);
        (format!("{}{n}{g}({a})", self.estatico(constr.unwrap_or(&m.decl), &n)), PRIM)
    }

    fn argumentos_inst(&mut self, m: &RefMetodo, args: &[Expr]) -> String {
        let info = self.t.m.info_metodo(m);
        let mut v = Vec::new();
        for (i, a) in args.iter().skip(1).enumerate() {
            let modo = info.as_ref().and_then(|x| x.modos.get(i).copied()).or_else(|| self.fuera.contains(&clave_arg(m, i)).then_some(Modo::Out));
            v.push(self.argumento(m, a, modo, i));
        }
        v.join(", ")
    }

    fn operando_op(&mut self, a: &Expr, p: &Tipo, min: u8) -> String {
        let p = p.limpio();
        if a.t.es_ref() {
            return self.lugar(a, min);
        }
        if a.t == p || matches!(a.k, K::Nulo | K::CastCs(..)) && a.t != Tipo::Objeto {
            return self.e(a, min);
        }
        let x = self.e(a, UNARIO);
        format!("({}){}", self.t.tipo(&p), if x.starts_with('-') { format!("({x})") } else { x })
    }

    fn grupo(&mut self, m: &Arc<RefMetodo>, o: &Expr, virt: bool) -> String {
        let n = self.nombre_metodo(m);
        let g = self.args_tipo(m, 0);
        if !m.con_this() {
            if !matches!(o.k, K::Nulo) {
                let r = self.receptor(o);
                if let Some(ns) = m.decl.nom().map(|x| x.raiz().ns.clone()) {
                    self.t.arch.usos.lock().unwrap_or_else(|e| e.into_inner()).insert(ns);
                }
                return format!("{r}{n}{g}");
            }
            return format!("{}{n}{g}", self.estatico(&m.decl, &n));
        }
        let pre = self.prefijo(m, virt || !self.es_virtual(m), o, &n);
        format!("{pre}{n}{g}")
    }

    fn es_virtual(&self, m: &RefMetodo) -> bool {
        self.t.m.info_metodo(m).is_none_or(|i| i.virtual_)
    }

    pub fn lambda(&mut self, l: &Lambda) -> String {
        let mut s = String::new();
        if l.estatica {
            s.push_str("static ");
        }
        if l.asinc {
            s.push_str("async ");
        }
        let tipada = l.params.iter().all(|p| !self.vars[*p as usize].t.alguno(&mut |x| crate::ajuste::es_anonimo(self.t.m, x)));
        let con_modo = l.modos.iter().any(|m| !matches!(m, Modo::Normal | Modo::Params));
        let ps: Vec<String> = l
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let n = self.var(*p);
                if !tipada || (!con_modo && l.params.len() < 100 && self.simple_tipo(l)) {
                    return n;
                }
                let vt = self.vars[*p as usize].t.clone();
                match (l.modos.get(i), &vt) {
                    (Some(Modo::Out), Tipo::Ref(x)) => format!("out {} {n}", self.t.tipo(x)),
                    (Some(Modo::In), Tipo::Ref(x)) => format!("in {} {n}", self.t.tipo(x)),
                    (Some(Modo::RefLectura), Tipo::Ref(x)) => format!("ref readonly {} {n}", self.t.tipo(x)),
                    _ => format!("{} {n}", self.t.tipo(&vt)),
                }
            })
            .collect();
        if ps.len() == 1 && !ps[0].contains(' ') {
            s.push_str(&ps[0]);
        } else {
            s.push_str(&format!("({})", ps.join(", ")));
        }
        s.push_str(" => ");
        match l.cuerpo.as_slice() {
            [Sent::Volver(Some(e))] => {
                let r = if e.t.es_ref() { self.refe(e) } else { self.e(e, ASIG) };
                s.push_str(&r);
            }
            [Sent::Expr(e)] if l.ret == Tipo::Void || l.asinc => {
                let mut x = self.sentencia_expr(e);
                x.pop();
                s.push_str(&x);
            }
            [] => s.push_str("{ }"),
            v => {
                s.push_str("{\n");
                self.sangria += 1;
                let mut o = String::new();
                self.lista(v, &mut o);
                self.sangria -= 1;
                s.push_str(&o);
                s.push_str(&"    ".repeat(self.sangria));
                s.push('}');
            }
        }
        s
    }
    /// Los tipos de los parámetros se deducen del delegado; siempre se conoce en nuestra salida.
    fn simple_tipo(&self, _l: &Lambda) -> bool {
        true
    }

    fn inis(&mut self, v: &[Ini]) -> String {
        let p: Vec<String> = v
            .iter()
            .map(|i| match i {
                Ini::Campo(n, e) => format!("{} = {}", id(n), self.e(e, ASIG)),
                Ini::Indice(a, e) => {
                    let a: Vec<String> = a.iter().map(|x| self.e(x, 0)).collect();
                    format!("[{}] = {}", a.join(", "), self.e(e, ASIG))
                }
                Ini::Add(a) if a.len() == 1 => self.e(&a[0], COND),
                Ini::Add(a) => format!("{{ {} }}", a.iter().map(|x| self.e(x, COND)).collect::<Vec<_>>().join(", ")),
                Ini::Anidado(n, v) => format!("{} = {{ {} }}", id(n), self.inis(v)),
            })
            .collect();
        p.join(", ")
    }

    fn ex(&mut self, e: &Expr) -> (String, u8) {
        let un = |s: String| (s, UNARIO);
        let pr = |s: String| (s, PRIM);
        match &e.k {
            K::Nulo => pr("null".into()),
            K::Int(v) => self.entero(*v, &e.t),
            K::R4(v) => {
                let s = r4(*v);
                let p = if s.starts_with('-') { UNARIO } else { PRIM };
                (s, p)
            }
            K::R8(v) => {
                let s = r8(*v);
                let p = if s.starts_with('-') { UNARIO } else { PRIM };
                (s, p)
            }
            K::Cad(s) => pr(cadena(s)),
            K::Crudo(s) => (s.to_string(), if s.starts_with('-') { UNARIO } else { PRIM }),
            K::Utf8(b) => {
                let u: Vec<u16> = String::from_utf8_lossy(b).encode_utf16().collect();
                pr(format!("{}u8", cadena(&u)))
            }
            K::Var(v) => pr(self.leida(*v)),
            K::DirVar(_) | K::DirCampo(..) | K::DirElem(..) if matches!(e.t, Tipo::Ptr(_)) => un(format!("&{}", self.lugar(e, UNARIO))),
            K::DirVar(_) | K::DirCampo(..) | K::DirElem(..) => (self.refe(e), UNARIO),
            K::DirTemp(x) => self.ex(x),
            K::Campo(o, f) => pr(self.campo(o.as_deref(), f)),
            K::Elem(a, i) => pr(self.elem(a, i)),
            K::Deref(x) => {
                if x.t.es_ref() {
                    if self.es_this(x) {
                        return pr("this".into());
                    }
                    return pr(self.lugar(x, PRIM));
                }
                // p[i] en lugar de *(p + i).
                if let K::Bin(Op::Mas, p, i, false) = &x.k {
                    if matches!(p.t, Tipo::Ptr(_)) {
                        let (p, i) = (self.e(p, PRIM), self.e(i, 0));
                        return pr(format!("{p}[{i}]"));
                    }
                }
                un(format!("*{}", self.e(x, UNARIO)))
            }
            K::Llamar { m, virt, args, forma, constr } => self.llamar(m, *virt, args, *forma, constr.as_ref()),
            K::Prop { nombre, m, virt, args, constr } => {
                let d = m.con_this() as usize;
                let n = id(nombre);
                if args.len() > d {
                    let i: Vec<String> = args[d..].iter().map(|x| if x.t.es_ref() { self.lugar(x, 0) } else { self.e(x, 0) }).collect();
                    let r = if self.es_this(&args[0]) {
                        let p = self.prefijo(m, *virt, &args[0], "");
                        if p == "base." { "base".into() } else { "this".to_string() }
                    } else {
                        let mut r = self.receptor(&args[0]);
                        if r.ends_with("->") {
                            r = format!("(*{}).", &r[..r.len() - 2]);
                        }
                        r.pop();
                        r
                    };
                    return pr(format!("{r}[{}]", i.join(", ")));
                }
                if d == 0 {
                    return pr(format!("{}{n}", self.estatico(constr.as_ref().unwrap_or(&m.decl), &n)));
                }
                let p = self.prefijo(m, *virt, &args[0], &n);
                pr(format!("{p}{n}"))
            }
            K::LlamarPtr(_, p, args) => {
                let p = self.e(p, PRIM);
                let a: Vec<String> = args.iter().map(|x| if x.t.es_ref() { self.refe(x) } else { self.e(x, 0) }).collect();
                pr(format!("{p}({})", a.join(", ")))
            }
            K::Nuevo(m, args) => {
                if args.len() == 2 {
                    if let K::DirFunc(f, o) = &args[1].k {
                        let g = self.grupo(f, &args[0], o.is_some());
                        return pr(format!("new {}({g})", self.t.tipo(&m.decl)));
                    }
                }
                if m.de("System", "Decimal") {
                    if let Some(s) = crate::expresiones::decimal(m, args) {
                        let p = if s.starts_with('-') { UNARIO } else { PRIM };
                        return (s, p);
                    }
                }
                let a = self.argumentos(m, args, 0);
                if crate::ajuste::es_anonimo(self.t.m, &m.decl) {
                    return pr(self.anonimo(m, args));
                }
                let mut t = self.t.tipo(&m.decl);
                if t.starts_with('(') && t.ends_with('?') {
                    return un(format!("({t})({a})"));
                }
                if t.starts_with('(') {
                    // Una tupla con nombre de tupla no admite `new`.
                    let v: Vec<String> = m.decl.args().iter().map(|x| self.t.tipo(x)).collect();
                    t = format!("global::System.ValueTuple<{}>", v.join(", "));
                }
                pr(format!("new {t}({a})"))
            }
            K::NuevaMat(v) => {
                let d: Vec<String> = v.iter().map(|x| self.e(x, 0)).collect();
                pr(self.nueva_mat(&e.t, &d.join(", ")))
            }
            K::Lista(v) => {
                let x: Vec<String> = v.iter().map(|x| self.e(x, ASIG)).collect();
                pr(format!("[{}]", x.join(", ")))
            }
            K::IniMat(v) => {
                let x: Vec<String> = v.iter().map(|x| if let K::IniMat(_) = x.k { self.e(x, ASIG) } else { self.e(x, ASIG) }).collect();
                let anon = matches!(&e.t, Tipo::Mat(t, _) if t.alguno(&mut |y| crate::ajuste::es_anonimo(self.t.m, y)));
                let cab = if e.t == Tipo::Nulo { String::new() } else if anon { "new[]".into() } else { self.nueva_mat(&e.t, "") };
                pr(if e.t == Tipo::Nulo { format!("{{ {} }}", x.join(", ")) } else if v.is_empty() { format!("{cab} {{ }}") } else { format!("{cab} {{ {} }}", x.join(", ")) })
            }
            K::Bin(op, a, b, chk) => {
                let (s, p) = signo(*op);
                let ya = self.chk;
                if *chk {
                    self.chk = true;
                }
                let x = self.e(a, p);
                let y = self.e(b, p + 1);
                self.chk = ya;
                let r = format!("{x} {s} {y}");
                // Los literales que desbordan son error de compilación salvo en `unchecked`.
                if *chk && !ya {
                    return pr(format!("checked({r})"));
                }
                if !*chk && ya {
                    return pr(format!("unchecked({r})"));
                }
                if a.es_int().is_some() && b.es_int().is_some() {
                    return pr(format!("unchecked({r})"));
                }
                (r, p)
            }
            K::Neg(x, chk) => {
                let s = self.e(x, UNARIO);
                let r = if s.starts_with('-') { format!("-({s})") } else { format!("-{s}") };
                if *chk { pr(format!("checked({r})")) } else { un(r) }
            }
            K::Compl(x) => un(format!("~{}", self.e(x, UNARIO))),
            K::No(x) => match &x.k {
                K::Es(y, t, None) => {
                    let s = self.e(y, REL);
                    (format!("{s} is not {}", self.t.tipo(t)), REL)
                }
                K::Es(y, t, Some(v)) => {
                    let s = self.e(y, REL);
                    let t = if *t == Tipo::Desconocido { "var".into() } else { self.t.tipo(t) };
                    (format!("{s} is not {t} {}", self.var(*v)), REL)
                }
                K::EsConst(y, c) => {
                    let s = self.e(y, REL);
                    (format!("{s} is not {}", self.e(c, REL)), REL)
                }
                _ => un(format!("!{}", self.e(x, UNARIO))),
            },
            K::Cmp(op, a, b, u) => {
                let flot = a.t.es_flotante() || b.t.es_flotante();
                if flot && *u && !matches!(op, Cmp::Dist) {
                    // «sin orden» incluido: es la negación de la comparación contraria.
                    let c = Expr { k: K::Cmp(op.negado(), a.clone(), b.clone(), false), t: Tipo::Bool };
                    return un(format!("!({})", self.e(&c, 0)));
                }
                let (s, p) = match op {
                    Cmp::Igual => ("==", IGUAL),
                    Cmp::Dist => ("!=", IGUAL),
                    Cmp::Menor => ("<", REL),
                    Cmp::MenorI => ("<=", REL),
                    Cmp::Mayor => (">", REL),
                    Cmp::MayorI => (">=", REL),
                };
                let x = self.e(a, p);
                let y = self.e(b, p + 1);
                (format!("{x} {s} {y}"), p)
            }
            K::Conv(x, ..) => {
                let t = self.t.tipo(&e.t);
                un(format!("({t}){}", self.e(x, UNARIO)))
            }
            K::CastCs(x, chk) => {
                let ya = std::mem::replace(&mut self.chk, *chk);
                let mut s = self.e(x, UNARIO);
                self.chk = ya;
                // (T)-1 se leería como resta con algunos tipos.
                if s.starts_with('-') || s.starts_with('+') || s.starts_with('&') || s.starts_with('*') {
                    s = format!("({s})");
                }
                let r = format!("({}){s}", self.t.tipo(&e.t));
                if *chk && !ya {
                    pr(format!("checked({r})"))
                } else if x.es_int().is_some_and(|v| v < 0) && matches!(e.t, Tipo::N(..)) && self.t.m.info(&e.t).is_none() {
                    pr(format!("unchecked({r})"))
                } else if x.es_const() && !matches!(x.k, K::Nulo) && e.t.es_entero() && !*chk && !crate::ajuste::cabe(x.es_int().unwrap_or(-1), &e.t) {
                    pr(format!("unchecked({r})"))
                } else {
                    un(r)
                }
            }
            K::Cast(x) | K::Caja(x) => un(format!("({}){}", self.t.tipo(&e.t), self.e(x, UNARIO))),
            K::EsInst(x, t) => {
                let s = self.e(x, REL);
                (format!("{s} as {}", self.t.tipo(t)), REL)
            }
            K::Es(x, t, v) => {
                let s = self.e(x, REL);
                let t = if *t == Tipo::Desconocido { "var".into() } else { self.t.tipo(t) };
                (match v {
                    None if t == "var" => format!("{s} is var _"),
                    None => format!("{s} is {t}"),
                    Some(v) => format!("{s} is {t} {}", self.var(*v)),
                }, REL)
            }
            K::EsConst(x, c) => {
                let s = self.e(x, REL);
                (format!("{s} is {}", self.e(c, REL)), REL)
            }
            K::Desencajar(_) | K::StackAlloc(_) => {
                self.falla("nodo sin ajustar");
                pr(String::new())
            }
            K::Largo(x) => {
                let r = self.receptor(x);
                pr(format!("{r}Length"))
            }
            K::Defecto => pr(format!("default({})", self.t.tipo(&e.t))),
            K::TokTipo(t) => pr(format!("typeof({}).TypeHandle", self.t.tipo(t))),
            K::TokCampo(f) => {
                let n = if f.def != 0 { sanear(&self.t.n.campo[f.def as usize]) } else { f.nombre.to_string() };
                pr(format!("typeof({}).GetField({}, (global::System.Reflection.BindingFlags)60)!.FieldHandle", self.t.tipo(&f.decl), cadena(&n.encode_utf16().collect::<Vec<_>>())))
            }
            K::TokMetodo(m) => {
                let ps: Vec<String> = m.params.iter().map(|p| match p.limpio() {
                    Tipo::Ref(x) => format!("typeof({}).MakeByRefType()", self.t.tipo(&x)),
                    p => format!("typeof({})", self.t.tipo(&p)),
                }).collect();
                let ps = if ps.is_empty() { "global::System.Type.EmptyTypes".into() } else { format!("new global::System.Type[] {{ {} }}", ps.join(", ")) };
                let d = self.t.tipo(&m.decl);
                pr(if &*m.nombre == ".ctor" {
                    format!("typeof({d}).GetConstructor((global::System.Reflection.BindingFlags)60, {ps})!.MethodHandle")
                } else {
                    let n = if m.def != 0 { self.t.n.metodo[m.def as usize].clone() } else { m.nombre.to_string() };
                    format!("typeof({d}).GetMethod({}, (global::System.Reflection.BindingFlags)60, {ps})!.MethodHandle", cadena(&n.encode_utf16().collect::<Vec<_>>()))
                })
            }
            K::TipoDe(t) => pr(format!("typeof({})", self.t.tipo(t))),
            K::TamDe(t) => pr(format!("sizeof({})", self.t.tipo(t))),
            K::DirFunc(m, _) => {
                let g = self.grupo(m, &Expr::nulo(), false);
                // De un método `[UnmanagedCallersOnly]` solo sale un puntero no administrado: el tipo lo pone la conversión.
                if m.def != 0 && self.t.m.tiene_attr(t::METHOD, m.def, "UnmanagedCallersOnlyAttribute") {
                    return un(format!("&{g}"));
                }
                un(format!("({})(&{g})", self.t.tipo(&e.t)))
            }
            // Como expresión suelta, `stackalloc` da un Span: el puntero se toma de él.
            K::StackAllocT(..) if matches!(e.t, Tipo::Ptr(_)) => {
                let s = self.apilada(e);
                un(format!("({})global::System.Runtime.CompilerServices.Unsafe.AsPointer(ref global::System.Runtime.InteropServices.MemoryMarshal.GetReference({s}))", self.t.tipo(&e.t)))
            }
            K::StackAllocT(..) => pr(self.apilada(e)),
            K::ArgLista => pr("__arglist".into()),
            K::HacerRef(x) => pr(format!("__makeref({})", self.lugar(x, 0))),
            K::ValorRef(x, t) => {
                let x = self.e(x, 0);
                pr(format!("__refvalue({x}, {})", self.t.tipo(t)))
            }
            K::TipoRef(x) => pr(format!("__reftype({}).TypeHandle", self.e(x, 0))),
            K::Cond(c, a, b) => {
                if e.t.es_ref() {
                    return (self.refe(e), UNARIO);
                }
                if let Some((t, y, es_y)) = logico_usuario(c, a, b) {
                    let (p, op) = if es_y { (YLOG, "&&") } else { (OLOG, "||") };
                    return (format!("{} {op} {}", self.e(t, p), self.e(y, p + 1)), p);
                }
                let (ea, eb) = (a, b);
                let c = self.e(c, COAL);
                let a = self.e(a, COND);
                let b = self.e(b, COND);
                // Dos literales darían `int`: basta con dar el tipo a uno.
                let menor = |x: &Expr| crate::ajuste::literal_menor(x) && !matches!(x.t, Tipo::IntPtr);
                let chico = |x: &Expr| matches!(x.t, Tipo::I1 | Tipo::U1 | Tipo::I2 | Tipo::U2 | Tipo::Char);
                let (a, b) = if (menor(ea) && (menor(eb) || chico(eb))) || (menor(eb) && chico(ea)) {
                    let t = self.t.tipo(&e.t);
                    let con = |s: String| if s.starts_with(['-', '(', '\'']) { format!("({t})({s})") } else { format!("({t}){s}") };
                    (if menor(ea) { con(a) } else { a }, if menor(eb) { con(b) } else { b })
                } else {
                    (a, b)
                };
                (format!("{c} ? {a} : {b}"), COND)
            }
            K::YLog(a, b) => {
                let x = self.e(a, YLOG);
                (format!("{x} && {}", self.e(b, YLOG)), YLOG)
            }
            K::OLog(a, b) => {
                let x = self.e(a, OLOG);
                (format!("{x} || {}", self.e(b, OLOG)), OLOG)
            }
            // x = T.op_Increment(x)  →  ++x
            K::Asig(l, r) if matches!(&r.k, K::Llamar { m, args, .. } if matches!(&*m.nombre, "op_Increment" | "op_Decrement" | "op_CheckedIncrement" | "op_CheckedDecrement") && !m.con_this() && matches!((&args[..], &l.k), ([Expr { k: K::Var(x), .. }], K::Var(y)) if x == y)) => {
                let K::Llamar { m, .. } = &r.k else { unreachable!() };
                let s = format!("{}{}", if m.nombre.ends_with("Increment") { "++" } else { "--" }, self.e(l, UNARIO));
                if m.nombre.starts_with("op_Checked") { pr(format!("checked({s})")) } else { un(s) }
            }
            K::Asig(l, r) => {
                if l.t.es_ref() {
                    let (l, r) = (self.lugar(l, UNARIO), self.refe(r));
                    return (format!("{l} = {r}"), ASIG);
                }
                if let K::Prop { m, args, .. } = &l.k {
                    let propio = self.en_ctor && args.first().is_some_and(|o| matches!(o.k, K::Var(0)));
                    if m.def != 0 && !propio && crate::iniciales::es_init(self.t.m, m) {
                        self.init_sueltos.extend(self.t.m.accesores.get(&m.def).filter(|a| a.1 == t::PROPERTY).map(|a| a.2));
                    }
                }
                let x = self.e(l, UNARIO);
                (format!("{x} = {}", self.e(r, ASIG)), ASIG)
            }
            K::AsigOp(op, l, r, chk) => {
                let x = self.e(l, UNARIO);
                let r = self.e(r, ASIG);
                let s = format!("{x} {}= {r}", signo(*op).0);
                if *chk && !self.chk { pr(format!("checked({s})")) } else { (s, ASIG) }
            }
            K::IncDec(l, mas, post, chk) => {
                let x = self.e(l, if *post { PRIM } else { UNARIO });
                let s = if *mas { "++" } else { "--" };
                let r = if *post { format!("{x}{s}") } else { format!("{s}{x}") };
                if *chk && !self.chk { pr(format!("checked({r})")) } else { (r, if *post { PRIM } else { UNARIO }) }
            }
            K::Coalesce(a, b) => {
                let x = self.e(a, COAL + 1);
                let y = if let K::LanzarE(_) = b.k { self.ex(b).0 } else { self.e(b, COAL) };
                (format!("{x} ?? {y}"), COAL)
            }
            K::CondAcc(a, r) => {
                let a = match a.k {
                    K::Hueco => String::new(),
                    K::CondAcc(..) => self.e(a, UNARIO),
                    _ => self.e(a, PRIM),
                };
                // Lo que siga detrás se saltaría también: fuera de aquí va entre paréntesis.
                (format!("{a}?{}", self.e(r, 0)), UNARIO)
            }
            K::Hueco => pr(String::new()),
            K::Lambda(l) => (self.lambda(l), ASIG),
            K::Interp(v) => pr(self.interpolada(v)),
            K::Tupla(v) => {
                let x: Vec<String> = v.iter().map(|x| self.e(x, ASIG)).collect();
                pr(format!("({})", x.join(", ")))
            }
            K::IniObj(o, v) => {
                let n = self.e(o, PRIM);
                let n = n.strip_suffix("()").map(str::to_string).unwrap_or(n);
                pr(format!("{n} {{ {} }}", self.inis(v)))
            }
            K::Con(o, v) => {
                let o = self.e(o, CAMBIO);
                (format!("{o} with {{ {} }}", self.inis(v)), CAMBIO)
            }
            K::Espera(x) => un(format!("await {}", self.e(x, UNARIO))),
            K::LanzarE(x) => {
                let s = self.lanzada(x);
                (if matches!(x.k, K::Cond(..)) { format!("throw ({s})") } else { format!("throw {s}") }, ASIG + 1)
            }
            K::CambioE(x, v) => {
                let x = self.e(x, CAMBIO);
                self.sangria += 1;
                let ind = "    ".repeat(self.sangria);
                let mut s = format!("{x} switch\n{}{{\n", "    ".repeat(self.sangria - 1));
                for (et, r) in v {
                    let p: Vec<String> = et.iter().map(|x| self.patron(x)).collect();
                    s.push_str(&format!("{ind}{} => {},\n", p.join(" or "), self.e(r, ASIG)));
                }
                self.sangria -= 1;
                s.push_str(&"    ".repeat(self.sangria));
                s.push('}');
                (s, CAMBIO)
            }
        }
    }

    fn patron(&mut self, x: &Etq) -> String {
        match x {
            Etq::Valor(e) => self.e(e, REL + 1),
            Etq::Rango(a, b) => {
                let (a, b) = (self.e(a, REL + 1), self.e(b, REL + 1));
                format!(">= {a} and <= {b}")
            }
            Etq::Nulo => "null".into(),
            Etq::Tipo(t, None) => self.t.tipo(t),
            Etq::Tipo(t, Some(v)) => format!("{} {}", self.t.tipo(t), self.var(*v)),
            Etq::Defecto => "_".into(),
        }
    }

    fn anonimo(&mut self, m: &RefMetodo, args: &[Expr]) -> String {
        let d = m.decl.nom().map_or(0, |n| n.def);
        let filas = self.t.m.filas_param(m.def, m.params.len());
        let _ = d;
        let v: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let n = id(self.t.m.meta.texto(t::PARAM, filas.get(i + 1).copied().unwrap_or(0), 2));
                let s = if literal_menor(a) || matches!(a.k, K::Nulo) { format!("({}){}", self.t.tipo(&m.params[i]), self.e(a, UNARIO)) } else { self.e(a, ASIG) };
                format!("{n} = {s}")
            })
            .collect();
        format!("new {{ {} }}", v.join(", "))
    }

    fn nueva_mat(&self, ti: &Tipo, dims: &str) -> String {
        // new T[n][]: los corchetes con tamaño van primero.
        let Tipo::Mat(el, r) = ti else { return "new object[0]".into() };
        let mut base = &**el;
        let mut suf = String::new();
        while let Tipo::Mat(x, r) = base {
            suf.push('[');
            (1..*r).for_each(|_| suf.push(','));
            suf.push(']');
            base = x;
        }
        let d = if dims.is_empty() { ",".repeat((*r as usize).saturating_sub(1)) } else { dims.to_string() };
        format!("new {}[{d}]{suf}", self.t.tipo(base))
    }

    fn interpolada(&mut self, v: &[Trozo]) -> String {
        let mut s = String::from("$\"");
        for x in v {
            match x {
                Trozo::Lit(l) => {
                    let mut z = String::new();
                    escapar(l, '"', &mut z);
                    s.push_str(&z.replace('{', "{{").replace('}', "}}"));
                }
                Trozo::Val(e, al, f) => {
                    let mut z = self.e(e, COND + 1);
                    if z.contains("::") || z.starts_with('{') || z.contains('\u{1}') || z.contains(':') {
                        z = format!("({z})");
                    }
                    s.push('{');
                    s.push_str(&z);
                    if let Some(a) = al {
                        s.push(',');
                        s.push_str(&self.e(a, COND + 1));
                    }
                    if let Some(f) = f {
                        s.push(':');
                        let mut z = String::new();
                        escapar(f, '"', &mut z);
                        s.push_str(&z);
                    }
                    s.push('}');
                }
            }
        }
        s.push('"');
        s
    }

    // ---- Sentencias ----

    fn sentencia_expr(&mut self, e: &Expr) -> String {
        if let K::IncDec(l, mas, false, chk) = &e.k {
            let e = Expr { k: K::IncDec(l.clone(), *mas, true, *chk), t: e.t.clone() };
            return self.sentencia_expr(&e);
        }
        let directa = match &e.k {
            K::Asig(..) | K::AsigOp(..) | K::IncDec(..) | K::Espera(_) | K::LlamarPtr(..) => true,
            K::Llamar { m, .. } => !m.nombre.starts_with("op_"),
            K::Nuevo(m, a) => !(a.len() == 2 && matches!(a[1].k, K::DirFunc(..))) && !m.de("System", "Decimal") && !crate::ajuste::es_anonimo(self.t.m, &m.decl),
            K::CondAcc(_, r) => return if es_llamada_final(r) { format!("{};", self.e(e, 0)) } else { format!("_ = {};", self.e(e, 0)) },
            K::IniObj(..) => true,
            _ => false,
        };
        // Un literal comprobado o entre `checked(...)` no es sentencia: checked { x += y; }
        if let K::AsigOp(_, _, _, true) | K::IncDec(_, _, _, true) = e.k {
            let ya = std::mem::replace(&mut self.chk, true);
            let s = self.e(e, 0);
            self.chk = ya;
            return format!("checked {{ {s}; }}");
        }
        let s = if e.t.es_ref() && !directa { self.lugar(e, 0) } else { self.e(e, 0) };
        if directa { format!("{s};") } else if e.t == Tipo::Void { format!("{s};") } else { format!("_ = {s};") }
    }

    fn linea(&self, o: &mut String, s: &str) {
        o.push_str(&"    ".repeat(self.sangria));
        o.push_str(s);
        o.push('\n');
    }

    fn cuerpo(&mut self, v: &[Sent], o: &mut String) {
        self.linea(o, "{");
        self.sangria += 1;
        self.lista(v, o);
        self.sangria -= 1;
        self.linea(o, "}");
    }

    pub fn lista(&mut self, v: &[Sent], o: &mut String) {
        for (i, s) in v.iter().enumerate() {
            self.sent(s, o, i + 1 == v.len());
        }
    }

    pub fn tipo_var(&self, v: V) -> String {
        let t = &self.vars[v as usize].t;
        if t.alguno(&mut |x| crate::ajuste::es_anonimo(self.t.m, x)) || *t == Tipo::Desconocido {
            return "var".into();
        }
        self.t.tipo(t)
    }

    fn apilada(&mut self, e: &Expr) -> String {
        let K::StackAllocT(t, n, v) = &e.k else { return String::new() };
        let te = self.t.tipo(t);
        match v {
            Some(v) => {
                let x: Vec<String> = v.iter().map(|x| self.e(x, ASIG)).collect();
                format!("stackalloc {te}[] {{ {} }}", x.join(", "))
            }
            None => format!("stackalloc {te}[{}]", self.e(n, 0)),
        }
    }

    fn decl(&mut self, v: V, e: Option<&Expr>) -> String {
        let vt = self.vars[v as usize].t.clone();
        let t = self.tipo_var(v);
        let n = self.var(v);
        match e {
            None if vt.es_ref() => {
                let Tipo::Ref(x) = &vt else { unreachable!() };
                let x = self.t.tipo(x);
                format!("ref {x} {n} = ref {}.NullRef<{x}>();", self.t.tipo(&crate::modulo::tipo_ext("System.Runtime.CompilerServices", "Unsafe")))
            }
            None => format!("{t} {n};"),
            Some(e) if vt.es_ref() => {
                let lectura = self.solo_lectura(e);
                let e = self.refe(e);
                let t = if lectura { t.replacen("ref ", "ref readonly ", 1) } else { t };
                format!("{t} {n} = {e};")
            }
            Some(e) if matches!(e.k, K::StackAllocT(..)) && e.t == vt => format!("{t} {n} = {};", self.apilada(e)),
            Some(e) => format!("{t} {n} = {};", self.e(e, ASIG)),
        }
    }

    /// ¿Es una referencia que C# considera de solo lectura?
    /// Lugar dentro de un parámetro `in`.
    fn lectura_total(&self, e: &Expr) -> bool {
        match &e.k {
            K::DirCampo(Some(o), _) | K::Campo(Some(o), _) => self.lectura_total(o),
            K::Var(v) => match self.vars[*v as usize].clase {
                ClaseVar::Param(i) if e.t.es_ref() => {
                    let m = self.t.m;
                    m.firma_metodo(self.metodo_actual).is_some_and(|s| matches!(m.modos_def(self.metodo_actual, &s).0.get(i as usize), Some(Modo::In | Modo::RefLectura)))
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn solo_lectura(&self, e: &Expr) -> bool {
        match &e.k {
            K::DirCampo(o, f) => {
                (&*f.nombre == "FixedElementField" && o.as_ref().is_some_and(|o| self.lectura_total(o)))
                    || (f.def != 0 && self.t.m.meta.celda(t::FIELD, f.def, 0) & 0x20 != 0 && !self.en_ctor)
                    || o.as_ref().is_some_and(|o| o.t.es_ref() && self.solo_lectura(o))
            }
            K::Prop { m, .. } | K::Llamar { m, .. } => {
                matches!(&m.firma.ret, Tipo::Mod(true, n, _) if &*n.nombre == "InAttribute") || matches!(&m.firma.ret, Tipo::Ref(x) if matches!(&**x, Tipo::Mod(_, n, _) if &*n.nombre == "InAttribute")) || (m.decl.es("System", "ReadOnlySpan`1") && matches!(&*m.nombre, "get_Item" | "GetPinnableReference"))
            }
            K::Cond(_, a, b) => self.solo_lectura(a) || self.solo_lectura(b),
            _ => false,
        }
    }

    fn si(&mut self, e: &Expr, a: &[Sent], b: &[Sent], o: &mut String, pre: &str) {
        let c = self.condicion(e);
        self.linea(o, &format!("{pre}if ({c})"));
        self.cuerpo(a, o);
        match b {
            [] => {}
            [Sent::Si(e2, a2, b2)] => self.si(e2, a2, b2, o, "else "),
            _ => {
                self.linea(o, "else");
                self.cuerpo(b, o);
            }
        }
    }

    /// Lo lanzado debe tener tipo de excepción; el compilador guarda como `object` lo que captura.
    fn lanzada(&mut self, e: &Expr) -> String {
        if e.t == Tipo::Objeto { format!("({}){}", self.t.tipo(&crate::modulo::tipo_system("Exception")), self.e(e, UNARIO)) } else { self.e(e, ASIG) }
    }

    fn sent(&mut self, s: &Sent, o: &mut String, ultima: bool) {
        match s {
            Sent::Expr(e) => {
                let s = self.sentencia_expr(e);
                self.linea(o, &s);
            }
            Sent::Decl(v, e) => {
                let s = self.decl(*v, e.as_ref());
                self.linea(o, &s);
            }
            Sent::Desarmar(v, e) => {
                let n: Vec<String> = v.iter().map(|v| match v {
                    Some(v) => format!("{} {}", self.tipo_var(*v), self.var(*v)),
                    None => "_".into(),
                }).collect();
                let e = self.e(e, ASIG);
                self.linea(o, &format!("({}) = {e};", n.join(", ")));
            }
            Sent::Si(e, a, b) => self.si(e, a, b, o, ""),
            Sent::Mientras(c, v) => {
                let c = c.as_ref().map_or("true".into(), |c| self.condicion(c));
                self.linea(o, &format!("while ({c})"));
                self.cuerpo(v, o);
            }
            Sent::HacerMientras(v, c) => {
                self.linea(o, "do");
                self.cuerpo(v, o);
                let c = self.condicion(c);
                self.linea(o, &format!("while ({c});"));
            }
            Sent::Para(i, c, p, v) => {
                let i: Vec<String> = i.iter().map(|s| match s {
                    Sent::Decl(v, e) => {
                        let mut s = self.decl(*v, e.as_ref());
                        s.pop();
                        s
                    }
                    Sent::Expr(e) => self.e(e, 0),
                    _ => String::new(),
                }).collect();
                let c = c.as_ref().map_or(String::new(), |c| self.condicion(c));
                let uno = Box::new(Expr::int(1));
                let p: Vec<String> = p.iter().map(|e| {
                    // Aquí no cabe un bloque `checked { … }`.
                    let (l, r) = match &e.k {
                        K::AsigOp(op, l, r, true) => (l, Some((*op, r))),
                        K::IncDec(l, mas, _, true) => (l, Some((if *mas { Op::Mas } else { Op::Menos }, &uno))),
                        _ => (&uno, None),
                    };
                    if let Some((op, r)) = r {
                        let simple = matches!(l.k, K::Var(_)) && matches!(l.t, Tipo::I4 | Tipo::U4 | Tipo::I8 | Tipo::U8) && l.t == r.t;
                        if simple {
                            let x = self.e(l, 0);
                            let ya = std::mem::replace(&mut self.chk, true);
                            let r = self.e(r, SUMA + 1);
                            self.chk = ya;
                            if matches!(op, Op::Mas | Op::Menos) {
                                return format!("{x} = checked({x} {} {r})", signo(op).0);
                            }
                        }
                        return format!("_ = {}", self.e(e, 0));
                    }
                    let mut s = self.sentencia_expr(e);
                    if s.ends_with(';') { s.pop(); }
                    s
                }).collect();
                self.linea(o, &format!("for ({}; {c}; {})", i.join(", "), p.join(", ")));
                self.cuerpo(v, o);
            }
            Sent::ParaCada(v, e, c, asinc) => {
                let es_ref = self.vars[*v as usize].t.es_ref();
                let e = self.e(e, 0);
                let mut t = self.tipo_var(*v);
                if es_ref && self.vars[*v as usize].fijada {
                    t = t.replacen("ref ", "ref readonly ", 1);
                }
                let n = self.var(*v);
                self.linea(o, &format!("{}foreach ({t} {n} in {e})", if *asinc { "await " } else { "" }));
                self.cuerpo(c, o);
            }
            Sent::Cambio(e, casos) => {
                let e = self.expr(e);
                self.linea(o, &format!("switch ({e})"));
                self.linea(o, "{");
                self.sangria += 1;
                for (et, v) in casos {
                    for x in et {
                        let l = if let Etq::Defecto = x { "default:".into() } else { format!("case {}:", self.patron(x)) };
                        self.linea(o, &l);
                    }
                    self.sangria += 1;
                    let vacio = v.is_empty();
                    let abierta = !vacio && crate::estructura::completa(v);
                    self.lista(v, o);
                    if vacio || abierta {
                        self.linea(o, "break;");
                    }
                    self.sangria -= 1;
                }
                self.sangria -= 1;
                self.linea(o, "}");
            }
            Sent::Intentar { cuerpo, capturas, final_, .. } => {
                self.linea(o, "try");
                self.cuerpo(cuerpo, o);
                for c in capturas {
                    let mut s = String::from("catch");
                    let objeto = c.tipo.as_ref().is_none_or(|t| *t == Tipo::Objeto);
                    match (&c.tipo, c.var) {
                        (Some(t), Some(v)) if !objeto => s.push_str(&format!(" ({} {})", self.t.tipo(t), self.var(v))),
                        (Some(t), None) if !objeto => s.push_str(&format!(" ({})", self.t.tipo(t))),
                        (_, Some(v)) => s.push_str(&format!(" ({} {})", self.t.tipo(&crate::modulo::tipo_system("Exception")), self.var(v))),
                        _ => {}
                    }
                    if let Some(f) = &c.filtro {
                        s.push_str(&format!(" when ({})", self.expr(f)));
                    }
                    self.linea(o, &s);
                    self.cuerpo(&c.cuerpo, o);
                }
                if let Some(f) = final_ {
                    self.linea(o, "finally");
                    self.cuerpo(f, o);
                }
            }
            Sent::Usar(v, e, c, asinc) => {
                let x = match v {
                    Some(v) => {
                        let mut s = self.decl(*v, Some(e));
                        s.pop();
                        s
                    }
                    None => self.expr(e),
                };
                self.linea(o, &format!("{}using ({x})", if *asinc { "await " } else { "" }));
                self.cuerpo(c, o);
            }
            Sent::Bloquear(e, c) => {
                let e = self.expr(e);
                self.linea(o, &format!("lock ({e})"));
                self.cuerpo(c, o);
            }
            Sent::Fijar(v, e, c) => {
                let x = if e.t.es_ref() { format!("&{}", self.lugar(e, UNARIO)) } else { self.e(e, ASIG) };
                let l = format!("fixed ({} {} = {x})", self.tipo_var(*v), self.var(*v));
                self.linea(o, &l);
                self.cuerpo(c, o);
            }
            Sent::Volver(None) => {
                self.linea(o, "return;")
            }
            Sent::Volver(Some(e)) => {
                let x = if e.t.es_ref() { self.refe(e) } else { self.e(e, ASIG) };
                self.linea(o, &format!("return {x};"));
            }
            Sent::Lanzar(None) => self.linea(o, "throw;"),
            Sent::Lanzar(Some(e)) => {
                let x = self.lanzada(e);
                self.linea(o, &format!("throw {x};"));
            }
            Sent::Ceder(e) => {
                let x = self.expr(e);
                self.linea(o, &format!("yield return {x};"));
            }
            Sent::CederFin => self.linea(o, "yield break;"),
            Sent::Romper => self.linea(o, "break;"),
            Sent::Continuar => self.linea(o, "continue;"),
            Sent::Ir(n) => self.linea(o, &format!("goto L{n};")),
            Sent::Etiqueta(n) => {
                let n = format!("{}L{n}:{}\n", "    ".repeat(self.sangria.saturating_sub(1)), if ultima { " ;" } else { "" });
                o.push_str(&n);
            }
            Sent::Bloque(v) if matches!(v.first(), Some(Sent::Nota(n)) if n == crate::ajuste::MARCA_INSEGURO) => {
                self.linea(o, "unsafe");
                self.cuerpo(&v[1..], o);
            }
            Sent::Bloque(v) => self.cuerpo(v, o),
            Sent::FuncLocal(f) => self.func_local(f, o),
            Sent::Nota(s) => {
                for l in s.lines() {
                    self.linea(o, &format!("// {l}"));
                }
            }
        }
    }

    fn func_local(&mut self, f: &FuncLocal, o: &mut String) {
        let l = &f.lambda;
        let mut ps = Vec::new();
        for (i, p) in l.params.iter().enumerate() {
            let vt = self.vars[*p as usize].t.clone();
            let n = self.var(*p);
            ps.push(match (l.modos.get(i), &vt) {
                (Some(Modo::Out), Tipo::Ref(x)) => format!("out {} {n}", self.t.tipo(x)),
                (Some(Modo::In), Tipo::Ref(x)) => format!("in {} {n}", self.t.tipo(x)),
                (Some(Modo::RefLectura), Tipo::Ref(x)) => format!("ref readonly {} {n}", self.t.tipo(x)),
                (Some(Modo::Params), t) => format!("params {} {n}", self.t.tipo(t)),
                _ => format!("{} {n}", self.t.tipo(&vt)),
            });
        }
        let r = self.t.tipo(&f.ret);
        let cab = format!("{}{}{r} {}({})", if l.estatica { "static " } else { "" }, if l.asinc { "async " } else { "" }, id(&f.nombre), ps.join(", "));
        self.linea(o, &cab);
        self.cuerpo(&l.cuerpo, o);
    }
}

fn es_llamada_final(e: &Expr) -> bool {
    match &e.k {
        K::Llamar { .. } => true,
        K::CondAcc(_, r) => es_llamada_final(r),
        _ => false,
    }
}

/// `T.op_False(t) ? t : (t & b)` es `t && b` con los operadores del tipo; `op_True` y `|`, `t || b`.
fn logico_usuario<'e>(c: &'e Expr, a: &'e Expr, b: &'e Expr) -> Option<(&'e Expr, &'e Expr, bool)> {
    let (c, a, b) = if let K::No(x) = &c.k { (&**x, b, a) } else { (c, a, b) };
    let K::Llamar { m, args, .. } = &c.k else { return None };
    let K::Llamar { m: m2, args: args2, .. } = &b.k else { return None };
    let es_y = match (&*m.nombre, &*m2.nombre) {
        ("op_False", "op_BitwiseAnd") => true,
        ("op_True", "op_BitwiseOr") => false,
        _ => return None,
    };
    let ([t], [t2, y]) = (args.as_slice(), args2.as_slice()) else { return None };
    let v = t.es_var()?;
    (m.decl == m2.decl && a.es_var() == Some(v) && t2.es_var() == Some(v) && a.t == m2.ret.limpio() && y.t == a.t).then_some((t, y, es_y))
}
