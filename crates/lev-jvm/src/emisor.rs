//! Escritura de expresiones y sentencias en Java. Los nombres de clase se escriben como marcas
//! `\u{1}nombre\u{2}` y se resuelven al final, cuando se conocen todas las importaciones.
use crate::ast::*;
use crate::clases::Unidad;
use crate::decl::ident;
use crate::ir::{KLl, OpBin, Rel};
use crate::metodo::es_this;
use crate::modelo::*;
use crate::ssa::Var;
use crate::tipos::*;
use std::collections::{HashMap, HashSet};

/// Valores de las variables capturadas, por clase y campo sintético.
pub type Capturas = HashMap<(Nom, Nom), (String, Option<Tipo>)>;

pub struct Em<'a, 'b> {
    pub u: &'a Unidad<'b>,
    pub o: String,
    pub ind: usize,
    pub c: &'a Clase,
    pub vars: &'a [Var],
    pub capt: &'a Capturas,
    /// Nombres de variables locales visibles: obligan a calificar campos estáticos.
    pub locales: HashSet<String>,
    /// Nombres locales de los métodos exteriores.
    pub fuera: &'a HashSet<String>,
    pub prof: u32,
    pub en_clinit: bool,
    /// Primer campo aún no declarado en este punto: se nombra con su clase para poder leerlo.
    pub adelante: usize,
    /// Etiquetas activas: (id, admite break sin etiqueta, admite continue).
    pila: Vec<(Et, bool, bool)>,
    nombres_et: HashMap<Et, String>,
}

const ASIG: u8 = 0;
const COND: u8 = 1;
const UNARIO: u8 = 12;
const PRIM: u8 = 13;

fn prec(o: OpBin) -> (u8, &'static str) {
    match o {
        OpBin::O => (4, "|"),
        OpBin::Xor => (5, "^"),
        OpBin::Y => (6, "&"),
        OpBin::Shl => (9, "<<"),
        OpBin::Shr => (9, ">>"),
        OpBin::Ushr => (9, ">>>"),
        OpBin::Sum => (10, "+"),
        OpBin::Res => (10, "-"),
        OpBin::Mul => (11, "*"),
        OpBin::Div => (11, "/"),
        OpBin::Mod => (11, "%"),
    }
}

pub fn txt_rel(r: Rel) -> &'static str {
    match r {
        Rel::Ig => "==",
        Rel::No => "!=",
        Rel::Me => "<",
        Rel::MaI => ">=",
        Rel::Ma => ">",
        Rel::MeI => "<=",
    }
}

pub fn escapar(s: &[u16], comilla: char) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    for r in char::decode_utf16(s.iter().copied()) {
        match r {
            Ok('\n') => o.push_str("\\n"),
            Ok('\r') => o.push_str("\\r"),
            Ok('\t') => o.push_str("\\t"),
            Ok('\u{8}') => o.push_str("\\b"),
            Ok('\u{c}') => o.push_str("\\f"),
            Ok('\\') => o.push_str("\\\\"),
            Ok(c) if c == comilla => {
                o.push('\\');
                o.push(c);
            }
            Ok(c) if (c as u32) < 32 => o.push_str(&format!("\\{:03o}", c as u32)),
            Ok(c) if c.is_ascii() && c != '\u{7f}' || c.is_alphanumeric() => o.push(c),
            Ok(c) => {
                let mut b = [0u16; 2];
                c.encode_utf16(&mut b).iter().for_each(|u| o.push_str(&format!("\\u{u:04x}")));
            }
            Err(e) => o.push_str(&format!("\\u{:04x}", e.unpaired_surrogate())),
        }
    }
    o
}

/// Escribe un tipo con marcas de clase.
pub fn tipo(t: &Tipo, o: &mut String) {
    match t {
        Tipo::Void => o.push_str("void"),
        Tipo::Bool => o.push_str("boolean"),
        Tipo::Byte => o.push_str("byte"),
        Tipo::Char => o.push_str("char"),
        Tipo::Short => o.push_str("short"),
        Tipo::Int => o.push_str("int"),
        Tipo::Long => o.push_str("long"),
        Tipo::Float => o.push_str("float"),
        Tipo::Double => o.push_str("double"),
        Tipo::Var(v) => o.push_str(&ident(v)),
        Tipo::Arreglo(e) => {
            tipo(e, o);
            o.push_str("[]");
        }
        Tipo::Comodin => o.push('?'),
        Tipo::Extiende(e) => {
            o.push_str("? extends ");
            tipo(e, o);
        }
        Tipo::Super(e) => {
            o.push_str("? super ");
            tipo(e, o);
        }
        Tipo::Nulo | Tipo::Desc => clase_marca("java/lang/Object", o),
        Tipo::Clase(c) => {
            match &c.externo {
                Some(e @ Tipo::Clase(ec)) => {
                    tipo(e, o);
                    o.push('.');
                    o.push_str(&ident(c.nombre.strip_prefix(&*ec.nombre).map(|s| s.trim_start_matches('$')).unwrap_or(&c.nombre)));
                }
                _ => clase_marca(&c.nombre, o),
            }
            if !c.args.is_empty() && !c.args.iter().any(|a| a.tiene_desc()) {
                o.push('<');
                for (i, a) in c.args.iter().enumerate() {
                    if i > 0 {
                        o.push_str(", ");
                    }
                    tipo(a, o);
                }
                o.push('>');
            }
        }
    }
}

pub fn clase_marca(n: &str, o: &mut String) {
    o.push('\u{1}');
    o.push_str(n);
    o.push('\u{2}');
}

pub fn literal(l: &Lit) -> String {
    match l {
        Lit::Nulo => "null".into(),
        Lit::Bool(v) => v.to_string(),
        Lit::Int(i32::MAX) => "\u{1}java/lang/Integer\u{2}.MAX_VALUE".into(),
        Lit::Int(i32::MIN) => "\u{1}java/lang/Integer\u{2}.MIN_VALUE".into(),
        Lit::Int(v) => v.to_string(),
        Lit::Char(c) => format!("'{}'", escapar(&[*c], '\'')),
        Lit::Long(i64::MAX) => "\u{1}java/lang/Long\u{2}.MAX_VALUE".into(),
        Lit::Long(i64::MIN) => "\u{1}java/lang/Long\u{2}.MIN_VALUE".into(),
        Lit::Long(v) => format!("{v}L"),
        Lit::Float(b) => {
            let f = f32::from_bits(*b);
            if *b == 0x7fc0_0000 {
                "\u{1}java/lang/Float\u{2}.NaN".into()
            } else if f.is_nan() {
                format!("\u{1}java/lang/Float\u{2}.intBitsToFloat({b:#x})")
            } else if f.is_infinite() {
                format!("\u{1}java/lang/Float\u{2}.{}", if f > 0.0 { "POSITIVE_INFINITY" } else { "NEGATIVE_INFINITY" })
            } else {
                format!("{f:?}f")
            }
        }
        Lit::Double(b) => {
            let f = f64::from_bits(*b);
            if *b == 0x7ff8_0000_0000_0000 {
                "\u{1}java/lang/Double\u{2}.NaN".into()
            } else if f.is_nan() {
                format!("\u{1}java/lang/Double\u{2}.longBitsToDouble({b:#x}L)")
            } else if f.is_infinite() {
                format!("\u{1}java/lang/Double\u{2}.{}", if f > 0.0 { "POSITIVE_INFINITY" } else { "NEGATIVE_INFINITY" })
            } else {
                format!("{f:?}")
            }
        }
        Lit::Cadena(s) => format!("\"{}\"", escapar(s, '"')),
        Lit::Clase(t) => {
            let mut o = String::new();
            tipo(t, &mut o);
            o + ".class"
        }
    }
}

fn negativo(l: &Lit) -> bool {
    match l {
        Lit::Int(v) => *v < 0 && *v != i32::MIN,
        Lit::Long(v) => *v < 0 && *v != i64::MIN,
        Lit::Float(b) => f32::from_bits(*b).is_sign_negative() && f32::from_bits(*b).is_finite(),
        Lit::Double(b) => f64::from_bits(*b).is_sign_negative() && f64::from_bits(*b).is_finite(),
        _ => false,
    }
}

impl<'a, 'b> Em<'a, 'b> {
    pub fn nuevo(u: &'a Unidad<'b>, c: &'a Clase, vars: &'a [Var], capt: &'a Capturas, fuera: &'a HashSet<String>, ind: usize, prof: u32) -> Self {
        let locales = vars.iter().filter_map(|v| v.nombre.as_ref().map(|s| s.to_string())).collect();
        Em { u, o: String::new(), ind, c, vars, capt, locales, fuera, prof, en_clinit: false, adelante: usize::MAX, pila: vec![], nombres_et: HashMap::new() }
    }
    fn p(&mut self, s: &str) {
        self.o.push_str(s);
    }
    pub fn nl(&mut self) {
        self.o.push('\n');
        for _ in 0..self.ind {
            self.o.push_str("    ");
        }
    }
    fn tipo(&mut self, t: &Tipo) {
        tipo(t, &mut self.o);
    }
    fn clase(&mut self, n: &str) {
        clase_marca(n, &mut self.o);
    }
    fn var(&mut self, v: u32) {
        let n = self.vars.get(v as usize).and_then(|v| v.nombre.clone()).unwrap_or_else(|| format!("v{v}").into());
        self.p(&n);
    }
    fn tipo_var(&mut self, v: u32) {
        let v = &self.vars[v as usize];
        if v.inferida {
            self.p("var");
            return;
        }
        let t = v.declarado.clone().unwrap_or_else(|| v.tipo.clone());
        self.tipo(&if t.tiene_desc() { t.borrado() } else { t });
    }

    pub fn expr(&mut self, e: &E, min: u8) {
        let n = self.nivel(e);
        if n < min {
            self.p("(");
            self.crudo(e);
            self.p(")");
        } else {
            self.crudo(e);
        }
    }

    fn nivel(&self, e: &E) -> u8 {
        match e {
            E::Asig(..) | E::AsigOp(..) | E::Lambda(_) => {
                if let E::Lambda(l) = e {
                    if l.cuerpo.is_none() {
                        return PRIM - 1;
                    }
                }
                ASIG
            }
            E::Cond(..) => COND,
            E::O(..) => 2,
            E::Y(..) => 3,
            E::Rel(r, ..) => {
                if matches!(r, Rel::Ig | Rel::No) {
                    7
                } else {
                    8
                }
            }
            E::Es(..) => 8,
            E::Bin(o, ..) => prec(*o).0,
            E::Concat(v) => {
                if v.len() == 1 && es_cadena(&v[0], self.vars) {
                    self.nivel(&v[0])
                } else {
                    10
                }
            }
            E::Conv(..) | E::Cast(..) | E::Neg(..) | E::No(_) => UNARIO,
            E::Inc(pre, ..) => UNARIO + !*pre as u8,
            E::Lit(l) if negativo(l) => UNARIO,
            E::Switch(_) => UNARIO,
            _ => PRIM,
        }
    }

    fn args(&mut self, v: &[E]) {
        self.p("(");
        for (i, e) in v.iter().enumerate() {
            if i > 0 {
                self.p(", ");
            }
            self.expr(e, 0);
        }
        self.p(")");
    }

    fn anonima(&self, n: &str) -> bool {
        self.u.cx.clases.get(n).is_some_and(|c| c.encierra.is_some() && c.info_interna().is_none_or(|i| i.simple.is_none()))
    }

    fn crudo(&mut self, e: &E) {
        match e {
            E::Var(v) => self.var(*v),
            E::Este => self.p("this"),
            E::EsteDe(n) => {
                if *n != self.c.nombre.0 {
                    if self.anonima(n) {
                        self.u.cx.nota(format!("{}: referencia al objeto de la clase anónima {n}, sin sintaxis en Java", self.c.nombre.0));
                    }
                    self.clase(n);
                    self.p(".");
                }
                self.p("this");
            }
            E::Excepcion => self.p("null /* excepción */"),
            E::Lit(l) => {
                let s = literal(l);
                self.p(&s);
            }
            E::Campo(o, f) => self.campo(o.as_deref(), f),
            E::Longitud(x) => {
                self.expr(x, PRIM);
                self.p(".length");
            }
            E::Ind(x, i) => {
                if matches!(**x, E::NuevoArr(..)) {
                    self.p("(");
                    self.crudo(x);
                    self.p(")");
                } else {
                    self.expr(x, PRIM);
                }
                self.p("[");
                self.expr(i, 0);
                self.p("]");
            }
            E::Llamar(k, o, m, v) => self.llamar(*k, o.as_deref(), m, v),
            E::Nuevo(m, v) => {
                self.p("new ");
                self.clase_nueva(&m.clase);
                self.args(v);
            }
            E::Crear(c) => self.crear(c),
            E::NuevoArr(t, d) => {
                let mut b = t;
                let mut n = 0;
                while let Tipo::Arreglo(e) = b {
                    b = e;
                    n += 1;
                }
                self.p("new ");
                self.tipo(&b.borrado());
                for i in 0..n {
                    self.p("[");
                    if let Some(e) = d.get(i) {
                        self.expr(e, 0);
                    }
                    self.p("]");
                }
            }
            E::ArrLit(t, _, v) => {
                self.p("new ");
                self.tipo(&t.borrado());
                self.llaves(v);
            }
            E::Bin(o, _, x, y) => {
                let (n, s) = prec(*o);
                self.expr(x, n);
                self.p(" ");
                self.p(s);
                self.p(" ");
                self.expr(y, n + 1);
            }
            E::Rel(r, _, x, y) => {
                let n = if matches!(r, Rel::Ig | Rel::No) { 7 } else { 8 };
                self.expr(x, n);
                self.p(" ");
                self.p(txt_rel(*r));
                self.p(" ");
                self.expr(y, n + 1);
            }
            E::Cmp(..) => self.p("0 /* comparación */"),
            E::Y(x, y) => {
                self.expr(x, 3);
                self.p(" && ");
                self.expr(y, 4);
            }
            E::O(x, y) => {
                self.expr(x, 2);
                self.p(" || ");
                self.expr(y, 3);
            }
            E::No(x) => {
                self.p("!");
                self.expr(x, UNARIO);
            }
            E::Neg(_, x) => {
                self.p("-");
                // `- -x` no debe leerse como `--x`.
                if matches!(**x, E::Neg(..)) || matches!(&**x, E::Lit(l) if negativo(l)) || matches!(**x, E::Inc(true, ..)) {
                    self.p("(");
                    self.crudo(x);
                    self.p(")");
                } else {
                    self.expr(x, UNARIO);
                }
            }
            E::Conv(_, t, x) => {
                self.p("(");
                self.tipo(t);
                self.p(") ");
                self.expr(x, UNARIO);
            }
            E::Cast(t, x) => {
                self.p("(");
                self.tipo(t);
                if let E::Lambda(l) = &**x {
                    for i in &l.extra {
                        if i.nombre_clase() != t.nombre_clase() {
                            self.p(" & ");
                            self.tipo(i);
                        }
                    }
                }
                self.p(") ");
                // `(Integer) -1` se leería como una resta.
                if matches!(**x, E::Neg(..) | E::Inc(true, ..)) || matches!(&**x, E::Lit(l) if negativo(l)) {
                    self.p("(");
                    self.crudo(x);
                    self.p(")");
                } else if matches!(**x, E::Lambda(_)) {
                    self.crudo(x);
                } else {
                    self.expr(x, UNARIO);
                }
            }
            E::Es(x, p) => {
                self.expr(x, 8);
                self.p(" instanceof ");
                self.patron(p, false);
            }
            E::Cond(c, x, y) => {
                self.expr(c, 2);
                self.p(" ? ");
                self.expr(x, if matches!(**x, E::Lambda(_)) { 0 } else { COND });
                self.p(" : ");
                self.expr(y, if matches!(**y, E::Lambda(_)) { 0 } else { COND });
            }
            // `f($VALUES = $values())`: Java crea la tabla por su cuenta.
            E::Asig(l, _) if matches!(&**l, E::Campo(None, f) if &*f.nombre == "$VALUES" && self.u.cx.clases.get(&f.clase).is_some_and(|c| c.es_enum())) => self.crudo(l),
            E::Asig(l, r) => {
                match &**l {
                    E::Campo(None, f) if self.en_clinit && f.clase == self.c.nombre.0 => self.p(&ident(&f.nombre)),
                    l => self.expr(l, UNARIO),
                }
                self.p(" = ");
                self.expr(r, 0);
            }
            E::AsigOp(o, l, r) => {
                self.expr(l, UNARIO);
                self.p(" ");
                self.p(prec(*o).1);
                self.p("= ");
                self.expr(r, 0);
            }
            E::Inc(pre, mas, l) => {
                let s = if *mas { "++" } else { "--" };
                if *pre {
                    self.p(s);
                }
                self.expr(l, UNARIO);
                if !*pre {
                    self.p(s);
                }
            }
            E::Concat(v) => {
                let hay = v.iter().take(2).any(|e| es_cadena(e, self.vars));
                if !hay {
                    self.p("\"\" + ");
                }
                for (i, e) in v.iter().enumerate() {
                    if i > 0 {
                        self.p(" + ");
                    }
                    self.expr(e, if i == 0 && hay { 10 } else { 11 });
                }
            }
            E::Lambda(l) => self.lambda(l),
            E::Switch(s) => {
                self.p("switch (");
                self.expr(&s.sel, 0);
                self.p(") ");
                self.casos(&s.casos, None);
            }
            E::Din(d, _) | E::ConstDin(d) => {
                let s = format!("null /* {} dinámico */", d.nombre);
                self.p(&s);
            }
            E::ConstAsa(_) => self.p("null /* asa de método */"),
        }
    }

    fn llaves(&mut self, v: &[E]) {
        self.p("{");
        // Listas largas en varias líneas.
        let largas = v.len() > 16;
        self.ind += 1;
        for (i, e) in v.iter().enumerate() {
            if i > 0 {
                self.p(",");
            }
            if largas && i % 16 == 0 {
                self.nl();
            } else if i > 0 {
                self.p(" ");
            }
            self.expr(e, 0);
        }
        self.ind -= 1;
        if largas {
            self.nl();
        }
        self.p("}");
    }

    fn patron(&mut self, p: &Patron, caso: bool) {
        match p {
            Patron::Tipo(t) => {
                self.tipo(t);
                if caso {
                    self.p(" _");
                }
            }
            Patron::Var(t, v) => {
                self.tipo(t);
                self.p(" ");
                self.var(*v);
            }
        }
    }

    fn capturada(&self, c: &Nom, f: &Nom) -> Option<String> {
        self.capt.get(&(c.clone(), f.clone())).map(|x| x.0.clone())
    }

    fn campo(&mut self, o: Option<&E>, f: &RefC) {
        match o {
            None if &*f.nombre == "$VALUES" && self.u.cx.clases.get(&f.clase).is_some_and(|c| c.es_enum()) => {
                self.clase(&f.clase);
                self.p(".values()");
            }
            None => {
                let propia = f.clase == self.c.nombre.0;
                let n = if &*f.nombre == "$assertionsDisabled" { crate::clases::ASERCIONES.to_string() } else { ident(&f.nombre) };
                let sin_declarar = self.adelante != usize::MAX && self.c.campos.iter().position(|x| x.nombre == f.nombre && x.desc == f.tipo).is_some_and(|i| i >= self.adelante);
                if !propia || sin_declarar || self.locales.contains(&n) || self.fuera.contains(&n) {
                    self.clase(&f.clase);
                    self.p(".");
                }
                self.p(&n);
            }
            Some(o) => {
                let de = match o {
                    E::Este => Some(self.c.nombre.0.clone()),
                    E::EsteDe(n) => Some(n.clone()),
                    // this$1.this$0…
                    E::Campo(Some(_), g) if es_this(&g.nombre) => g.tipo.nombre_clase().cloned(),
                    _ => None,
                };
                if let Some(d) = de {
                    let sint = self.u.cx.clases.get(&f.clase).is_some_and(|c| c.campos.iter().any(|x| x.nombre == f.nombre && x.es(acc::SYNTHETIC)));
                    if f.nombre.starts_with("val$") && (sint || self.capturada(&f.clase, &f.nombre).is_some()) {
                        match self.capturada(&f.clase, &f.nombre) {
                            Some(s) => self.p(&s),
                            None => self.p(&ident(&f.nombre[4..])),
                        }
                        return;
                    }
                    if es_this(&f.nombre) && sint {
                        if let Some(n) = f.tipo.nombre_clase() {
                            return self.crudo(&E::EsteDe(n.clone()));
                        }
                    }
                    if d != self.c.nombre.0 && self.anonima(&d) {
                        return self.p(&ident(&f.nombre));
                    }
                    self.crudo(&E::EsteDe(d));
                } else {
                    self.expr(o, PRIM);
                }
                self.p(".");
                self.p(&ident(&f.nombre));
            }
        }
    }

    fn llamar(&mut self, k: KLl, o: Option<&E>, m: &RefM, v: &[E]) {
        let n = m.clase.nombre_clase().cloned().unwrap_or_else(|| "java/lang/Object".into());
        if &*m.nombre == "<init>" {
            if let Some(o) = o.filter(|o| **o != E::Este) {
                self.expr(o, PRIM);
                self.p(".");
            }
            self.p(if n == self.c.nombre.0 { "this" } else { "super" });
            self.args(v);
            return;
        }
        let nom = ident(&m.nombre);
        match (k, o) {
            (KLl::Estatica, _) | (_, None) => {
                if n != self.c.nombre.0 {
                    self.clase(&n);
                    self.p(".");
                }
            }
            (KLl::Especial, Some(o)) if n != self.c.nombre.0 && matches!(o, E::Este | E::EsteDe(_)) => {
                let propia = self.c.metodo(&m.nombre, &m.desc).is_some_and(|x| x.es(acc::PRIVATE)) && self.c.nombre.0 == n;
                if !propia {
                    if let E::EsteDe(x) = o {
                        self.clase(x);
                        self.p(".");
                    } else if m.interfaz || self.u.cx.mundo.es_interfaz(&n) == Some(true) {
                        self.clase(&n);
                        self.p(".");
                    }
                    self.p("super.");
                }
            }
            (_, Some(E::Este)) => {}
            (_, Some(E::EsteDe(x))) if self.anonima(x) || *x == self.c.nombre.0 => {}
            (_, Some(o)) => {
                self.expr(o, PRIM);
                self.p(".");
            }
        }
        self.p(&nom);
        self.args(v);
    }

    /// Nombre de clase en `new`, con diamante si es genérica.
    fn clase_nueva(&mut self, t: &Tipo) {
        self.tipo(&t.borrado());
        if let Some(n) = t.nombre_clase() {
            if self.u.cx.mundo.clase(n).is_some_and(|c| !c.params.is_empty()) {
                self.p("<>");
            }
        }
    }

    fn crear(&mut self, c: &Crear) {
        let n = c.m.clase.nombre_clase().cloned().unwrap_or_else(|| "".into());
        let k = self.u.cx.clases.get(&n).copied();
        let explicito = c.externo.as_ref().filter(|o| match o {
            E::Este => false,
            E::EsteDe(_) => false,
            _ => true,
        });
        if let Some(o) = explicito {
            self.expr(o, PRIM);
            self.p(".");
        }
        self.p("new ");
        match k {
            Some(k) if self.anonima(&n) && !self.u.abierta(&n) => {
                let (sup, _) = crate::clases::supertipo_anonima(k);
                self.tipo(&sup);
                self.args(&c.args);
                self.p(" ");
                let mut capt = self.capt.clone();
                for (f, e) in &c.capt {
                    let s = (self.texto_capt(e), self.tipo_capt(e));
                    capt.insert((n.clone(), f.clone()), s);
                }
                let mut fuera = self.fuera.clone();
                fuera.extend(self.locales.iter().cloned());
                let s = self.u.cuerpo_clase(k, &capt, &fuera, self.ind, self.prof + 1);
                self.p(&s);
            }
            _ => {
                if k.is_some() && self.anonima(&n) {
                    self.u.cx.nota(format!("{n}: clase anónima que se crea a sí misma; Java no puede escribirlo"));
                }
                if explicito.is_some() {
                    // `o.new Interna()` se escribe con el nombre simple.
                    let s = self.u.simple(&n);
                    self.p(&s);
                    if self.u.cx.mundo.clase(&n).is_some_and(|c| !c.params.is_empty()) {
                        self.p("<>");
                    }
                } else {
                    self.clase_nueva(&c.m.clase);
                }
                self.args(&c.args);
            }
        }
    }

    /// Texto con que una clase local ve un valor capturado.
    pub fn texto_capt(&mut self, e: &E) -> String {
        match e {
            // `this` guardado en una variable: dentro de la otra clase ya no es `this`.
            E::Este => {
                let mut o = String::new();
                clase_marca(&self.c.nombre, &mut o);
                o + ".this"
            }
            e => self.suelta(e),
        }
    }

    /// Tipo declarado de una variable capturada.
    pub fn tipo_capt(&self, e: &E) -> Option<Tipo> {
        match e {
            E::Var(v) => self.vars.get(*v as usize).and_then(|v| v.declarado.clone()).filter(|t| !t.tiene_desc()),
            E::Campo(Some(_), f) => self.capt.get(&(f.clase.clone(), f.nombre.clone())).and_then(|x| x.1.clone()),
            _ => None,
        }
    }

    /// Texto de una expresión sin alterar la salida.
    pub fn suelta(&mut self, e: &E) -> String {
        let o = std::mem::take(&mut self.o);
        self.expr(e, PRIM);
        std::mem::replace(&mut self.o, o)
    }

    fn lambda(&mut self, l: &Lambda) {
        let Some(c) = &l.cuerpo else {
            let Asa::Metodo(k, m) = &l.impl_ else { return self.p("null /* asa de campo */") };
            match l.capturas.first() {
                Some(E::Este) if *k == 7 && m.clase.nombre_clase() != Some(&self.c.nombre.0) => self.p("super"),
                Some(o) => self.expr(o, PRIM),
                None => {
                    let c = m.clase.clone();
                    self.tipo(&c);
                }
            }
            self.p("::");
            let n = if *k == 8 { "new".to_string() } else { ident(&m.nombre) };
            self.p(&n);
            return;
        };
        // n -> new T[n]  ⇒  T[]::new
        if let ([p], [S::Ret(Some(E::NuevoArr(t, d)))]) = (&l.params[..], &c[..]) {
            if d[..] == [E::Var(*p)] {
                self.tipo(&t.borrado());
                self.p("::new");
                return;
            }
        }
        if l.params.len() == 1 && !l.explicito {
            self.var(l.params[0]);
        } else {
            self.p("(");
            for (i, x) in l.params.iter().enumerate() {
                if i > 0 {
                    self.p(", ");
                }
                if l.explicito {
                    self.tipo_var(*x);
                    self.p(" ");
                }
                self.var(*x);
            }
            self.p(")");
        }
        self.p(" -> ");
        let pila = std::mem::take(&mut self.pila);
        match &c[..] {
            [S::Ret(Some(e))] => self.expr(e, 0),
            [S::Expr(e)] if sentencia(e) => self.expr(e, 0),
            c => self.bloque(c),
        }
        self.pila = pila;
    }

    // ---------------------------------------------------------------- sentencias

    pub fn bloque(&mut self, v: &[S]) {
        if v.is_empty() {
            return self.p("{}");
        }
        self.p("{");
        self.ind += 1;
        self.sentencias(v);
        self.ind -= 1;
        self.nl();
        self.p("}");
    }

    pub fn sentencias(&mut self, v: &[S]) {
        for s in v {
            self.nl();
            self.sent(s);
        }
    }

    /// Escribe la etiqueta si algún salto interior la necesita.
    fn etiquetar(&mut self, e: Et, cuerpo: &[&[S]], sw: bool, bucle: bool) {
        // ¿Hay un `break`/`continue` dentro de otra construcción que lo capturaría?
        fn rec(v: &[S], e: Et, br: bool, co: bool) -> bool {
            v.iter().any(|s| match s {
                S::Break(x) => *x == e && !br,
                S::Continue(x) => *x == e && !co,
                S::Bucle(_, d) | S::Mientras(_, _, d) | S::Hacer(_, d, _) | S::Para(_, _, _, _, d) | S::ParaCada(_, _, _, d) => rec(d, e, false, false),
                S::Switch(_, _, cs) => cs.iter().any(|c| rec(&c.cuerpo, e, false, co)),
                s => {
                    let mut r = false;
                    s.bloques(&mut |b| r = r || rec(b, e, br, co));
                    r
                }
            })
        }
        if cuerpo.iter().any(|c| rec(c, e, sw || bucle, bucle)) {
            let n = self.nombres_et.len();
            let l = format!("L{}", n + 1);
            self.p(&l);
            self.p(": ");
            self.nombres_et.insert(e, l);
        }
        self.pila.push((e, sw || bucle, bucle));
    }

    fn cuerpo_bucle(&mut self, d: &[S]) {
        self.bloque(d);
        self.pila.pop();
    }

    fn decl(&mut self, x: u32, e: Option<&E>) {
        self.tipo_var(x);
        self.p(" ");
        self.var(x);
        if let Some(e) = e {
            self.p(" = ");
            match e {
                E::ArrLit(t, _, v) if !self.vars[x as usize].inferida && self.vars[x as usize].tipo == *t => self.llaves(v),
                e => self.expr(e, 0),
            }
        }
    }

    fn sent(&mut self, s: &S) {
        match s {
            S::Expr(e) => {
                if sentencia(e) {
                    self.expr(e, 0);
                } else {
                    // Una expresión que no es sentencia válida se evalúa asignándola.
                    self.p("var ");
                    let mut n = "ignorado".to_string();
                    while self.locales.contains(&n) || self.fuera.contains(&n) {
                        n.push('_');
                    }
                    self.p(&n);
                    self.locales.insert(n);
                    self.p(" = ");
                    self.expr(e, 0);
                }
                self.p(";");
            }
            S::Decl(x, e) => {
                self.decl(*x, e.as_ref());
                self.p(";");
            }
            S::Si(c, a, d) => {
                self.p("if (");
                self.expr(c, 0);
                self.p(") ");
                self.bloque(a);
                if !d.is_empty() {
                    self.p(" else ");
                    if let [x @ S::Si(..)] = &d[..] {
                        self.sent(x);
                    } else {
                        self.bloque(d);
                    }
                }
            }
            S::Bucle(e, d) => {
                self.etiquetar(*e, &[d], false, true);
                self.p("while (true) ");
                self.cuerpo_bucle(d);
            }
            S::Mientras(e, c, d) => {
                self.etiquetar(*e, &[d], false, true);
                self.p("while (");
                self.expr(c, 0);
                self.p(") ");
                self.cuerpo_bucle(d);
            }
            S::Hacer(e, d, c) => {
                self.etiquetar(*e, &[d], false, true);
                self.p("do ");
                self.cuerpo_bucle(d);
                self.p(" while (");
                self.expr(c, 0);
                self.p(");");
            }
            S::Para(e, i, c, a, d) => {
                // Las declaraciones de distinto tipo no caben en la cabecera.
                let tipos: Vec<String> = i
                    .iter()
                    .filter_map(|s| {
                        if let S::Decl(x, _) = s {
                            let o = std::mem::take(&mut self.o);
                            self.tipo_var(*x);
                            Some(std::mem::replace(&mut self.o, o))
                        } else {
                            None
                        }
                    })
                    .collect();
                let fuera = tipos.windows(2).any(|w| w[0] != w[1]) || tipos.len() > 1 && tipos[0] == "var";
                if fuera {
                    self.p("{");
                    self.ind += 1;
                    self.sentencias(i);
                    self.nl();
                }
                self.etiquetar(*e, &[d], false, true);
                self.p("for (");
                if !fuera {
                    for (j, s) in i.iter().enumerate() {
                        if j > 0 {
                            self.p(", ");
                        }
                        match s {
                            S::Decl(x, e) if j > 0 => {
                                self.var(*x);
                                if let Some(e) = e {
                                    self.p(" = ");
                                    self.expr(e, 0);
                                }
                            }
                            S::Decl(x, e) => self.decl(*x, e.as_ref()),
                            S::Expr(e) => self.expr(e, 0),
                            _ => {}
                        }
                    }
                }
                self.p(";");
                if let Some(c) = c {
                    self.p(" ");
                    self.expr(c, 0);
                }
                self.p(";");
                for (j, e) in a.iter().enumerate() {
                    self.p(if j > 0 { ", " } else { " " });
                    self.expr(e, 0);
                }
                self.p(") ");
                self.cuerpo_bucle(d);
                if fuera {
                    self.ind -= 1;
                    self.nl();
                    self.p("}");
                }
            }
            S::ParaCada(e, x, c, d) => {
                self.etiquetar(*e, &[d], false, true);
                self.p("for (");
                self.tipo_var(*x);
                self.p(" ");
                self.var(*x);
                self.p(" : ");
                self.expr(c, 0);
                self.p(") ");
                self.cuerpo_bucle(d);
            }
            S::Etiq(e, d) => {
                let n = self.nombres_et.len();
                let l = format!("L{}", n + 1);
                self.p(&l);
                self.p(": ");
                self.nombres_et.insert(*e, l);
                self.pila.push((*e, false, false));
                self.bloque(d);
                self.pila.pop();
            }
            S::Break(e) => {
                let cerca = self.pila.iter().rev().find(|x| x.1).is_some_and(|x| x.0 == *e);
                self.p("break");
                if !cerca {
                    let l = self.nombres_et.get(e).cloned().unwrap_or_else(|| "L0".into());
                    self.p(" ");
                    self.p(&l);
                }
                self.p(";");
            }
            S::Continue(e) => {
                let cerca = self.pila.iter().rev().find(|x| x.2).is_some_and(|x| x.0 == *e);
                self.p("continue");
                if !cerca {
                    let l = self.nombres_et.get(e).cloned().unwrap_or_else(|| "L0".into());
                    self.p(" ");
                    self.p(&l);
                }
                self.p(";");
            }
            S::Switch(e, x, cs) => {
                let v: Vec<&[S]> = cs.iter().map(|c| &c.cuerpo[..]).collect();
                self.etiquetar(*e, &v, true, false);
                self.p("switch (");
                self.expr(x, 0);
                self.p(") ");
                self.casos(cs, Some(*e));
                self.pila.pop();
            }
            S::Ret(e) => {
                self.p("return");
                if let Some(e) = e {
                    self.p(" ");
                    self.expr(e, 0);
                }
                self.p(";");
            }
            S::Yield(e) => {
                self.p("yield ");
                self.expr(e, 0);
                self.p(";");
            }
            S::Lanzar(e) => {
                self.p("throw ");
                self.expr(e, 0);
                self.p(";");
            }
            S::Try(r, d, k, f) => {
                self.p("try ");
                if !r.is_empty() {
                    self.p("(");
                    for (i, r) in r.iter().enumerate() {
                        if i > 0 {
                            self.p("; ");
                        }
                        match &r.valor {
                            Some(e) => self.decl(r.var, Some(e)),
                            None => self.var(r.var),
                        }
                    }
                    self.p(") ");
                }
                self.bloque(d);
                for k in k {
                    self.p(" catch (");
                    if k.tipos.is_empty() {
                        self.clase("java/lang/Throwable");
                    }
                    for (i, t) in k.tipos.iter().enumerate() {
                        if i > 0 {
                            self.p(" | ");
                        }
                        self.clase(t);
                    }
                    self.p(" ");
                    match k.var {
                        Some(x) => self.var(x),
                        None => self.p("ignorada"),
                    }
                    self.p(") ");
                    self.bloque(&k.cuerpo);
                }
                if let Some(f) = f {
                    self.p(" finally ");
                    self.bloque(f);
                }
            }
            S::Sync(e, d) => {
                self.p("synchronized (");
                self.expr(e, 0);
                self.p(") ");
                self.bloque(d);
            }
            S::Assert(c, m) => {
                self.p("assert ");
                self.expr(c, 0);
                if let Some(m) = m {
                    self.p(" : ");
                    self.expr(m, 0);
                }
                self.p(";");
            }
            S::Clase(n) => {
                if let Some(k) = self.u.cx.clases.get(n).copied() {
                    let mut fuera = self.fuera.clone();
                    fuera.extend(self.locales.iter().cloned());
                    let s = self.u.declarar_clase(k, self.capt, &fuera, self.ind, self.prof + 1);
                    self.p(s.trim_start());
                }
            }
            S::Nota(n) => {
                self.p("// ");
                self.p(n);
            }
            S::MonEnt(_) | S::MonSal(_) => self.p("// monitor sin estructura"),
        }
    }

    fn casos(&mut self, cs: &[Caso], et: Option<Et>) {
        self.p("{");
        self.ind += 1;
        // Con caídas entre casos hace falta la forma clásica.
        let flecha = et.is_none() || !cs.iter().any(|c| c.cae);
        for c in cs {
            self.nl();
            let mut j = 0;
            let mut def = false;
            for e in &c.etiquetas {
                if let Etiqueta::Defecto = e {
                    def = true;
                    continue;
                }
                self.p(if j == 0 { "case " } else { ", " });
                j += 1;
                match e {
                    Etiqueta::Int(v) => self.p(&v.to_string()),
                    Etiqueta::Char(c) => self.p(&literal(&Lit::Char(*c))),
                    Etiqueta::Cadena(s) => self.p(&literal(&Lit::Cadena(s.clone()))),
                    Etiqueta::Enum(_, n) => self.p(&ident(n)),
                    Etiqueta::Nulo => self.p("null"),
                    Etiqueta::Patron(p, g) => {
                        self.patron(p, true);
                        if let Some(g) = g {
                            self.p(" when ");
                            self.expr(g, 0);
                        }
                    }
                    Etiqueta::Defecto => {}
                }
            }
            if def {
                let solo_nulo = c.etiquetas.contains(&Etiqueta::Nulo) && j == 1;
                if solo_nulo {
                    self.p(", default");
                } else if j == 0 {
                    self.p("default");
                } else if flecha {
                    // `case 1, 2` comparte cuerpo con el caso por defecto: basta con `default`.
                    let n = self.o.rfind("case ").unwrap_or(self.o.len());
                    self.o.truncate(n);
                    self.p("default");
                } else {
                    self.p(": default");
                }
            }
            if flecha {
                self.p(" -> ");
                match (&c.cuerpo[..], et) {
                    ([S::Yield(e)], None) => {
                        self.expr(e, 0);
                        self.p(";");
                    }
                    ([s @ S::Lanzar(_)], _) => self.sent(s),
                    ([s @ S::Expr(e)], Some(_)) if sentencia(e) => self.sent(s),
                    (v, _) => self.bloque(v),
                }
            } else {
                self.p(": ");
                let decl = c.cuerpo.iter().any(|s| matches!(s, S::Decl(..) | S::Clase(_)));
                if decl {
                    self.p("{");
                }
                self.ind += 1;
                self.sentencias(&c.cuerpo);
                if !c.cae && !no_sigue(&c.cuerpo) {
                    self.nl();
                    self.p("break;");
                }
                self.ind -= 1;
                if decl {
                    self.nl();
                    self.p("}");
                }
            }
        }
        self.ind -= 1;
        self.nl();
        self.p("}");
    }
}

/// ¿Puede ser una sentencia por sí sola?
fn sentencia(e: &E) -> bool {
    matches!(e, E::Asig(..) | E::AsigOp(..) | E::Inc(..) | E::Llamar(..) | E::Nuevo(..) | E::Crear(_))
}

fn es_cadena(e: &E, vars: &[Var]) -> bool {
    match e {
        E::Lit(Lit::Cadena(_)) | E::Concat(_) => true,
        E::Var(v) => vars.get(*v as usize).is_some_and(|v| v.tipo.es_cadena()),
        E::Campo(_, f) => f.tipo.es_cadena(),
        E::Llamar(_, _, m, _) => m.tipo.ret.es_cadena(),
        E::Cast(t, _) => t.es_cadena(),
        E::Cond(_, x, y) => es_cadena(x, vars) && es_cadena(y, vars),
        E::Asig(l, _) | E::AsigOp(_, l, _) => es_cadena(l, vars),
        E::Ind(a, _) => match &**a {
            E::Var(v) => vars.get(*v as usize).is_some_and(|v| v.tipo.elem().is_some_and(|t| t.es_cadena())),
            E::Campo(_, f) => f.tipo.elem().is_some_and(|t| t.es_cadena()),
            _ => false,
        },
        _ => false,
    }
}
