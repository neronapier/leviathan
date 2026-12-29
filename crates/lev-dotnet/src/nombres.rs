//! Identificadores válidos y escritura de tipos.

use crate::meta::t;
use crate::modulo::{Modulo, ValorAttr};
use crate::tipos::*;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex};

const RESERVADAS: &[&str] = &[
    "abstract", "as", "base", "bool", "break", "byte", "case", "catch", "char", "checked", "class", "const", "continue",
    "decimal", "default", "delegate", "do", "double", "else", "enum", "event", "explicit", "extern", "false", "finally",
    "fixed", "float", "for", "foreach", "goto", "if", "implicit", "in", "int", "interface", "internal", "is", "lock",
    "long", "namespace", "new", "null", "object", "operator", "out", "override", "params", "private", "protected",
    "public", "readonly", "ref", "return", "sbyte", "sealed", "short", "sizeof", "stackalloc", "static", "string",
    "struct", "switch", "this", "throw", "true", "try", "typeof", "uint", "ulong", "unchecked", "unsafe", "ushort",
    "using", "virtual", "void", "volatile", "while", "field", "await", "yield", "record", "scoped", "required", "file",
    "var", "dynamic", "nameof", "extension", "allows", "when", "where", "async", "partial", "value_", "_",
];

/// Identificador válido, con `@` si es palabra reservada.
pub fn id(s: &str) -> String {
    let s = sanear(s);
    if RESERVADAS.contains(&s.as_str()) { format!("@{s}") } else { s }
}

pub fn valido(s: &str) -> bool {
    let mut c = s.chars();
    c.next().is_some_and(|c| c.is_alphabetic() || c == '_') && c.all(|c| c.is_alphanumeric() || c == '_')
}

pub fn sanear(s: &str) -> String {
    if valido(s) {
        return s.to_string();
    }
    let mut r = String::new();
    for c in s.chars() {
        if c.is_alphanumeric() || c == '_' {
            if r.is_empty() && !c.is_alphabetic() && c != '_' {
                r.push('_');
            }
            r.push(c);
        } else {
            r.push('_');
        }
    }
    if r.is_empty() { "_vacio".into() } else { r }
}

/// `IDisposable` → `Disposable`.
pub fn sin_prefijo_interfaz(s: &str) -> &str {
    match s.strip_prefix('I') {
        Some(r) if r.starts_with(char::is_uppercase) => r,
        _ => s,
    }
}

/// Nombres definitivos de los miembros del módulo.
pub struct Nombres {
    pub tipo: Vec<String>,
    pub metodo: Vec<String>,
    pub campo: Vec<String>,
}

impl Nombres {
    pub fn nuevo(m: &Modulo) -> Nombres {
        let mut r = Nombres {
            tipo: vec![String::new(); m.n_tipos() as usize + 1],
            metodo: vec![String::new(); m.meta.filas(t::METHOD) as usize + 1],
            campo: vec![String::new(); m.meta.filas(t::FIELD) as usize + 1],
        };
        // Tipos de primer nivel: únicos por espacio de nombres y aridad.
        let mut vistos: HashSet<(String, String, usize)> = HashSet::new();
        for d in 1..=m.n_tipos() {
            if m.padre[d as usize] == 0 {
                let n = m.nom_def(d);
                r.tipo[d as usize] = unico(sanear(sin_aridad(&n.nombre)), |s| !vistos.insert((n.ns.to_string(), s.to_string(), n.aridad())));
            }
        }
        let entrada = crate::clases::entrada(m);
        for d in 1..=m.n_tipos() {
            let mut miembros: HashSet<String> = HashSet::new();
            let mut met: HashMap<&str, String> = HashMap::new();
            // El punto de entrada se llama `Main` en C#: F# lo llama `main` y los ofuscadores, de cualquier modo.
            if entrada != 0 && m.duenio_metodo[entrada as usize] == d && !m.metodos_de(d).any(|f| m.meta.texto(t::METHOD, f, 3) == "Main") {
                met.insert(m.meta.texto(t::METHOD, entrada, 3), "Main".into());
                miembros.insert("Main".into());
            }
            let mut props: HashSet<String> = HashSet::new();
            for p in m.propiedades.get(&d).cloned().unwrap_or(0..0) {
                props.insert(sanear(m.meta.texto(t::PROPERTY, p, 1)));
            }
            if !m.sueltos().is_empty() {
                props.extend(m.metodos_de(d).filter_map(|f| m.sueltos().get(&f)).map(|s| sanear(&s.1)));
            }
            miembros.extend(props);
            // Primero los nombres válidos, que se conservan.
            for ronda in [true, false] {
                for f in m.metodos_de(d) {
                    let n = m.meta.texto(t::METHOD, f, 3);
                    if valido(n) != ronda {
                        continue;
                    }
                    let s = met.entry(n).or_insert_with(|| if ronda { n.to_string() } else { unico(sanear(n), |s| miembros.contains(s)) });
                    miembros.insert(s.clone());
                    r.metodo[f as usize] = s.clone();
                }
            }
            for ronda in [true, false] {
                for h in &m.hijos[d as usize] {
                    let n = m.nom_def(*h);
                    let b = sin_aridad(&n.nombre);
                    if valido(b) == ronda {
                        let a = n.aridad();
                        let mut s = sanear(b);
                        if !ronda || miembros.contains(&s) {
                            s = unico(s, |s| miembros.contains(s) || miembros.contains(&format!("{s}`{a}")));
                        }
                        miembros.insert(format!("{s}`{a}"));
                        r.tipo[*h as usize] = s;
                    }
                }
            }
            for h in &m.hijos[d as usize] {
                miembros.insert(r.tipo[*h as usize].clone());
            }
            let mut campos: HashSet<String> = HashSet::new();
            let eventos: HashSet<&str> = m.eventos.get(&d).cloned().unwrap_or(0..0).map(|e| m.meta.texto(t::EVENT, e, 1)).collect();
            for ronda in [true, false] {
                for f in m.campos_de(d) {
                    let n = m.meta.texto(t::FIELD, f, 1);
                    if valido(n) == ronda {
                        r.campo[f as usize] = unico(sanear(n), |s| campos.contains(s) || (miembros.contains(s) && !eventos.contains(n)));
                        campos.insert(r.campo[f as usize].clone());
                    }
                }
            }
        }
        r
    }
}

fn unico(base: String, mut ocupado: impl FnMut(&str) -> bool) -> String {
    if !ocupado(&base) {
        return base;
    }
    for i in 1.. {
        let s = format!("{base}_{i}");
        if !ocupado(&s) {
            return s;
        }
    }
    base
}

/// Anotaciones de un tipo que C# guarda en atributos: nulabilidad, `dynamic` y nombres de tupla.
#[derive(Default, Clone)]
pub struct Anot {
    pub nulos: Vec<u8>,
    pub contexto: u8,
    pub dinamico: Option<Vec<bool>>,
    pub nombres: Vec<Option<String>>,
    pub con_nombres: bool,
}

struct Cursor<'x> {
    a: &'x Anot,
    n: usize,
    d: usize,
    t: usize,
}
impl Cursor<'_> {
    fn nulo(&mut self) -> bool {
        self.n += 1;
        2 == match self.a.nulos.len() {
            0 => self.a.contexto,
            1 => self.a.nulos[0],
            _ => self.a.nulos.get(self.n - 1).copied().unwrap_or(0),
        }
    }
    fn din(&mut self) -> bool {
        self.d += 1;
        self.a.dinamico.as_ref().is_some_and(|v| v.get(self.d - 1).copied().unwrap_or(false))
    }
}

impl Anot {
    /// Lee las anotaciones de un parámetro, campo, propiedad...
    pub fn de(m: &Modulo, tabla: usize, fila: u32, contexto: u8) -> Anot {
        let mut a = Anot { contexto, ..Default::default() };
        if fila == 0 {
            return a;
        }
        for ca in m.filas_attr(tabla, fila) {
            match m.nombre_attr(*ca).1 {
                "NullableAttribute" => match m.leer_attr(*ca).and_then(|x| x.fijos.into_iter().next()) {
                    Some(ValorAttr::Entero(_, v)) => a.nulos = vec![v as u8],
                    Some(ValorAttr::Matriz(_, Some(v))) => a.nulos = v.iter().map(|x| if let ValorAttr::Entero(_, v) = x { *v as u8 } else { 0 }).collect(),
                    _ => {}
                },
                "DynamicAttribute" => {
                    a.dinamico = Some(match m.leer_attr(*ca).and_then(|x| x.fijos.into_iter().next()) {
                        Some(ValorAttr::Matriz(_, Some(v))) => v.iter().map(|x| matches!(x, ValorAttr::Entero(_, 1))).collect(),
                        _ => vec![true],
                    })
                }
                "TupleElementNamesAttribute" => {
                    if let Some(ValorAttr::Matriz(_, Some(v))) = m.leer_attr(*ca).and_then(|x| x.fijos.into_iter().next()) {
                        a.nombres = v.into_iter().map(|x| if let ValorAttr::Cadena(s) = x { s } else { None }).collect();
                        a.con_nombres = true;
                    }
                }
                _ => {}
            }
        }
        a
    }
}

/// Contexto de nulabilidad que rige en un tipo o método.
pub fn contexto_nulos(m: &Modulo, tipo: u32, metodo: u32) -> u8 {
    let lee = |tb, f| m.attr(tb, f, "NullableContextAttribute").and_then(|a| if let Some(ValorAttr::Entero(_, v)) = a.fijos.first() { Some(*v as u8) } else { None });
    if metodo != 0 {
        if let Some(v) = lee(t::METHOD, metodo) {
            return v;
        }
    }
    let mut d = tipo;
    while d != 0 {
        if let Some(v) = lee(t::TYPEDEF, d) {
            return v;
        }
        d = m.padre[d as usize];
    }
    0
}

/// Archivo en construcción: los tipos se escriben como marcas y se resuelven al cerrar el archivo.
#[derive(Default)]
pub struct Arch {
    pub refs: Mutex<Vec<Arc<Nom>>>,
    indice: Mutex<HashMap<String, usize>>,
    /// Espacios que hay que importar aunque no se nombre ningún tipo (métodos de extensión).
    pub usos: Mutex<HashSet<Arc<str>>>,
}

impl Arch {
    pub fn marca(&self, n: &Arc<Nom>) -> String {
        let c = format!("{}|{}", n.def, n.completo());
        let mut i = self.indice.lock().unwrap_or_else(|e| e.into_inner());
        let k = *i.entry(c).or_insert_with(|| {
            let mut r = self.refs.lock().unwrap_or_else(|e| e.into_inner());
            r.push(n.clone());
            r.len() - 1
        });
        format!("\u{1}{k}\u{2}")
    }
}

pub struct Tipador<'x, 'a> {
    pub m: &'x Modulo<'a>,
    pub n: &'x Nombres,
    pub arch: &'x Arch,
    /// Nombres de los parámetros genéricos en vigor.
    pub gt: Vec<String>,
    pub gm: Vec<String>,
}

impl Tipador<'_, '_> {
    pub fn tipo(&self, ti: &Tipo) -> String {
        self.con(ti, &Anot::default())
    }
    pub fn con(&self, ti: &Tipo, a: &Anot) -> String {
        let mut s = String::new();
        self.esc(ti, &mut Cursor { a, n: 0, d: 0, t: 0 }, &mut s, 0);
        s
    }

    fn esc(&self, ti: &Tipo, c: &mut Cursor, o: &mut String, prof: u32) {
        if prof > 80 {
            o.push_str("object");
            return;
        }
        let nulo = |c: &mut Cursor, o: &mut String, v: bool| {
            let _ = c;
            if v {
                o.push('?')
            }
        };
        match ti {
            Tipo::Mod(_, _, x) => {
                c.d += 1;
                self.esc(x, c, o, prof + 1);
            }
            Tipo::Ref(x) => {
                c.d += 1;
                o.push_str("ref ");
                self.esc(x, c, o, prof + 1);
            }
            Tipo::Ptr(x) => {
                c.d += 1;
                self.esc(x, c, o, prof + 1);
                o.push('*');
            }
            Tipo::Mat(..) => {
                // int[][,]: los rangos se escriben de fuera hacia dentro.
                let mut e = ti;
                let mut rangos = Vec::new();
                while let Tipo::Mat(x, r) = e.pelado() {
                    c.d += 1;
                    rangos.push((*r, c.nulo()));
                    e = x;
                }
                self.esc(e, c, o, prof + 1);
                // Un `?` intermedio invierte el orden de lectura: se agrupa por tramos.
                let mut i = 0;
                let mut tramos: Vec<String> = Vec::new();
                while i < rangos.len() {
                    let mut j = i;
                    let mut s = String::new();
                    loop {
                        s.push('[');
                        for _ in 1..rangos[j].0 {
                            s.push(',');
                        }
                        s.push(']');
                        if rangos.get(j + 1).is_none_or(|r| r.1) {
                            break;
                        }
                        j += 1;
                    }
                    if rangos[i].1 {
                        s.push('?');
                    }
                    tramos.push(s);
                    i = j + 1;
                }
                tramos.iter().rev().for_each(|s| o.push_str(s));
            }
            Tipo::Var(i) => {
                c.d += 1;
                let v = c.nulo();
                o.push_str(self.gt.get(*i as usize).map_or("object", |s| s));
                nulo(c, o, v);
            }
            Tipo::MVar(i) => {
                c.d += 1;
                let v = c.nulo();
                o.push_str(self.gm.get(*i as usize).map_or("object", |s| s));
                nulo(c, o, v);
            }
            Tipo::Func(f) => {
                c.d += 1;
                o.push_str("delegate*");
                match f.conv & 0xf {
                    1 => o.push_str(" unmanaged[Cdecl]"),
                    2 => o.push_str(" unmanaged[Stdcall]"),
                    3 => o.push_str(" unmanaged[Thiscall]"),
                    4 => o.push_str(" unmanaged[Fastcall]"),
                    9 => o.push_str(" unmanaged"),
                    _ => {}
                }
                o.push('<');
                // El retorno va primero en las anotaciones pero último en el texto.
                let mut r = String::new();
                self.esc(&f.ret, c, &mut r, prof + 1);
                for p in &f.params {
                    self.esc(p, c, o, prof + 1);
                    o.push_str(", ");
                }
                o.push_str(&r);
                o.push('>');
            }
            Tipo::Objeto => {
                if c.din() {
                    let v = c.nulo();
                    o.push_str("dynamic");
                    return nulo(c, o, v);
                }
                let v = c.nulo();
                o.push_str("object");
                nulo(c, o, v);
            }
            Tipo::Cadena => {
                c.d += 1;
                let v = c.nulo();
                o.push_str("string");
                nulo(c, o, v);
            }
            Tipo::N(n, args) => {
                c.d += 1;
                if n.es("System", "Nullable`1") && args.len() == 1 {
                    self.esc(&args[0], c, o, prof + 1);
                    o.push('?');
                    return;
                }
                if n.padre.is_none() && n.def == 0 && &*n.ns == "System" && n.nombre.starts_with("ValueTuple`") && args.len() >= 2 && args.len() <= 7 {
                    c.nulo();
                    let base = c.t;
                    if c.a.con_nombres {
                        c.t += args.len();
                    }
                    o.push('(');
                    for (i, x) in args.iter().enumerate() {
                        if i > 0 {
                            o.push_str(", ");
                        }
                        self.esc(x, c, o, prof + 1);
                        if let Some(Some(s)) = c.a.nombres.get(base + i) {
                            o.push(' ');
                            o.push_str(&id(s));
                        }
                    }
                    o.push(')');
                    return;
                }
                let valor = self.m.es_valor(ti) == Some(true);
                let v = if !valor || !args.is_empty() { c.nulo() && !valor } else { false };
                if n.padre.is_none() && n.def == 0 && args.is_empty() && &*n.ns == "System" && &*n.nombre == "Decimal" {
                    o.push_str("decimal");
                    return;
                }
                self.nombre(n, o, &mut |k, o| {
                    for i in k {
                        if i.1 {
                            o.push_str(", ");
                        }
                        match args.get(i.0) {
                            Some(x) => self.esc(x, c, o, prof + 1),
                            None => {}
                        }
                    }
                }, !args.is_empty());
                nulo(c, o, v);
            }
            _ => {
                c.d += 1;
                o.push_str(palabra(ti));
            }
        }
    }

    /// Escribe un nombre anidado repartiendo los argumentos entre niveles.
    fn nombre(&self, n: &Arc<Nom>, o: &mut String, arg: &mut dyn FnMut(Vec<(usize, bool)>, &mut String), con_args: bool) {
        let mut cadena = vec![n.clone()];
        while let Some(p) = cadena.last().unwrap().padre.clone() {
            cadena.push(p);
        }
        let mut k = 0;
        for (i, x) in cadena.iter().rev().enumerate() {
            if i == 0 {
                o.push_str(&self.arch.marca(x));
            } else {
                o.push('.');
                o.push_str(&id(&self.simple(x)));
            }
            let a = x.aridad();
            if a > 0 {
                o.push('<');
                if con_args {
                    arg((k..k + a).map(|j| (j, j > k)).collect(), o);
                } else {
                    for _ in 1..a {
                        o.push(',');
                    }
                }
                o.push('>');
                k += a;
            }
        }
    }

    pub fn simple(&self, n: &Nom) -> String {
        if n.def != 0 { self.n.tipo[n.def as usize].clone() } else { sanear(sin_aridad(&n.nombre)) }
    }
}

pub fn palabra(t: &Tipo) -> &'static str {
    match t {
        Tipo::Void => "void",
        Tipo::Bool => "bool",
        Tipo::Char => "char",
        Tipo::I1 => "sbyte",
        Tipo::U1 => "byte",
        Tipo::I2 => "short",
        Tipo::U2 => "ushort",
        Tipo::I4 => "int",
        Tipo::U4 => "uint",
        Tipo::I8 => "long",
        Tipo::U8 => "ulong",
        Tipo::R4 => "float",
        Tipo::R8 => "double",
        Tipo::IntPtr => "nint",
        Tipo::UIntPtr => "nuint",
        Tipo::Cadena => "string",
        Tipo::RefTipada => "System.TypedReference",
        _ => "object",
    }
}
