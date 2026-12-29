//! A qué se refiere cada nombre de un texto en Python, Lua, C, Java o C#: qué variable de qué ámbito, o qué miembro.
//!
//! No comprueba que el texto sea correcto: parte de código que ya lo es. Lo que no sabe resolver queda sin dueño.
use crate::NADA;
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum L {
    Python,
    Lua,
    C,
    Java,
    CSharp,
}
pub fn lengua(ruta: &str) -> Option<L> {
    Some(match ruta.rsplit_once('.')?.1 { "py" => L::Python, "lua" => L::Lua, "c" | "h" => L::C, "java" => L::Java, "cs" => L::CSharp, _ => return None })
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Q {
    Id,
    P,
    Num,
    Txt,
}
#[derive(Clone, Copy, Debug)]
pub struct Tz {
    pub a: usize,
    pub b: usize,
    pub q: Q,
    pub linea: u32,
    /// Sangría, si empieza una línea que no continúa la anterior.
    pub abre: Option<u32>,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Papel {
    No,
    /// Variable, función o clase: su símbolo, o nada si no se declara a la vista.
    Nombre(Option<u32>),
    Miembro,
    /// `f(x=1)`, `F(x: 1)`: el trozo que da nombre a lo que se llama.
    Clave(u32),
    /// `new { x }`: a la vez el miembro y la variable.
    Junto(Option<u32>),
    /// `import x`: el módulo y la variable.
    Modulo(Option<u32>),
    /// `from m import x`: el nombre de allí y la variable de aquí. El número es el de su módulo en `pide`.
    Trae(u32, Option<u32>),
    /// `from m import x as y`: el nombre de allí.
    Pide(u32),
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum A {
    Modulo,
    Clase,
    Funcion,
    Bloque,
}
#[derive(Clone, Debug)]
pub struct Ambito {
    pub que: A,
    pub padre: u32,
    pub linea: u32,
    /// Dónde está escrito su nombre.
    pub nombre: u32,
    /// Busca nombres al ejecutarse: `eval`, `locals`.
    pub opaco: bool,
}
#[derive(Clone, Debug)]
pub struct Simbolo {
    pub nombre: String,
    pub ambito: u32,
    pub param: bool,
    /// Lo pone el lenguaje sin escribirlo: el `self` de `function a:b()`.
    pub implicito: bool,
}
pub struct Hoja {
    pub l: L,
    pub tz: Vec<Tz>,
    pub papel: Vec<Papel>,
    pub de: Vec<u32>,
    pub ambitos: Vec<Ambito>,
    pub simbolos: Vec<Simbolo>,
    por: FxHashMap<(u32, String), u32>,
    /// Con cada corchete, el que lo cierra o lo abre.
    pub par: Vec<u32>,
    /// Módulos a los que se piden cosas, con los puntos de delante.
    pub pide: Vec<String>,
    /// Nombre de aquí → módulo que guarda.
    pub modulos: Vec<(String, String)>,
    pub estrella: Vec<u32>,
    /// Campos que una clase declara con su tipo: en Python son los parámetros con que se crea.
    pub anotados: Vec<(u32, String)>,
    /// Líneas del preprocesador.
    pub pre: Vec<(usize, usize)>,
    globales: FxHashMap<(u32, String), bool>,
}

struct Lector<'a> {
    t: &'a str,
    b: &'a [u8],
    l: L,
    i: usize,
    v: Vec<Tz>,
    linea: u32,
    nueva: bool,
    sangra: u32,
    hondo: i32,
    pre: Vec<(usize, usize)>,
}
impl Lector<'_> {
    fn pon(&mut self, a: usize, b: usize, q: Q, linea: u32) {
        let abre = (self.nueva && self.hondo <= 0).then_some(self.sangra);
        self.nueva = false;
        self.v.push(Tz { a, b, q, linea, abre })
    }
    fn ve(&mut self, k: usize) {
        let k = k.min(self.b.len());
        self.linea += self.b[self.i.min(k)..k].iter().filter(|c| **c == b'\n').count() as u32;
        self.i = k;
    }
    fn busca(&self, k: usize, f: &[u8]) -> usize {
        self.b.get(k..).and_then(|r| r.windows(f.len()).position(|w| w == f)).map_or(self.b.len(), |x| k + x + f.len())
    }
    fn cadena(&mut self, ini: usize, cierre: &[u8], escapes: bool, llaves: usize, hondo: u32) {
        let l = self.linea;
        self.pon(ini, ini, Q::Txt, l);
        while self.i < self.b.len() {
            let r = &self.b[self.i..];
            if r.starts_with(cierre) {
                if !escapes && self.l == L::CSharp && cierre.len() == 1 && r.get(1) == Some(&cierre[0]) { self.i += 2; continue }
                self.i += cierre.len();
                return;
            }
            if r[0] == b'\\' && escapes { let k = self.i + 2; self.ve(k); continue }
            if r[0] == b'\n' && cierre.len() == 1 && escapes { return }
            if r[0] == b'{' && llaves > 0 && hondo < 30 {
                let n = r.iter().take_while(|c| **c == b'{').count();
                if llaves == 1 && n > 1 && n % 2 == 0 || n < llaves { self.i += n; continue }
                self.i += n;
                self.pon(self.i - 1, self.i, Q::P, self.linea);
                self.corre(true, hondo + 1);
                // Lo que sigue a «:» es el formato, que puede llevar más valores.
                while self.i < self.b.len() && self.b[self.i] != b'}' {
                    if self.b[self.i] == b'{' { self.i += 1; self.pon(self.i - 1, self.i, Q::P, self.linea); self.corre(true, hondo + 1); self.pon(self.i.min(self.b.len() - 1), (self.i + 1).min(self.b.len()), Q::P, self.linea) }
                    let k = self.i + 1;
                    self.ve(k);
                }
                if self.i < self.b.len() { self.pon(self.i, self.i + 1, Q::P, self.linea) }
                self.i = (self.i + llaves).min(self.b.len());
                continue;
            }
            let k = self.i + 1;
            self.ve(k);
        }
    }
    /// Hasta el final, o hasta que se cierra el valor de dentro de una cadena.
    fn corre(&mut self, dentro: bool, hondo: u32) {
        let mut n = 0i32;
        if dentro { self.hondo += 1 }
        while self.i < self.b.len() {
            let (i, c) = (self.i, self.b[self.i]);
            let otro = self.b.get(i + 1).copied().unwrap_or(0);
            if dentro && n == 0 && (c == b'}' || c == b':' && otro != b':' && otro != b'=' || c == b'!' && otro != b'=' && self.l == L::Python) { break }
            let l = self.linea;
            let llaves = matches!(self.l, L::C | L::Java | L::CSharp);
            match c {
                b'\n' => { self.nueva = true; self.sangra = 0; self.linea += 1; self.i += 1 }
                b' ' | b'\t' | b'\r' | 12 => { if self.nueva { self.sangra += if c == b'\t' { 8 } else { 1 } } self.i += 1 }
                b'\\' => self.ve(i + 1 + (otro == b'\r') as usize + (otro == b'\n' || otro == b'\r') as usize),
                b'#' if self.l == L::Python => self.ve(self.busca(i, b"\n") - 1),
                b'#' if self.nueva && matches!(self.l, L::C | L::CSharp) => {
                    let mut k = self.busca(i, b"\n");
                    while k >= 2 && self.b[k - 2] == b'\\' && k < self.b.len() { k = self.busca(k, b"\n") }
                    self.pre.push((i, k));
                    self.ve(k.saturating_sub(1).max(i + 1));
                }
                b'/' if llaves && otro == b'/' => self.ve(self.busca(i, b"\n") - 1),
                b'/' if llaves && otro == b'*' => self.ve(self.busca(i + 2, b"*/")),
                b'-' if self.l == L::Lua && otro == b'-' => {
                    let k = match larga(&self.b[i + 2..]) { Some(n) => self.busca(i + 2, &cierre_largo(n)), None => self.busca(i, b"\n") - 1 };
                    self.ve(k)
                }
                b'[' if self.l == L::Lua && larga(&self.b[i..]).is_some() => {
                    let n = larga(&self.b[i..]).unwrap_or(0);
                    self.pon(i, i, Q::Txt, l);
                    self.ve(self.busca(i, &cierre_largo(n)))
                }
                b'"' | b'\'' => {
                    let tres = [c; 3];
                    let largo = self.b[i..].iter().take_while(|x| **x == c).count();
                    if largo >= 3 && (self.l == L::Python || c == b'"' && matches!(self.l, L::Java | L::CSharp)) {
                        let q = if self.l == L::CSharp { vec![c; largo] } else { tres.to_vec() };
                        self.i += q.len();
                        self.cadena(i, &q, self.l != L::CSharp, 0, hondo)
                    } else { self.i += 1; self.cadena(i, &[c], true, 0, hondo) }
                }
                b'$' | b'@' if self.l == L::CSharp && { let k = self.b[i..].iter().take_while(|x| matches!(x, b'$' | b'@')).count(); self.b.get(i + k) == Some(&b'"') } => {
                    let k = self.b[i..].iter().take_while(|x| matches!(x, b'$' | b'@')).count();
                    let p = &self.b[i..i + k];
                    let (n, literal) = (p.iter().filter(|x| **x == b'$').count(), p.contains(&b'@'));
                    let q = self.b[i + k..].iter().take_while(|x| **x == b'"').count();
                    let (q, crudo) = if q >= 3 && !literal { (q, true) } else { (1, false) };
                    self.i = i + k + q;
                    self.cadena(i, &vec![b'"'; q], !literal && !crudo, n, hondo)
                }
                c if c.is_ascii_alphabetic() || c == b'_' || c >= 0x80 || c == b'$' && self.l == L::Java || c == b'@' && self.l == L::CSharp && (otro.is_ascii_alphabetic() || otro == b'_') => {
                    let mut k = i + 1;
                    while k < self.b.len() && (self.b[k].is_ascii_alphanumeric() || self.b[k] == b'_' || self.b[k] >= 0x80 || self.b[k] == b'$' && self.l == L::Java) { k += 1 }
                    // `rb"…"`, `f'…'`, `L"…"`.
                    if let Some(q @ (b'"' | b'\'')) = self.b.get(k).copied() && k - i <= 2 && (self.l == L::Python || self.l == L::C) {
                        let f = self.l == L::Python && self.b[i..k].iter().any(|x| matches!(x, b'f' | b'F' | b't' | b'T'));
                        let n = if self.l == L::Python && self.b[k..].starts_with(&[q; 3]) { 3 } else { 1 };
                        self.i = k + n;
                        self.cadena(i, &vec![q; n], true, f as usize, hondo);
                        continue;
                    }
                    self.pon(i, k, Q::Id, l);
                    self.i = k
                }
                c if c.is_ascii_digit() || c == b'.' && otro.is_ascii_digit() => {
                    let mut k = i + 1;
                    while k < self.b.len() && (self.b[k].is_ascii_alphanumeric() || self.b[k] == b'_' || self.b[k] == b'.' && self.b.get(k + 1).is_some_and(|x| x.is_ascii_digit())) { k += 1 }
                    self.pon(i, k, Q::Num, l);
                    self.i = k
                }
                _ => {
                    let r = &self.b[i..];
                    let k = [&b"**="[..], b"//=", b">>=", b"<<=", b"...", b"==", b"!=", b"~=", b"<=", b">=", b"=>", b"->", b"::", b":=", b"+=", b"-=", b"*=", b"/=", b"%=", b"|=", b"&=", b"^=", b"@=", b"&&", b"||", b"**", b"//", b".."].iter().find(|s| r.starts_with(s)).map_or(1, |s| s.len());
                    self.pon(i, i + k, Q::P, l);
                    match c { b'(' | b'[' | b'{' => { n += 1; if !llaves { self.hondo += 1 } } b')' | b']' | b'}' => { n -= 1; if !llaves { self.hondo = (self.hondo - 1).max(0) } } _ => {} }
                    self.i += k
                }
            }
        }
        if dentro { self.hondo -= 1 }
    }
}
/// `[`, unos cuantos `=` y `[`.
fn larga(b: &[u8]) -> Option<usize> {
    let n = b.get(1..)?.iter().take_while(|c| **c == b'=').count();
    (b[0] == b'[' && b.get(n + 1) == Some(&b'[')).then_some(n)
}
fn cierre_largo(n: usize) -> Vec<u8> {
    [vec![b']'], vec![b'='; n], vec![b']']].concat()
}

const CLAVE_PY: &[&str] = &["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield"];
const CLAVE_LUA: &[&str] = &["and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in", "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while"];
const CLAVE_C: &[&str] = &["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "_Bool", "_Atomic"];
const CLAVE_JAVA: &[&str] = &["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "do", "double", "else", "enum", "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native", "new", "package", "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws", "transient", "try", "void", "volatile", "while", "true", "false", "null", "_"];
const CLAVE_CS: &[&str] = &["abstract", "as", "base", "bool", "break", "byte", "case", "catch", "char", "checked", "class", "const", "continue", "decimal", "default", "delegate", "do", "double", "else", "enum", "event", "explicit", "extern", "false", "finally", "fixed", "float", "for", "foreach", "goto", "if", "implicit", "in", "int", "interface", "internal", "is", "lock", "long", "namespace", "new", "null", "object", "operator", "out", "override", "params", "private", "protected", "public", "readonly", "ref", "return", "sbyte", "sealed", "short", "sizeof", "stackalloc", "static", "string", "struct", "switch", "this", "throw", "true", "try", "typeof", "uint", "ulong", "unchecked", "unsafe", "ushort", "using", "virtual", "void", "volatile", "while"];
/// Palabras que solo a veces son del lenguaje: tampoco sirven como nombre nuevo.
const A_VECES: &[&str] = &["var", "value", "await", "async", "yield", "nameof", "record", "when", "where", "with", "dynamic", "partial", "get", "set", "init", "add", "remove", "field", "from", "select", "let", "into", "join", "on", "equals", "by", "group", "orderby", "ascending", "descending", "and", "or", "not", "sealed", "permits", "_"];
pub fn reservada(l: L, n: &str) -> bool {
    match l { L::Python => CLAVE_PY, L::Lua => CLAVE_LUA, L::C => CLAVE_C, L::Java => CLAVE_JAVA, L::CSharp => CLAVE_CS }.contains(&n)
}
/// ¿Puede llamarse algo así?
pub fn vale(l: L, n: &str) -> bool {
    let bien = |c: char| c.is_ascii_alphanumeric() || c == '_' || !c.is_ascii() && c.is_alphanumeric() && l != L::Lua && l != L::C;
    n.len() < 200 && n.chars().next().is_some_and(|c| bien(c) && !c.is_ascii_digit()) && n.chars().all(bien) && !reservada(l, n) && !(matches!(l, L::Java | L::CSharp) && A_VECES.contains(&n)) && !(l == L::Python && matches!(n, "self" | "cls" | "match" | "case" | "_" | "print" | "super")) && !(l == L::Lua && matches!(n, "self" | "_ENV" | "_G"))
}

/// Un bloque abierto en los lenguajes de llaves.
#[derive(Clone, Copy, PartialEq, Debug)]
enum B {
    /// Espacio de nombres, archivo.
    Fuera,
    Clase,
    Codigo,
    /// `new X { A = 1 }`.
    Inicial,
    /// `new { a = 1, b }`.
    Anonimo,
}
struct Abierto {
    que: B,
    ambito: u32,
    /// Paréntesis abiertos al empezar.
    en: usize,
    /// Se cierra con su llave, o al acabar la sentencia o el valor.
    llave: bool,
    /// Solo un valor: también lo cierran una coma o un paréntesis de más.
    valor: bool,
}
const MAX_HONDO: u32 = 150;

impl Hoja {
    pub fn leer(t: &str, l: L) -> Hoja {
        let mut x = Lector { t, b: t.as_bytes(), l, i: 0, v: vec![], linea: 1, nueva: true, sangra: 0, hondo: 0, pre: vec![] };
        x.corre(false, 0);
        let (v, pre) = (x.v, x.pre);
        let _ = x.t;
        let n = v.len();
        let mut par = vec![NADA; n];
        let mut pila: Vec<usize> = vec![];
        for (k, z) in v.iter().enumerate().filter(|z| z.1.q == Q::P) {
            match &t[z.a..z.b] {
                "(" | "[" | "{" => pila.push(k),
                c @ (")" | "]" | "}") => {
                    let abre = match c { ")" => "(", "]" => "[", _ => "{" };
                    if let Some(p) = pila.last() && t[v[*p].a..v[*p].b] == *abre { par[k] = *p as u32; par[*p] = k as u32; pila.pop(); }
                }
                _ => {}
            }
        }
        let raiz = Ambito { que: A::Modulo, padre: NADA, linea: 0, nombre: NADA, opaco: false };
        let mut h = Hoja { l, papel: vec![Papel::No; n], de: vec![0; n], tz: v, ambitos: vec![raiz], simbolos: vec![], por: FxHashMap::default(), par, pide: vec![], modulos: vec![], estrella: vec![], anotados: vec![], pre, globales: FxHashMap::default() };
        match l { L::Python => h.python(t), L::Lua => h.lua(t), _ => h.llaves(t) }
        h
    }
    pub fn txt<'a>(&self, t: &'a str, k: usize) -> &'a str {
        self.tz.get(k).map_or("", |z| &t[z.a..z.b])
    }
    fn es_id(&self, t: &str, k: usize) -> bool {
        self.tz.get(k).is_some_and(|z| z.q == Q::Id) && !reservada(self.l, self.txt(t, k))
    }
    fn ambito(&mut self, que: A, padre: u32, linea: u32, nombre: u32) -> u32 {
        self.ambitos.push(Ambito { que, padre, linea, nombre, opaco: false });
        self.ambitos.len() as u32 - 1
    }
    fn declara(&mut self, a: u32, n: &str, param: bool) -> u32 {
        if let Some(s) = self.por.get(&(a, n.to_string())) && *s != NADA { return *s }
        self.simbolos.push(Simbolo { nombre: n.into(), ambito: a, param, implicito: false });
        let s = self.simbolos.len() as u32 - 1;
        self.por.insert((a, n.into()), s);
        s
    }
    pub fn dentro(&self, mut k: u32, a: u32) -> bool {
        while k != NADA { if k == a { return true } k = self.ambitos.get(k as usize).map_or(NADA, |x| x.padre) }
        false
    }
    /// ¿Es una variable corriente, y no el nombre de una función, una clase o algo que se pide a otro módulo?
    pub fn es_variable(&self, k: u32) -> bool {
        let Some(Papel::Nombre(Some(s))) = self.papel.get(k as usize) else { return false };
        !self.papel.iter().any(|p| matches!(p, Papel::Trae(_, Some(x)) | Papel::Modulo(Some(x)) if x == s)) && !self.ambitos.iter().any(|a| self.papel.get(a.nombre as usize) == Some(&Papel::Nombre(Some(*s))))
    }
    pub fn simbolo(&self, a: u32, n: &str) -> Option<u32> {
        self.por.get(&(a, n.to_string())).copied().filter(|s| *s != NADA)
    }
    fn busca(&self, mut a: u32, n: &str) -> Option<u32> {
        while a != NADA {
            if let Some(s) = self.por.get(&(a, n.to_string())) { return (*s != NADA).then_some(*s) }
            a = self.ambitos[a as usize].padre;
        }
        None
    }

    // ---------------------------------------------------------------- Lua

    fn lua(&mut self, t: &str) {
        #[derive(PartialEq)]
        enum Fin { Fin, Hasta, Tras }
        // Bloques abiertos: ámbito y cómo acaban.
        let mut pila: Vec<(u32, Fin, usize)> = vec![(0, Fin::Tras, 0)];
        // Lo que se declara al acabar la sentencia o al llegar a `do`: (nombres, en qué bloque, paréntesis abiertos).
        let mut pendientes: Vec<(Vec<u32>, bool, usize, usize)> = vec![];
        let mut corch: Vec<usize> = vec![];
        let n = self.tz.len();
        let mut k = 0;
        while k <= n {
            let s = self.txt(t, k);
            let id = k < n && self.tz[k].q == Q::Id;
            let clave = id && reservada(L::Lua, s);
            // ¿Acaba aquí la sentencia anterior?
            let antes = k > 0 && { let p = self.txt(t, k - 1); match self.tz[k - 1].q { Q::Num | Q::Txt => true, Q::Id => !reservada(L::Lua, p) || matches!(p, "end" | "nil" | "true" | "false"), Q::P => matches!(p, ")" | "]" | "}" | "..." | ">") } };
            let corta = k == n || s == ";" || s == "::" || id && antes && (!clave || !matches!(s, "and" | "or" | "do" | "then" | "in"))
                // `local a = b do … end`: este `do` abre un bloque.
                || s == "do" && antes && (pendientes.last().is_some_and(|x| !x.1 && x.2 == pila.len() && x.3 == corch.len()) || pila.last().is_some_and(|x| x.1 == Fin::Hasta));
            if corta {
                while let Some((v, hasta_do, b, c)) = pendientes.pop() {
                    if hasta_do || b != pila.len() || c != corch.len() { pendientes.push((v, hasta_do, b, c)); break }
                    let a = pila.last().map_or(0, |x| x.0);
                    self.activa(t, &v, a);
                }
                while pila.last().is_some_and(|x| x.1 == Fin::Hasta && x.2 == corch.len()) { pila.pop(); }
            }
            if k == n { break }
            let a = pila.last().map_or(0, |x| x.0);
            self.de[k] = a;
            match s {
                "(" | "[" | "{" => corch.push(k),
                ")" | "]" | "}" => { corch.pop(); }
                "do" => {
                    let b = self.ambito(A::Bloque, a, self.tz[k].linea, NADA);
                    if pendientes.last().is_some_and(|x| x.1 && x.2 == pila.len()) && let Some((v, ..)) = pendientes.pop() { self.activa(t, &v, b) }
                    pila.push((b, Fin::Fin, corch.len()));
                }
                "then" | "repeat" => { let b = self.ambito(A::Bloque, a, self.tz[k].linea, NADA); pila.push((b, if s == "then" { Fin::Fin } else { Fin::Tras }, corch.len())) }
                "elseif" => { if pila.len() > 1 { pila.pop(); } }
                "else" => { if pila.len() > 1 { pila.pop(); } let p = pila.last().map_or(0, |x| x.0); let b = self.ambito(A::Bloque, p, self.tz[k].linea, NADA); pila.push((b, Fin::Fin, corch.len())) }
                "end" => { if pila.len() > 1 && let Some(x) = pila.pop() { corch.truncate(x.2) } }
                "until" => if let Some(x) = pila.last_mut() && pila_no_raiz(x.0) { x.1 = Fin::Hasta },
                "function" => {
                    let local = k > 0 && self.txt(t, k - 1) == "local";
                    let mut q = k + 1;
                    let (mut nombre, mut yo) = (NADA, false);
                    if self.es_id(t, q) {
                        nombre = q as u32;
                        self.de[q] = a;
                        let x = self.txt(t, q);
                        let s = if local { Some(self.nueva(a, x)) } else { self.busca(a, x) };
                        self.papel[q] = Papel::Nombre(s);
                        while matches!(self.txt(t, q + 1), "." | ":") && self.es_id(t, q + 2) { yo = self.txt(t, q + 1) == ":"; q += 2; nombre = q as u32; self.papel[q] = Papel::Miembro; self.de[q] = a }
                        q += 1;
                    } else if k >= 2 && self.txt(t, k - 1) == "=" && self.tz[k - 2].q == Q::Id { nombre = k as u32 - 2 }
                    let f = self.ambito(A::Funcion, a, self.tz[k].linea, nombre);
                    if yo { let s = self.declara(f, "self", true); self.simbolos[s as usize].implicito = true }
                    let z = self.par.get(q).copied().filter(|z| *z != NADA).map_or(q, |z| z as usize);
                    for j in q..=z.min(n - 1) { self.de[j] = f; if self.es_id(t, j) { let s = self.declara(f, self.txt(t, j), true); self.papel[j] = Papel::Nombre(Some(s)) } }
                    pila.push((f, Fin::Fin, corch.len()));
                    k = z;
                }
                "local" if self.txt(t, k + 1) != "function" => {
                    let (mut v, mut q) = (vec![], k + 1);
                    while self.es_id(t, q) {
                        v.push(q as u32);
                        self.de[q] = a;
                        q += 1;
                        if self.txt(t, q) == "<" { q += 3 }
                        if self.txt(t, q) != "," { break }
                        q += 1;
                    }
                    if self.txt(t, q) == "=" { pendientes.push((v, false, pila.len(), corch.len())) } else { self.activa(t, &v, a); q -= 1 }
                    k = q;
                }
                "for" => {
                    let (mut v, mut q) = (vec![], k + 1);
                    while self.es_id(t, q) { v.push(q as u32); q += 1; if self.txt(t, q) != "," { break } q += 1 }
                    pendientes.push((v, true, pila.len(), corch.len()));
                    k = q;
                }
                "goto" => k += 1,
                "::" => k += 2,
                _ if id && !clave => {
                    let p = if k > 0 { self.txt(t, k - 1) } else { "" };
                    let en_tabla = corch.last().is_some_and(|c| self.txt(t, *c) == "{") && matches!(p, "{" | "," | ";") && self.txt(t, k + 1) == "=";
                    self.papel[k] = if en_tabla || p == "." || p == ":" { Papel::Miembro } else { Papel::Nombre(self.busca(a, s)) };
                }
                _ => {}
            }
            k += 1;
        }
        fn pila_no_raiz(a: u32) -> bool { a != 0 }
    }
    /// Otra variable con el mismo nombre en el mismo bloque: tapa a la anterior.
    fn nueva(&mut self, a: u32, n: &str) -> u32 {
        self.por.remove(&(a, n.to_string()));
        self.declara(a, n, false)
    }
    fn activa(&mut self, t: &str, v: &[u32], a: u32) {
        for k in v { let s = self.nueva(a, self.txt(t, *k as usize)); self.papel[*k as usize] = Papel::Nombre(Some(s)); self.de[*k as usize] = a }
    }

    // ---------------------------------------------------------------- Python

    fn python(&mut self, t: &str) {
        let n = self.tz.len();
        let mut pila: Vec<(u32, u32)> = vec![];
        let mut k = 0;
        while k < n {
            let fin = (k + 1..n).find(|j| self.tz[*j].abre.is_some()).unwrap_or(n);
            let s = self.tz[k].abre.unwrap_or(0);
            while pila.last().is_some_and(|x| x.0 >= s) { pila.pop(); }
            let a = pila.last().map_or(0, |x| x.1);
            if let Some(b) = self.sentencia(t, k, fin, a, 0) { pila.push((s, b)) }
            k = fin;
        }
        // Qué es cada nombre, cuando ya se sabe todo lo que declara cada función.
        for k in 0..n {
            let (Papel::Nombre(None) | Papel::Trae(_, None) | Papel::Modulo(None)) = self.papel[k] else { continue };
            let x = self.txt(t, k).to_string();
            let mio = self.de[k];
            let r = self.resuelve_py(mio, &x);
            let en_clase = r.is_some_and(|s| self.ambitos[self.simbolos[s as usize].ambito as usize].que == A::Clase);
            self.papel[k] = match self.papel[k] { Papel::Nombre(_) if en_clase => Papel::Miembro, Papel::Nombre(_) => Papel::Nombre(r), Papel::Trae(m, _) => Papel::Trae(m, r), _ => Papel::Modulo(r) };
        }
    }
    fn resuelve_py(&self, mio: u32, x: &str) -> Option<u32> {
        let mut s = mio;
        let mut fuera = false;
        while s != NADA {
            match self.globales.get(&(s, x.to_string())) { Some(true) => return self.simbolo(0, x), Some(false) => { fuera = true; s = self.ambitos[s as usize].padre; continue } None => {} }
            if (s == mio || self.ambitos[s as usize].que != A::Clase) && !(fuera && s == 0) && let Some(r) = self.simbolo(s, x) { return Some(r) }
            s = self.ambitos[s as usize].padre;
        }
        None
    }
    /// Los dos puntos que acaban la cabecera, saltando corchetes y `lambda`.
    fn dos_puntos(&self, t: &str, mut k: usize, z: usize) -> Option<usize> {
        let mut l = 0;
        while k < z {
            match self.txt(t, k) { "(" | "[" | "{" if self.par[k] != NADA => k = self.par[k] as usize, "lambda" => l += 1, ":" if l > 0 => l -= 1, ":" => return Some(k), _ => {} }
            k += 1;
        }
        None
    }
    /// Una sentencia de `k` a `z`. Si abre una función o una clase, su ámbito.
    fn sentencia(&mut self, t: &str, mut k: usize, z: usize, a: u32, hondo: u32) -> Option<u32> {
        if k >= z || hondo > MAX_HONDO { return None }
        if self.txt(t, k) == "async" { k += 1 }
        let s = self.txt(t, k);
        match s {
            "@" => self.expr(t, k + 1, z, a, hondo),
            "def" | "class" if self.es_id(t, k + 1) => {
                let c = k + 1;
                self.pon_nombre(t, c, a);
                let (a, mut q) = self.de_tipo(t, c + 1, a, hondo);
                let b = self.ambito(if s == "def" { A::Funcion } else { A::Clase }, a, self.tz[k].linea, c as u32);
                if self.txt(t, q) == "(" && self.par[q] != NADA {
                    let f = self.par[q] as usize;
                    if s == "def" { self.params(t, q + 1, f, a, b, hondo) } else { self.papel_llamada(t, q, f, a, hondo) }
                    q = f + 1;
                }
                let p = self.dos_puntos(t, q, z).unwrap_or(z);
                self.expr(t, q, p, a, hondo);
                self.varias(t, p + 1, z, b, hondo);
                return Some(b);
            }
            "type" if self.es_id(t, k + 1) && matches!(self.txt(t, k + 2), "=" | "[") => {
                self.pon_nombre(t, k + 1, a);
                let (b, q) = self.de_tipo(t, k + 2, a, hondo);
                self.expr(t, q + 1, z, b, hondo);
            }
            "import" => {
                let mut q = k + 1;
                while q < z {
                    let i = q;
                    while self.txt(t, q + 1) == "." && q + 2 < z { q += 2 }
                    let camino: String = (i..=q.min(z - 1)).map(|j| self.txt(t, j)).collect();
                    if self.txt(t, q + 1) == "as" && q + 2 < z { q += 2; self.pon_nombre(t, q, a); self.modulos.push((self.txt(t, q).into(), camino)) }
                    else { let x = self.txt(t, i); self.declara(a, x, false); self.de[i] = a; self.papel[i] = if q == i { Papel::Modulo(None) } else { Papel::No }; self.modulos.push((x.into(), x.into())); if q > i && let Some(s) = self.simbolo(a, x) { self.simbolos[s as usize].implicito = true } }
                    q += 2;
                }
            }
            "from" => {
                let mut q = k + 1;
                let mut m = String::new();
                while q < z && self.txt(t, q) != "import" { m.push_str(self.txt(t, q)); q += 1 }
                let i = self.pide.len() as u32;
                self.pide.push(m);
                q += 1;
                while q < z {
                    if self.txt(t, q) == "*" { self.estrella.push(i) }
                    if self.es_id(t, q) {
                        if self.txt(t, q + 1) == "as" && q + 2 < z { self.papel[q] = Papel::Pide(i); self.de[q] = a; let x = self.txt(t, q); q += 2; self.pon_nombre(t, q, a); self.modulos.push((self.txt(t, q).into(), format!("{}\u{0}{x}", self.pide[i as usize]))) }
                        else { let x = self.txt(t, q); self.declara(a, x, false); self.de[q] = a; self.papel[q] = Papel::Trae(i, None); self.modulos.push((x.into(), format!("{}\u{0}{x}", self.pide[i as usize]))) }
                    }
                    q += 1;
                }
            }
            "global" | "nonlocal" => for j in k + 1..z { if self.es_id(t, j) {
                let x = self.txt(t, j).to_string();
                if s == "global" { self.declara(0, &x, false); }
                self.globales.insert((a, x), s == "global");
                self.papel[j] = Papel::Nombre(None);
                self.de[j] = a;
            } },
            "for" => {
                let p = self.dos_puntos(t, k, z).unwrap_or(z);
                let en = self.palabra(t, k + 1, p, "in").unwrap_or(p);
                self.destino(t, k + 1, en, a, hondo);
                self.expr(t, en + 1, p, a, hondo);
                self.varias(t, p + 1, z, a, hondo);
            }
            "with" | "except" | "if" | "elif" | "while" | "else" | "try" | "finally" => {
                let p = self.dos_puntos(t, k, z).unwrap_or(z);
                self.expr(t, k + 1, p, a, hondo);
                for j in k + 1..p {
                    if self.txt(t, j) != "as" { continue }
                    let mut f = j + 1;
                    while f < p && self.txt(t, f) != "," && self.txt(t, f) != ")" { if self.par[f] != NADA && self.par[f] as usize > f { f = self.par[f] as usize } f += 1 }
                    self.destino(t, j + 1, f, a, hondo);
                }
                self.varias(t, p + 1, z, a, hondo);
            }
            "match" | "case" if k + 1 < z && !matches!(self.txt(t, k + 1), "=" | "." | ":" | "," | ")") && let Some(p) = self.dos_puntos(t, k + 1, z).filter(|p| *p + 1 == z || s == "case") => {
                let si = if s == "case" { self.palabra(t, k + 1, p, "if").unwrap_or(p) } else { k + 1 };
                self.expr(t, k + 1, p, a, hondo);
                for j in k + 1..si {
                    if self.es_id(t, j) && matches!(self.papel[j], Papel::Nombre(_)) && self.txt(t, j - 1) != "." && !matches!(self.txt(t, j + 1), "." | "(") && self.txt(t, j) != "_" { self.pon_nombre(t, j, a) }
                }
                self.varias(t, p + 1, z, a, hondo);
            }
            _ if self.partes(t, k, z, ";").len() > 1 => return self.varias(t, k, z, a, hondo),
            _ => {
                // `x: T`, `x: T = 1`.
                if self.es_id(t, k) && self.txt(t, k + 1) == ":" {
                    self.pon_nombre(t, k, a);
                    if self.ambitos[a as usize].que == A::Clase { self.anotados.push((a, self.txt(t, k).into())) }
                    self.expr(t, k + 2, z, a, hondo);
                    return None;
                }
                let mut i = k;
                for (x, y) in self.partes(t, k, z, "=") { if y < z { self.destino(t, x, y, a, hondo) } i = x }
                self.expr(t, i, z, a, hondo);
                if self.es_id(t, k) && matches!(self.txt(t, k + 1), "+=" | "-=" | "*=" | "/=" | "//=" | "%=" | "**=" | "|=" | "&=" | "^=" | ">>=" | "<<=" | "@=") { self.pon_nombre(t, k, a) }
                if s == "del" { for j in k + 1..z { if self.es_id(t, j) && matches!(self.papel[j], Papel::Nombre(_)) && !matches!(self.txt(t, j + 1), "." | "[" | "(") && !matches!(self.txt(t, j - 1), "[") { self.pon_nombre(t, j, a) } } }
            }
        }
        None
    }
    /// `[T, *U: (int, str)]`: un ámbito para ellos y lo que sigue.
    fn de_tipo(&mut self, t: &str, q: usize, a: u32, hondo: u32) -> (u32, usize) {
        if self.txt(t, q) != "[" || self.par[q] == NADA { return (a, q) }
        let (f, b) = (self.par[q] as usize, self.ambito(A::Bloque, a, self.tz[q].linea, NADA));
        self.expr(t, q + 1, f, b, hondo);
        for (x, y) in self.partes(t, q + 1, f, ",") { let x = x + matches!(self.txt(t, x), "*" | "**") as usize; if x < y && self.es_id(t, x) { self.pon_nombre(t, x, b) } }
        (b, f + 1)
    }
    fn varias(&mut self, t: &str, k: usize, z: usize, a: u32, hondo: u32) -> Option<u32> {
        if k < z { for (x, y) in self.partes(t, k, z, ";") { self.sentencia(t, x, y, a, hondo + 1); } }
        None
    }
    /// Parte por un signo que no esté entre corchetes.
    fn partes(&self, t: &str, k: usize, z: usize, s: &str) -> Vec<(usize, usize)> {
        let (mut v, mut i, mut j) = (vec![], k, k);
        while j < z {
            if self.par[j] != NADA && self.par[j] as usize > j { j = self.par[j] as usize }
            else if self.txt(t, j) == s && self.tz[j].q == Q::P { v.push((i, j)); i = j + 1 }
            // Los valores por omisión de `lambda` no se asignan a nada.
            else if self.txt(t, j) == "lambda" && s == "=" { break }
            j += 1;
        }
        v.push((i, z));
        v
    }
    fn palabra(&self, t: &str, mut k: usize, z: usize, s: &str) -> Option<usize> {
        while k < z { if self.par[k] != NADA && self.par[k] as usize > k { k = self.par[k] as usize } else if self.txt(t, k) == s { return Some(k) } k += 1 }
        None
    }
    fn pon_nombre(&mut self, t: &str, k: usize, a: u32) {
        let x = self.txt(t, k).to_string();
        // El valor de una lista por comprensión se queda en ella, pero `:=` lo da a la función.
        if !self.globales.contains_key(&(a, x.clone())) { self.declara(a, &x, false); }
        self.de[k] = a;
        self.papel[k] = Papel::Nombre(None);
    }
    /// Lo que recibe un valor: `a, (b, c.d), e[0]`.
    fn destino(&mut self, t: &str, k: usize, z: usize, a: u32, hondo: u32) {
        self.expr(t, k, z, a, hondo);
        let mut j = k;
        while j < z {
            let abre = matches!(self.txt(t, j), "(" | "[") && self.par[j] != NADA;
            if abre && j > k && !matches!(self.txt(t, j - 1), "," | "(" | "[" | "*") { j = self.par[j] as usize + 1; continue }
            if self.es_id(t, j) && matches!(self.papel[j], Papel::Nombre(_)) && !matches!(self.txt(t, j + 1), "." | "[" | "(") || self.es_id(t, j) && j + 1 == z && matches!(self.papel[j], Papel::Nombre(_)) { self.pon_nombre(t, j, a) }
            j += 1;
        }
    }
    fn params(&mut self, t: &str, k: usize, z: usize, a: u32, b: u32, hondo: u32) {
        for (x, y) in self.partes(t, k, z, ",") {
            let mut x = x;
            while x < y && matches!(self.txt(t, x), "*" | "**" | "/") { x += 1 }
            if x < y && self.es_id(t, x) {
                self.declara(b, self.txt(t, x), true);
                self.de[x] = b;
                self.papel[x] = Papel::Nombre(None);
                self.expr(t, x + 1, y, a, hondo);
            }
        }
    }
    fn papel_llamada(&mut self, t: &str, k: usize, z: usize, a: u32, hondo: u32) {
        self.expr(t, k, z + 1, a, hondo)
    }
    fn expr(&mut self, t: &str, k: usize, z: usize, a: u32, hondo: u32) {
        let mut j = k;
        while j < z {
            let s = self.txt(t, j);
            let q = self.tz[j].q;
            self.de[j] = a;
            if q == Q::P && matches!(s, "(" | "[" | "{") && self.par[j] != NADA && (self.par[j] as usize) < z && hondo < MAX_HONDO {
                let f = self.par[j] as usize;
                let mut a2 = a;
                if let Some(para) = self.palabra(t, j + 1, f, "for") {
                    // Lista por comprensión: sus variables son suyas, pero lo primero que recorre se calcula fuera.
                    a2 = self.ambito(A::Bloque, a, self.tz[j].linea, NADA);
                    let en = self.palabra(t, para, f, "in").unwrap_or(f);
                    let mut sig = en + 1;
                    while sig < f && !matches!(self.txt(t, sig), "for" | "if" | "async") { if self.par[sig] != NADA && self.par[sig] as usize > sig { sig = self.par[sig] as usize } sig += 1 }
                    let mut p = para;
                    loop {
                        let e = self.palabra(t, p, f, "in").unwrap_or(f);
                        self.destino(t, p + 1, e, a2, hondo + 1);
                        match self.palabra(t, e.min(f), f, "for") { Some(x) => p = x, None => break }
                    }
                    self.expr(t, j + 1, para, a2, hondo + 1);
                    self.expr(t, en + 1, sig.min(f), a, hondo + 1);
                    self.expr(t, sig, f, a2, hondo + 1);
                    self.renueva(t, j + 1, f);
                } else {
                    self.expr(t, j + 1, f, a2, hondo + 1);
                    if s == "(" && j > 0 && (self.es_id(t, j - 1) || matches!(self.txt(t, j - 1), ")" | "]")) {
                        for (x, y) in self.partes(t, j + 1, f, ",") { if y > x + 1 && self.es_id(t, x) && self.txt(t, x + 1) == "=" { self.papel[x] = Papel::Clave(j as u32 - 1) } }
                    }
                }
                self.de[f] = a;
                j = f + 1;
                continue;
            }
            if s == "lambda" && q == Q::Id && let Some(p) = self.dos_puntos_lambda(t, j + 1, z) {
                let b = self.ambito(A::Bloque, a, self.tz[j].linea, NADA);
                self.params(t, j + 1, p, a, b, hondo + 1);
                let mut f = p + 1;
                while f < z && !matches!(self.txt(t, f), "," | "for" | ")" | "]" | "}" | ":" | "=") { if self.txt(t, f) == "lambda" && let Some(x) = self.dos_puntos_lambda(t, f + 1, z) { f = x } if self.par[f] != NADA && self.par[f] as usize > f { f = self.par[f] as usize } f += 1 }
                if hondo < MAX_HONDO { self.expr(t, p + 1, f.min(z), b, hondo + 1) }
                j = f;
                continue;
            }
            if self.es_id(t, j) {
                let antes = if j > 0 { self.txt(t, j - 1) } else { "" };
                self.papel[j] = if antes == "." && !(j > 1 && self.tz[j - 1].abre.is_some()) { Papel::Miembro } else { Papel::Nombre(None) };
                if self.txt(t, j + 1) == ":=" { let mut d = a; while self.ambitos[d as usize].que == A::Bloque && self.ambitos[d as usize].padre != NADA { d = self.ambitos[d as usize].padre } let x = self.txt(t, j); if !self.globales.contains_key(&(d, x.to_string())) { self.declara(d, x, false); } }
                if antes != "." && matches!(s, "eval" | "exec" | "locals" | "vars" | "globals") && self.txt(t, j + 1) == "(" { self.ambitos[a as usize].opaco = true }
            }
            j += 1;
        }
    }
    /// Los destinos se han marcado antes de recorrer lo demás; esto solo repone los que quedaron sin papel.
    fn renueva(&mut self, t: &str, k: usize, z: usize) {
        for j in k..z { if self.es_id(t, j) && self.papel[j] == Papel::No { self.papel[j] = Papel::Nombre(None) } }
    }
    fn dos_puntos_lambda(&self, t: &str, mut k: usize, z: usize) -> Option<usize> {
        let mut l = 0;
        while k < z { match self.txt(t, k) { "lambda" => l += 1, ":" if l > 0 => l -= 1, ":" => return Some(k), _ => {} } if self.par[k] != NADA && self.par[k] as usize > k { k = self.par[k] as usize } k += 1 }
        None
    }

    // ---------------------------------------------------------------- C, Java y C#

    /// ¿Puede ser el final de un tipo lo que hay antes de `k`?
    fn tras_tipo(&self, t: &str, k: usize) -> bool {
        if k == 0 { return false }
        let p = self.txt(t, k - 1);
        match self.tz[k - 1].q {
            Q::Id => !matches!(p, "return" | "else" | "new" | "throw" | "case" | "in" | "is" | "as" | "not" | "and" | "or" | "when" | "await" | "yield" | "instanceof" | "goto" | "do" | "out" | "ref" | "assert" | "default" | "typeof" | "break" | "continue" | "extends" | "implements" | "throws" | "super" | "this" | "base" | "null" | "true" | "false" | "import" | "package" | "using" | "namespace" | "class" | "interface" | "enum" | "struct" | "record" | "select" | "by" | "on" | "equals" | "where" | "ascending" | "descending" | "orderby" | "finally" | "try" | "if" | "while" | "switch" | "lock" | "with" | "operator" | "params" | "stackalloc" | "sizeof" | "nameof" | "delegate" | "unsafe" | "checked" | "unchecked" | "fixed" | "for" | "foreach")
                || self.l == L::C && p == "struct",
            Q::P => match p {
                ">" => {
                    // Los de un tipo genérico: `Lista<A, B[]> x`.
                    let (mut n, mut j) = (0i32, k - 1);
                    loop {
                        match self.txt(t, j) { ">" => n += 1, "<" => { n -= 1; if n == 0 { return j > 0 && self.es_id(t, j - 1) } } "," | "." | "?" | "[" | "]" | "&" | "extends" | "super" => {} _ if self.tz[j].q == Q::Id => {} _ => return false }
                        if j == 0 || k - j > 200 { return false }
                        j -= 1;
                    }
                }
                "]" => { let mut j = k - 1; while j > 0 && matches!(self.txt(t, j - 1), ",") { j -= 1 } j > 1 && self.txt(t, j - 1) == "[" && (self.tz[j - 2].q == Q::Id || matches!(self.txt(t, j - 2), ">" | "]" | "?")) }
                "?" => k > 1 && self.l == L::CSharp && matches!(self.txt(t, k), _) && (self.tz[k - 2].q == Q::Id || matches!(self.txt(t, k - 2), ">" | "]")) && matches!(self.txt(t, k + 1), "=" | ";" | "," | ")" | "in" | "{" | "=>"),
                "*" => { let mut j = k - 1; while j > 0 && self.txt(t, j - 1) == "*" { j -= 1 } j > 0 && { let x = self.txt(t, j - 1); x.ends_with("_t") || matches!(x, "void" | "char" | "int" | "byte" | "short" | "long" | "float" | "double" | "uint" | "ulong" | "ushort" | "sbyte" | "bool" | "const" | "ref") } }
                "..." => self.l == L::Java,
                _ => false,
            },
            _ => false,
        }
    }
    /// ¿Lo que se abre en `k` es lo que sigue a un `new`?
    fn tras_new(&self, t: &str, k: usize) -> bool {
        let mut j = k;
        while j > 0 && k - j < 200 {
            j -= 1;
            match self.txt(t, j) { "new" => return true, "." | "," | "?" | "<" | ">" | "extends" | "super" => {} "]" if self.par[j] != NADA => j = self.par[j] as usize, _ if self.tz[j].q == Q::Id => {} _ => return false }
        }
        false
    }
    fn llaves(&mut self, t: &str) {
        let n = self.tz.len();
        let l = self.l;
        let mut pila = vec![Abierto { que: B::Fuera, ambito: 0, en: 0, llave: true, valor: false }];
        let mut corch: Vec<usize> = vec![];
        // Lo que abrirá la próxima llave: con paréntesis de más o de menos no cuenta.
        let mut viene: Option<(B, u32)> = None;
        // Ámbitos de una función o de un bucle a la espera de su cuerpo: hasta dónde llega la cabecera.
        let mut cabecera: Vec<(usize, u32)> = vec![];
        let mut tarde: Vec<u32> = vec![];
        let flecha = if l == L::Java { "->" } else { "=>" };
        let mut k = 0;
        while k < n {
            let s = self.txt(t, k);
            let sig = self.txt(t, k + 1);
            let antes = if k > 0 { self.txt(t, k - 1) } else { "" };
            while cabecera.last().is_some_and(|c| k > c.0) { cabecera.pop(); }
            let abierto = pila.last().map_or((B::Fuera, 0, 0), |x| (x.que, x.ambito, x.en));
            let a = cabecera.last().map_or(abierto.1, |c| c.1);
            self.de[k] = a;
            if self.tz[k].q == Q::P {
                match s {
                    "{" => {
                        let (que, b) = match viene.take() {
                            Some(x) => x,
                            None if antes == "new" && l == L::CSharp => (B::Anonimo, a),
                            None if antes == "with" && l == L::CSharp => (B::Inicial, a),
                            None if (antes == ")" && self.par[k - 1] != NADA && self.tras_new(t, self.par[k - 1] as usize)) || antes != ")" && antes != "]" && self.tras_new(t, k) => if l == L::Java { let b = self.ambito(A::Clase, a, self.tz[k].linea, NADA); (B::Clase, b) } else { (B::Inicial, a) },
                            None if abierto.0 == B::Inicial && matches!(antes, "=" | "{" | ",") => (B::Inicial, a),
                            None if abierto.0 == B::Fuera && l != L::C => (B::Fuera, 0),
                            None => { let b = self.ambito(A::Bloque, a, self.tz[k].linea, NADA); (B::Codigo, b) }
                        };
                        corch.push(k);
                        pila.push(Abierto { que, ambito: b, en: corch.len(), llave: true, valor: false });
                    }
                    "(" | "[" => {
                        corch.push(k);
                        let f = self.par[k];
                        let brazo = l == L::CSharp && matches!(antes, "{" | ",") && corch.len() > 1 && self.txt(t, corch[corch.len() - 2]) == "{";
                        if s == "(" && f != NADA && l != L::C && (antes == "delegate" || self.txt(t, f as usize + 1) == flecha && !(k > 0 && self.es_id(t, k - 1) && antes != "async") && antes != ">" && !brazo) {
                            let f = f as usize;
                            let b = self.ambito(A::Bloque, a, self.tz[k].linea, NADA);
                            cabecera.push((f, b));
                            // El cuerpo empieza detrás del paréntesis, que aún está abierto.
                            if antes == "delegate" || self.txt(t, f + 2) == "{" { viene = Some((B::Codigo, b)) } else { pila.push(Abierto { que: B::Codigo, ambito: b, en: corch.len() - 1, llave: false, valor: true }) }
                            if (k + 1..f).all(|j| if (j - k) % 2 == 1 { self.es_id(t, j) } else { self.txt(t, j) == "," }) { for j in (k + 1..f).step_by(2) { self.declara(b, self.txt(t, j), true); } }
                        }
                    }
                    ")" | "]" | "}" => {
                        // Lo que acaba con el valor que lo contiene.
                        while pila.len() > 1 && pila.last().is_some_and(|x| !x.llave && x.en >= corch.len()) { pila.pop(); }
                        if s == "}" { while pila.len() > 1 && !pila.last().is_some_and(|x| x.llave) { pila.pop(); } if pila.len() > 1 { pila.pop(); } }
                        corch.pop();
                        if s == "}" && !matches!(sig, "else" | "catch" | "finally" | "while" | "." | ")" | "," | ";" | "?") { while pila.len() > 1 && pila.last().is_some_and(|x| !x.llave && !x.valor && x.en == corch.len()) { pila.pop(); } }
                    }
                    ";" => { viene = None; if sig != "else" { while pila.len() > 1 && pila.last().is_some_and(|x| !x.llave && x.en >= corch.len()) { pila.pop(); } } }
                    "," => while pila.len() > 1 && pila.last().is_some_and(|x| !x.llave && x.valor && x.en >= corch.len()) { pila.pop(); },
                    // Valor inicial de un campo.
                    "=" if matches!(abierto.0, B::Clase | B::Fuera) && corch.len() == abierto.2 && viene.is_none() => { let b = self.ambito(A::Bloque, a, self.tz[k].linea, NADA); pila.push(Abierto { que: B::Codigo, ambito: b, en: corch.len(), llave: false, valor: false }) }
                    _ => {}
                }
                k += 1;
                continue;
            }
            if self.tz[k].q != Q::Id { k += 1; continue }
            let fuera = matches!(abierto.0, B::Clase | B::Fuera) && cabecera.is_empty();
            if matches!(s, "class" | "interface" | "enum" | "struct" | "record" | "union") && antes != "." && self.es_id(t, k + 1) && !(s == "record" && !matches!(self.txt(t, k + 2), "(" | "{" | "<" | ":" | ";" | "implements" | "where")) && !(l == L::C && self.txt(t, k + 2) != "{") {
                let b = self.ambito(A::Clase, a, self.tz[k + 1].linea, k as u32 + 1);
                viene = Some((B::Clase, b));
                // Los componentes de un registro son miembros.
                let mut q = k + 2;
                while q < n && !matches!(self.txt(t, q), "{" | ";" | "(") { q += 1 }
                k = if self.txt(t, q) == "(" && self.par[q] != NADA { self.par[q] as usize + 1 } else { k + 2 };
                continue;
            }
            // Bucles y demás: lo que declaran entre paréntesis vale hasta el final de su sentencia.
            if matches!(s, "for" | "foreach" | "catch" | "using" | "try" | "fixed") && sig == "(" && self.par[k + 1] != NADA && !fuera {
                let f = self.par[k + 1] as usize;
                let b = self.ambito(A::Bloque, a, self.tz[k].linea, NADA);
                self.tras_cabecera(t, f, b, &mut cabecera, &mut pila, corch.len());
                k += 1;
                continue;
            }
            if s == "this" && sig == "[" && fuera && self.par[k + 1] != NADA {
                let b = self.ambito(A::Funcion, a, self.tz[k].linea, NADA);
                let f = self.par[k + 1] as usize;
                cabecera.push((f, b));
                viene = Some((B::Codigo, b));
                if self.txt(t, f + 1) == "=>" { viene = None; pila.push(Abierto { que: B::Codigo, ambito: b, en: corch.len(), llave: false, valor: false }) }
                k += 1;
                continue;
            }
            if fuera && s == "static" && sig == "{" { let b = self.ambito(A::Funcion, a, self.tz[k].linea, NADA); viene = Some((B::Codigo, b)); k += 1; continue }
            if reservada(l, s) { k += 1; continue }
            // Funciones: `T f(…) {`, `T f<X>(…) =>`, y en C# también las de dentro de otra.
            let mut q = k + 1;
            if l == L::CSharp && sig == "<" { let mut m = 0i32; while q < n && q - k < 200 { match self.txt(t, q) { "<" => m += 1, ">" => { m -= 1; if m == 0 { break } } "," | "." | "?" | "[" | "]" => {} _ if self.tz[q].q == Q::Id => {} _ => break } q += 1 } q += 1 }
            if self.txt(t, q) == "(" && self.par[q] != NADA && antes != "." && antes != "new" && antes != "@" && antes != "=" {
                let f = self.par[q] as usize;
                let tras = self.txt(t, f + 1);
                let abre = matches!(tras, "{" | "=>") || matches!(tras, "throws" | "where") || fuera && matches!(tras, ";" | ":" | "default");
                if abre && (fuera || corch.len() == abierto.2 && cabecera.is_empty() && self.tras_tipo(t, k)) && corch.len() == abierto.2 {
                    let propio = !fuera || l == L::C;
                    if propio { let x = self.declara(a, s, false); if !tarde.contains(&x) { tarde.push(x) } self.papel[k] = Papel::Nombre(Some(x)) }
                    let b = self.ambito(A::Funcion, a, self.tz[k].linea, k as u32);
                    // Hasta la llave: los tipos, las condiciones y la llamada a otro constructor.
                    let mut z = f;
                    while z + 1 < n && !matches!(self.txt(t, z + 1), "{" | ";" | "=>") { z += 1; if self.par[z] != NADA && self.par[z] as usize > z { z = self.par[z] as usize } }
                    cabecera.push((z, b));
                    match self.txt(t, z + 1) { "{" => viene = Some((B::Codigo, b)), "=>" => pila.push(Abierto { que: B::Codigo, ambito: b, en: corch.len(), llave: false, valor: false }), _ => {} }
                    k += 1;
                    continue;
                }
            }
            // Propiedades y eventos de C#.
            if fuera && l == L::CSharp && matches!(sig, "{" | "=>") && viene.is_none() && abierto.0 == B::Clase && self.tras_tipo(t, k) {
                let b = self.ambito(A::Funcion, a, self.tz[k].linea, k as u32);
                let v = self.declara(b, "value", true);
                self.simbolos[v as usize].implicito = true;
                if sig == "{" { viene = Some((B::Codigo, b)) } else { pila.push(Abierto { que: B::Codigo, ambito: b, en: corch.len(), llave: false, valor: false }) }
                k += 1;
                continue;
            }
            if fuera {
                // Campos: no son variables, pero en una clase de dentro de una función tapan a las suyas. En C, las globales.
                if matches!(sig, "=" | ";" | "," | "[") && self.tras_tipo(t, k) && corch.len() == abierto.2 {
                    if l == L::C && abierto.0 == B::Fuera { let x = self.declara(0, s, false); if !tarde.contains(&x) { tarde.push(x) } self.papel[k] = Papel::Nombre(Some(x)) } else { self.por.insert((a, s.into()), NADA); }
                } else { self.papel[k] = Papel::Nombre(None) }
                k += 1;
                continue;
            }
            // Funciones sin nombre: `x -> …`, `(a, b) => …`, `delegate (int a) {`.
            let en = corch.last().copied();
            if l != L::C && sig == flecha && !(matches!(antes, "{" | ",") && en.is_some_and(|c| self.txt(t, c) == "{")) && antes != "." && antes != "case" && antes != ")" {
                let b = self.ambito(A::Bloque, a, self.tz[k].linea, NADA);
                let x = self.declara(b, s, true);
                self.papel[k] = Papel::Nombre(Some(x));
                self.de[k] = b;
                self.cuerpo(t, k + 1, b, &mut viene, &mut pila, corch.len());
                k += 2;
                continue;
            }
            // `var (a, b) = …`.
            if s == "var" && sig == "(" && self.par[k + 1] != NADA { for j in k + 2..self.par[k + 1] as usize { if self.es_id(t, j) && self.txt(t, j) != "_" { let x = self.declara(a, self.txt(t, j), false); self.papel[j] = Papel::Nombre(Some(x)); self.de[j] = a } } k = self.par[k + 1] as usize; k += 1; continue }
            if antes == "." || antes == "->" && l == L::C || antes == "::" { self.papel[k] = Papel::Miembro; k += 1; continue }
            if sig == ":" && self.tz[k + 1].b - self.tz[k + 1].a == 1 {
                match (antes, en.map(|c| self.txt(t, c))) {
                    ("(" | ",", Some("(")) if l == L::CSharp => { let c = en.unwrap_or(1).saturating_sub(1); self.papel[k] = Papel::Clave(c as u32); k += 1; continue }
                    ("{" | ",", Some("{")) if l == L::CSharp && abierto.0 == B::Codigo && k > 1 && en.is_some_and(|c| c > 0 && (self.txt(t, c - 1) == "is" || self.txt(t, c - 1) == "case" || self.es_id(t, c - 1) || matches!(self.txt(t, c - 1), ":" | "not" | "," | "{"))) && !matches!(self.txt(t, k + 2), "for" | "while" | "do" | "if") => { self.papel[k] = Papel::Miembro; k += 1; continue }
                    (";" | "{" | "}", _) => { k += 1; continue }
                    _ => {}
                }
            }
            if matches!(antes, "goto" | "break" | "continue") { k += 1; continue }
            if matches!(antes, "{" | ",") && en == corch.last().copied() && en.is_some_and(|c| self.txt(t, c) == "{") {
                if matches!(abierto.0, B::Inicial | B::Anonimo) && sig == "=" { self.papel[k] = Papel::Miembro; k += 1; continue }
                if abierto.0 == B::Anonimo && matches!(sig, "," | "}") { self.papel[k] = Papel::Junto(self.busca(a, s)); k += 1; continue }
            }
            let consulta = l == L::CSharp && matches!(antes, "from" | "let" | "into" | "join") && matches!(sig, "in" | "=" | "where" | "select" | "orderby" | "group" | "join" | "from");
            if (consulta || self.tras_tipo(t, k) && (matches!(sig, "=" | ";" | "," | ")" | ":" | "in" | "[" | "&&" | "||" | "=>" | "?" | "->" | "when" | "}" | "and" | "or") || l == L::CSharp && sig == "is")) && s != "_" {
                let x = self.declara(a, s, !cabecera.is_empty() && self.ambitos[a as usize].que == A::Funcion);
                self.papel[k] = Papel::Nombre(Some(x));
                k += 1;
                continue;
            }
            self.papel[k] = if l == L::Java && sig == "(" { Papel::No } else { Papel::Nombre(self.busca(a, s)) };
            k += 1;
        }
        // Lo que se puede usar antes de declararlo.
        for x in tarde {
            let (n, a) = (self.simbolos[x as usize].nombre.clone(), self.simbolos[x as usize].ambito);
            for k in 0..self.tz.len() { if self.papel[k] == Papel::Nombre(None) && self.txt(t, k) == n && self.dentro(self.de[k], a) { self.papel[k] = Papel::Nombre(Some(x)) } }
        }
    }
    /// El cuerpo de una función sin nombre, detrás de su flecha.
    fn cuerpo(&self, t: &str, flecha: usize, b: u32, viene: &mut Option<(B, u32)>, pila: &mut Vec<Abierto>, en: usize) {
        if self.txt(t, flecha + 1) == "{" { *viene = Some((B::Codigo, b)) } else { pila.push(Abierto { que: B::Codigo, ambito: b, en, llave: false, valor: true }) }
    }
    fn tras_cabecera(&mut self, _t: &str, f: usize, b: u32, cabecera: &mut Vec<(usize, u32)>, pila: &mut Vec<Abierto>, en: usize) {
        cabecera.push((f, b));
        pila.push(Abierto { que: B::Codigo, ambito: b, en, llave: false, valor: false });
    }
}
