//! Nombres que contradicen lo que se ve en el código.
//!
//! No dice que un nombre sea bueno: solo encuentra los que no pueden serlo, por lo que hace la función, por lo que es la
//! variable o por cómo se enlaza la estructura. Cuando falta un dato (una llamada por puntero, un tipo sin aclarar) no
//! dice nada.
use crate::gui::datos::Vista;
use crate::modelo::Funcion;
use lev_proyecto::constantes::{self, Algoritmo};
use lev_proyecto::{Tipo, TipoCampo};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// Lo que hace una función por sí misma.
#[derive(Clone, Debug, Default)]
struct Hace {
    /// Escribe en memoria que no es suya.
    escribe: bool,
    /// Y no solo para devolver un valor por un parámetro.
    cambia: bool,
    /// Llama por un puntero: puede hacer cualquier cosa.
    a_ciegas: bool,
    externas: BTreeSet<String>,
    llama: Vec<u64>,
    /// Los parámetros, en orden, y cuáles se sabe que son punteros.
    params: Vec<String>,
    punteros: HashSet<String>,
    /// Variable que se da tal cual a otra función, y en qué puesto.
    da: Vec<(String, u64, usize)>,
}
/// Lo que se sabe de todo el programa.
#[derive(Debug, Default)]
pub struct Hechos {
    /// Los nombres que ya tienen dueño.
    nombres: HashSet<String>,
    hace: HashMap<u64, Hace>,
    /// Estructura -> campo -> veces que se recorre por él: `x = x->campo`.
    avances: HashMap<String, HashMap<String, u32>>,
    /// Tabla de datos -> los algoritmos que delata.
    tablas: HashMap<String, Vec<&'static Algoritmo>>,
    /// Los enteros de 32 bits no pueden ser punteros.
    largo: bool,
}
/// Lo que se sabe de una función y de lo que aparece en ella, para comprobar sus nombres sin el programa delante.
#[derive(Clone, Debug, Default)]
pub struct Propio {
    hechos: Arc<Hechos>,
    dir: u64,
    sin_valor: bool,
    /// Parámetro o variable -> su tipo.
    tipos: HashMap<String, String>,
    escritas: HashSet<String>,
    /// Salen de la función: quien las recibe puede escribir en ellas.
    pasadas: HashSet<String>,
    /// Identidad del campo -> lo que se sabe de él.
    campos: BTreeMap<String, Miembro>,
    /// Los que delatan sus constantes y las tablas que usa.
    algoritmos: Vec<&'static Algoritmo>,
    /// La suma de TEA y los suyos: si sube, cifra; si baja, descifra.
    cifra: Option<bool>,
    /// El parámetro que, si es nulo, hace que devuelva algo distinto de cero.
    nulo_si: Option<String>,
}
#[derive(Clone, Debug, Default)]
struct Miembro {
    ancho: u8,
    puntero: bool,
    flotante: bool,
    /// Veces que se recorre por él, y por el que más de los otros campos de su estructura.
    avanza: u32,
    avanza_otro: u32,
    /// Los demás nombres de su estructura.
    vecinos: HashSet<String>,
}

fn es(c: char) -> bool { c.is_ascii_alphanumeric() || c == '_' }
fn palabras(t: &str) -> impl Iterator<Item = &str> { t.split(|c| !es(c)).filter(|w| !w.is_empty()) }
/// Cada declaración: nombre y tipo.
fn declara(t: &str) -> Option<(String, String)> {
    let t = t.trim().trim_end_matches(';').split('[').next()?.trim();
    let n = palabras(t).last()?;
    let tipo = t.strip_suffix(n)?.trim();
    (!tipo.is_empty()).then(|| (n.to_string(), tipo.to_string()))
}
fn declaraciones(c: &str) -> HashMap<String, String> {
    let Some(k) = c.find('{') else { return HashMap::new() };
    let params = c[..k].split_once('(').map_or("", |x| x.1).trim().trim_end_matches(')').split(',').filter_map(declara);
    params.chain(c[k..].lines().skip(1).take_while(|l| !l.trim().is_empty()).filter_map(declara)).collect()
}
/// Los números que hay escritos, con lo que tienen delante. Lo que va entre comillas no cuenta.
fn numeros(c: &str) -> Vec<(u64, u8)> {
    let b = c.as_bytes();
    let (mut v, mut i, mut antes) = (vec![], 0, b' ');
    while i < b.len() {
        let ini = i;
        match b[i] {
            q @ (b'"' | b'\'') => { i += 1; while i < b.len() && b[i] != q { i += if b[i] == b'\\' { 2 } else { 1 } } i += 1 }
            x if x.is_ascii_alphanumeric() || x == b'_' => {
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') { i += 1 }
                if x.is_ascii_digit() {
                    let t = c[ini..i].trim_end_matches(['u', 'U', 'l', 'L']);
                    let n = match t.strip_prefix("0x").or(t.strip_prefix("0X")) { Some(h) => u64::from_str_radix(h, 16), None => t.parse() };
                    if let Ok(n) = n { v.push((n, antes)) }
                }
            }
            _ => i += 1,
        }
        if !b[ini].is_ascii_whitespace() { antes = b[ini] }
    }
    v
}
/// Las tablas de los datos: `.m_dato_2020 = {1, 2, 3},`.
fn tablas(datos: &str) -> HashMap<String, Vec<&'static Algoritmo>> {
    let mut r = HashMap::new();
    for (k, _) in datos.match_indices(" = {") {
        let n = palabras(datos[..k].rsplit('\n').next().unwrap_or_default().split('[').next().unwrap_or_default()).last().unwrap_or_default();
        let resto = &datos[k + 4..];
        // El conjunto que las contiene no es una tabla.
        if resto.trim_start().starts_with(['.', '{']) { continue }
        // Con lo del principio basta, y algunas ocupan megas.
        let mut fin = resto.find('}').unwrap_or(resto.len()).min(20_000);
        while !resto.is_char_boundary(fin) { fin -= 1 }
        let v = constantes::en_tabla(&numeros(&resto[..fin]).into_iter().map(|x| x.0).collect::<Vec<_>>());
        if !v.is_empty() { r.insert(n.strip_prefix("m_").unwrap_or(n).to_string(), v); }
    }
    r
}
/// `if (param_1 == 0 || …) return 1;`: con un puntero nulo dice que sí.
fn nulo_si(c: &str, punteros: &HashSet<String>) -> Option<String> {
    let nulo = |t: &str| t.split(" || ").next().map(llano).and_then(|t| t.strip_suffix(" == 0")).map(llano).filter(|n| n.starts_with("param_") && punteros.contains(*n)).map(String::from);
    let ls: Vec<&str> = c.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    let k = ls.iter().position(|l| l.starts_with("if ") || l.starts_with("return "))?;
    if ls[k].contains("&&") { return None }
    if let Some(t) = ls[k].strip_prefix("return ") { return nulo(t.trim_end_matches(';')) }
    let n = ls[k].strip_prefix("if (")?.trim_end_matches(['{', ' ']).strip_suffix(')').and_then(nulo)?;
    let r = ls.get(k + 1)?.strip_prefix("return ")?.trim_end_matches(';');
    r.parse::<i64>().is_ok_and(|x| x > 0).then_some(n)
}
/// Los dos lados de una asignación. Con una operación, también lo es.
fn asigna(l: &str) -> Option<(&str, &str)> {
    let b = l.as_bytes();
    let mut hondo = 0i32;
    for (i, x) in b.iter().enumerate() {
        match x {
            b'(' | b'[' => hondo += 1,
            b')' | b']' => hondo -= 1,
            b'"' | b'\'' => return None,
            b'=' if hondo == 0 && b.get(i + 1) != Some(&b'=') && !matches!(i.checked_sub(1).and_then(|k| b.get(k)), Some(b'=' | b'!' | b'<' | b'>')) => return Some((l[..i].trim_end_matches(['+', '-', '*', '/', '%', '&', '|', '^', ' ']), &l[i + 1..])),
            _ => {}
        }
    }
    None
}
/// `(T *)x` y `(x)` son `x`.
fn llano(mut t: &str) -> &str {
    loop {
        t = t.trim().trim_end_matches(';');
        let Some(r) = t.strip_prefix('(') else { return t };
        let mut hondo = 1;
        let Some(k) = r.char_indices().find_map(|(i, c)| { hondo += match c { '(' => 1, ')' => -1, _ => 0 }; (hondo == 0).then_some(i) }) else { return t };
        if k + 1 == r.len() { t = &r[..k]; continue }
        let molde = !r[..k].is_empty() && r[..k].chars().all(|c| es(c) || c == ' ' || c == '*') && r[k + 1..].starts_with(|c: char| es(c) || c == '(');
        if !molde { return t }
        t = &r[k + 1..];
    }
}
/// Las llamadas de una línea: a quién y con qué.
fn llamadas(l: &str) -> Vec<(&str, Vec<&str>)> {
    let mut v = vec![];
    for (i, _) in l.match_indices('(') {
        let n = l[..i].rsplit(|c| !es(c)).next().unwrap_or_default();
        if n.is_empty() || matches!(n, "if" | "while" | "for" | "switch" | "return" | "sizeof") { continue }
        let (mut hondo, mut ini, mut args) = (0, i + 1, vec![]);
        for (k, c) in l[i..].char_indices().map(|(k, c)| (i + k, c)) {
            match c {
                // Una cadena puede llevar cualquier cosa.
                '"' => { args.clear(); break }
                '(' | '[' => hondo += 1,
                ')' | ']' => { hondo -= 1; if hondo == 0 { args.push(&l[ini..k]); break } }
                ',' if hondo == 1 => { args.push(&l[ini..k]); ini = k + 1 }
                _ => {}
            }
        }
        v.push((n, args));
    }
    v
}
/// Los argumentos de la biblioteca de C que son punteros.
fn puntero_en(f: &str, k: usize) -> bool {
    match f {
        "strlen" | "strdup" | "free" | "fclose" | "puts" | "atoi" | "strtol" | "strtoul" | "strtod" | "realloc" | "memset" | "strchr" | "strrchr" | "memchr" | "printf" | "getenv" | "perror" => k == 0,
        "strcmp" | "strncmp" | "strcasecmp" | "strcpy" | "strncpy" | "strcat" | "strncat" | "strstr" | "memcpy" | "memmove" | "memcmp" | "fopen" | "fputs" | "fprintf" => k < 2,
        _ => false,
    }
}
/// Variables por las que se lee o se escribe: `*(T *)(x + 8)`, `x->campo`.
fn seguidas<'a>(l: &'a str, r: &mut HashSet<&'a str>) {
    for (i, _) in l.match_indices("*)") {
        let Some(k) = l[..i].rfind('(').filter(|k| l[..*k].trim_end().ends_with('*')) else { continue };
        // `a * (T *)…` no se escribe: un puntero no se multiplica.
        if !l[k + 1..i].chars().all(|c| es(c) || c == ' ' || c == '*') { continue }
        let t = l[i + 2..].trim_start_matches('(');
        let n = t.split(|c| !es(c)).next().unwrap_or_default();
        let resto = &t[n.len()..];
        if resto.is_empty() || resto.starts_with([')', ';']) || resto.strip_prefix(" + ").is_some_and(|x| x.split(')').next().is_some_and(|x| x.bytes().all(|b| b.is_ascii_digit()))) { r.insert(n); }
    }
    for (i, _) in l.match_indices("->") { r.insert(l[..i].rsplit(|c| !es(c)).next().unwrap_or_default()); }
}
/// Por qué campos se recorre cada estructura, también en dos pasos: `b = a->campo; a = b;`.
fn avances(c: &str, tipos: &HashMap<String, String>, r: &mut HashMap<String, HashMap<String, u32>>) {
    let (mut de, mut copias) = (vec![], HashSet::new());
    for (a, b) in c.lines().filter(|l| l.contains(" = ")).filter_map(|l| asigna(l.trim())) {
        let b = llano(b);
        if !tipos.contains_key(a) { continue }
        match b.split_once("->") {
            Some((x, k)) if tipos.contains_key(x) && k.chars().all(es) => de.push((a, x, k)),
            None if tipos.contains_key(b) => { copias.insert((a, b)); }
            _ => {}
        }
    }
    for (a, x, k) in de {
        if a != x && !copias.contains(&(x, a)) { continue }
        if let Some(t) = tipos.get(x).and_then(|t| t.strip_prefix("struct ")).map(|t| t.trim_end_matches(['*', ' '])) { *r.entry(t.into()).or_default().entry(k.into()).or_default() += 1 }
    }
}
/// Lo que escribe una función en memoria, si no es solo devolver algo por un parámetro, y por qué variable llega a ella.
fn escritas<'a>(c: &'a str, tipos: &HashMap<String, String>) -> (bool, bool, HashSet<&'a str>) {
    let lineas: Vec<(&str, &str)> = c.lines().filter_map(|l| asigna(l.trim())).collect();
    // Lo que apunta al marco de la función es suyo.
    let mut suyas: HashSet<&str> = ["marco"].into();
    for _ in 0..3 {
        for (a, b) in &lineas {
            if tipos.contains_key(*a) && palabras(b).any(|w| suyas.contains(w)) && (b.contains('&') || !b.contains(['*', '[', '('])) { suyas.insert(a); }
        }
    }
    let (mut fuera, mut cambia, mut por) = (false, false, HashSet::new());
    for (a, _) in &lineas {
        if tipos.contains_key(*a) { continue }
        let raiz = palabras(a).find(|w| tipos.contains_key(*w) || w.starts_with("dato_") || suyas.contains(w));
        match raiz {
            Some(w) if suyas.contains(w) => {}
            Some(w) => {
                fuera = true;
                cambia |= !w.starts_with("param_") || a.contains("->") || tipos.get(w).is_some_and(|t| t.contains("struct "));
                por.insert(w);
            }
            None => (fuera, cambia) = (true, true),
        }
    }
    (fuera, cambia, por)
}
fn hace(v: &Vista, f: &Funcion) -> Hace {
    let mut h = Hace::default();
    let Some(c) = &f.c else { return Hace { a_ciegas: true, ..h } };
    let decl = declaraciones(c);
    (h.escribe, h.cambia, _) = escritas(c, &decl);
    let k = c.find('{').unwrap_or(c.len());
    h.params = c[..k].split_once('(').map_or("", |x| x.1).split(',').filter_map(|t| declara(t.trim().trim_end_matches(')')).map(|x| x.0)).collect();
    let dirs: HashMap<&str, u64> = f.refs.iter().filter(|r| r.clase == "funcion").map(|r| (&r.nombre[..], r.dir)).collect();
    let mut punteros = HashSet::new();
    for l in c[k..].lines() {
        seguidas(l, &mut punteros);
        for (g, args) in llamadas(l) {
            for (k, a) in args.iter().enumerate() {
                let a = llano(a);
                if !decl.contains_key(a) { continue }
                if puntero_en(g, k) { punteros.insert(a); } else if let Some(d) = dirs.get(g) { h.da.push((a.into(), *d, k)) }
            }
        }
    }
    h.punteros = punteros.into_iter().filter(|n| decl.contains_key(*n)).map(String::from).collect();
    h.punteros.extend(decl.iter().filter(|(_, t)| t.ends_with('*')).map(|x| x.0.clone()));
    h.a_ciegas = c.contains("(funcion *)") || c.contains("(*)");
    for r in f.refs.iter().filter(|r| r.clase == "funcion") {
        if !r.externa && v.por_dir.contains_key(&r.dir) { h.llama.push(r.dir) } else { h.externas.insert(r.nombre.clone()); }
    }
    h
}

impl Hechos {
    /// De las funciones que se piden y de todas a las que llegan.
    pub fn de(v: &Vista, cuales: &[usize]) -> Arc<Self> {
        let Some(p) = v.programa() else { return Default::default() };
        let mut r = Self { tablas: tablas(&p.datos), largo: p.largo == 64 || p.tipos.iter().flat_map(|t| &t.campos).any(|c| matches!(c.tipo, TipoCampo::Puntero(_)) && c.ancho == 8), ..Default::default() };
        for f in &p.funciones { r.nombres.extend([v.nombre(f), f.nombre.clone(), f.id.clone()]) }
        for f in &p.funciones { r.nombres.extend(f.refs.iter().filter(|r| r.externa).map(|r| r.nombre.clone())) }
        let mut faltan: Vec<usize> = cuales.to_vec();
        while let Some(i) = faltan.pop() {
            let Some(f) = p.funciones.get(i).filter(|f| !r.hace.contains_key(&f.dir)) else { continue };
            let h = hace(v, f);
            faltan.extend(h.llama.iter().filter_map(|d| v.por_dir.get(d)));
            r.hace.insert(f.dir, h);
        }
        // Lo que otra función usa como puntero lo es también en quien se lo da.
        for _ in 0..8 {
            let nuevos: Vec<(u64, String)> = r.hace.iter().flat_map(|(d, h)| h.da.iter().map(move |x| (d, h, x))).filter(|(_, h, (n, g, k))| !h.punteros.contains(n) && r.hace.get(g).is_some_and(|g| g.params.get(*k).is_some_and(|p| g.punteros.contains(p)))).map(|(d, _, x)| (*d, x.0.clone())).collect();
            if nuevos.is_empty() { break }
            for (d, n) in nuevos { if let Some(h) = r.hace.get_mut(&d) { h.punteros.insert(n); } }
        }
        for c in p.funciones.iter().filter_map(|f| f.c.as_deref()).filter(|c| c.contains("->")) { avances(c, &declaraciones(c), &mut r.avances) }
        Arc::new(r)
    }
    /// Todo lo que puede llegar a hacer. Sin recursión, y con tope: pasado, no se sabe.
    fn alcanza(&self, d: u64) -> Hace {
        let (mut r, mut pila, mut vistas) = (Hace::default(), vec![d], HashSet::from([d]));
        while let Some(x) = pila.pop() {
            let Some(h) = self.hace.get(&x).filter(|_| vistas.len() < 3000) else { r.a_ciegas = true; continue };
            r.escribe |= h.escribe;
            r.a_ciegas |= h.a_ciegas;
            r.externas.extend(h.externas.iter().cloned());
            pila.extend(h.llama.iter().filter(|d| vistas.insert(**d)));
        }
        r
    }
}

impl Propio {
    pub fn nuevo(h: &Arc<Hechos>, f: &Funcion, tipos: &[(String, &Tipo)]) -> Self {
        let c = f.c.as_deref().unwrap_or_default();
        let decl = declaraciones(c);
        let por = escritas(c, &decl).2.into_iter().map(String::from).collect();
        let mut pasadas = HashSet::new();
        let cuerpo = c.find('{').map_or("", |k| &c[k..]);
        for l in cuerpo.lines() {
            let l = l.trim();
            let llamada = palabras(l).any(|w| l.contains(&format!("{w}(")) && !matches!(w, "if" | "while" | "for" | "switch" | "return" | "sizeof"));
            if llamada || l.starts_with("return") || asigna(l).is_some() {
                let dentro = if llamada { l } else { asigna(l).map_or(l, |x| x.1) };
                pasadas.extend(palabras(dentro).filter(|w| decl.contains_key(*w)).map(String::from));
            }
        }
        let mut campos = BTreeMap::new();
        for (id, t) in tipos {
            let recorre = |n: &str| h.avances.get(&t.nombre).and_then(|m| m.get(n)).copied().unwrap_or(0);
            for k in &t.campos {
                campos.insert(format!("{id}+{:x}", k.desp), Miembro {
                    ancho: k.ancho,
                    puntero: matches!(k.tipo, TipoCampo::Puntero(_)),
                    flotante: k.tipo == TipoCampo::Flotante,
                    avanza: recorre(&k.nombre),
                    avanza_otro: t.campos.iter().filter(|o| o.desp != k.desp).map(|o| recorre(&o.nombre)).max().unwrap_or(0),
                    vecinos: t.campos.iter().filter(|o| o.desp != k.desp).map(|o| o.nombre.clone()).collect(),
                });
            }
        }
        let ns = numeros(cuerpo);
        let mut algoritmos = constantes::en_valores(ns.iter().map(|x| x.0));
        let suyas: BTreeSet<&str> = palabras(cuerpo).filter(|w| h.tablas.contains_key(*w)).collect();
        algoritmos.extend(suyas.into_iter().flat_map(|w| h.tablas[w].iter().copied()));
        // Sumar 0x61c88647 es restar 0x9e3779b9.
        let paso = |sube: bool| ns.iter().any(|(n, s)| match n & 0xffff_ffff { 0x9e3779b9 => *s == if sube { b'+' } else { b'-' }, 0x61c88647 => *s == if sube { b'-' } else { b'+' }, _ => false });
        let igual = cuerpo.contains("= 0x9e3779b9") || cuerpo.contains("= 0x61c88647") || cuerpo.contains("= -0x61c88647");
        let cifra = match (paso(true), paso(false)) { (true, false) if !igual => Some(true), (false, true) if !igual => Some(false), _ => None };
        let nulo_si = h.hace.get(&f.dir).and_then(|x| nulo_si(cuerpo, &x.punteros));
        Self { algoritmos: constantes::unicos(algoritmos), cifra, nulo_si, hechos: h.clone(), dir: f.dir, sin_valor: c.trim_start().starts_with("void "), tipos: decl, escritas: por, pasadas, campos }
    }
    /// Qué algoritmos se reconocen en ella.
    pub fn algoritmos(&self) -> impl Iterator<Item = &'static str> { self.algoritmos.iter().map(|a| a.que) }
    /// Lo que conviene mirar antes de creerse un nombre que podría ser.
    pub fn aviso(&self, de: &str, nombre: &str) -> Option<String> {
        let v = partes(nombre);
        // Que algo esté vacío o mal sí puede decirse de lo que no hay.
        let si = v.first().is_some_and(|w| matches!(&w[..], "is" | "has" | "can" | "check" | "validate" | "es" | "tiene" | "comprobar" | "validar"));
        let no = v.iter().any(|w| matches!(&w[..], "null" | "nil" | "empty" | "invalid" | "error" | "bad" | "missing" | "not" | "no" | "end" | "done" | "eof" | "zero" | "none" | "unset" | "failed" | "corrupt" | "nulo" | "vacio" | "vacia" | "invalido" | "mal" | "fin"));
        let p = self.nulo_si.as_ref().filter(|_| de == "f" && si && !no)?;
        Some(format!("Ojo: devuelve que sí cuando {p} es nulo; puede ser lo contrario de lo que dice."))
    }
    /// Por qué no puede llamarse así lo que hay en `de`: la regla y su explicación.
    pub fn contradice(&self, de: &str, antes: &str, nombre: &str) -> Option<(&'static str, String)> {
        if matches!(de, "f" | "r") && let Some(n) = constantes::desmentido(&self.algoritmos, nombre) { return Some(("constantes", format!("dice {n} y tiene {}", self.algoritmos().collect::<Vec<_>>().join(", ")))) }
        let v = partes(nombre);
        match de.as_bytes().first() {
            Some(b'f') => self.funcion(&v, nombre),
            Some(b't') => self.campo(&v, nombre, self.campos.get(de)?),
            Some(b'v') => self.variable(&v, antes),
            _ => None,
        }
    }
    fn funcion(&self, v: &[String], nombre: &str) -> Option<(&'static str, String)> {
        if self.hechos.nombres.contains(nombre) { return Some(("repetido", format!("ya hay otra función que se llama {nombre}"))) }
        let suyo = self.hechos.hace.get(&self.dir)?;
        let todo = self.hechos.alcanza(self.dir);
        let dice = |l: &[&str]| v.iter().any(|w| l.contains(&&w[..]));
        let (cifra, descifra) = (dice(&["encrypt", "encipher", "encode", "cifrar", "cifra"]), dice(&["decrypt", "decipher", "decode", "descifrar", "descifra"]));
        if cifra != descifra && self.cifra.is_some_and(|c| c != cifra) { return Some(("sentido", format!("la suma de TEA {}: es lo contrario", if cifra { "baja" } else { "sube" }))) }
        let empieza = |l: &[&str]| v.first().is_some_and(|w| l.contains(&&w[..]));
        let llega = |l: &[&str]| todo.a_ciegas || todo.externas.iter().any(|e| { let e = e.to_lowercase(); l.iter().any(|x| e.contains(x)) });
        if dice(&["free", "deallocate", "liberar", "libera"]) && !llega(&["free", "delete", "destroy", "release", "unmap", "zdl", "dealloc", "close"]) { return Some(("libera", "no libera nada".into())) }
        if dice(&["allocate", "alloc", "malloc", "reservar", "reserva"]) && !llega(&["alloc", "znw", "zna", "dup", "map", "new", "create", "getline", "asprintf"]) { return Some(("reserva", "no reserva memoria".into())) }
        if dice(&["print", "imprimir", "imprime", "display", "mostrar", "muestra"]) && !llega(&["print", "put", "write", "log", "show", "message", "display"]) { return Some(("imprime", "no escribe nada en la salida".into())) }
        if dice(&["open", "abrir"]) && !llega(&["open", "socket", "create", "accept"]) { return Some(("abre", "no abre nada".into())) }
        if dice(&["close", "cerrar"]) && !llega(&["close", "shutdown", "free"]) { return Some(("cierra", "no cierra nada".into())) }
        let ademas = dice(&["and", "or", "y", "update", "set", "copy", "merge", "store", "write"]);
        if !ademas && empieza(&["is", "has", "are", "can", "compare", "count", "es", "tiene", "comparar", "contar"]) && suyo.cambia { return Some(("consulta", "su nombre dice que solo mira, y escribe en memoria".into())) }
        // Quien busca puede dejar apuntado lo que encuentra.
        if empieza(&["get", "obtener"]) && !ademas && suyo.cambia { return Some(("obtiene", "su nombre dice que solo mira, y escribe en memoria".into())) }
        if empieza(&["is", "has", "get", "find", "count", "calculate", "compute", "compare", "search", "lookup", "es", "tiene", "obtener", "buscar", "contar", "calcular", "comparar"]) && self.sin_valor { return Some(("sin_valor", "no devuelve nada".into())) }
        if empieza(&["set", "write", "store", "update", "append", "insert", "initialize", "init", "reset", "clear", "swap", "push", "copy", "remove", "delete", "escribir", "guardar", "actualizar", "insertar", "inicializar", "copiar", "borrar", "eliminar"]) && !todo.escribe && !todo.a_ciegas && todo.externas.is_empty() { return Some(("cambia", "no cambia nada".into())) }
        None
    }
    fn variable(&self, v: &[String], antes: &str) -> Option<(&'static str, String)> {
        let t = self.tipos.get(antes)?;
        let usado = self.hechos.hace.get(&self.dir).is_some_and(|h| h.punteros.contains(antes));
        if cuenta(v) && if t.ends_with('*') { t.contains("struct ") || t.contains("char") } else { usado } { return Some(("es_puntero", "su nombre es de un número y se usa como puntero".into())) }
        let corto = palabras(t).any(|w| matches!(w, "char" | "int8_t" | "uint8_t" | "int16_t" | "uint16_t" | "short" | "float" | "double" | "bool") || self.hechos.largo && matches!(w, "int" | "unsigned" | "int32_t" | "uint32_t")) && !t.contains('*');
        // `using_stack_buffer` es un sí o un no.
        if apunta(v) && corto && t != "bool" { return Some(("es_numero", format!("su nombre es de un puntero y es un número ({t})"))) }
        if antes.starts_with("param_") && t.contains('*') {
            let dice = |l: &[&str]| v.first().is_some_and(|w| l.contains(&&w[..]));
            let (escrita, pasada) = (self.escritas.contains(antes), self.pasadas.contains(antes));
            if dice(&["output", "out", "dest", "destination", "dst", "salida", "destino"]) && !escrita && !pasada { return Some(("destino", "no se escribe en él".into())) }
            if dice(&["input", "source", "src", "entrada", "origen"]) && escrita { return Some(("origen", "se escribe en él".into())) }
        }
        None
    }
    fn campo(&self, v: &[String], nombre: &str, m: &Miembro) -> Option<(&'static str, String)> {
        if m.vecinos.contains(nombre) { return Some(("repetido_campo", format!("la estructura ya tiene un campo {nombre}"))) }
        if cuenta(v) && m.puntero { return Some(("campo_puntero", "su nombre es de un número y guarda un puntero".into())) }
        if apunta(v) && !m.puntero && (m.flotante || m.ancho < 4 || self.hechos.largo && m.ancho < 8) { return Some(("campo_numero", "su nombre es de un puntero y guarda un número".into())) }
        let dice = |l: &[&str]| v.iter().any(|w| l.contains(&&w[..]));
        if dice(&["next", "siguiente"]) && !m.puntero && m.ancho < 4 { return Some(("enlace", "no enlaza con nada".into())) }
        if dice(&["next", "siguiente"]) && m.avanza_otro > 3 * m.avanza { return Some(("enlace", "la estructura se recorre por otro campo".into())) }
        if dice(&["prev", "previous", "anterior"]) && m.avanza > 3 * m.avanza_otro { return Some(("enlace", "la estructura se recorre por él".into())) }
        None
    }
}
/// Las palabras de un nombre.
fn partes(n: &str) -> Vec<String> {
    let mut t = String::new();
    let mut antes = ' ';
    for c in n.chars() {
        if c.is_ascii_uppercase() && antes.is_ascii_lowercase() { t.push(' ') }
        t.push(if c.is_ascii_alphabetic() { c.to_ascii_lowercase() } else { ' ' });
        antes = c;
    }
    t.split_whitespace().map(String::from).collect()
}
/// ¿Es nombre de un número?
fn cuenta(v: &[String]) -> bool {
    v.last().is_some_and(|w| matches!(&w[..], "length" | "len" | "size" | "count" | "index" | "number" | "num" | "flag" | "flags" | "offset" | "counter" | "code" | "longitud" | "tamano" | "cantidad" | "indice" | "numero" | "contador" | "codigo"))
}
/// ¿Es nombre de algo a lo que se apunta?
fn apunta(v: &[String]) -> bool {
    // `is_root_node` es un sí o un no, y `first_byte_of_string`, un byte.
    !v.iter().any(|w| matches!(&w[..], "is" | "has" | "in" | "of" | "bit" | "bits" | "es" | "de" | "en")) && v.last().is_some_and(|w| matches!(&w[..], "string" | "str" | "buffer" | "ptr" | "pointer" | "list" | "array" | "structure" | "struct" | "node" | "callback" | "path" | "filename" | "cadena" | "puntero" | "lista" | "estructura" | "nodo" | "ruta"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn propio(c: &str, externas: &[&str]) -> Propio {
        let decl = declaraciones(c);
        let e = escritas(c, &decl);
        let h = Hace { escribe: e.0, cambia: e.1, externas: externas.iter().map(|x| x.to_string()).collect(), ..Default::default() };
        let hechos = Hechos { nombres: ["leer_linea".to_string()].into(), hace: [(1, h)].into(), largo: true, ..Default::default() };
        Propio { dir: 1, sin_valor: c.starts_with("void "), escritas: e.2.into_iter().map(String::from).collect(), tipos: decl, hechos: Arc::new(hechos), ..Default::default() }
    }
    fn regla(p: &Propio, de: &str, antes: &str, n: &str) -> &'static str { p.contradice(de, antes, n).map_or("", |x| x.0) }

    #[test]
    fn lo_que_hace_una_funcion_desmiente_su_nombre() {
        let mira = propio("int fun_1(struct estructura_1 *param_1, int param_2)\n{\n    int v1;\n    bool v2;\n    uint8_t marco[16];\n\n    *(int *)((uint64_t)&marco[8]) = 3;\n    v1 = param_1->campo_8;\n    return v1 == param_2;\n}", &[]);
        for (n, r) in [("free_node", "libera"), ("allocate_buffer", "reserva"), ("print_total", "imprime"), ("set_total", "cambia"), ("leer_linea", "repetido"), ("get_total", ""), ("is_equal", ""), ("freeze", "")] { assert_eq!(regla(&mira, "f", "fun_1", n), r, "{n}") }
        for (de, n, r) in [("param_1", "string_length", "es_puntero"), ("param_1", "account", ""), ("param_2", "file_path", "es_numero"), ("param_2", "total", ""), ("param_2", "bit_buffer", ""), ("v2", "using_stack_buffer", ""), ("param_1", "output_buffer", "destino")] { assert_eq!(regla(&mira, "v", de, n), r, "{n}") }
        let cambia = propio("void fun_1(struct estructura_1 *param_1, char *param_2)\n{\n    int v1;\n\n    v1 = 0;\n    param_1->campo_8 = v1;\n    free(param_2);\n}", &["free"]);
        for (n, r) in [("free_node", ""), ("is_empty", "consulta"), ("get_total", "obtiene"), ("find_total", "sin_valor"), ("calculate_sum", "sin_valor"), ("reset_total", "")] { assert_eq!(regla(&cambia, "f", "fun_1", n), r, "{n}") }
        assert_eq!(regla(&cambia, "v", "param_1", "source_account"), "origen");
    }
    #[test]
    fn los_numeros_se_leen_con_su_signo_y_sin_las_cadenas() {
        assert_eq!(numeros("v1 = -0x10ULL + 7u; f(\"0x55 \\\" 9\", 'x', v3[2]); a - 12"), [(16, b'-'), (7, b'+'), (2, b'['), (12, b'-')]);
        assert_eq!(numeros("\"sin cerrar 5"), []);
        assert_eq!(numeros("0x 99999999999999999999999 'é' 3"), [(3, b'\'')]);
        let t = tablas("struct x datos = {\n    .m_dato_2020 = {99, 124, 119, 123, 242, 107, 111, 197, 48, 1,\n        103},\n    .m_dato_3000 = {1, 2},\n};\nuint32_t otra[4] = {0, 0x77073096, 0xee0e612c, 0x990951baU};\n");
        assert_eq!(t.iter().map(|(n, v)| (&n[..], v[0].nombre)).collect::<BTreeMap<_, _>>(), [("dato_2020", "aes"), ("otra", "crc32")].into());
    }
    #[test]
    fn con_un_puntero_nulo_no_es_valido() {
        let ps: HashSet<String> = ["param_1".to_string()].into();
        for (c, si) in [("int v1;\n\n    if (param_1 == 0) {\n        return 1;\n    }", true), ("if (param_1 == 0 || *(int *)(param_1 + 8) == 0) {\n return 1;", true), ("return param_1 == 0 || param_2 > 3;", true),
            ("if (param_1 == 0) {\n return 0;", false), ("if (param_1 != 0) {\n return 1;", false), ("if (param_1 == 0 && param_2) {\n return 1;", false), ("if (param_2 == 0) {\n return 1;", false), ("if (param_1 == 0) {\n return -1;", false), ("", false)] { assert_eq!(nulo_si(c, &ps).is_some(), si, "{c}") }
        let p = Propio { nulo_si: Some("param_1".into()), ..Default::default() };
        for (n, si) in [("is_valid_record", true), ("has_items", true), ("is_empty", false), ("is_invalid_state", false), ("copy_record", false)] { assert_eq!(p.aviso("f", n).is_some(), si, "{n}") }
    }
    #[test]
    fn una_llamada_por_puntero_puede_hacer_cualquier_cosa() {
        let mut p = propio("int fun_1(void)\n{\n    return 0;\n}", &[]);
        assert_eq!(regla(&p, "f", "fun_1", "free_all"), "libera");
        Arc::get_mut(&mut p.hechos).unwrap().hace.get_mut(&1).unwrap().a_ciegas = true;
        assert_eq!(regla(&p, "f", "fun_1", "free_all"), "");
        // Lo que llama no se conoce.
        let h = Arc::get_mut(&mut p.hechos).unwrap().hace.get_mut(&1).unwrap();
        (h.a_ciegas, h.llama) = (false, vec![99]);
        assert_eq!(regla(&p, "f", "fun_1", "free_all"), "");
    }
    #[test]
    fn una_lista_se_recorre_por_el_siguiente() {
        let m = |avanza: u32, avanza_otro: u32| Miembro { ancho: 8, puntero: true, avanza, avanza_otro, vecinos: ["child".to_string()].into(), ..Default::default() };
        let mut p = propio("int fun_1(void)\n{\n    return 0;\n}", &[]);
        p.campos = [("t@a+0".to_string(), m(2, 0)), ("t@a+8".to_string(), m(0, 2))].into();
        for (de, n, r) in [("t@a+0", "next_item", ""), ("t@a+0", "prev", "enlace"), ("t@a+8", "next", "enlace"), ("t@a+8", "prev", ""), ("t@a+8", "child", "repetido_campo"), ("t@a+8", "string_length", "campo_puntero")] { assert_eq!(regla(&p, de, "", n), r, "{de} {n}") }
    }
    #[test]
    fn lo_que_se_usa_como_puntero_lo_es() {
        let mut r = HashSet::new();
        for l in ["*(int *)(v1 + 8) = 0;", "v2 = *(uint64_t *)v3;", "v4 = v5->campo_8;", "*(int *)(v6 + v7) = 0;", "v8 = (uint64_t *)v9;"] { seguidas(l, &mut r) }
        assert_eq!(r, ["v1", "v3", "v5"].into());
        assert_eq!(llamadas("v1 = strlen((char *)(param_2)) + f(a, (b + c), g(d));"), [("strlen", vec!["(char *)(param_2)"]), ("f", vec!["a", " (b + c)", " g(d)"]), ("g", vec!["d"])]);
        assert_eq!([llano(" (char *)(param_2)"), llano("((uint64_t)v1);"), llano("(a + b) * c")], ["param_2", "v1", "(a + b) * c"]);
    }
    #[test]
    fn se_recorre_en_uno_o_dos_pasos() {
        let c = "void f(struct e_1 *param_1)\n{\n    struct e_1 *v1;\n    struct e_1 *v2;\n\n    v1 = v1->campo_0;\n    v2 = (struct e_1 *)param_1->campo_8;\n    param_1 = v2;\n    v2 = v1->campo_10;\n}";
        let mut r = HashMap::new();
        avances(c, &declaraciones(c), &mut r);
        assert_eq!(r["e_1"], [("campo_0".to_string(), 1), ("campo_8".to_string(), 1)].into());
    }
    #[test]
    fn una_asignacion_se_distingue_de_una_comparacion() {
        assert_eq!(asigna("v1 = v1->campo_8;"), Some(("v1", " v1->campo_8;")));
        assert_eq!(asigna("*v2 += 1;"), Some(("*v2", " 1;")));
        for l in ["if (a == b) {", "return a <= b;", "f(\"a = b\");", "for (i = 0; i < n; i++) {", ""] { assert_eq!(asigna(l), None, "{l}") }
    }
}
