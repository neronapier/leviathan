//! Escritura del JavaScript: nombres, precedencias y funciones anidadas.
use super::ast::*;
use super::ayudas;
use super::declarar::{Cosa, Declarado, Fuera, declarar};
use super::ir::subir;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tipo { Normal, Metodo, Constructor }

pub struct Fun {
    pub nombre: Arc<[u16]>,
    /// Parámetros formales sin contar `this`.
    pub nparam: u32,
    pub estricta: bool,
    pub tipo: Tipo,
    /// Cuerpo, o desensamblado comentado y motivo.
    pub cuerpo: Result<Vec<St>, (String, String)>,
    pub ambitos: Vec<Ex>,
    /// Tiene `yield` propios.
    pub cede: bool,
    /// Generadora que ya incluye lo que hacía su envoltura.
    pub absorbe: bool,
    /// Envoltura de una generadora asíncrona.
    pub asinc_gen: bool,
    /// Casillas que son el propio parámetro.
    pub alias: FxHashMap<(u32, u32), u32>,
    /// Valores por defecto.
    pub defectos: FxHashMap<u32, Ex>,
    /// Lo que se sabe de cómo se escribió, si el bytecode lo conserva (V8).
    pub nat: Option<Box<Nat>>,
}

#[derive(Default)]
pub struct Nat {
    pub flecha: bool,
    pub asinc: bool,
    pub gen_: bool,
    /// Se nombra a sí misma.
    pub propia: bool,
    /// Constructor que `class` da por hecho.
    pub defecto: bool,
    /// Nombres para parámetros que no lo conservan.
    pub params: &'static [&'static str],
    /// Casillas que se escriben con un nombre fijo (`#x`, el de la clase, el de la función) y no se declaran.
    pub fijas: FxHashMap<(u32, u32), String>,
    /// Nombres originales de las demás.
    pub nombres: FxHashMap<(u32, u32), String>,
}

pub struct Modulo {
    pub funs: Vec<Fun>,
    pub fuera: Vec<Option<Fuera>>,
    /// Globales que nombra cada función o las que contiene.
    globales: Vec<FxHashSet<String>>,
    decl: Vec<Declarado>,
    reservados: FxHashSet<String>,
}

const PALABRAS: &[&str] = &["abstract", "arguments", "await", "async", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "debugger", "default", "delete", "do", "double", "else", "enum", "eval", "export", "extends", "false", "final", "finally", "float", "for", "function", "get", "goto", "if", "implements", "import", "in", "instanceof", "int", "interface", "let", "long", "native", "new", "null", "of", "package", "private", "protected", "public", "return", "set", "short", "static", "super", "switch", "synchronized", "this", "throw", "throws", "transient", "true", "try", "typeof", "undefined", "var", "void", "volatile", "while", "with", "yield", "NaN", "Infinity"];

pub fn identificador(s: &[u16]) -> Option<String> {
    let s = String::from_utf16(s).ok()?;
    let mut c = s.chars();
    let p = c.next()?;
    // Fuera de ASCII, solo letras latinas, griegas y cirílicas corrientes: lo demás va entre comillas.
    let letra = |c: char| c.is_ascii_alphabetic() || c == '_' || c == '$' || c.is_alphabetic() && matches!(c, '\u{c0}'..='\u{24f}' | '\u{391}'..='\u{3c9}' | '\u{410}'..='\u{44f}');
    let ok = letra(p) && c.all(|c| letra(c) || c.is_ascii_digit());
    ok.then_some(s)
}
/// Identificador que puede nombrar una variable.
fn nombrable(s: &[u16]) -> Option<String> { identificador(s).filter(|s| !PALABRAS.contains(&s.as_str())) }

pub fn comillas(s: &[u16]) -> String {
    let mut r = String::with_capacity(s.len() + 2);
    r.push('"');
    for c in char::decode_utf16(s.iter().copied()) {
        match c {
            Ok('"') => r.push_str("\\\""), Ok('\\') => r.push_str("\\\\"), Ok('\n') => r.push_str("\\n"), Ok('\r') => r.push_str("\\r"), Ok('\t') => r.push_str("\\t"),
            Ok(c) if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}' | '\u{feff}' | '\u{200b}'..='\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2060}'..='\u{2069}') => r.push_str(&format!("\\u{:04x}", c as u32)),
            Ok(c) => r.push(c),
            Err(e) => r.push_str(&format!("\\u{:04x}", e.unpaired_surrogate())),
        }
    }
    r.push('"');
    r
}

fn numero(n: f64) -> String {
    if n.is_nan() { return "NaN".into() }
    if n.is_infinite() { return if n > 0.0 { "Infinity" } else { "-Infinity" }.into() }
    if n == 0.0 { return if n.is_sign_negative() { "-0" } else { "0" }.into() }
    let a = n.abs();
    if !(1e-6..1e21).contains(&a) { format!("{n:e}") } else { format!("{n}") }
}

impl Modulo {
    pub fn nuevo(funs: Vec<Fun>) -> Self {
        let mut reservados: FxHashSet<String> = PALABRAS.iter().map(|s| s.to_string()).collect();
        for f in &funs { if let Ok(c) = &f.cuerpo { for s in c { s.todas(&mut |e| match e {
            Ex::Global(n) => if let Some(n) = identificador(n) { reservados.insert(n); },
            Ex::Ayuda(Ay::SinIniciar, v) => if let Some(Ex::Str(n)) = v.first() && let Some(n) = identificador(n) { reservados.insert(n); },
            Ex::Interna(n) => { reservados.insert(n.split('.').next().unwrap_or("").into()); }
            _ => {}
        }) } } }
        for n in ["Object", "Reflect", "Symbol", "globalThis", "Array"] { reservados.insert(n.into()); }
        let n = funs.len();
        Modulo { funs, fuera: vec![None; n], globales: vec![FxHashSet::default(); n], decl: (0..n).map(|_| Declarado::default()).collect(), reservados }
    }

    /// Casillas exteriores de cada función, de dentro a fuera, y colocación de las declaraciones.
    pub fn enlazar(&mut self) {
        let n = self.funs.len();
        let mut hijas: Vec<Vec<(u32, Ambito)>> = vec![vec![]; n];
        for (i, f) in self.funs.iter().enumerate() {
            if let Ok(c) = &f.cuerpo { for s in c { s.todas(&mut |e| if let Ex::Func(g, a) = e && let Ex::Entorno(a) = **a && (*g as usize) < n { hijas[i].push((*g, a)) }) } }
        }
        // Recorrido en postorden sin recursión; un ciclo (archivo dañado) se corta.
        let mut estado = vec![0u8; n];
        for r in 0..n {
            let mut pila = vec![(r, 0usize)];
            if estado[r] != 0 { continue }
            estado[r] = 1;
            while let Some((f, k)) = pila.last_mut() {
                if let Some(&(g, _)) = hijas[*f].get(*k) {
                    *k += 1;
                    if estado[g as usize] == 0 { estado[g as usize] = 1; pila.push((g as usize, 0)) }
                    continue;
                }
                let f = *f;
                pila.pop();
                estado[f] = 2;
                let mut fu = Fuera::default();
                let mut gl: FxHashSet<String> = FxHashSet::default();
                if let Ok(c) = &self.funs[f].cuerpo { for s in c { s.todas(&mut |e| match e {
                    Ex::Casilla(Ambito::Padre(k), s) => { fu.entry((*k, *s)).or_insert(false); }
                    Ex::Global(n) => { gl.extend(identificador(n)); }
                    Ex::Prop(o, p) => if let (Ex::ObjGlobal, Ex::Str(n)) = (&**o, &**p) { gl.extend(identificador(n)); },
                    Ex::Asigna(a, _) | Ex::AsignaOp(_, a, _) | Ex::Paso(_, _, a) => if let Ex::Casilla(Ambito::Padre(k), s) = **a { fu.insert((k, s), true); },
                    _ => {}
                }) } }
                for (g, a) in &hijas[f] {
                    if self.globales[*g as usize].len() < 4096 { gl.extend(self.globales[*g as usize].iter().cloned()) }
                    if let Some(h) = &self.fuera[*g as usize] { for (&(k, s), &e) in h {
                        if let Some(Ambito::Padre(m)) = subir(&self.funs[f].ambitos, *a, k) { *fu.entry((m, s)).or_insert(false) |= e }
                    } }
                }
                self.fuera[f] = Some(fu);
                self.globales[f] = gl;
            }
        }
        use rayon::prelude::*;
        super::parametros::parametros(&mut self.funs, &self.fuera);
        let fuera = &self.fuera;
        let leer = |f: u32| fuera.get(f as usize).and_then(|x| x.as_ref());
        self.decl = self.funs.par_iter_mut().map(|f| {
            let Ok(c) = &mut f.cuerpo else { return Declarado::default() };
            let ya = f.alias.keys().chain(f.nat.iter().flat_map(|n| n.fijas.keys())).copied().collect();
            match declarar(c, &ya, &f.ambitos, &leer) { Ok(d) => d, Err(e) => { f.cuerpo = Err((e, String::new())); Declarado::default() } }
        }).collect();
    }
}

/// Ámbito de cierres en tiempo de escritura, con el nombre de sus casillas.
struct Env { nombres: RefCell<FxHashMap<u32, String>>, nativas: RefCell<FxHashSet<u32>>, padre: Option<Rc<Env>> }

fn sube(e: &Option<Rc<Env>>, n: u32) -> Option<Rc<Env>> { let mut e = e.clone(); for _ in 0..n { e = e?.padre.clone() } e }

pub struct Escritor<'a> {
    m: &'a Modulo,
    sal: String,
    sangria: usize,
    /// Nombres ocupados por las funciones que se están escribiendo.
    ocupados: FxHashMap<String, u32>,
    usadas: BTreeSet<Ay>,
    pila: Vec<u32>,
    declaradas_globales: FxHashSet<String>,
    presupuesto: usize,
    /// Clases abiertas: dentro todo es estricto.
    clases: u32,
    /// Funciones que ya han salido.
    escritas: FxHashSet<u32>,
    pub notas: Vec<String>,
}

struct Marco {
    f: u32,
    env: Option<Rc<Env>>,
    locales: Vec<Option<Rc<Env>>>,
    vars: FxHashMap<Var, String>,
    params: Vec<String>,
    nparams: u32,
    resto: Option<u32>,
    global: bool,
    asincrona: bool,
    etiquetas: FxHashMap<Eti, String>,
    propios: Vec<String>,
    /// Sangría del cuerpo de la función.
    base: usize,
}

#[derive(Clone, PartialEq)]
enum Forma { Expresion, Declaracion, Miembro(String, &'static str) }

/// Hace lo que la máquina de Hermes al cargar un módulo: una sola vez, con los nombres relativos al que lo pide.
const CARGADOR: &str = r#"const $cargados = {};
const $modulo = (n) => {
  if (n in $cargados) return $cargados[n].exports;
  const m = $cargados[n] = { exports: {} };
  $modulos[n](m.exports, (r) => {
    if (typeof r === "number") return $modulo(r);
    const p = r[0] === "/" ? [] : String(n).split("/").slice(0, -1);
    for (const x of r.split("/")) if (x === "..") p.pop(); else if (x !== "." && x) p.push(x);
    return $modulo(p.join("/"));
  }, m);
  return m.exports;
};
"#;

impl<'a> Escritor<'a> {
    pub fn nuevo(m: &'a Modulo, presupuesto: usize) -> Self {
        Escritor { m, sal: String::new(), sangria: 0, ocupados: FxHashMap::default(), usadas: BTreeSet::new(), pila: vec![], declaradas_globales: FxHashSet::default(), presupuesto, clases: 0, escritas: FxHashSet::default(), notas: vec![] }
    }

    fn linea(&mut self) { self.sal.push('\n'); for _ in 0..self.sangria { self.sal.push_str("  ") } }

    fn libre(&mut self, base: &str) -> String {
        let vale = |s: &Self, n: &str| !s.m.reservados.contains(n) && !s.ocupados.contains_key(n);
        let base = if base.is_empty() { "v" } else { base };
        let n = if vale(self, base) { base.to_string() } else { (2..).map(|i| format!("{base}{i}")).find(|n| vale(self, n)).unwrap_or_default() };
        *self.ocupados.entry(n.clone()).or_default() += 1;
        n
    }
    fn suelta(&mut self, v: &[String]) { for n in v { if let Some(k) = self.ocupados.get_mut(n) { *k -= 1; if *k == 0 { self.ocupados.remove(n); } } } }

    /// Programa completo: la función global y las que nadie crea.
    /// `modulos`: nombre y función de cada módulo CommonJS incluido en el archivo; el primero es el de entrada.
    pub fn programa(mut self, global: u32, modulos: &[(String, u32)]) -> (String, Vec<String>) {
        if let Some(f) = self.m.funs.get(global as usize) && let Ok(c) = &f.cuerpo {
            for s in c { if let St::Ex(Ex::Ayuda(Ay::SinIniciar, v)) = s && let Some(Ex::Str(n)) = v.first() && let Some(n) = identificador(n) { self.declaradas_globales.insert(n); } }
        }
        self.funcion_global(global);
        self.escritas.insert(global);
        if !modulos.is_empty() { self.modulos(modulos) }
        let cuerpo = std::mem::take(&mut self.sal);
        let sueltas = self.sueltas();
        let estricta = self.m.funs.get(global as usize).is_some_and(|f| f.estricta);
        let mut t = String::new();
        if estricta { t.push_str("\"use strict\";\n") }
        let mut todas: Vec<Ay> = vec![];
        fn pide(a: Ay, v: &mut Vec<Ay>) { if v.contains(&a) { return } for d in ayudas::texto(a).1 { pide(*d, v) } v.push(a) }
        for a in &self.usadas { pide(*a, &mut todas) }
        for a in todas { let x = ayudas::texto(a).2; if !x.is_empty() { t.push_str(x); t.push('\n') } }
        if self.sal.is_empty() && !t.is_empty() { t.push('\n') }
        t.push_str(cuerpo.trim_start_matches('\n'));
        if !t.ends_with('\n') { t.push('\n') }
        t.push_str(&sueltas);
        (t, self.notas)
    }

    fn modulos(&mut self, v: &[(String, u32)]) {
        let ma = self.marco(u32::MAX, None);
        self.sal.push_str("\n\n// Módulos CommonJS del archivo.\nconst $modulos = {");
        self.sangria += 1;
        for (n, f) in v {
            self.linea();
            self.sal.push_str(&comillas(&cad(n)));
            self.sal.push_str(": ");
            self.func(*f, &Ex::Entorno(Ambito::Ninguno), &ma, Forma::Expresion);
            self.sal.push(',');
        }
        self.sangria -= 1;
        self.sal.push_str("\n};\n");
        self.sal.push_str(CARGADOR);
        self.sal.push_str(&format!("$modulo({});\n", comillas(&cad(&v[0].0))));
    }

    /// Lo que está en el archivo y nadie usa se conserva como comentario.
    fn sueltas(&mut self) -> String {
        let n = self.m.funs.len() as u32;
        let (usadas, avisos) = (self.usadas.clone(), self.notas.len());
        let mut cuantas = 0;
        let ma = self.marco(u32::MAX, None);
        // Primero las que no crea ninguna otra: sus interiores salen dentro.
        let mut creadas: FxHashSet<u32> = FxHashSet::default();
        for f in &self.m.funs { if let Ok(c) = &f.cuerpo { for s in c { s.todas(&mut |e| if let Ex::Func(g, _) = e { creadas.insert(*g); }) } } }
        for vuelta in 0..2 {
            for f in 0..n {
                if self.escritas.contains(&f) || vuelta == 0 && creadas.contains(&f) || self.sal.len() > self.presupuesto { continue }
                self.func(f, &Ex::Entorno(Ambito::Ninguno), &ma, Forma::Expresion);
                self.sal.push('\n');
                cuantas += 1;
            }
        }
        self.usadas = usadas;
        self.notas.truncate(avisos);
        let t = std::mem::take(&mut self.sal);
        if cuantas == 0 { return String::new() }
        self.notas.push(format!("{cuantas} funciones que el programa contiene y no usa: van al final, como comentario"));
        let mut r = String::from("\n// El archivo contiene además estas funciones, que nadie usa:\n");
        for l in t.lines() { r.push_str(if l.is_empty() { "//" } else { "// " }); r.push_str(l); r.push('\n'); }
        r
    }

    fn funcion_global(&mut self, g: u32) {
        let mut ma = self.marco(g, None);
        ma.global = true;
        self.pila.push(g);
        self.cuerpo(g, &mut ma);
        self.pila.pop();
        self.suelta(&ma.propios);
    }

    fn marco(&mut self, f: u32, env: Option<Rc<Env>>) -> Marco {
        Marco { f, env, locales: vec![], vars: FxHashMap::default(), params: vec![], nparams: 0, resto: None, global: false, asincrona: false, etiquetas: FxHashMap::default(), propios: vec![], base: self.sangria }
    }

    /// Crea los ámbitos locales y reparte nombres a parámetros, variables y casillas.
    fn nombrar(&mut self, f: u32, ma: &mut Marco) {
        let m = self.m;
        let fun = &m.funs[f as usize];
        let Ok(c) = &fun.cuerpo else { return };
        let mut maxp = 0;
        let mut pistas: Vec<(Cosa, String)> = vec![];
        let mut pist_p: FxHashMap<u32, String> = FxHashMap::default();
        for s in c { s.todas(&mut |e| match e {
            Ex::Param(n) => maxp = maxp.max(n + 1),
            Ex::Resto(n) => ma.resto = Some(*n),
            // `this.x = p` da nombre a `p`.
            Ex::Asigna(a, b) => { if let (Ex::Prop(_, k), Ex::Param(p)) = (&**a, &**b) && let Ex::Str(k) = &**k && let Some(n) = nombrable(k) { pist_p.entry(*p).or_insert(n); } }
            _ => {}
        }) }
        for (p, d) in &fun.defectos { maxp = maxp.max(p + 1); d.cada(&mut |e| if let Ex::Param(n) = e { maxp = maxp.max(n + 1) }) }
        let maxp = if maxp > 255 + fun.nparam { fun.nparam } else { maxp };
        if let Some(r) = ma.resto && (r < maxp || r > 1000) { ma.resto = None }
        ma.nparams = maxp.max(match ma.resto { Some(r) => r, None => fun.nparam.min(1000) });
        while (ma.params.len() as u32) < ma.nparams {
            let i = ma.params.len() as u32;
            let base = pist_p.get(&i).cloned().or_else(|| Some(fun.nat.as_ref()?.params.get(i as usize)?.to_string())).unwrap_or_else(|| { let l = b"abcdefghijklmnopqrstuvwxyz"; (l[(i % 26) as usize] as char).to_string() });
            let n = self.libre(&base);
            ma.propios.push(n.clone());
            ma.params.push(n);
        }
        if ma.resto.is_some() && ma.params.len() as u32 == ma.nparams { let n = self.libre("resto"); ma.propios.push(n.clone()); ma.params.push(n); }
        // Ámbitos.
        let base = ma.locales.len();
        for a in &fun.ambitos {
            let p = match a { Ex::Entorno(Ambito::Padre(k)) => sube(&ma.env, *k), Ex::Entorno(Ambito::Local(i)) => ma.locales.get(base + *i as usize).cloned().flatten(), _ => None };
            ma.locales.push(Some(Rc::new(Env { nombres: RefCell::default(), nativas: RefCell::default(), padre: p })));
        }
        fn junta(l: &[St], m: &Modulo, p: &mut Vec<(Cosa, String)>) {
            for s in l {
                let par = match s {
                    St::Decl(_, a, Some(b)) => Some((a, b)),
                    St::Decl(_, a, None) => { if let Some(c) = cosa(a) { p.push((c, String::new())) } None }
                    St::Ex(Ex::Asigna(a, b)) => Some((&**a, &**b)),
                    St::Cada(_, de, a, b, _) => { if let Some(c) = cosa(a) { p.push((c, if *de { singular(&pista(b, m)) } else { "clave".into() })) } None }
                    St::Intenta(_, Some((Some(v), _)), _) => { p.push((Cosa::Var(*v), "error".into())); None }
                    St::Bucle(_, Clase_::Para(Some(i), ..), _) => { if let St::Ex(Ex::Asigna(a, _)) = &**i && let Some(c) = cosa(a) { p.push((c, "i".into())) } None }
                    _ => None,
                };
                if let Some((a, b)) = par && let Some(c) = cosa(a) { p.push((c, pista(b, m))) }
                s.listas(&mut |l| junta(l, m, p));
            }
        }
        junta(c, m, &mut pistas);
        // Las casillas usadas solo desde dentro también necesitan nombre.
        let mut mas: Vec<Cosa> = vec![];
        for s in c { s.todas(&mut |e| match e {
            Ex::Var(v) => mas.push(Cosa::Var(*v)),
            Ex::Casilla(Ambito::Local(a), s) => mas.push(Cosa::Casilla(*a, *s)),
            Ex::Func(g, en) => if let Ex::Entorno(a) = **en && let Some(Some(fu)) = m.fuera.get(*g as usize) {
                let mut v: Vec<_> = fu.keys().copied().collect();
                v.sort_unstable();
                for (k, s) in v { if let Some(Ambito::Local(a)) = subir(&fun.ambitos, a, k) { mas.push(Cosa::Casilla(a, s)) } }
            },
            _ => {}
        }) }
        let mut mejor: FxHashMap<Cosa, String> = FxHashMap::default();
        let mut orden: Vec<Cosa> = vec![];
        for (c, p) in pistas.into_iter().chain(mas.into_iter().map(|c| (c, String::new()))) {
            let e = mejor.entry(c).or_insert_with(|| { orden.push(c); String::new() });
            if e.is_empty() { *e = p }
        }
        if let Some(n) = &fun.nat { for ((a, s), n) in &n.fijas { if let Some(Some(e)) = ma.locales.get(base + *a as usize) { e.nombres.borrow_mut().insert(*s, n.clone()); e.nativas.borrow_mut().insert(*s); } } }
        for k in &m.decl[f as usize].nativas { if let Cosa::Casilla(a, s) = k && let Some(Some(e)) = ma.locales.get(base + *a as usize) { e.nativas.borrow_mut().insert(*s); } }
        for (&(a, s), &p) in &fun.alias { if let (Some(Some(e)), Some(n)) = (ma.locales.get(base + a as usize), ma.params.get(p as usize)) { e.nombres.borrow_mut().insert(s, n.clone()); } }
        orden.retain(|c| !matches!(c, Cosa::Casilla(a, s) if fun.alias.contains_key(&(*a, *s)) || fun.nat.as_ref().is_some_and(|n| n.fijas.contains_key(&(*a, *s)))));
        for c in orden {
            let mut p = mejor.remove(&c).unwrap_or_default();
            if let Cosa::Casilla(a, s) = c && let Some(n) = fun.nat.as_ref().and_then(|n| n.nombres.get(&(a, s))) && let Some(n) = nombrable(&cad(n)) { p = n }
            let n = self.libre(&p);
            ma.propios.push(n.clone());
            match c {
                Cosa::Var(v) => { ma.vars.insert(v, n); }
                Cosa::Casilla(a, s) => if let Some(Some(e)) = ma.locales.get(base + a as usize) { e.nombres.borrow_mut().insert(s, n); }
            }
        }
    }

    fn env_de(ma: &Marco, a: Ambito) -> Option<Rc<Env>> { match a { Ambito::Local(i) => ma.locales.get(i as usize).cloned().flatten(), Ambito::Padre(k) => sube(&ma.env, k), Ambito::Ninguno => None } }

    fn casilla(&mut self, ma: &Marco, a: Ambito, s: u32) -> String {
        let e = Self::env_de(ma, a);
        match e {
            Some(e) => { let n = e.nombres.borrow().get(&s).cloned(); n.unwrap_or_else(|| { let t = format!("sinNombre{s}"); self.notas.push(format!("función {}: lee una casilla de cierre que nadie escribe", ma.f)); t }) }
            None => { self.notas.push(format!("función {}: ámbito de cierres desconocido", ma.f)); format!("desconocida{s}") }
        }
    }

    fn cuerpo(&mut self, f: u32, ma: &mut Marco) {
        self.nombrar(f, ma);
        let m = self.m;
        match &m.funs[f as usize].cuerpo {
            Ok(c) => { ma.base = self.sangria; self.lista(c, ma, f) }
            Err((e, d)) => {
                self.linea();
                let n = String::from_utf16_lossy(&m.funs[f as usize].nombre);
                self.notas.push(format!("función {f} ({n}): {e}"));
                self.sal.push_str(&format!("// No recuperada: {e}"));
                for l in d.lines() { self.linea(); self.sal.push_str("//   "); self.sal.push_str(l) }
                self.linea();
                self.sal.push_str(&format!("throw new Error({});", comillas(&cad(&format!("función no recuperada: {e}")))));
            }
        }
    }

    // ---- Funciones -------------------------------------------------------------------------------------------

    /// Generadora: `[copias de parámetros…, return generador(interior)]`.
    fn generadora(&self, f: u32) -> Option<(u32, Ambito, usize)> {
        let c = self.m.funs.get(f as usize)?.cuerpo.as_ref().ok()?;
        let St::Ret(Some(Ex::Ayuda(Ay::Generador, a))) = c.last()? else { return None };
        let Ex::Func(g, en) = &a[0] else { return None };
        let Ex::Entorno(en) = **en else { return None };
        let simple = |e: &Ex| matches!(e, Ex::Param(_) | Ex::Args | Ex::Este | Ex::Resto(_) | Ex::Func(..)) || e.constante();
        if !c[..c.len() - 1].iter().all(|s| match s { St::Ambito(_) | St::Decl(_, _, None) => true, St::Decl(_, _, Some(e)) => simple(e), St::Ex(Ex::Asigna(_, e)) => simple(e), _ => false }) { return None }
        if !self.m.funs.get(*g as usize)?.cede_o_mal() { return None }
        Some((*g, en, c.len() - 1))
    }
    /// Asíncrona: `return asincrona(generadora, this, arguments)`.
    fn asincrona(&self, f: u32) -> Option<(u32, Ambito)> {
        let c = self.m.funs.get(f as usize)?.cuerpo.as_ref().ok()?;
        let r = c.iter().filter(|s| !matches!(s, St::Ambito(_))).collect::<Vec<_>>();
        let [St::Ret(Some(Ex::Llama(k, a) | Ex::LlamaCon(k, _, a)))] = &r[..] else { return None };
        if **k != Ex::Interna("$spawnAsync") && !self.m.funs[f as usize].asinc_gen { return None }
        let [Ex::Func(g, en), Ex::Este, Ex::Args] = &a[..] else { return None };
        let Ex::Entorno(en) = **en else { return None };
        self.generadora(*g)?;
        Some((*g, en))
    }

    fn propias(&self, f: u32) -> (bool, bool) {
        // ¿Usa `this`/`arguments`/`new.target` propios?
        let mut r = (false, false);
        let mut mira = |e: &Ex| match e { Ex::Este => r.0 = true, Ex::Args | Ex::NewTarget => r.1 = true, _ => {} };
        if let Some(f) = self.m.funs.get(f as usize) {
            if let Ok(c) = &f.cuerpo { for s in c { s.todas(&mut mira) } }
            for d in f.defectos.values() { d.cada(&mut mira) }
        }
        r
    }

    fn escribe_defectos(&mut self, f: u32, ma: &Marco, def: &mut FxHashMap<u32, String>) {
        let m = self.m;
        let mut v: Vec<(&u32, &Ex)> = m.funs[f as usize].defectos.iter().collect();
        v.sort_unstable_by_key(|d| d.0);
        for (p, d) in v { let ini = self.sal.len(); self.ex(d, 2, ma); def.insert(*p, self.sal.split_off(ini)); }
    }

    fn func(&mut self, f: u32, en: &Ex, ma: &Marco, forma: Forma) {
        let env = match en { Ex::Entorno(Ambito::Local(i)) => ma.locales.get(*i as usize).cloned().flatten(), Ex::Entorno(Ambito::Padre(k)) => sube(&ma.env, *k), _ => None };
        let m = self.m;
        let Some(fun) = m.funs.get(f as usize) else { self.sal.push_str("undefined /* función inexistente */"); return };
        if self.pila.contains(&f) || self.pila.len() > 400 { self.sal.push_str("undefined /* función recursiva en su propia creación */"); self.notas.push(format!("función {f}: se crea dentro de sí misma")); return }
        if self.sal.len() > self.presupuesto { self.sal.push_str("undefined /* resultado demasiado grande */"); if self.notas.last().is_none_or(|n| !n.starts_with("resultado")) { self.notas.push("resultado demasiado grande: se omiten funciones repetidas".into()) } return }
        let padre_estricto = self.pila.iter().any(|p| m.funs[*p as usize].estricta);
        self.pila.push(f);
        self.escritas.insert(f);
        let mut asin = None;
        let mut gen_ = None;
        // Valores por defecto ya escritos, por parámetro.
        let mut def: FxHashMap<u32, String> = FxHashMap::default();
        let mut real = f;
        let mut ma2 = self.marco(f, env);
        if let Some((g, en)) = self.asincrona(f) {
            // La envoltura no tiene casillas propias: solo aporta el ámbito.
            for a in &fun.ambitos {
                let p = match a { Ex::Entorno(Ambito::Padre(k)) => sube(&ma2.env, *k), Ex::Entorno(Ambito::Local(i)) => ma2.locales.get(*i as usize).cloned().flatten(), _ => None };
                ma2.locales.push(Some(Rc::new(Env { nombres: RefCell::default(), nativas: RefCell::default(), padre: p })));
            }
            ma2.env = match en { Ambito::Local(i) => ma2.locales.get(i as usize).cloned().flatten(), Ambito::Padre(k) => sube(&ma2.env, k), _ => None };
            ma2.locales.clear();
            self.escritas.insert(g);
            asin = Some(g);
            real = g;
        }
        if let Some((g, en, n)) = self.generadora(real) { self.escritas.insert(g); gen_ = Some((g, en, n)); }
        let (este, args) = { let (a, b) = self.propias(real); let (c, d) = gen_.map_or((false, false), |g| self.propias(g.0)); (a || c, b || d) };
        let nombre = nombrable(&fun.nombre);
        // El nombre propio de una expresión de función taparía a otro igual que se use dentro.
        let flecha = if let Some(n) = &fun.nat { n.flecha } else { fun.tipo == Tipo::Metodo && !fun.cede && !este && !args && gen_.is_none_or(|_| asin.is_some() && !fun.asinc_gen) && fun.cuerpo.is_ok() };
        // Los nombres se reparten antes de escribir la cabecera.
        let doble = asin.is_some() && fun.asinc_gen;
        ma2.asincrona = asin.is_some() && !doble;
        ma2.f = real;
        let ini = self.sal.len();
        self.sangria += 1;
        let directiva = fun.estricta && !padre_estricto && self.clases == 0;
        let mut ocupa = None;
        let mut envuelve = None;
        if let (Forma::Expresion, Some(n)) = (&forma, &nombre) {
            // ¿Se puede escribir `function n() {}`?
            let propia = fun.nat.as_ref().is_some_and(|x| x.propia);
            if !propia && (self.ocupados.contains_key(n) || self.m.globales[f as usize].contains(n)) { envuelve = Some(n.clone()) } else { ocupa = Some(n.clone()); *self.ocupados.entry(n.clone()).or_default() += 1 }
        }
        match gen_ {
            None => { self.cuerpo(real, &mut ma2); self.escribe_defectos(real, &ma2, &mut def) }
            Some((g, en, n)) => {
                self.nombrar(real, &mut ma2);
                if let Ok(c) = &m.funs[real as usize].cuerpo { ma2.base = self.sangria; self.lista(&c[..n], &mut ma2, real) }
                // El interior ve los mismos parámetros y, como padre, el ámbito de la envoltura.
                let mut ma3 = self.marco(g, None);
                ma3.env = match en { Ambito::Local(i) => ma2.locales.get(i as usize).cloned().flatten(), Ambito::Padre(k) => sube(&ma2.env, k), _ => None };
                ma3.params = ma2.params.clone();
                ma3.resto = ma2.resto;
                ma3.asincrona = asin.is_some() && !doble;
                self.pila.push(g);
                self.cuerpo(g, &mut ma3);
                self.escribe_defectos(g, &ma3, &mut def);
                self.pila.pop();
                ma2.params = ma3.params;
                ma2.nparams = ma2.nparams.max(ma3.nparams);
                if ma3.resto.is_some() { ma2.resto = ma3.resto }
                ma2.propios.extend(ma3.propios);
            }
        }
        self.sangria -= 1;
        let cuerpo = self.sal.split_off(ini);
        self.pila.pop();
        // Parámetros.
        let mut ps: Vec<String> = vec![];
        let formales = if asin.is_some() || gen_.is_some() { fun.nparam.max(m.funs[real as usize].nparam) } else { fun.nparam };
        for (i, p) in ma2.params.iter().enumerate() {
            if ma2.resto == Some(i as u32) { ps.push(format!("...{p}")); break }
            if let Some(d) = def.get(&(i as u32)) && !directiva { ps.push(format!("{p} = {d}")); continue }
            // Un parámetro que no cuenta en `length` tiene valor por defecto o viene detrás de otro que lo tiene.
            ps.push(if i as u32 >= formales && !directiva && ma2.resto.is_none() { format!("{p} = undefined") } else { p.clone() });
        }
        let ps = ps.join(", ");
        let est = if gen_.is_none() && asin.is_none() && fun.cede { "*" } else if gen_.is_some() && (asin.is_none() || doble) { "*" } else { "" };
        let est = if fun.nat.as_ref().is_some_and(|n| n.gen_) { "*" } else { est };
        let asy = if asin.is_some() || fun.nat.as_ref().is_some_and(|n| n.asinc) { "async " } else { "" };
        let (mut dir, mut pre) = (String::new(), String::new());
        if directiva { for (i, p) in ma2.params.iter().enumerate() { if let Some(d) = def.get(&(i as u32)) { pre.push_str(&format!("\n{}if ({p} === undefined) {p} = {d};", "  ".repeat(self.sangria + 1))) } } }
        if directiva { dir = format!("\n{}\"use strict\";", "  ".repeat(self.sangria + 1)) }
        let cierre = if cuerpo.is_empty() && dir.is_empty() && pre.is_empty() { "{}".to_string() } else { format!("{{{dir}{pre}{cuerpo}\n{}}}", "  ".repeat(self.sangria)) };
        let t = match forma {
            Forma::Miembro(k, pre) => if pre.is_empty() { format!("{asy}{est}{k}({ps}) {cierre}") } else { format!("{pre} {k}({ps}) {cierre}") },
            Forma::Declaracion => format!("{asy}function{est} {}({ps}) {cierre}", nombre.clone().or_else(|| identificador(&fun.nombre)).unwrap_or_default()),
            Forma::Expresion if flecha => {
                // `(x) => { return e }` se abrevia.
                let c = cuerpo.trim();
                let corto = c.strip_prefix("return ").and_then(|c| c.strip_suffix(';')).filter(|c| dir.is_empty() && !c.starts_with('{') && !c.contains('\n') && m.funs[real as usize].cuerpo.as_ref().is_ok_and(|b| b.iter().filter(|s| !matches!(s, St::Ambito(_))).count() == 1) && gen_.is_none());
                let base = match corto { Some(c) => format!("{asy}({ps}) => {c}"), None => format!("{asy}({ps}) => {cierre}") };
                format!("({base})")
            }
            Forma::Expresion => {
                let n = if envuelve.is_some() { String::new() } else { nombre.clone().unwrap_or_default() };
                // Los métodos no se pueden usar con `new`: se conserva escribiéndolos como tales.
                format!("{asy}function{est}{}{n}({ps}) {cierre}", if n.is_empty() || !est.is_empty() && n.is_empty() { "" } else { " " })
            }
        };
        self.sal.push_str(&t);
        self.suelta(&ma2.propios);
        if let Some(n) = ocupa { self.suelta(&[n]) }
    }

    /// Función como valor: conserva el nombre que tendría y no toma otro del sitio donde se asigna.
    fn func_valor(&mut self, f: u32, en: &Ex, ma: &Marco, destino: Option<&str>) {
        let Some(fun) = self.m.funs.get(f as usize) else { self.sal.push_str("undefined"); return };
        let nombre = String::from_utf16(&fun.nombre).unwrap_or_default();
        let nombre = if nombre.starts_with("?anon") { String::new() } else { nombre };
        let (este, args) = self.propias(f);
        let flecha = if let Some(n) = &fun.nat { n.flecha } else { fun.tipo == Tipo::Metodo && !este && !args && self.generadora(f).is_none() };
        if fun.nat.as_ref().is_some_and(|n| n.propia) && nombrable(&fun.nombre).is_some() && fun.tipo != Tipo::Metodo { self.func(f, en, ma, Forma::Expresion); return }
        if destino == Some(&nombre) && (flecha || self.ocupados.contains_key(&nombre)) { self.func(f, en, ma, Forma::Expresion); return }
        let id = nombrable(&fun.nombre);
        let propio = id.as_ref().is_some_and(|n| !flecha && !self.ocupados.contains_key(n) && !self.m.globales[f as usize].contains(n));
        if nombre.is_empty() {
            if destino.is_some() { self.sal.push_str("(0, "); self.func(f, en, ma, Forma::Expresion); self.sal.push(')') } else { self.func(f, en, ma, Forma::Expresion) }
        } else if propio && fun.tipo != Tipo::Metodo { self.func(f, en, ma, Forma::Expresion) }
        else {
            // `{ nombre: function () {} }.nombre` da el nombre sin crear ninguna variable.
            let k = clave(&fun.nombre);
            let acc = match identificador(&fun.nombre) { Some(n) => format!(".{n}"), None => format!("[{}]", comillas(&fun.nombre)) };
            if fun.tipo == Tipo::Metodo && !flecha { self.sal.push_str("({ "); self.func(f, en, ma, Forma::Miembro(k, "")); }
            else { self.sal.push_str(&format!("({{ {k}: ")); self.func(f, en, ma, Forma::Expresion); }
            self.sal.push_str(&format!(" }}){acc}"));
        }
    }

    // ---- Sentencias ------------------------------------------------------------------------------------------

    fn lista(&mut self, l: &[St], ma: &mut Marco, f: u32) {
        let mut i = 0;
        // Al principio del programa, `var f; f = function f() {}` es una declaración de función.
        let mut hechas: FxHashSet<usize> = FxHashSet::default();
        if ma.global && self.sangria == 0 {
            let mut fs: Vec<(usize, String)> = vec![];
            for (k, s) in l.iter().enumerate() {
                match s {
                    St::Ambito(_) | St::Ex(Ex::Ayuda(Ay::SinIniciar, _)) => {}
                    St::Ex(Ex::Asigna(a, b)) if let (Ex::Prop(o, p), Ex::Func(g, _)) = (&**a, &**b) && **o == Ex::ObjGlobal && let Ex::Str(p) = &**p => {
                        if let Some(n) = self.global_prop(&Ex::Str(p.clone())) && self.m.funs.get(*g as usize).is_some_and(|f| f.nombre == *p && f.tipo != Tipo::Metodo || self.generadora(*g).is_some() || self.asincrona(*g).is_some()) { fs.push((k, n)) }
                    }
                    _ => break,
                }
            }
            for (k, s) in l.iter().enumerate() {
                if let St::Ex(Ex::Ayuda(Ay::SinIniciar, v)) = s && let Some(Ex::Str(n)) = v.first() && let Some(n) = identificador(n) && fs.iter().any(|f| f.1 == n) { hechas.insert(k); }
            }
            for (k, _) in &fs { if let St::Ex(Ex::Asigna(_, b)) = &l[*k] && let Ex::Func(g, en) = &**b { hechas.insert(*k); self.linea(); self.func(*g, en, ma, Forma::Declaracion) } }
        }
        while i < l.len() {
            if hechas.contains(&i) { i += 1; continue }
            // Las declaraciones sin valor seguidas van juntas.
            if let St::Decl(_, a, None) = &l[i] {
                let mut v = vec![a];
                while let Some(St::Decl(_, a, None)) = l.get(i + 1) { v.push(a); i += 1 }
                self.linea();
                self.sal.push_str("let ");
                for (k, a) in v.into_iter().enumerate() { if k > 0 { self.sal.push_str(", ") } self.ex(a, 0, ma) }
                self.sal.push(';');
            } else if !matches!(l[i], St::Ambito(_)) { self.linea(); self.sent(&l[i], ma, f) }
            i += 1;
        }
    }

    fn bloque(&mut self, l: &[St], ma: &mut Marco, f: u32) {
        self.sal.push('{');
        self.sangria += 1;
        let n = self.sal.len();
        self.lista(l, ma, f);
        self.sangria -= 1;
        if self.sal.len() > n { self.linea() }
        self.sal.push('}');
    }

    fn etiqueta(&mut self, e: Option<Eti>, cu: &[St], ma: &mut Marco, bucle: bool) {
        // Solo hace falta si algún salto cruza otro bucle o `switch`.
        fn cruza(l: &[St], e: Eti, bucle: bool, dentro_b: bool, dentro_s: bool) -> bool {
            l.iter().any(|s| match s {
                St::Rompe(Some(x)) => *x == e && (!bucle || dentro_b || dentro_s),
                St::Sigue(Some(x)) => *x == e && dentro_b,
                s => {
                    let (b, q) = (dentro_b || matches!(s, St::Bucle(..) | St::Cada(..)), dentro_s || matches!(s, St::Elige(..)));
                    let mut r = false;
                    s.listas(&mut |l| r |= cruza(l, e, bucle, b, q));
                    r
                }
            })
        }
        if let Some(x) = e && cruza(cu, x, bucle, false, false) {
            let n = (1..).map(|i| if i == 1 { "fuera".to_string() } else { format!("fuera{i}") }).find(|n| !ma.etiquetas.values().any(|v| v == n)).unwrap_or_default();
            self.sal.push_str(&n);
            self.sal.push_str(": ");
            ma.etiquetas.insert(x, n);
        }
    }

    fn salto(&mut self, que: &str, e: Option<Eti>, ma: &Marco) {
        self.sal.push_str(que);
        if let Some(e) = e && let Some(n) = ma.etiquetas.get(&e) { self.sal.push(' '); self.sal.push_str(n) }
        self.sal.push(';');
    }

    fn sent(&mut self, s: &St, ma: &mut Marco, f: u32) {
        // Nadie llama a `return()` en la generadora de una función asíncrona.
        if ma.asincrona && matches!(s, St::Nota(n) if n.starts_with("Aviso: si se abandona")) { return }
        let m = self.m;
        match s {
            St::Ex(Ex::Ayuda(Ay::SinIniciar, v)) if !v.is_empty() => {
                if let Some(Ex::Str(n)) = v.first() { match identificador(n) { Some(n) => { self.sal.push_str("var "); self.sal.push_str(&n) } None => { self.sal.push_str("globalThis["); self.sal.push_str(&comillas(n)); self.sal.push_str("] = undefined") } } }
                self.sal.push(';');
            }
            St::Ex(e) => {
                let e = if let Ex::Ayuda(Ay::Valor, v) = e && let [x] = &v[..] { x } else { e };
                let n = self.sal.len();
                self.ex(e, 0, ma);
                // No puede empezar como un bloque, una declaración o una directiva.
                let t = &self.sal[n..];
                if t.starts_with('{') || t.starts_with("function") || t.starts_with("async function") || t.starts_with("class") || t.starts_with("let[") || t.starts_with('"') { self.sal.insert(n, '('); self.sal.push(')') }
                self.sal.push(';');
            }
            St::Ambito(_) => {}
            St::Decl(k, a, b) => {
                if let Some(Ex::Func(g, en)) = b && *k && self.sangria_raiz(ma) && let Some(fu) = m.funs.get(*g as usize) && fu.tipo != Tipo::Metodo {
                    let n = self.nombre_de(a, ma);
                    if n.is_some() && n == nombrable(&fu.nombre) { self.func(*g, en, ma, Forma::Declaracion); return }
                }
                if let Some(Ex::Clase(c)) = b && let Some(n) = nombrable(&c.nombre) && self.nombre_de(a, ma).as_ref() == Some(&n) { self.clase(c, ma, true); return }
                self.sal.push_str(if *k && b.is_some() { "const " } else { "let " });
                let n = self.nombre_de(a, ma);
                self.ex(a, 0, ma);
                if let Some(b) = b { self.sal.push_str(" = "); self.valor(b, n.as_deref(), ma) }
                self.sal.push(';');
            }
            St::Cada(e, de, a, b, cu) => {
                self.etiqueta(*e, cu, ma, true);
                let b = if let Ex::Ayuda(Ay::IteradorA, o) = b { self.sal.push_str("for await ("); &o[0] } else { self.sal.push_str("for ("); b };
                if let Ex::Var(v) = a && m.decl[f as usize].cabecera.contains(v) { self.sal.push_str(if m.decl[f as usize].constantes.contains(&Cosa::Var(*v)) { "const " } else { "let " }) }
                self.ex(a, 20, ma);
                self.sal.push_str(if *de { " of " } else { " in " });
                self.ex(b, 2, ma);
                self.sal.push_str(") ");
                self.bloque(cu, ma, f);
            }
            St::Si(c, a, b) => {
                self.sal.push_str("if (");
                self.ex(c, 0, ma);
                self.sal.push_str(") ");
                self.bloque(a, ma, f);
                if !b.is_empty() {
                    self.sal.push_str(" else ");
                    if let [s @ St::Si(..)] = &b[..] { self.sent(s, ma, f) } else { self.bloque(b, ma, f) }
                }
            }
            St::Bucle(e, k, cu) => {
                self.etiqueta(*e, cu, ma, true);
                match k {
                    Clase_::Siempre => { self.sal.push_str("while (true) "); self.bloque(cu, ma, f) }
                    Clase_::Mientras(c) => { self.sal.push_str("while ("); self.ex(c, 0, ma); self.sal.push_str(") "); self.bloque(cu, ma, f) }
                    Clase_::Hasta(c) => { self.sal.push_str("do "); self.bloque(cu, ma, f); self.sal.push_str(" while ("); self.ex(c, 0, ma); self.sal.push_str(");") }
                    Clase_::Para(i, c, p) => {
                        self.sal.push_str("for (");
                        if let Some(i) = i && let St::Ex(x) = &**i {
                            if let Ex::Asigna(a, _) = x && let Ex::Var(v) = **a && m.decl[f as usize].cabecera.contains(&v) { self.sal.push_str("let ") }
                            let n = self.sal.len();
                            self.ex(x, 0, ma);
                            // `in` no puede aparecer suelto en la cabecera.
                            if self.sal[n..].contains(" in ") { let t = self.sal.split_off(n); match t.split_once(" = ") { Some((a, b)) => self.sal.push_str(&format!("{a} = ({b})")), None => self.sal.push_str(&format!("({t})")) } }
                        }
                        self.sal.push(';');
                        if let Some(c) = c { self.sal.push(' '); self.ex(c, 0, ma) }
                        self.sal.push(';');
                        if let Some(p) = p { self.sal.push(' '); self.ex(p, 0, ma) }
                        self.sal.push_str(") ");
                        self.bloque(cu, ma, f);
                    }
                }
            }
            St::Bloque(e, cu) => { self.etiqueta(Some(*e), cu, ma, false); self.bloque(cu, ma, f) }
            St::Rompe(e) => self.salto("break", *e, ma),
            St::Sigue(e) => self.salto("continue", *e, ma),
            St::Ret(None) => self.sal.push_str("return;"),
            St::Ret(Some(e)) => { self.sal.push_str("return "); self.ex(e, 0, ma); self.sal.push(';') }
            St::Lanza(e) => { self.sal.push_str("throw "); self.ex(e, 0, ma); self.sal.push(';') }
            St::Intenta(a, b, c) => {
                self.sal.push_str("try ");
                self.bloque(a, ma, f);
                if let Some((p, b)) = b {
                    let usa = p.is_some_and(|p| { let mut u = false; for s in b { s.todas(&mut |e| u |= *e == Ex::Var(p)) } u });
                    self.sal.push_str(" catch ");
                    if let Some(p) = p && usa { let n = ma.vars.get(p).cloned().unwrap_or_default(); self.sal.push_str(&format!("({n}) ")) }
                    self.bloque(b, ma, f);
                }
                if let Some(c) = c { self.sal.push_str(" finally "); self.bloque(c, ma, f) }
            }
            St::Elige(e, d, c) => {
                self.etiqueta(*e, &[], ma, true);
                self.sal.push_str("switch (");
                self.ex(d, 0, ma);
                self.sal.push_str(") {");
                self.sangria += 1;
                for (k, (v, cu)) in c.iter().enumerate() {
                    for x in v {
                        self.linea();
                        match x { Some(x) => { self.sal.push_str("case "); self.ex(x, 0, ma); self.sal.push(':') } None => self.sal.push_str("default:") }
                    }
                    if cu.is_empty() && k + 1 == c.len() { continue }
                    let llaves = cu.iter().any(|s| matches!(s, St::Decl(..)));
                    if llaves { self.sal.push_str(" {") }
                    self.sangria += 1;
                    self.lista(cu, ma, f);
                    if !matches!(cu.last(), Some(St::Ret(_) | St::Lanza(_) | St::Rompe(_) | St::Sigue(_))) { self.linea(); self.sal.push_str("break;") }
                    self.sangria -= 1;
                    if llaves { self.linea(); self.sal.push('}') }
                }
                self.sangria -= 1;
                self.linea();
                self.sal.push('}');
            }
            St::Nota(t) => { self.sal.push_str("/* "); self.sal.push_str(&t.replace("*/", "* /")); self.sal.push_str(" */") }
            St::Depura => self.sal.push_str("debugger;"),
        }
    }

    /// ¿Se está escribiendo directamente en el cuerpo de la función (no en un bloque)?
    fn sangria_raiz(&self, ma: &Marco) -> bool { self.sangria == ma.base }

    fn nombre_de(&mut self, a: &Ex, ma: &Marco) -> Option<String> {
        match a { Ex::Var(v) => ma.vars.get(v).cloned(), Ex::Casilla(a, s) => Some(self.casilla(ma, *a, *s)), Ex::Global(n) => identificador(n), _ => None }
    }

    /// Valor que se asigna a algo con nombre.
    fn valor(&mut self, e: &Ex, destino: Option<&str>, ma: &Marco) {
        match e { Ex::Func(g, en) => self.func_valor(*g, en, ma, destino), Ex::Clase(c) => self.clase(c, ma, destino.is_some_and(|d| cad(d) == c.nombre)), e => self.ex(e, 2, ma) }
    }

    // ---- Expresiones -----------------------------------------------------------------------------------------

    fn ayuda(&mut self, a: Ay) -> &'static str { self.usadas.insert(a); ayudas::texto(a).0 }

    fn args(&mut self, v: &[Ex], ma: &Marco) {
        self.sal.push('(');
        for (i, e) in v.iter().enumerate() { if i > 0 { self.sal.push_str(", ") } self.valor(e, None, ma) }
        self.sal.push(')');
    }

    fn acceso(&mut self, p: &Ex, ma: &Marco) {
        let id = match p { Ex::Casilla(a, s) => Some(self.casilla(ma, *a, *s)).filter(|n| n.starts_with('#')), Ex::Str(s) => identificador(s), Ex::Lit(s) => Some(s.to_string()), _ => None };
        match id { Some(n) => { self.sal.push('.'); self.sal.push_str(&n) } None => { self.sal.push('['); self.ex(p, 0, ma); self.sal.push(']') } }
    }

    fn global_prop(&mut self, p: &Ex) -> Option<String> {
        if let Ex::Str(s) = p && let Some(n) = identificador(s) && self.declaradas_globales.contains(&n) && !self.ocupados.contains_key(&n) { Some(n) } else { None }
    }

    /// Escribe `e` en un hueco que exige precedencia `min` (0 coma, 2 asignación … 17 unaria, 19 llamada, 20 primaria).
    fn ex(&mut self, e: &Ex, min: u8, ma: &Marco) {
        let p = prec(e);
        let par = p < min;
        if par { self.sal.push('(') }
        self.ex1(e, ma);
        if par { self.sal.push(')') }
    }

    fn ex1(&mut self, e: &Ex, ma: &Marco) {
        match e {
            Ex::Num(Real(n)) => self.sal.push_str(&numero(*n)),
            Ex::Str(s) => self.sal.push_str(&comillas(s)),
            Ex::Lit(s) => self.sal.push_str(&comillas(&cad(s))),
            Ex::Bool(b) => self.sal.push_str(if *b { "true" } else { "false" }),
            Ex::Nulo => self.sal.push_str("null"),
            Ex::Indef => self.sal.push_str("undefined"),
            Ex::BigInt(b) => { self.sal.push_str(b); self.sal.push('n') }
            Ex::Regex(a, b) => self.regex(a, b),
            Ex::Vacio => { let n = self.ayuda(Ay::SinIniciar); self.sal.push_str(n) }
            Ex::Var(v) => { let n = ma.vars.get(v).cloned().unwrap_or_else(|| format!("v{v}")); self.sal.push_str(&n) }
            Ex::Casilla(a, s) => { let n = self.casilla(ma, *a, *s); self.sal.push_str(&n) }
            Ex::CasillaDe(..) | Ex::AmbitoDe(..) | Ex::Entorno(_) => { self.notas.push(format!("función {}: ámbito de cierres sin resolver", ma.f)); self.sal.push_str("undefined /* ámbito sin resolver */") }
            Ex::ObjGlobal => self.sal.push_str("globalThis"),
            Ex::Global(n) => match identificador(n) { Some(n) => self.sal.push_str(&n), None => { self.sal.push_str("globalThis["); self.sal.push_str(&comillas(n)); self.sal.push(']') } },
            Ex::Este => self.sal.push_str("this"),
            Ex::Args => self.sal.push_str("arguments"),
            Ex::NewTarget => self.sal.push_str("new.target"),
            Ex::Param(n) => match ma.params.get(*n as usize) { Some(p) if ma.resto.is_none_or(|r| *n < r) => { let p = p.clone(); self.sal.push_str(&p) } _ => self.sal.push_str(&format!("arguments[{n}]")) },
            Ex::Resto(n) => match ma.params.get(*n as usize) { Some(p) if ma.resto == Some(*n) => { let p = p.clone(); self.sal.push_str(&p) } _ => self.sal.push_str(&format!("[...arguments].slice({n})")) },
            Ex::Capturada => self.sal.push_str("undefined /* excepción */"),
            Ex::Un(o, a) => {
                let s = match o { Uni::Neg => "-", Uni::Mas => "+", Uni::No => "!", Uni::NoBit => "~", Uni::Typeof => "typeof ", Uni::Delete => "delete " };
                self.sal.push_str(s);
                let n = self.sal.len();
                self.ex(a, 17, ma);
                if matches!(o, Uni::Neg | Uni::Mas) && self.sal[n..].starts_with(['-', '+']) { self.sal.insert(n, ' ') }
            }
            Ex::Bin(o, a, b) => {
                let (s, p) = binario(*o);
                // `**` asocia por la derecha y no admite un operando izquierdo con signo.
                let (i, d) = if *o == Bin::Exp { (18, p) } else { (p, p + 1) };
                self.ex(a, i, ma);
                self.sal.push(' '); self.sal.push_str(s); self.sal.push(' ');
                self.ex(b, d, ma);
            }
            Ex::Log(o, a, b) => {
                let (s, p) = match o { Log::Y => ("&&", 5), Log::O => ("||", 4), Log::Nulo => ("??", 4) };
                // `??` no se puede mezclar con `&&` y `||` sin paréntesis.
                let mezcla = |x: &Ex| matches!(x, Ex::Log(q, ..) if (*q == Log::Nulo) != (*o == Log::Nulo));
                self.ex(a, if mezcla(a) { 20 } else { p }, ma);
                self.sal.push(' '); self.sal.push_str(s); self.sal.push(' ');
                self.ex(b, if mezcla(b) { 20 } else if matches!(&**b, Ex::Log(q, ..) if q == o) { p } else { p + 1 }, ma);
            }
            Ex::Cond(a, b, c) => { self.ex(a, 4, ma); self.sal.push_str(" ? "); self.ex(b, 2, ma); self.sal.push_str(" : "); self.ex(c, 2, ma) }
            Ex::Prop(o, k) => {
                if **o == Ex::ObjGlobal && let Some(n) = self.global_prop(k) { self.sal.push_str(&n); return }
                if matches!(**o, Ex::Num(_)) { self.sal.push('('); self.ex(o, 0, ma); self.sal.push(')') } else { self.ex(o, 19, ma) }
                self.acceso(k, ma);
            }
            Ex::Llama(f, v) => {
                if let Ex::Interna(n) = **f { if let Some(p) = n.strip_prefix('$') { self.interna(p); self.args(v, ma); return } }
                // `(0, f)()` con una global corriente es `f()`.
                let f = match &**f { Ex::Coma(c) => match &c[..] { [_, p @ Ex::Prop(o, k)] if **o == Ex::ObjGlobal && self.global_prop(k).is_some() => p, _ => &**f }, f => f };
                if matches!(f, Ex::Func(..)) { self.sal.push('('); self.ex(f, 0, ma); self.sal.push(')') } else { self.ex(f, 19, ma) }
                self.args(v, ma);
            }
            Ex::LlamaCon(f, t, v) => {
                if matches!(**f, Ex::Func(..)) { self.sal.push('('); self.ex(f, 0, ma); self.sal.push(')') } else { self.ex(f, 19, ma) }
                self.sal.push_str(".call(");
                self.ex(t, 2, ma);
                for x in v { self.sal.push_str(", "); self.valor(x, None, ma) }
                self.sal.push(')');
            }
            Ex::Nuevo(f, v) => {
                self.sal.push_str("new ");
                let mut ll = false;
                f.cada(&mut |e| ll |= !matches!(e, Ex::Var(_) | Ex::Casilla(..) | Ex::Global(_) | Ex::Str(_) | Ex::Prop(..) | Ex::ObjGlobal | Ex::Lit(_) | Ex::Param(_) | Ex::Este));
                if ll { self.sal.push('('); self.ex(f, 0, ma); self.sal.push(')') } else { self.ex(f, 19, ma) }
                self.args(v, ma);
            }
            Ex::Super(v) => { self.sal.push_str("super"); self.args(v, ma) }
            Ex::SuperProp(k) => { self.sal.push_str("super"); self.acceso(k, ma) }
            Ex::Expande(a) => { self.sal.push_str("..."); self.ex(a, 2, ma) }
            Ex::Matriz(v) => {
                self.sal.push('[');
                for (i, x) in v.iter().enumerate() {
                    if i > 0 { self.sal.push_str(if *x == Ex::Vacio { "," } else { ", " }) }
                    if *x != Ex::Vacio { self.valor(x, None, ma) }
                }
                if v.last() == Some(&Ex::Vacio) { self.sal.push(',') }
                self.sal.push(']');
            }
            Ex::Objeto(v) => self.objeto(v, ma),
            Ex::Func(g, en) => self.func_valor(*g, en, ma, None),
            Ex::Plantilla(q, v) => {
                self.sal.push('`');
                for (i, t) in q.iter().enumerate() {
                    let c = comillas(t);
                    let c = c[1..c.len() - 1].replace("\\\"", "\"").replace('`', "\\`").replace("${", "\\${");
                    self.sal.push_str(&c);
                    if let Some(x) = v.get(i) { self.sal.push_str("${"); self.ex(x, 0, ma); self.sal.push('}') }
                }
                self.sal.push('`');
            }
            Ex::Asigna(a, b) => { let n = self.nombre_de(a, ma).filter(|_| !matches!(**a, Ex::Prop(..))); self.ex(a, 18, ma); self.sal.push_str(" = "); self.valor(b, n.as_deref(), ma) }
            Ex::AsignaOp(o, a, b) => { self.ex(a, 18, ma); self.sal.push(' '); self.sal.push_str(binario(*o).0); self.sal.push_str("= "); self.ex(b, 2, ma) }
            Ex::Paso(m, pre, a) => { let s = if *m { "++" } else { "--" }; if *pre { self.sal.push_str(s) } self.ex(a, 18, ma); if !*pre { self.sal.push_str(s) } }
            Ex::Ayuda(k, v) => self.ayudante(*k, v, ma),
            Ex::Interna("%fn") => { let n = self.m.funs.get(ma.f as usize).and_then(|f| nombrable(&f.nombre)); match n { Some(n) => self.sal.push_str(&n), None => { self.notas.push(format!("función {}: se nombra a sí misma y no tiene nombre", ma.f)); self.sal.push_str("undefined /* la propia función */") } } }
            Ex::Interna(n) => match n.strip_prefix('$') { Some(p) => self.interna(p), None => self.sal.push_str(n) },
            Ex::Yield(a) => { self.sal.push_str(if ma.asincrona { "await" } else { "yield" }); if **a != Ex::Indef || ma.asincrona { self.sal.push(' '); self.ex(a, if ma.asincrona { 17 } else { 2 }, ma) } }
            Ex::YieldDe(a) => { self.sal.push_str("yield* "); self.ex(a, 2, ma) }
            Ex::Await(a) => { self.sal.push_str("await "); self.ex(a, 17, ma) }
            Ex::Coma(v) => { self.sal.push('('); for (i, x) in v.iter().enumerate() { if i > 0 { self.sal.push_str(", ") } self.ex(x, 2, ma) } self.sal.push(')') }
            Ex::Clase(c) => self.clase(c, ma, false),
        }
    }

    fn interna(&mut self, p: &'static str) {
        match p {
            "spawnAsync" => { let n = self.ayuda(Ay::Asincrona); self.sal.push_str(n) }
            "modulo" => self.sal.push_str("$modulo"),
            "HermesInternal" | "HermesInternal.concat" => self.sal.push_str(p),
            _ => { self.notas.push(format!("función interna de Hermes «{p}» usada como valor: sin equivalente")); self.sal.push_str(&format!("HermesInternal.{p}")) }
        }
    }

    fn ayudante(&mut self, k: Ay, v: &[Ex], ma: &Marco) {
        match (k, v) {
            (Ay::NoVacio, [x, ..]) if self.nativa(x, ma) => self.ex(x, 19, ma),
            (Ay::Padre, [o]) => { self.sal.push_str("Object.getPrototypeOf("); self.ex(o, 2, ma); self.sal.push(')') }
            (Ay::Prototipo, [o]) => { self.ex(o, 19, ma); self.sal.push_str(".prototype") }
            (Ay::LeeCon, [o, p, t]) => { self.sal.push_str("Reflect.get("); self.ex(o, 2, ma); self.sal.push_str(", "); self.ex(p, 2, ma); self.sal.push_str(", "); self.ex(t, 2, ma); self.sal.push(')') }
            (Ay::PonCon, [o, p, x, t]) => { self.sal.push_str("Reflect.set("); for (i, e) in [o, p, x, t].into_iter().enumerate() { if i > 0 { self.sal.push_str(", ") } self.ex(e, 2, ma) } self.sal.push(')') }
            (Ay::Construye, [f, nt, a @ ..]) => {
                self.sal.push_str("Reflect.construct("); self.ex(f, 2, ma); self.sal.push_str(", [");
                for (i, e) in a.iter().enumerate() { if i > 0 { self.sal.push_str(", ") } self.valor(e, None, ma) }
                self.sal.push_str("], "); self.ex(nt, 2, ma); self.sal.push(')');
            }
            (k, v) => {
                let n = self.ayuda(k);
                if n.is_empty() { self.notas.push(format!("función {}: operación interna {k:?} sin escribir", ma.f)); self.sal.push_str("undefined /* operación interna */"); return }
                self.sal.push_str(n);
                // El nombre lo lleva la clave, como en un literal.
                self.args(v, ma);
            }
        }
    }

    /// ¿Falla por sí sola si aún no tiene valor?
    fn nativa(&self, x: &Ex, ma: &Marco) -> bool {
        match x { Ex::Var(v) => self.m.decl.get(ma.f as usize).is_some_and(|d| d.nativas.contains(&Cosa::Var(*v))), Ex::Casilla(a, s) => Self::env_de(ma, *a).is_some_and(|e| e.nativas.borrow().contains(s)), _ => false }
    }

    /// `con_nombre`: donde se escribe ya le da su nombre o lo declara.
    fn clase(&mut self, c: &Clase, ma: &Marco, con_nombre: bool) {
        let m = self.m;
        let id = nombrable(&c.nombre);
        let envuelve = id.is_none() && !c.nombre.is_empty() && !con_nombre;
        if envuelve { self.sal.push_str(&format!("({{ {}: ", comillas(&c.nombre))) }
        self.sal.push_str("class");
        if let Some(n) = &id { self.sal.push(' '); self.sal.push_str(n) }
        if let Some(b) = &c.base { self.sal.push_str(" extends "); self.ex(b, 19, ma) }
        self.sal.push_str(" {");
        self.clases += 1;
        self.sangria += 1;
        let ini = self.sal.len();
        if let Some(Ex::Func(g, en)) = &c.constructor {
            if m.funs.get(*g as usize).is_some_and(|f| f.nat.as_ref().is_some_and(|n| n.defecto)) { self.escritas.insert(*g); }
            else { self.linea(); self.func(*g, en, ma, Forma::Miembro("constructor".into(), "")) }
        }
        let mut campos = [c.campos.as_ref().map(|x| self.campos(x, false, ma)).unwrap_or_default(), c.estaticos.as_ref().map(|x| self.campos(x, true, ma)).unwrap_or_default()];
        for (est, x) in &c.miembros {
            if let Miembro::Campo(s, k) = x {
                // El orden en que se calculan las claves es el del original: antes van los campos que lo preceden.
                let k = self.clave_ex(k, ma);
                match campos.iter().position(|c| c.iter().any(|x| x.0 == Some(*s))) {
                    Some(q) => {
                        let n = campos[q].iter().position(|x| x.0 == Some(*s)).unwrap_or(0);
                        for (j, (_, t)) in campos[q].drain(..=n).enumerate().collect::<Vec<_>>() { self.linea(); if j == n { self.sal.push_str(&if q == 1 { format!("static {k}{t}") } else { format!("{k}{t}") }) } else { self.sal.push_str(&t) } }
                    }
                    None => { self.linea(); self.sal.push_str(&format!("{k}; /* valor sin recuperar */")); self.notas.push(format!("función {}: campo de clase sin valor recuperado", ma.f)) }
                }
                continue;
            }
            self.linea();
            if *est { self.sal.push_str("static ") }
            let (k, f, pre) = match x { Miembro::Valor(k, f) => (k, f, ""), Miembro::Get(k, f) => (k, f, "get"), Miembro::Set(k, f) => (k, f, "set"), _ => continue };
            let k = self.clave_ex(k, ma);
            if let Ex::Func(g, en) = f { self.func(*g, en, ma, Forma::Miembro(k, pre)) }
        }
        for (_, t) in campos.into_iter().flatten() { self.linea(); self.sal.push_str(&t) }
        self.clases -= 1;
        self.sangria -= 1;
        if self.sal.len() > ini { self.linea() }
        self.sal.push('}');
        if envuelve { self.sal.push_str(&format!(" }})[{}]", comillas(&c.nombre))) }
    }

    /// Campos que rellena un inicializador, ya escritos; los de clave calculada, con su casilla y sin la clave.
    fn campos(&mut self, x: &Ex, est: bool, ma: &Marco) -> Vec<(Option<u32>, String)> {
        let m = self.m;
        let Ex::Func(g, en) = x else { return vec![] };
        let Some(fun) = m.funs.get(*g as usize) else { return vec![] };
        self.escritas.insert(*g);
        let env = match **en { Ex::Entorno(a) => Self::env_de(ma, a), _ => None };
        let l = match &fun.cuerpo { Ok(l) => l, Err((e, _)) => {
            self.notas.push(format!("función {g}: campos de clase sin recuperar: {e}"));
            return vec![(None, format!("static {{ throw new Error({}); }}", comillas(&cad(&format!("campos sin recuperar: {e}")))))];
        } };
        let mut ma2 = self.marco(*g, env);
        self.pila.push(*g);
        self.nombrar(*g, &mut ma2);
        ma2.base = self.sangria;
        let mut r = vec![];
        let mut antes: Vec<St> = vec![];
        let mut declaradas: Vec<Ex> = vec![];
        let ini = self.sal.len();
        let mut mal = false;
        let l = match l.last() { Some(St::Ret(None | Some(Ex::Indef))) => &l[..l.len() - 1], _ => &l[..] };
        for s in l {
            if matches!(s, St::Ambito(_)) { continue }
            // Lo que se declaró para un campo no se ve desde otro.
            s.todas(&mut |e| mal |= declaradas.contains(e));
            let St::Ex(Ex::Ayuda(Ay::Define, a)) = s else { antes.push(s.clone()); continue };
            if a[0] != Ex::Este { antes.push(s.clone()); continue }
            let listo = |antes: &mut Vec<St>, d: &mut Vec<Ex>| { for s in antes.iter() { if let St::Decl(_, a, _) = s { d.push(a.clone()) } } std::mem::take(antes) };
            if est && !antes.is_empty() {
                let mut usa = false;
                for s in &antes { if let St::Decl(_, d, _) = s { a[2].cada(&mut |e| usa |= e == d) } }
                if !usa { let b = listo(&mut antes, &mut declaradas); self.sal.push_str("static "); self.bloque(&b, &mut ma2, *g); r.push((None, self.sal.split_off(ini))) }
            }
            let (slot, k) = match &a[1] {
                Ex::Casilla(q, s) => { let n = self.casilla(&ma2, *q, *s); if n.starts_with('#') { (None, n) } else { (Some(*s), String::new()) } }
                k => (None, self.clave_ex(k, &ma2)),
            };
            let nombre = match &a[1] { Ex::Str(s) => String::from_utf16_lossy(s), _ => k.clone() };
            if est && slot.is_none() { self.sal.push_str("static ") }
            self.sal.push_str(&k);
            if !antes.is_empty() {
                let mut b = listo(&mut antes, &mut declaradas);
                b.push(St::Ret(Some(a[2].clone())));
                self.sal.push_str(" = (() => ");
                self.bloque(&b, &mut ma2, *g);
                self.sal.push_str(")()");
            } else if a[2] != Ex::Indef { self.sal.push_str(" = "); self.valor(&a[2], Some(&nombre), &ma2) }
            self.sal.push(';');
            r.push((slot, self.sal.split_off(ini)));
        }
        if !antes.is_empty() {
            if est { self.sal.push_str("static "); self.bloque(&antes, &mut ma2, *g); r.push((None, self.sal.split_off(ini))) } else { mal = true }
        }
        self.pila.pop();
        self.suelta(&ma2.propios);
        if mal { self.notas.push(format!("función {g}: los campos de una clase comparten variables que aquí no se pueden colocar")); r.push((None, "static { throw new Error(\"campos sin recuperar\"); }".into())) }
        r
    }

    fn regex(&mut self, a: &[u16], b: &[u16]) {
        // Se escribe como literal si no contiene nada que lo cierre antes.
        let (Ok(p), Ok(f)) = (String::from_utf16(a), String::from_utf16(b)) else {
            self.sal.push_str(&format!("new RegExp({}, {})", comillas(a), comillas(b)));
            return;
        };
        let mut clase = false;
        let mut esc = false;
        let mut r = String::new();
        for c in p.chars() {
            match c {
                '\n' => { r.push_str(if esc { "n" } else { "\\n" }); esc = false; continue }
                '\r' => { r.push_str(if esc { "r" } else { "\\r" }); esc = false; continue }
                '\u{2028}' | '\u{2029}' => { if !esc { r.push('\\') } r.push_str(&format!("u{:04x}", c as u32)); esc = false; continue }
                '/' if !esc && !clase => r.push('\\'),
                '[' if !esc => clase = true,
                ']' if !esc => clase = false,
                _ => {}
            }
            esc = c == '\\' && !esc;
            r.push(c);
        }
        if p.is_empty() { r = "(?:)".into() }
        self.sal.push_str(&format!("/{r}/{f}"));
    }

    fn objeto(&mut self, v: &[Miembro], ma: &Marco) {
        if v.is_empty() { self.sal.push_str("{}"); return }
        let ini = self.sal.len();
        let varias = v.len() > 4 || v.iter().any(|m| !matches!(m, Miembro::Valor(_, x) if !matches!(x, Ex::Func(..) | Ex::Objeto(_))));
        self.sal.push('{');
        self.sangria += 1;
        for (i, m) in v.iter().enumerate() {
            if i > 0 { self.sal.push(',') }
            if varias { self.linea() } else { self.sal.push(' ') }
            match m {
                Miembro::Expande(e) => { self.sal.push_str("..."); self.ex(e, 2, ma) }
                Miembro::Campo(..) => {}
                Miembro::Get(k, x) | Miembro::Set(k, x) => { let c = self.clave_ex(k, ma); if let Ex::Func(g, en) = x { self.func(*g, en, ma, Forma::Miembro(c, if matches!(m, Miembro::Get(..)) { "get" } else { "set" })) } }
                Miembro::Valor(k, x) => {
                    let c = self.clave_ex(k, ma);
                    if let Ex::Func(g, en) = x && self.m.funs.get(*g as usize).is_some_and(|f| f.tipo == Tipo::Metodo && f.nat.as_ref().is_some_and(|n| !n.flecha)) { self.func(*g, en, ma, Forma::Miembro(c, "")); continue }
                    if let Ex::Func(g, en) = x && let Some(f) = self.m.funs.get(*g as usize) {
                        let mismo = matches!(k, Ex::Str(k) if *k == f.nombre);
                        let (este, args) = self.propias(*g);
                        if mismo && f.tipo == Tipo::Metodo && (este || args || self.generadora(*g).is_some()) { self.func(*g, en, ma, Forma::Miembro(c, "")); continue }
                        self.sal.push_str(&c); self.sal.push_str(": ");
                        let n = String::from_utf16(&f.nombre).unwrap_or_default();
                        if mismo && (f.tipo == Tipo::Metodo || nombrable(&f.nombre).is_none_or(|n| self.ocupados.contains_key(&n) || self.m.globales[*g as usize].contains(&n))) { self.func(*g, en, ma, Forma::Expresion) } else { self.func_valor(*g, en, ma, Some(if mismo { &n } else { "" })) }
                        continue;
                    }
                    self.sal.push_str(&c); self.sal.push_str(": ");
                    self.ex(x, 2, ma);
                }
            }
        }
        self.sangria -= 1;
        if varias { self.linea() } else { self.sal.push(' ') }
        self.sal.push('}');
        let _ = ini;
    }

    fn clave_ex(&mut self, k: &Ex, ma: &Marco) -> String {
        match k {
            Ex::Str(s) if **s == *cad("__proto__") => "[\"__proto__\"]".into(),
            Ex::Str(s) => clave(s),
            Ex::Lit(s) => clave(&cad(s)),
            Ex::Num(Real(n)) if *n >= 0.0 => numero(*n),
            Ex::Interna(n) => n.to_string(),
            Ex::Casilla(a, s) if self.casilla(ma, *a, *s).starts_with('#') => self.casilla(ma, *a, *s),
            Ex::Ayuda(Ay::AClave, v) if v.len() == 1 => self.clave_ex(&Ex::Coma(v.clone()), ma),
            Ex::Coma(v) if v.len() == 1 => { let n = self.sal.len(); self.sal.push('['); self.ex(&v[0], 2, ma); self.sal.push(']'); self.sal.split_off(n) }
            k => { let n = self.sal.len(); self.sal.push('['); self.ex(k, 2, ma); self.sal.push(']'); self.sal.split_off(n) }
        }
    }
}

impl Fun { fn cede_o_mal(&self) -> bool { self.cede } }

fn clave(s: &[u16]) -> String { identificador(s).unwrap_or_else(|| comillas(s)) }

fn cosa(e: &Ex) -> Option<Cosa> { match e { Ex::Var(v) => Some(Cosa::Var(*v)), Ex::Casilla(Ambito::Local(a), s) => Some(Cosa::Casilla(*a, *s)), _ => None } }

/// Nombre sugerido por el valor que recibe una variable.
fn pista(e: &Ex, m: &Modulo) -> String {
    let corta = |s: &[u16]| nombrable(s).filter(|s| s.len() <= 40).unwrap_or_default();
    let minus = |s: String| { let mut c = s.chars(); match c.next() { Some(p) if p.is_ascii_uppercase() && s.chars().nth(1).is_some_and(|c| c.is_ascii_lowercase()) => { let n = p.to_ascii_lowercase().to_string() + c.as_str(); if PALABRAS.contains(&n.as_str()) { String::new() } else { n } } _ => s } };
    match e {
        Ex::Func(f, _) => m.funs.get(*f as usize).map(|f| corta(&f.nombre)).unwrap_or_default(),
        Ex::Prop(_, k) => match &**k { Ex::Str(s) => corta(s), Ex::Num(_) | Ex::Var(_) => "elem".into(), _ => String::new() },
        Ex::Llama(f, _) | Ex::LlamaCon(f, ..) => {
            let n = match &**f { Ex::Prop(_, k) => if let Ex::Str(s) = &**k { corta(s) } else { String::new() }, Ex::Global(s) => corta(s), _ => String::new() };
            for p in ["get", "create", "make", "find", "read", "load"] { if let Some(r) = n.strip_prefix(p) && r.starts_with(|c: char| c.is_ascii_uppercase()) { return minus(r.into()) } }
            if n.is_empty() { "r".into() } else { format!("{n}Res").replace("ResRes", "Res") }
        }
        Ex::Nuevo(f, _) => match &**f { Ex::Global(s) => minus(corta(s)), Ex::Prop(_, k) => if let Ex::Str(s) = &**k { minus(corta(s)) } else { String::new() }, _ => String::new() },
        Ex::Global(s) => minus(corta(s)),
        Ex::Este => "self".into(),
        Ex::Args => "args".into(),
        Ex::Matriz(_) => "lista".into(), Ex::Objeto(_) => "obj".into(), Ex::Regex(..) => "patron".into(),
        Ex::Num(_) => "n".into(), Ex::Str(_) | Ex::Plantilla(..) => "s".into(), Ex::Bool(_) | Ex::Bin(Bin::Ig | Bin::IgE | Bin::NoIg | Bin::NoIgE | Bin::Men | Bin::May | Bin::MenIg | Bin::MayIg, ..) => "ok".into(),
        Ex::Yield(_) => "recibido".into(),
        Ex::Bin(Bin::Suma, a, _) | Ex::Log(_, a, _) | Ex::Cond(_, a, _) => pista(a, m),
        _ => String::new(),
    }
}
fn singular(s: &str) -> String { let r = if let Some(p) = s.strip_suffix("ies") { format!("{p}y") } else { s.strip_suffix('s').map(String::from).unwrap_or_default() }; if r.len() > 1 && !PALABRAS.contains(&r.as_str()) { r } else { "elem".into() } }


fn binario(o: Bin) -> (&'static str, u8) {
    match o {
        Bin::Suma => ("+", 14), Bin::Resta => ("-", 14), Bin::Mul => ("*", 15), Bin::Div => ("/", 15), Bin::Mod => ("%", 15), Bin::Exp => ("**", 16),
        Bin::Izq => ("<<", 13), Bin::Der => (">>", 13), Bin::DerU => (">>>", 13), Bin::Y => ("&", 9), Bin::Xor => ("^", 8), Bin::O => ("|", 7),
        Bin::Ig => ("==", 10), Bin::NoIg => ("!=", 10), Bin::IgE => ("===", 10), Bin::NoIgE => ("!==", 10),
        Bin::Men => ("<", 11), Bin::MenIg => ("<=", 11), Bin::May => (">", 11), Bin::MayIg => (">=", 11), Bin::En => ("in", 11), Bin::InstanceOf => ("instanceof", 11),
    }
}

fn prec(e: &Ex) -> u8 {
    match e {
        Ex::Num(Real(n)) if *n < 0.0 || n.is_sign_negative() => 17,
        Ex::BigInt(b) if b.starts_with('-') => 17,
        Ex::Un(..) | Ex::Await(_) => 17,
        Ex::Bin(o, ..) => binario(*o).1,
        Ex::Log(Log::Y, ..) => 5,
        Ex::Log(..) => 4,
        Ex::Cond(..) => 3,
        Ex::Asigna(..) | Ex::AsignaOp(..) | Ex::Yield(_) | Ex::YieldDe(_) => 2,
        Ex::Paso(..) => 18,
        Ex::Prop(..) | Ex::Llama(..) | Ex::LlamaCon(..) | Ex::Nuevo(..) | Ex::Ayuda(..) => 19,
        Ex::Func(..) => 19,
        _ => 20,
    }
}
