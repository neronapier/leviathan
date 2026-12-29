//! Nombres nuevos y estables para lo que C# no puede nombrar: los de un ofuscador (ilegales, invisibles o repetidos).
//!
//! Se decide sobre los metadatos y se vuelve a abrir el módulo con los nombres ya cambiados, de modo que el resto de la
//! canalización no distingue un ensamblado ofuscado de otro. El número de cada nombre es su fila en los metadatos.

use crate::api::Clase;
use crate::meta::t;
use crate::modulo::{Accesor, Modulo};
use crate::nombres::{sanear, valido};
use crate::tipos::*;
use std::collections::{BTreeMap, HashMap, HashSet};

/// (tabla, fila, columna) → texto nuevo.
pub type Renombres = HashMap<(usize, u32, usize), String>;

pub struct Plan {
    pub nuevos: Renombres,
    /// Nombre completo antiguo de cada tipo: los atributos citan los tipos por escrito.
    pub tipos: Vec<(String, u32)>,
    /// Propiedades y campos que un atributo puede citar: (tipo, nombre antiguo) → nuevo.
    pub miembros: HashMap<(u32, String), String>,
    pub cuantos: usize,
}

/// Nombre que C# puede escribir o que ponen los propios compiladores.
fn conocido(n: &str, ajeno: bool) -> bool {
    if valido(n) || matches!(n, ".ctor" | ".cctor" | "<Module>" | "<Main>") {
        return true;
    }
    if n.is_empty() || n.chars().any(|c| c != ' ' && if c.is_ascii() { !c.is_ascii_graphic() } else { !c.is_alphanumeric() }) {
        return false;
    }
    if ajeno {
        return true;
    }
    let n = PREFIJOS.iter().find_map(|p| n.strip_prefix(p.0)).unwrap_or(n);
    // VB: `$State`, `$VB$Local_x`, `_Closure$__1-0`. C#: datos incrustados con su resumen, `CS$<>8__locals1`.
    if n.contains("$__") || n.strip_prefix('$').is_some_and(|r| r.starts_with(|c: char| c.is_ascii_uppercase())) || n.len() >= 32 && n.bytes().take(32).all(|c| c.is_ascii_digit() || (b'A'..=b'F').contains(&c)) {
        return true;
    }
    if ["CS$", "VB$", "__StaticArrayInitTypeSize=", "$$method", "<PrivateImplementationDetails>"].iter().any(|p| n.starts_with(p)) {
        return true;
    }
    let Some(i) = n.rfind('>').filter(|_| n.starts_with('<')) else { return false };
    let r = &n[i + 1..];
    // Parámetros de los delegados sintéticos: `<p0>`.
    if r.is_empty() && n.strip_prefix("<p").and_then(|x| x.strip_suffix('>')).is_some_and(|x| x.parse::<u16>().is_ok()) {
        return true;
    }
    r.contains("__") || matches!(r, "c" | "P" | "O" | "9" | "d") || r.starts_with("d`") || r.starts_with(['$']) || r.starts_with("A{") || r.starts_with("F{")
}

/// `Espacio.IInterfaz<X>.Miembro`: el nombre de una implementación explícita.
fn de_interfaz(n: &str) -> bool {
    n.rsplit_once('.').is_some_and(|(a, b)| (valido(b) || b == "this[]") && !a.is_empty() && a.chars().all(|c| c.is_alphanumeric() || "_.<>,[]`()*?: @$".contains(c)))
}

struct Conjuntos(Vec<usize>);
impl Conjuntos {
    fn raiz(&mut self, x: usize) -> usize {
        let mut r = x;
        while self.0[r] != r {
            r = self.0[r];
        }
        let mut y = x;
        while self.0[y] != r {
            (y, self.0[y]) = (self.0[y], r);
        }
        r
    }
    fn unir(&mut self, a: usize, b: usize) {
        let (a, b) = (self.raiz(a), self.raiz(b));
        self.0[a.max(b)] = a.min(b);
    }
}

const PREFIJOS: [(&str, Accesor); 4] = [("get_", Accesor::Get), ("set_", Accesor::Set), ("add_", Accesor::Add), ("remove_", Accesor::Remove)];
fn sin_prefijo(n: &str) -> &str {
    let n = n.rsplit('.').next().unwrap_or(n);
    PREFIJOS.iter().find_map(|p| n.strip_prefix(p.0)).unwrap_or(n)
}

struct Datos<'x, 'a> {
    m: &'x Modulo<'a>,
    ajeno: bool,
    gastados: HashSet<&'x str>,
    /// Todos los nombres del módulo: los nuevos no pueden coincidir con ninguno.
    usados: HashSet<String>,
    r: Renombres,
}

impl<'x> Datos<'x, '_> {
    fn texto(&self, tb: usize, f: u32, c: usize) -> &'x str {
        self.m.meta.texto(tb, f, c)
    }
    fn malo(&self, n: &str) -> bool {
        // `Main` queda para el punto de entrada, se llame como se llame.
        !conocido(n, self.ajeno) || n == "Main" || self.gastados.contains(n)
    }
    /// Un nombre legible se conserva en lo posible; si no, clase y fila.
    fn nuevo(&mut self, viejo: &str, clase: &str, fila: u32) -> String {
        let legible = viejo.chars().filter(|c| c.is_alphabetic()).count() >= 3 && viejo.chars().all(|c| c == ' ' || c.is_ascii_graphic() || c.is_alphanumeric());
        if legible && !valido(viejo) {
            let s = sanear(viejo);
            if self.usados.insert(s.clone()) {
                return s;
            }
        }
        let mut s = format!("{clase}{fila}");
        while !self.usados.insert(s.clone()) {
            s.push('_');
        }
        s
    }
    fn pon(&mut self, tb: usize, f: u32, c: usize, s: String) {
        if self.texto(tb, f, c) != s {
            self.r.insert((tb, f, c), s);
        }
    }
    fn final_(&self, tb: usize, f: u32, c: usize) -> String {
        self.r.get(&(tb, f, c)).cloned().unwrap_or_else(|| self.texto(tb, f, c).to_string())
    }
}

/// Nombres que ya no distinguen nada: los que coinciden donde C# no lo admite.
fn gastados<'x>(m: &'x Modulo, ajeno: bool) -> HashSet<&'x str> {
    let me = &m.meta;
    let mut g = HashSet::new();
    let mut tipos: HashSet<(u32, &str, &str, usize)> = HashSet::new();
    let mut espacios: HashSet<&str> = HashSet::new();
    for d in 2..=m.n_tipos() {
        if m.padre[d as usize] == 0 {
            espacios.extend(me.texto(t::TYPEDEF, d, 2).split('.').filter(|s| !s.is_empty()));
        }
    }
    for d in 2..=m.n_tipos() {
        let tn = sin_aridad(me.texto(t::TYPEDEF, d, 1));
        let p = m.padre[d as usize];
        if !tipos.insert((p, if p == 0 { me.texto(t::TYPEDEF, d, 2) } else { "" }, tn, m.nom_def(d).aridad())) {
            g.insert(tn);
        }
        let mut campos: HashSet<&str> = HashSet::new();
        for f in m.campos_de(d) {
            let n = me.texto(t::FIELD, f, 1);
            if !campos.insert(n) {
                g.insert(n);
            }
        }
        let mut metodos: HashMap<&str, Vec<Firma>> = HashMap::new();
        for f in m.metodos_de(d) {
            let n = me.texto(t::METHOD, f, 3);
            let v = metodos.entry(n).or_default();
            if matches!(n, ".ctor" | ".cctor" | "op_Implicit" | "op_Explicit" | "op_CheckedExplicit") || n.contains(['.', '<']) || v.len() > 400 {
                continue;
            }
            let Some(x) = m.firma_metodo(f) else { continue };
            if v.iter().any(|y| y.n_gen == x.n_gen && y.params == x.params) {
                g.insert(n);
            }
            v.push(x);
        }
        if ajeno || m.info_def(d).clase == Clase::Enum {
            continue;
        }
        let props: Vec<(&str, usize)> = m.propiedades.get(&d).cloned().unwrap_or(0..0).map(|p| (me.texto(t::PROPERTY, p, 1), m.firma_propiedad(p).map_or(0, |f| f.params.len()))).collect();
        let eventos: Vec<&str> = m.eventos.get(&d).cloned().unwrap_or(0..0).map(|e| me.texto(t::EVENT, e, 1)).collect();
        let hijos: Vec<&str> = m.hijos[d as usize].iter().map(|h| sin_aridad(me.texto(t::TYPEDEF, *h, 1))).collect();
        let mut vistos: HashSet<&str> = metodos.keys().copied().collect();
        vistos.insert(tn);
        for (v, propio) in [(campos.iter().copied().collect::<Vec<_>>(), true), (hijos, false)] {
            for n in v {
                if vistos.contains(n) {
                    g.insert(n);
                }
                if propio && !eventos.contains(&n) {
                    vistos.insert(n);
                }
            }
        }
        if metodos.contains_key(tn) {
            g.insert(tn);
        }
        let mut sin_params: HashSet<&str> = HashSet::new();
        for (n, k) in props.iter().copied().chain(eventos.iter().map(|e| (*e, 0))) {
            if vistos.contains(n) || k == 0 && !sin_params.insert(n) {
                g.insert(n);
            }
        }
        if p == 0 && me.texto(t::TYPEDEF, d, 2).is_empty() && espacios.contains(tn) && espacios.iter().any(|e| *e == tn && (2..=m.n_tipos()).any(|x| me.texto(t::TYPEDEF, x, 2).split('.').next() == Some(tn))) {
            g.insert(tn);
        }
    }
    g.retain(|n| conocido(n, ajeno) && !n.is_empty() && !matches!(*n, ".ctor" | ".cctor") && !n.starts_with('<'));
    g
}

/// Decide si el módulo lo necesita y con qué nombres. `None` en cualquier ensamblado corriente.
pub fn plan(m: &Modulo, origen: Option<&str>) -> Option<Plan> {
    let me = &m.meta;
    let ajeno = origen.is_some();
    let gastados = gastados(m, ajeno);
    let explicitos: HashSet<u32> = (1..=me.filas(t::METHODIMPL)).filter_map(|i| Some(me.codificada(t::METHODIMPL, i, 1)).filter(|x| x.0 == t::METHOD).map(|x| x.1)).collect();
    let acepta = |n: &str| conocido(n, ajeno) || de_interfaz(n);
    let columnas = [(t::TYPEDEF, 1), (t::FIELD, 1), (t::METHOD, 3), (t::PROPERTY, 1), (t::EVENT, 1), (t::GENERICPARAM, 3), (t::PARAM, 2)];
    let hay = !gastados.is_empty()
        || columnas.iter().any(|(tb, c)| (1..=me.filas(*tb)).any(|f| { let n = me.texto(*tb, f, *c); !acepta(if *tb == t::TYPEDEF { sin_aridad(n) } else { n }) && !(*tb == t::PARAM && n.is_empty()) }))
        || (2..=m.n_tipos()).any(|d| me.texto(t::TYPEDEF, d, 2).split('.').any(|s| !s.is_empty() && !conocido(s, ajeno)));
    if !hay {
        return None;
    }
    // Ya se sabe que está ofuscado: solo F# admite de por sí nombres con cualquier signo.
    let ajeno = origen == Some("F#");
    let mut usados: HashSet<String> = HashSet::new();
    for (tb, c) in columnas {
        usados.extend((1..=me.filas(tb)).map(|f| sin_aridad(me.texto(tb, f, c)).to_string()));
    }
    let mut x = Datos { m, ajeno, gastados, usados, r: HashMap::new() };
    tipos(&mut x);
    genericos(&mut x);
    // Los delegados los implementa el entorno, que busca sus métodos por el nombre.
    let delegado = |d: u32| m.info_def(d).clase == Clase::Delegado;
    for f in 1..=me.filas(t::FIELD) {
        let n = me.texto(t::FIELD, f, 1);
        if x.malo(n) && n != "value__" {
            let e = m.info_def(m.duenio_campo[f as usize]).clase == Clase::Enum;
            let s = x.nuevo(n, if e { "Valor" } else { "campo" }, f);
            x.pon(t::FIELD, f, 1, s);
        }
    }
    // Los `fixed T x[N]` se reconocen por los nombres que les da el compilador.
    for f in 1..=me.filas(t::FIELD) {
        if m.tiene_attr(t::FIELD, f, "FixedBufferAttribute") {
            let d = m.tipo_campo(f).nom().map_or(0, |n| n.def);
            if d != 0 && m.nom_def(d).valor == Some(true) {
                x.r.insert((t::TYPEDEF, d, 1), format!("<{}>e__FixedBuffer", x.final_(t::FIELD, f, 1)));
                if let Some(c) = m.campos_de(d).next() {
                    x.r.insert((t::FIELD, c, 1), "FixedElementField".into());
                }
            }
        }
    }
    miembros(&mut x, &explicitos, &delegado);
    for f in 1..=me.filas(t::METHOD) {
        let mut vistos: HashSet<&str> = HashSet::new();
        for p in me.rango(t::METHOD, f, 5, t::PARAM) {
            let n = me.texto(t::PARAM, p, 2);
            if !n.is_empty() && (!conocido(n, ajeno) || !vistos.insert(n)) {
                x.pon(t::PARAM, p, 2, String::new());
            }
        }
    }
    // Citas desde el propio módulo a miembros de sus tipos genéricos.
    for f in 1..=me.filas(t::MEMBERREF) {
        let tok = (t::MEMBERREF as u32) << 24 | f;
        let s = if me.blob_de(t::MEMBERREF, f, 2).first() == Some(&6) {
            m.campo(tok).filter(|c| c.def != 0).map(|c| x.final_(t::FIELD, c.def, 1))
        } else {
            m.metodo(tok).filter(|c| c.def != 0).map(|c| x.final_(t::METHOD, c.def, 3))
        };
        if let Some(s) = s {
            x.pon(t::MEMBERREF, f, 1, s);
        }
    }
    let mut miembros = HashMap::new();
    for d in 1..=m.n_tipos() {
        for f in m.campos_de(d) {
            if let Some(s) = x.r.get(&(t::FIELD, f, 1)) {
                miembros.entry((d, me.texto(t::FIELD, f, 1).to_string())).or_insert(s.clone());
            }
        }
        for p in m.propiedades.get(&d).cloned().unwrap_or(0..0) {
            if let Some(s) = x.r.get(&(t::PROPERTY, p, 1)) {
                miembros.entry((d, me.texto(t::PROPERTY, p, 1).to_string())).or_insert(s.clone());
            }
        }
    }
    let cuantos = x.r.keys().filter(|k| k.0 != t::MEMBERREF && !(k.0 == t::TYPEDEF && k.2 == 2)).count();
    Some(Plan { nuevos: x.r, tipos: (1..=m.n_tipos()).map(|d| (m.nom_def(d).completo(), d)).collect(), miembros, cuantos })
}

fn tipos(x: &mut Datos) {
    let m = x.m;
    // Trozos de los espacios de nombres, numerados por orden de aparición.
    let mut trozos: HashMap<&str, String> = HashMap::new();
    let mut n_esp = 0;
    let mut simples: HashSet<&str> = HashSet::new();
    for d in 2..=m.n_tipos() {
        let ns = x.texto(t::TYPEDEF, d, 2);
        if !ns.is_empty() && m.padre[d as usize] == 0 {
            let v: Vec<String> = ns.split('.').map(|s| {
                if !x.malo(s) || s == "System" {
                    return s.to_string();
                }
                if let Some(y) = trozos.get(s) {
                    return y.clone();
                }
                n_esp += 1;
                let y = x.nuevo(s, "Espacio", n_esp);
                trozos.insert(s, y.clone());
                y
            }).collect();
            x.pon(t::TYPEDEF, d, 2, v.join("."));
        }
    }
    for d in 2..=m.n_tipos() {
        let n = sin_aridad(x.texto(t::TYPEDEF, d, 1));
        // Con los nombres gastados, dos tipos iguales en sitios distintos tampoco ayudan a leer.
        if x.malo(n) || !x.gastados.is_empty() && !simples.insert(n) && n.chars().count() < 3 {
            let clase = match m.info_def(d).clase {
                Clase::Interfaz => "Interfaz",
                Clase::Estructura => "Estructura",
                Clase::Enum => "Enumeracion",
                Clase::Delegado => "Delegado",
                Clase::Clase => "Clase",
            };
            let s = x.nuevo(n, clase, d);
            x.pon(t::TYPEDEF, d, 1, s);
        }
    }
}

fn genericos(x: &mut Datos) {
    let m = x.m;
    let me = &m.meta;
    let raiz = |mut d: u32| {
        while m.padre[d as usize] != 0 {
            d = m.padre[d as usize];
        }
        d
    };
    let mal = |x: &Datos, v: &[u32]| {
        let mut s = HashSet::new();
        v.iter().any(|g| { let n = me.texto(t::GENERICPARAM, *g, 3); x.malo(n) || !s.insert(n) })
    };
    let malas: HashSet<u32> = (1..=m.n_tipos()).filter(|d| mal(x, m.genericos(t::TYPEDEF, *d))).map(raiz).collect();
    for d in 1..=m.n_tipos() {
        if malas.contains(&raiz(d)) {
            for (i, g) in m.genericos(t::TYPEDEF, d).iter().enumerate() {
                x.pon(t::GENERICPARAM, *g, 3, format!("T{}", i + 1));
            }
        }
    }
    for f in 1..=me.filas(t::METHOD) {
        let v = m.genericos(t::METHOD, f);
        if !v.is_empty() && mal(x, v) {
            for (i, g) in v.iter().enumerate() {
                x.pon(t::GENERICPARAM, *g, 3, format!("TM{}", i + 1));
            }
        }
    }
}

/// Métodos, propiedades y eventos. Los virtuales que se redefinen o implementan entre sí comparten nombre.
fn miembros(x: &mut Datos, explicitos: &HashSet<u32>, delegado: &dyn Fn(u32) -> bool) {
    let m = x.m;
    let me = &m.meta;
    let (n_met, n_prop, n_ev) = (me.filas(t::METHOD), me.filas(t::PROPERTY), me.filas(t::EVENT));
    // Nombres atados desde fuera: métodos de las bases y las interfaces ajenas.
    let mut fuera: HashSet<String> = HashSet::new();
    let mut desconocido = false;
    let mut vistos: HashSet<Tipo> = HashSet::new();
    let mut cola: Vec<Tipo> = Vec::new();
    for d in 1..=m.n_tipos() {
        let i = m.info_def(d);
        cola.extend(i.base.iter().chain(&i.interfaces).filter(|b| b.nom().is_none_or(|n| n.def == 0)).cloned());
    }
    while let Some(b) = cola.pop() {
        let b = b.nom().map_or(b.clone(), |n| Tipo::N(n.clone(), sin_args()));
        if vistos.len() > 5000 || !vistos.insert(b.clone()) {
            continue;
        }
        let Some(i) = m.info(&b) else {
            desconocido = true;
            continue;
        };
        fuera.extend(i.metodos.iter().filter(|(_, v)| i.clase == Clase::Interfaz || v.iter().any(|y| y.virtual_)).map(|(n, _)| n.to_string()));
        cola.extend(i.base.iter().chain(&i.interfaces).cloned());
    }
    // Implementaciones explícitas: privadas y asociadas por MethodImpl a un método de interfaz.
    let mut explicita: BTreeMap<u32, crate::modulo::RefMetodo> = BTreeMap::new();
    for i in 1..=me.filas(t::METHODIMPL) {
        let ((t::METHOD, f), (tb, y)) = (me.codificada(t::METHODIMPL, i, 1), me.codificada(t::METHODIMPL, i, 2)) else { continue };
        if f == 0 || f > n_met || me.celda(t::METHOD, f, 2) & 7 == 6 {
            continue;
        }
        if let Some(r) = m.metodo((tb as u32) << 24 | y).filter(|r| m.info(&r.decl).is_none_or(|i| i.clase == Clase::Interfaz)) {
            explicita.entry(f).or_insert(r);
        }
    }
    // Nodos: un método cada uno, más propiedades y eventos.
    let mut u = Conjuntos((0..(n_met + n_prop + n_ev + 1) as usize).collect());
    let np = |tb: usize, f: u32| if tb == t::PROPERTY { (n_met + f) as usize } else { (n_met + n_prop + f) as usize };
    let mut familias: HashMap<(&str, usize, u32), Vec<(u32, Firma)>> = HashMap::new();
    for f in 1..=n_met {
        let d = m.duenio_metodo[f as usize];
        if me.celda(t::METHOD, f, 2) & 0x40 == 0 || explicita.contains_key(&f) || d == 0 || delegado(d) {
            continue;
        }
        if let Some(s) = m.firma_metodo(f) {
            familias.entry((me.texto(t::METHOD, f, 3), s.params.len(), s.n_gen)).or_default().push((f, s));
        }
    }
    for v in familias.values() {
        // Sobrecargas en un mismo tipo: hay que separarlas por la firma.
        let mut duenios = HashSet::new();
        if v.iter().all(|(f, _)| duenios.insert(m.duenio_metodo[*f as usize])) {
            v.iter().for_each(|(f, _)| u.unir(v[0].0 as usize, *f as usize));
            continue;
        }
        let mut g: HashMap<String, u32> = HashMap::new();
        for (f, s) in v {
            // Un parámetro genérico puede llegar ya sustituido desde la clase derivada.
            let abierta = s.params.iter().chain([&s.ret]).any(|p| p.alguno(&mut |t| matches!(t, Tipo::Var(_))));
            let c = if abierta { "?".into() } else { format!("{:?}{:?}", s.ret, s.params) };
            let a = *g.entry(c).or_insert(*f);
            u.unir(a as usize, *f as usize);
        }
        // Las que no se dejan comparar arrastran a las que redefinen.
        for (f, _) in v {
            if let Ok(i) = m.redefinido(*f) {
                if i.fila != 0 {
                    u.unir(i.fila as usize, *f as usize);
                }
            }
        }
    }
    for (f, (_, tb, p)) in &m.accesores {
        if *p != 0 && *f != 0 && *f <= n_met && matches!(*tb, t::PROPERTY | t::EVENT) {
            u.unir(np(*tb, *p), *f as usize);
        }
    }
    let mut grupos: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for n in 1..=(n_met + n_prop + n_ev) as usize {
        let r = u.raiz(n);
        grupos.entry(r).or_default().push(n);
    }
    let atado = |x: &Datos, n: &str| fuera.contains(n) || desconocido && valido(n) && !x.gastados.contains(n);
    for g in grupos.values() {
        let mets: Vec<u32> = g.iter().filter(|n| **n <= n_met as usize).map(|n| *n as u32).collect();
        let pes: Vec<(usize, u32)> = g.iter().filter(|n| **n > n_met as usize).map(|n| *n as u32 - n_met).map(|n| if n <= n_prop { (t::PROPERTY, n) } else { (t::EVENT, n - n_prop) }).collect();
        // Los de las implementaciones explícitas se escriben al final.
        if mets.iter().any(|f| explicita.contains_key(f)) {
            continue;
        }
        let virtual_ = |f: &u32| me.celda(t::METHOD, *f, 2) & 0x40 != 0;
        let fijo = mets.iter().filter(|f| virtual_(f)).map(|f| me.texto(t::METHOD, *f, 3)).find(|n| atado(x, n));
        if let Some((tb, p)) = pes.first().copied() {
            let viejo = me.texto(tb, p, 1);
            let iguales = pes.iter().all(|(a, b)| me.texto(*a, *b, 1) == viejo);
            let indice = tb == t::PROPERTY && pes.iter().any(|(a, b)| *a == tb && m.firma_propiedad(*b).is_some_and(|f| !f.params.is_empty()));
            let nombre = if let Some(n) = fijo.filter(|n| sin_prefijo(n) != *n) {
                sin_prefijo(n).to_string()
            } else if iguales && !x.malo(viejo) {
                viejo.to_string()
            } else if indice {
                // El indizador se reconoce por `DefaultMember`.
                let d = mets.first().map_or(0, |f| m.duenio_metodo[*f as usize]);
                match m.attr(t::TYPEDEF, d, "DefaultMemberAttribute").and_then(|a| a.fijos.into_iter().next()) {
                    Some(crate::modulo::ValorAttr::Cadena(Some(s))) if valido(&s) => s,
                    _ => x.nuevo("", "Propiedad", p),
                }
            } else {
                x.nuevo(viejo, if tb == t::PROPERTY { "Propiedad" } else { "Evento" }, p)
            };
            for (a, b) in &pes {
                x.pon(*a, *b, 1, nombre.clone());
            }
            for f in mets {
                if let Some((p, _)) = m.accesores.get(&f).and_then(|a| PREFIJOS.iter().find(|p| p.1 == a.0)) {
                    x.pon(t::METHOD, f, 3, format!("{p}{nombre}"));
                }
            }
            continue;
        }
        if fijo.is_some() {
            continue;
        }
        let Some(f) = mets.first().copied() else { continue };
        let viejo = me.texto(t::METHOD, f, 3);
        if delegado(m.duenio_metodo[f as usize]) || explicitos.contains(&f) && de_interfaz(viejo) || !x.malo(viejo) || crate::clases::entrada(m) == f {
            continue;
        }
        let s = x.nuevo(viejo, "Metodo", f);
        for f in mets {
            x.pon(t::METHOD, f, 3, s.clone());
        }
    }
    // `Interfaz.Miembro`, con el nombre que haya recibido el miembro.
    for (f, r) in &explicita {
        let viejo = me.texto(t::METHOD, *f, 3);
        let nuevo = if r.def != 0 { x.final_(t::METHOD, r.def, 3) } else { r.nombre.to_string() };
        let propiedad = m.accesores.get(f).copied();
        let corto = viejo.rsplit('.').next().unwrap_or(viejo);
        // VB y F# asocian así miembros con nombre propio: se respetan.
        let igual = (corto == nuevo || viejo.contains('.') && r.nombre.contains('.')) && de_interfaz(viejo);
        if !igual && (!x.ajeno || x.malo(viejo) && !de_interfaz(viejo) || r.def != 0 && x.r.contains_key(&(t::METHOD, r.def, 3))) {
            x.pon(t::METHOD, *f, 3, format!("I.{nuevo}"));
        }
        if let Some((_, tb, p)) = propiedad.filter(|a| matches!(a.1, t::PROPERTY | t::EVENT)) {
            let s = sin_prefijo(&nuevo).to_string();
            let pv = me.texto(tb, p, 1);
            if s != nuevo && !(de_interfaz(pv) && pv.rsplit('.').next() == Some(&s)) && (!x.ajeno || x.malo(pv)) {
                x.pon(tb, p, 1, format!("I.{s}"));
            }
        }
    }
}
