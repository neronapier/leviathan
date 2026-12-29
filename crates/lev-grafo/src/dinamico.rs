//! De nombres a relaciones en los lenguajes que los buscan al ejecutarse (Python, JavaScript, Lua, GDScript…).
//!
//! Cada motor describe su código como ámbitos con lo que se nombra en cada uno; aquí se decide a qué se refiere cada nombre.
//! Un nombre que se define una sola vez es lo que dice ser; si se define varias, o si depende de qué objeto llegue, la
//! relación queda como deducida. De un objeto del que no se sabe nada solo se dice algo si un único método se llama así.
use crate::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Que {
    #[default]
    Modulo,
    Clase,
    Funcion,
    /// Función sin nombre: lo suyo es de quien la contiene.
    Anonima,
}
/// `a.b.c`. Vacío al principio, un valor del que no se sabe nada: `f().x` es `["", "x"]`.
pub type Camino = Vec<String>;
/// Métodos que tienen los objetos del propio lenguaje: que el programa defina uno con ese nombre no dice que sea ese.
const CORRIENTES: &[&str] = &[
    "add", "append", "apply", "bind", "call", "catch", "charAt", "charCodeAt", "clear", "close", "concat", "copy", "count", "delete", "emit", "endswith", "entries", "every", "extend", "filter", "find", "findIndex",
    "finally", "flush", "forEach", "format", "get", "has", "hasOwnProperty", "includes", "index", "indexOf", "insert", "items", "join", "keys", "length", "log", "lower", "map", "match", "next", "off", "on", "once", "open",
    "pop", "push", "read", "reduce", "remove", "replace", "reverse", "search", "seek", "send", "set", "shift", "slice", "some", "sort", "splice", "split", "startswith", "strip", "sub", "substr", "substring", "test",
    "then", "toFixed", "toLowerCase", "toString", "toUpperCase", "trim", "unshift", "update", "upper", "valueOf", "values", "write",
];
/// Topes contra archivos hechos para agotar la memoria: funciones dentro de funciones y partes de un camino.
const MAX_RUTA: usize = 400;
const MAX_SUBE: usize = 300;
const MAX_CAMINO: usize = 32;
/// Primer nombre de un camino que empieza en la clase de la que se hereda.
pub const SUPER: &str = "super()";

#[derive(Clone, Debug, PartialEq)]
pub enum Hecho {
    Llama(Camino),
    Lee(Camino),
    Escribe(Camino),
    /// `destino = valor`, o `destino = valor(…)` si es verdadero.
    Ata(Camino, Camino, bool),
    /// `modulo` se pide; si se da, `nombre` es lo que se toma de él y `como`, el nombre que recibe aquí.
    Importa { modulo: String, nombre: Option<String>, como: Option<String> },
    Texto(String),
}
#[derive(Clone, Debug, Default)]
pub struct Ambito {
    pub que: Que,
    pub nombre: String,
    pub linea: u32,
    /// El que lo contiene; el del módulo es el primero y se contiene a sí mismo.
    pub padre: usize,
    /// Nombre del objeto propio: `self`, `this`.
    pub yo: Option<String>,
    /// Variables propias que no se ven fuera, parámetros incluidos.
    pub locales: Vec<String>,
    pub bases: Vec<Camino>,
    pub hechos: Vec<Hecho>,
}
#[derive(Clone, Copy, Debug)]
pub struct Reglas {
    pub constructor: &'static str,
    /// Los nombres del módulo se ven desde dentro de sus clases sin decir de cuál (GDScript).
    pub miembros_a_la_vista: bool,
    /// El objeto propio lo es por costumbre, no porque lo diga el lenguaje (Lua).
    pub yo_supuesto: bool,
    /// Los hechos salen de mirar el texto, no de analizarlo: nada es seguro.
    pub por_texto: bool,
}
pub struct Guion {
    pub modulo: String,
    pub archivo: String,
    pub ambitos: Vec<Ambito>,
    pub reglas: Reglas,
    /// Tabla u objeto que el módulo entrega a quien lo pide: lo suyo se nombra como del módulo.
    pub entrega: Option<String>,
    /// Con qué nombre da el módulo cada cosa suya; vacío, lo que da es la cosa misma.
    pub publica: Vec<(String, Camino)>,
}
/// Los motores distinguen con `#…` las variables distintas que se llaman igual.
fn corto(s: &str) -> &str {
    s.char_indices().skip(1).find(|x| x.1 == '#').map_or(s, |x| &s[..x.0])
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Valor<'a> {
    Def(usize),
    Fuera(&'a str, Option<&'a str>),
    Alias(&'a Camino, bool),
    Dato,
}
#[derive(Clone, Debug, PartialEq)]
enum Res {
    Funcion(usize),
    Clase(usize),
    Objeto(usize),
    /// Variable de un ámbito.
    Dato(usize, String),
    Campo(usize, String),
    Fuera(String),
    Nada,
}
struct Mesa<'a> {
    g: &'a Guion,
    /// Por ámbito: nombre → lo que se le da, en orden.
    ligados: Vec<FxHashMap<&'a str, Vec<Valor<'a>>>>,
    /// Los campos que cada clase da a sus objetos.
    campos: Vec<FxHashSet<&'a str>>,
    /// Métodos con ese nombre.
    metodos: FxHashMap<&'a str, Vec<usize>>,
    bases: Vec<Vec<Res>>,
    hijas: Vec<Vec<usize>>,
}

impl<'a> Mesa<'a> {
    fn nueva(g: &'a Guion) -> Self {
        let n = g.ambitos.len();
        let mut m = Mesa { g, ligados: vec![FxHashMap::default(); n], campos: vec![FxHashSet::default(); n], metodos: FxHashMap::default(), bases: vec![vec![]; n], hijas: vec![vec![]; n] };
        for (k, a) in g.ambitos.iter().enumerate() {
            if k > 0 && matches!(a.que, Que::Clase | Que::Funcion) {
                m.ligados[a.padre].entry(&a.nombre).or_default().push(Valor::Def(k));
                if a.que == Que::Funcion && g.ambitos[a.padre].que == Que::Clase { m.metodos.entry(&a.nombre).or_default().push(k) }
            }
            for l in &a.locales { m.ligados[k].entry(l).or_default(); }
        }
        for (k, a) in g.ambitos.iter().enumerate() {
            for h in &a.hechos {
                let (c, v) = match h {
                    Hecho::Escribe(c) => (c, Valor::Dato),
                    Hecho::Ata(c, v, llama) => (c, Valor::Alias(v, *llama)),
                    Hecho::Importa { modulo, nombre, como: Some(como) } => { m.ligados[k].entry(como).or_default().push(Valor::Fuera(modulo, nombre.as_deref())); continue }
                    _ => continue,
                };
                match &c[..] {
                    [x] => { let s = m.ambito_de(k, x).unwrap_or(if g.ambitos[k].que == Que::Clase { k } else { 0 }); m.ligados[s].entry(x).or_default().push(v) }
                    _ => {}
                }
            }
        }
        for k in 0..n {
            let v: Vec<Res> = g.ambitos[k].bases.iter().map(|b| m.resolver(g.ambitos[k].padre, b, 0).0).collect();
            for b in &v { if let Res::Clase(b) = b && *b != k { m.hijas[*b].push(k) } }
            m.bases[k] = v;
        }
        // Los campos de un objeto son de la clase más general que les da valor; los de una clase, suyos.
        let (mut pone, mut suyos): (Vec<(usize, &str)>, Vec<(usize, &str)>) = (vec![], vec![]);
        for (k, a) in g.ambitos.iter().enumerate() {
            for h in &a.hechos {
                if let Hecho::Escribe(c) | Hecho::Ata(c, ..) = h && let [x, y] = &c[..] {
                    if let Some(c) = m.clase_de_yo(k, x) { pone.push((c, y)) }
                    else if x != SUPER { match m.resolver(k, &c[..1], 0) { (Res::Objeto(c), Certeza::Segura, _) => pone.push((c, y)), (Res::Clase(c), Certeza::Segura, _) => suyos.push((c, y)), _ => {} } }
                }
            }
        }
        let de_mas: Vec<bool> = {
            for (c, y) in &pone { m.campos[*c].insert(y); }
            pone.iter().map(|(c, y)| m.bases[*c].iter().any(|b| matches!(b, Res::Clase(b) if b != c && m.miembro(*b, y).is_ok_and(|x| x.0 != *c)))).collect()
        };
        for ((c, y), _) in pone.iter().zip(de_mas).filter(|x| x.1) { m.campos[*c].remove(y); }
        for (c, y) in suyos { m.campos[c].insert(y); }
        m
    }
    /// El ámbito donde está definido un nombre visto desde otro.
    fn ambito_de(&self, k: usize, x: &str) -> Option<usize> {
        let mut s = k;
        for _ in 0..MAX_SUBE {
            // El cuerpo de una clase no lo ven sus métodos, salvo en los lenguajes en que sí.
            if (s == k || self.g.ambitos[s].que != Que::Clase || self.g.reglas.miembros_a_la_vista) && self.ligados[s].contains_key(x) { return Some(s) }
            if s == 0 { return None }
            s = self.g.ambitos[s].padre;
        }
        self.ligados[0].contains_key(x).then_some(0)
    }
    /// La clase de `self`, si `x` es el objeto propio.
    fn clase_de_yo(&self, k: usize, x: &str) -> Option<usize> {
        let mut s = k;
        for _ in 0..MAX_SUBE {
            if s == 0 { break }
            let a = &self.g.ambitos[s];
            if a.yo.as_deref() == Some(x) { return (self.g.ambitos[a.padre].que == Que::Clase).then_some(a.padre) }
            if a.que != Que::Clase && a.locales.iter().any(|l| l == x) { return None }
            s = a.padre;
        }
        None
    }
    fn clase_actual(&self, mut k: usize) -> Option<usize> {
        for _ in 0..MAX_SUBE { if k == 0 || self.g.ambitos[k].que == Que::Clase { break } k = self.g.ambitos[k].padre }
        (self.g.ambitos[k].que == Que::Clase).then_some(k)
    }
    /// Un miembro en la clase o en las que hereda. `Err(base)`: puede estar en una de fuera.
    fn miembro(&self, c: usize, x: &str) -> Result<(usize, Option<usize>), Option<String>> {
        let (mut v, mut k, mut fuera) = (vec![c], 0, None);
        while k < v.len() && v.len() < 200 {
            let y = v[k];
            k += 1;
            if let Some(l) = self.ligados[y].get(x) {
                let f = l.iter().rev().find_map(|v| if let Valor::Def(d) = v { Some(*d) } else { None });
                return Ok((y, f));
            }
            if self.campos[y].contains(x) { return Ok((y, None)) }
            for b in &self.bases[y] {
                match b { Res::Clase(b) if !v.contains(b) => v.push(*b), Res::Fuera(s) => fuera = fuera.or(Some(s.clone())), _ => {} }
            }
        }
        Err(fuera)
    }
    /// ¿Lo redefine alguna clase que hereda de esta?
    fn redefinido(&self, c: usize, x: &str) -> bool {
        let (mut v, mut k) = (self.hijas[c].clone(), 0);
        while k < v.len() && v.len() < 1000 {
            if self.ligados[v[k]].contains_key(x) { return true }
            for h in &self.hijas[v[k]] { if !v.contains(h) { v.push(*h) } }
            k += 1;
        }
        false
    }
    fn resolver(&self, k: usize, c: &[String], hondo: u32) -> (Res, Certeza, Fuente) {
        use Certeza::*;
        let nada = (Res::Nada, Deducida, Fuente::Sintaxis);
        let Some((x, resto)) = c.split_first() else { return nada };
        let (mut r, mut cz) = if x.is_empty() || hondo > 8 || c.len() > MAX_CAMINO {
            (Res::Nada, Deducida)
        } else if x == SUPER {
            match self.clase_actual(k).and_then(|c| self.bases[c].first().cloned()) { Some(Res::Clase(b)) => (Res::Clase(b), Segura), Some(Res::Fuera(s)) => (Res::Fuera(s), Segura), _ => (Res::Nada, Deducida) }
        } else if let Some(c) = self.clase_de_yo(k, x) {
            (Res::Objeto(c), if self.g.reglas.yo_supuesto { Deducida } else { Segura })
        } else if let Some(s) = self.ambito_de(k, x) {
            let l = &self.ligados[s][x.as_str()];
            // Los parámetros no se atan nunca: no se sabe qué traen.
            let una = if l.len() == 1 { Segura } else { Deducida };
            let local = s != 0 && self.g.ambitos[s].que != Que::Clase;
            match l.iter().rev().find(|v| !matches!(v, Valor::Dato)).or(l.last()) {
                None if local => (Res::Nada, Deducida),
                None => (Res::Dato(s, x.clone()), Segura),
                Some(Valor::Def(d)) => (if self.g.ambitos[*d].que == Que::Clase { Res::Clase(*d) } else { Res::Funcion(*d) }, una),
                Some(Valor::Fuera(m, n)) => (Res::Fuera(n.map_or_else(|| m.to_string(), |n| format!("{m}.{n}"))), una),
                Some(Valor::Alias(v, llama)) if l.len() == 1 && v.first() != Some(x) => {
                    let (r, c, _) = self.resolver(s, v, hondo + 1);
                    match (r, llama) {
                        (Res::Clase(d), true) => (if resto.is_empty() && !local { Res::Dato(s, x.clone()) } else { Res::Objeto(d) }, c),
                        (r @ (Res::Clase(_) | Res::Funcion(_) | Res::Fuera(_)), false) if local || !resto.is_empty() => (r, c),
                        _ if local => (Res::Nada, Deducida),
                        _ => (Res::Dato(s, x.clone()), Segura),
                    }
                }
                Some(_) if local => (Res::Nada, Deducida),
                Some(_) if self.g.ambitos[s].que == Que::Clase => (Res::Campo(s, x.clone()), Segura),
                Some(_) => (Res::Dato(s, x.clone()), Segura),
            }
        } else {
            (Res::Fuera(x.clone()), Segura)
        };
        let mut de = Fuente::Sintaxis;
        for (j, m) in resto.iter().enumerate() {
            let ultimo = j + 1 == resto.len();
            r = match r {
                Res::Clase(c) | Res::Objeto(c) => match self.miembro(c, m) {
                    Ok((d, Some(f))) => {
                        if matches!(r, Res::Objeto(_)) && self.redefinido(c, m) || self.ligados[d][m.as_str()].len() > 1 { cz = Deducida }
                        if self.g.ambitos[f].que == Que::Clase { Res::Clase(f) } else { Res::Funcion(f) }
                    }
                    Ok((d, None)) => Res::Campo(d, m.clone()),
                    Err(Some(b)) => { cz = Deducida; Res::Fuera(format!("{b}.{m}")) }
                    Err(None) => { cz = Deducida; if ultimo { Res::Campo(c, m.clone()) } else { Res::Nada } }
                },
                Res::Fuera(s) => Res::Fuera(format!("{s}.{m}")),
                _ => {
                    cz = Deducida;
                    de = Fuente::Nombre;
                    match self.metodos.get(m.as_str()).map(|v| &v[..]) { Some([f]) if ultimo && !CORRIENTES.contains(&m.as_str()) => Res::Funcion(*f), _ => Res::Nada }
                }
            };
        }
        (r, if self.g.reglas.por_texto { Deducida } else { cz }, de)
    }
}

/// El grafo de un módulo. Lo que toma de otros queda como `i@modulo.nombre` hasta que se reúnen.
pub fn resolver(g: &Guion) -> Obra {
    let mut o = Obra::default();
    if g.ambitos.is_empty() { return o }
    let m = Mesa::nueva(g);
    let archivo = o.archivo(&g.archivo);
    let mut nodo = vec![NADA; g.ambitos.len()];
    let mut veces: FxHashMap<String, u32> = FxHashMap::default();
    let mut ruta: Vec<String> = vec![String::new(); g.ambitos.len()];
    for (k, a) in g.ambitos.iter().enumerate() {
        if a.que == Que::Anonima || k > 0 && (a.padre >= k || ruta[a.padre].len() > MAX_RUTA) { ruta[k] = ruta.get(a.padre).cloned().unwrap_or_default(); nodo[k] = nodo.get(a.padre).copied().unwrap_or(NADA); continue }
        let nombre = if k == 0 { g.modulo.clone() } else { format!("{}.{}", ruta[a.padre], corto(&a.nombre)) };
        let (c, letra) = match a.que { Que::Modulo => (Clase::Modulo, 'm'), Que::Clase => (Clase::Clase, 't'), _ => (Clase::Funcion, 'f') };
        let n0 = veces.entry(format!("{letra}@{nombre}")).or_insert(0u32);
        *n0 += 1;
        let id = (*n0..).map(|n| if n == 1 { format!("{letra}@{nombre}") } else { format!("{letra}@{nombre}~{n}") }).find(|i| o.hay(i).is_none()).unwrap_or_default();
        nodo[k] = o.nodo(c, &id, &nombre);
        o.situar(nodo[k], archivo, a.linea);
        if k > 0 { o.contiene(nodo[a.padre], nodo[k], Fuente::Sintaxis) }
        ruta[k] = if k > 0 && g.entrega.as_ref() == Some(&a.nombre) && a.padre == 0 { g.modulo.clone() } else { nombre };
    }
    let bien = |o: &mut Obra, de: u32, que: Relacion, a: u32, cz: Certeza, f: Fuente| if de != NADA && a != NADA { o.une(de, que, a, if g.reglas.por_texto { Certeza::Deducida } else { cz }, f) };
    let variable = |o: &mut Obra, s: usize, x: &str, clase: Clase| {
        let n = format!("{}.{x}", ruta[s]);
        let id = format!("{}@{n}", if clase == Clase::Dato { 'd' } else { 'k' });
        if let Some(d) = o.hay(&id) { return d }
        let d = o.nodo(clase, &id, &format!("{}.{}", ruta[s], corto(x)));
        o.situar(d, archivo, 0);
        if nodo[s] != NADA { o.contiene(nodo[s], d, Fuente::Sintaxis) }
        d
    };
    let dato = |o: &mut Obra, s: usize, x: &str| variable(o, s, x, Clase::Dato);
    let campo = |o: &mut Obra, s: usize, x: &str| variable(o, s, x, Clase::Campo);
    let constructor = |c: usize| m.miembro(c, g.reglas.constructor).ok().and_then(|x| x.1);
    for (k, a) in g.ambitos.iter().enumerate() {
        let de = nodo[k];
        for b in &m.bases[k] {
            match b { Res::Clase(b) => bien(&mut o, de, Relacion::Hereda, nodo[*b], Certeza::Segura, Fuente::Sintaxis), Res::Fuera(s) => { let f = o.de_fuera(s); bien(&mut o, de, Relacion::Hereda, f, Certeza::Segura, Fuente::Sintaxis) } _ => {} }
            // Lo que redefine de su base.
            if let Res::Clase(b) = b {
                for (x, l) in &m.ligados[k] {
                    let mio = l.iter().rev().find_map(|v| if let Valor::Def(d) = v { Some(*d) } else { None }).filter(|d| g.ambitos[*d].que == Que::Funcion && *x != g.reglas.constructor);
                    if let (Some(d), Ok((_, Some(f)))) = (mio, m.miembro(*b, x)) && g.ambitos[f].que == Que::Funcion && f != d { bien(&mut o, nodo[d], Relacion::Hereda, nodo[f], Certeza::Segura, Fuente::Sintaxis) }
                }
            }
        }
        let usa = |o: &mut Obra, c: &Camino, que: Relacion| {
            // Dar valor a una variable la escribe, aunque valga lo mismo que otra cosa.
            if let (Relacion::Escribe, [x]) = (que, &c[..]) {
                let s = m.ambito_de(k, x).unwrap_or(0);
                // La variable que guarda una clase es la clase.
                if m.ligados[s].get(x.as_str()).is_some_and(|l| l.iter().any(|v| matches!(v, Valor::Def(d) if g.ambitos[*d].que == Que::Clase))) { return }
                let d = if s == 0 { dato(o, 0, x) } else if g.ambitos[s].que == Que::Clase { campo(o, s, x) } else { return };
                return bien(o, de, que, d, Certeza::Segura, Fuente::Sintaxis);
            }
            let (r, cz, f) = m.resolver(k, c, 0);
            // Sin `self.`, un nombre desconocido puede ser de la clase de la que se hereda, que está en otro archivo.
            if g.reglas.miembros_a_la_vista && c.len() == 1 && matches!(r, Res::Fuera(_)) && de != NADA && m.ambito_de(k, &c[0]).is_none() && let Some(t) = m.clase_actual(k) && let Err(Some(b)) = m.miembro(t, &c[0]) {
                return o.quiza.push((de, que, format!("{b}.{}", c[0]), c[0].clone()));
            }
            // De `a.b.c` también se lee `a`, o se usa si es una clase.
            if c.len() > 1 && c[0] != SUPER {
                match m.resolver(k, &c[..1], 0) {
                    (Res::Dato(s, x), z, _) => { let d = dato(o, s, &x); bien(o, de, Relacion::Lee, d, z, Fuente::Sintaxis) }
                    (Res::Clase(x), z, _) => bien(o, de, Relacion::Usa, nodo[x], z, Fuente::Sintaxis),
                    _ => {}
                }
            }
            let lee = if que == Relacion::Llama { Relacion::Lee } else { que };
            match r {
                Res::Funcion(x) => bien(o, de, if que == Relacion::Llama { que } else { Relacion::Cita }, nodo[x], cz, f),
                Res::Clase(x) => {
                    bien(o, de, Relacion::Usa, nodo[x], cz, f);
                    if que == Relacion::Llama && let Some(i) = constructor(x) { bien(o, de, que, nodo[i], cz, f) }
                }
                Res::Dato(s, x) => { let d = dato(o, s, &x); bien(o, de, lee, d, cz, f) }
                Res::Campo(s, x) => { let d = campo(o, s, &x); bien(o, de, lee, d, cz, f) }
                Res::Fuera(s) => { let d = o.de_fuera(&s); bien(o, de, match que { Relacion::Lee => Relacion::Cita, q => q }, d, cz, f) }
                // Quizá lo defina otro archivo.
                Res::Nada if que == Relacion::Llama && c.len() > 1 && de != NADA && !CORRIENTES.contains(&c[c.len() - 1].as_str()) && !m.metodos.contains_key(c[c.len() - 1].as_str()) => o.por_nombre.push((de, c[c.len() - 1].clone())),
                Res::Objeto(_) | Res::Nada => {}
            }
        };
        for h in &a.hechos {
            match h {
                Hecho::Llama(c) => usa(&mut o, c, Relacion::Llama),
                Hecho::Lee(c) => usa(&mut o, c, Relacion::Lee),
                Hecho::Escribe(c) | Hecho::Ata(c, ..) => usa(&mut o, c, Relacion::Escribe),
                Hecho::Texto(t) => if !t.is_empty() { let s = o.cadena(t); if de != NADA { o.une(de, Relacion::Cita, s, Certeza::Segura, Fuente::Sintaxis) } },
                Hecho::Importa { modulo, .. } => { let i = o.de_fuera(modulo); if nodo[0] != NADA { o.une(nodo[0], Relacion::Importa, i, Certeza::Segura, Fuente::Sintaxis) } }
            }
        }
    }
    for (n, c) in &g.publica {
        let x = match m.resolver(0, c, 0).0 { Res::Funcion(x) | Res::Clase(x) => nodo[x], Res::Dato(0, x) => dato(&mut o, 0, &x), Res::Fuera(s) => o.de_fuera(&s), _ => NADA };
        if x != NADA { o.publica.push((if n.is_empty() { g.modulo.clone() } else { format!("{}.{n}", g.modulo) }, x)) }
    }
    // Lo que solo se define y nadie toca también está en el programa.
    for (s, l) in m.ligados.iter().enumerate().filter(|(s, _)| *s == 0 || g.ambitos[*s].que == Que::Clase) {
        for x in l.iter().filter(|x| !x.1.is_empty() && x.1.iter().all(|v| matches!(v, Valor::Dato | Valor::Alias(..)))).map(|x| *x.0) {
            if s == 0 { dato(&mut o, s, x); } else { campo(&mut o, s, x); }
        }
    }
    o
}
/// Busca en el texto la línea de cada clase y función. `declara` da el nombre que declara una línea. Si un nombre no aparece
/// tantas veces como se define, no se sabe cuál es cuál y se queda sin línea.
pub fn situar(g: &mut Guion, texto: &str, declara: impl Fn(&str) -> Option<&str>) {
    let mut hay: FxHashMap<&str, Vec<u32>> = FxHashMap::default();
    for (k, l) in texto.lines().enumerate() { if let Some(n) = declara(l) { hay.entry(n).or_default().push(k as u32 + 1) } }
    let mut son: FxHashMap<String, Vec<usize>> = FxHashMap::default();
    for (k, a) in g.ambitos.iter().enumerate().skip(1) { if matches!(a.que, Que::Clase | Que::Funcion) { son.entry(corto(&a.nombre).rsplit('.').next().unwrap_or_default().to_string()).or_default().push(k) } }
    for (n, v) in son {
        let l = hay.get(n.as_str()).map_or(&[][..], |l| l);
        for (i, k) in v.iter().enumerate() { g.ambitos[*k].linea = if l.len() == v.len() { l[i] } else { 0 } }
    }
}

#[cfg(test)]
mod pruebas {
    use super::*;
    use Hecho::*;
    fn c(t: &str) -> Camino { t.split('.').map(String::from).collect() }
    fn a(que: Que, nombre: &str, padre: usize, yo: Option<&str>, locales: &[&str], bases: &[&str], hechos: Vec<Hecho>) -> Ambito {
        Ambito { que, nombre: nombre.into(), linea: 0, padre, yo: yo.map(String::from), locales: locales.iter().map(|x| x.to_string()).collect(), bases: bases.iter().map(|b| c(b)).collect(), hechos }
    }
    fn aristas(g: &Grafo) -> Vec<String> {
        let n = |k: u32| g.nodos[k as usize].nombre.trim_start_matches("m.").to_string();
        g.aristas.iter().filter(|a| !matches!(a.que, Relacion::Contiene) && g.nodos[a.de as usize].clase != Clase::Programa).map(|a| format!("{} {}{} {}", n(a.de), a.que.clave(), if a.certeza == Certeza::Segura { "" } else { "?" }, n(a.a))).collect()
    }
    #[test]
    fn nombres() {
        let g = Guion { modulo: "m".into(), archivo: "m.py".into(), entrega: None, publica: vec![], reglas: Reglas { constructor: "__init__", miembros_a_la_vista: false, yo_supuesto: false, por_texto: false }, ambitos: vec![
            a(Que::Modulo, "", 0, None, &[], &[], vec![Importa { modulo: "json".into(), nombre: None, como: Some("json".into()) }, Importa { modulo: "otro".into(), nombre: Some("leer".into()), como: Some("leer".into()) }, Escribe(c("total"))]),
            a(Que::Clase, "A", 0, None, &[], &[], vec![]),
            a(Que::Funcion, "__init__", 1, Some("self"), &["self"], &[], vec![Escribe(c("self.n"))]),
            a(Que::Funcion, "ver", 1, Some("self"), &["self"], &[], vec![Llama(c("self.valor")), Lee(c("self.n"))]),
            a(Que::Funcion, "valor", 1, Some("self"), &["self"], &[], vec![]),
            a(Que::Clase, "B", 0, None, &[], &["A"], vec![]),
            a(Que::Funcion, "valor", 5, Some("self"), &["self"], &[], vec![Llama(c("super().valor")), Llama(c("total"))]),
            a(Que::Funcion, "f", 0, None, &["x", "y"], &[], vec![Ata(c("x"), c("B"), true), Llama(c("B")), Llama(c("x.ver")), Llama(c("json.loads")), Llama(c("leer")), Llama(c("y.ver")), Llama(c("y.valor")), Llama(c("print"))]),
            a(Que::Anonima, "", 7, None, &["z"], &[], vec![Llama(c("f")), Lee(c("z"))]),
        ] };
        let r = aristas(&resolver(&g).acabar());
        let mut e = vec!["A.__init__ escribe A.n", "A.ver llama? A.valor", "A.ver lee A.n", "B hereda A", "B.valor hereda A.valor", "B.valor llama A.valor", "B.valor lee total",
            "f usa B", "f llama A.__init__", "f llama A.ver", "f llama json.loads", "f llama otro.leer", "f llama f", "f llama print", " escribe total", " importa json", " importa otro"];
        let mut r: Vec<String> = r.into_iter().map(|x| if let Some(x) = x.strip_prefix("m ") { format!(" {x}") } else { x }).collect();
        // `y` es un parámetro: `ver` solo hay uno, `valor` hay dos. Con `x.ver` queda la mejor de las dos.
        r.sort(); e.sort();
        assert_eq!(r, e);
    }
    #[test]
    fn entre_archivos() {
        let uno = |modulo: &str, hechos| resolver(&Guion { modulo: modulo.into(), archivo: format!("{modulo}.js"), entrega: None, publica: vec![], reglas: Reglas { constructor: "constructor", miembros_a_la_vista: false, yo_supuesto: false, por_texto: false }, ambitos: vec![a(Que::Modulo, "", 0, None, &[], &[], hechos), a(Que::Funcion, "leer", 0, None, &[], &[], vec![])] });
        let mut x = uno("programa", vec![Importa { modulo: "./util".into(), nombre: Some("leer".into()), como: Some("l".into()) }, Llama(c("l"))]);
        x.renombrar_modulo("programa", "src/app", "/");
        x.sumar(uno("src/util", vec![]));
        assert_eq!(aristas(&x.acabar()), ["src/app llama src/util.leer", "src/app importa src/util"]);
    }
    #[test]
    fn ciclos() {
        let g = Guion { modulo: "m".into(), archivo: "m".into(), entrega: None, publica: vec![], reglas: Reglas { constructor: "", miembros_a_la_vista: true, yo_supuesto: false, por_texto: false }, ambitos: vec![
            a(Que::Modulo, "", 0, None, &[], &[], vec![Ata(c("a"), c("b"), false), Ata(c("b"), c("a"), false), Llama(c("a.x.y")), Llama(vec![]), Lee(c(""))]),
            a(Que::Clase, "A", 0, None, &[], &["B"], vec![]), a(Que::Clase, "B", 0, None, &[], &["A", "B"], vec![Llama(c("super().x"))]),
        ] };
        resolver(&g).acabar();
    }
}
