//! Cambia nombres en un texto ya escrito en Python, Lua o C, y las variables de los métodos en Java y C#.
//!
//! Cambia todos los usos o ninguno: si un nombre nuevo pudiera confundirse con otro, o si no se sabe qué usos son del
//! programa, no se toca y se dice por qué. Al acabar, el texto se vuelve a leer y cada nombre tiene que referirse a lo mismo.
use crate::ambitos::*;
use crate::renombrar::*;
use crate::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Miembros de los objetos de Python que los programas también definen.
const DE_PYTHON: &[&str] = &[
    "add", "append", "clear", "copy", "count", "decode", "difference", "discard", "encode", "endswith", "extend", "find", "format", "get", "index", "insert", "intersection", "items", "join", "keys", "lower", "lstrip", "partition", "pop", "popitem", "read",
    "readline", "readlines", "remove", "replace", "reverse", "rfind", "rsplit", "rstrip", "seek", "send", "setdefault", "sort", "split", "splitlines", "startswith", "strip", "sub", "tell", "throw", "title", "translate", "union", "update", "upper",
    "values", "write", "writelines", "close", "flush", "fileno", "isatty", "args", "name", "value", "real", "imag", "group", "groups", "match", "search", "run", "start", "stop", "step", "acquire", "release", "wait", "set", "put", "cancel", "result",
    "setUp", "tearDown", "isoformat", "year", "month", "day", "hour", "minute", "second", "errno", "strerror", "filename", "default", "encoding", "path", "open", "exists", "parent", "stem", "suffix", "data", "forward", "emit", "handle", "fields",
];
const DE_LUA: &[&str] = &["byte", "char", "dump", "find", "format", "gmatch", "gsub", "len", "lower", "match", "rep", "reverse", "sub", "upper", "pack", "unpack", "read", "write", "lines", "close", "flush", "seek", "setvbuf", "insert", "remove", "concat", "sort", "n"];
const LIBRES_LUA: &[&str] = &["_G", "_VERSION", "_ENV", "assert", "collectgarbage", "dofile", "error", "getmetatable", "ipairs", "load", "loadfile", "loadstring", "next", "pairs", "pcall", "print", "rawequal", "rawget", "rawlen", "rawset", "require", "select", "setfenv", "getfenv", "setmetatable", "tonumber", "tostring", "type", "unpack", "xpcall", "warn", "module", "arg", "coroutine", "debug", "io", "math", "os", "package", "string", "table", "utf8", "bit", "bit32", "jit", "ffi"];

/// Nombre del lenguaje y lo que en él se puede cambiar.
fn admite(l: L) -> (&'static str, &'static str) {
    match l {
        L::Python => ("Python", "se nombran las clases, las funciones, las variables y los campos; un módulo se llama como su archivo"),
        L::Lua => ("Lua", "se nombran las funciones, las variables y los campos; un módulo se llama como su archivo"),
        L::C => ("WebAssembly", "solo hay funciones, variables globales y variables locales: no tiene clases ni campos"),
        L::Java => ("Java", "esto no tiene nombre propio"),
        L::CSharp => ("C#", "esto no tiene nombre propio"),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Sim(usize, u32);

struct Mesa<'a> {
    rutas: &'a [&'a str],
    textos: &'a [&'a str],
    h: Vec<Option<Hoja>>,
    /// Ámbitos que tienen nodo en el grafo, por archivo.
    con_nodo: Vec<FxHashMap<u32, u32>>,
}
/// Lo que cambia, ya decidido.
#[derive(Default)]
struct Plan {
    sims: FxHashMap<Sim, String>,
    miembros: FxHashMap<(L, String), String>,
    /// Variables globales de Lua que nadie declara con `local`.
    globales: FxHashMap<String, String>,
    /// Argumentos con nombre: (archivo, trozo) → nombre nuevo.
    claves: FxHashMap<(usize, u32), String>,
}

impl<'a> Mesa<'a> {
    fn hoja(&self, k: usize) -> Option<&Hoja> {
        self.h.get(k)?.as_ref()
    }
    fn txt(&self, k: usize, j: usize) -> &'a str {
        self.hoja(k).map_or("", |h| h.txt(self.textos[k], j))
    }
    /// El nombre de algo donde se define, si aquí se le da otro al pedirlo.
    fn real(&self, k: usize, j: usize) -> &str {
        let x = self.txt(k, j);
        self.hoja(k).and_then(|h| h.modulos.iter().find(|m| m.0 == x)).and_then(|m| m.1.split_once('\0')).map_or(x, |m| m.1)
    }
    /// El módulo del programa que se llama así, visto desde un archivo.
    fn modulo(&self, desde: usize, m: &str) -> Option<usize> {
        let suyo = |r: &str| { let r = r.strip_suffix(".py").or(r.strip_suffix(".lua")).unwrap_or(r); r.strip_suffix("/__init__").unwrap_or(r).to_string() };
        let puntos = m.len() - m.trim_start_matches('.').len();
        let resto = m.trim_start_matches('.').replace('.', "/");
        if puntos > 0 {
            let mut d: Vec<&str> = self.rutas[desde].split('/').collect();
            for _ in 0..puntos { d.pop(); }
            if !resto.is_empty() { d.push(&resto) }
            let r = d.join("/");
            return self.rutas.iter().position(|x| suyo(x) == r);
        }
        if resto.is_empty() { return None }
        let v: Vec<usize> = (0..self.rutas.len()).filter(|k| { let r = suyo(self.rutas[*k]); r == resto || r.ends_with(&format!("/{resto}")) }).collect();
        v.iter().copied().find(|k| suyo(self.rutas[*k]) == resto).or(if v.len() == 1 { Some(v[0]) } else { None })
    }
    /// `m.x`: el módulo del programa al que se le pide, si lo que hay delante del punto lo es.
    fn de_modulo(&self, k: usize, j: usize) -> Option<usize> {
        let h = self.hoja(k)?;
        if h.l != L::Python { return None }
        let mut i = j;
        let mut partes = vec![];
        while i >= 2 && self.txt(k, i - 1) == "." && h.tz[i - 2].q == Q::Id { partes.push(self.txt(k, i - 2)); i -= 2 }
        if partes.is_empty() || i >= 1 && self.txt(k, i - 1) == "." { return None }
        partes.reverse();
        let (_, m) = h.modulos.iter().rev().find(|x| x.0 == partes[0])?;
        let mut m = match m.split_once('\0') { Some((a, b)) => if a.ends_with('.') { format!("{a}{b}") } else { format!("{a}.{b}") }, None => m.clone() };
        for p in &partes[1..] { m.push('.'); m.push_str(p) }
        self.modulo(k, &m)
    }
    /// El símbolo de una función o una clase, o el miembro que es.
    fn dueno(&self, k: usize, a: u32) -> Option<Result<u32, String>> {
        let h = self.hoja(k)?;
        let j = h.ambitos.get(a as usize)?.nombre;
        if j == NADA { return None }
        Some(match h.papel[j as usize] { Papel::Nombre(Some(s)) => Ok(s), Papel::Miembro => Err(self.txt(k, j as usize).to_string()), Papel::Nombre(None) if h.l == L::Lua => return None, _ => return None })
    }
}

/// Cambia los nombres pedidos en estos textos (ruta y contenido) y en su grafo. Lo que no se puede, se devuelve con su motivo;
/// lo segundo es lo que conviene saber de lo que sí se ha cambiado.
pub fn renombrar(v: &mut [(&str, &mut String)], o: &mut Obra, pedidos: &Pedidos) -> (Rechazos, Vec<String>) {
    if pedidos.is_empty() { return Default::default() }
    let (textos, nombres, no, notas) = {
        let rutas: Vec<&str> = v.iter().map(|x| x.0).collect();
        let t: Vec<&str> = v.iter().map(|x| x.1.as_str()).collect();
        hacer(&rutas, &t, o, pedidos)
    };
    for (k, t) in textos.into_iter().enumerate() { if let Some(t) = t { *v[k].1 = t } }
    o.poner_nombres(&nombres);
    (no, notas)
}

type Hecho = (Vec<Option<String>>, Vec<(u32, String)>, Rechazos, Vec<String>);
fn hacer(rutas: &[&str], textos: &[&str], o: &Obra, pedidos: &Pedidos) -> Hecho {
    let (mut no, mut notas): (Rechazos, Vec<String>) = Default::default();
    let de_ruta: FxHashMap<&str, usize> = rutas.iter().enumerate().map(|(k, r)| (*r, k)).collect();
    let archivo = |n: u32| -> Option<usize> { de_ruta.get(o.ver(o.ver(n)?.archivo)?.nombre.as_str()).copied() };
    let corto = |n: &Nodo| n.nombre.rsplit('.').next().unwrap_or("").to_string();
    // Solo se leen los archivos de los lenguajes que hacen falta; de Java y C#, solo el que se cita.
    let nodo_de = |id: &str| o.hay(de_local(id).map_or(id, |x| x.0));
    let lenguas: FxHashSet<L> = pedidos.keys().filter_map(|i| archivo(nodo_de(i)?)).filter_map(|k| lengua(rutas[k])).collect();
    let citados: FxHashSet<usize> = pedidos.keys().filter_map(|i| archivo(nodo_de(i)?)).collect();
    let h: Vec<Option<Hoja>> = rutas.iter().enumerate().map(|(k, r)| lengua(r).filter(|l| lenguas.contains(l) && (*l != L::Java || citados.contains(&k))).map(|l| Hoja::leer(textos[k], l))).collect();
    let mut m = Mesa { rutas, textos, h, con_nodo: vec![FxHashMap::default(); rutas.len()] };
    for (i, n) in o.nodos().iter().enumerate().filter(|n| matches!(n.1.clase, Clase::Funcion | Clase::Clase) && n.1.linea > 0) {
        let Some(k) = archivo(i as u32) else { continue };
        let Some(h) = m.hoja(k) else { continue };
        if let Some(a) = ambito_de(h, textos[k], n) { m.con_nodo[k].insert(i as u32, a); }
    }
    let padres = o.padres();
    let ajenos: FxHashSet<&str> = o.nodos().iter().filter(|n| n.clase == Clase::Importacion).filter_map(|n| n.nombre.rsplit_once('.')).map(|x| x.1).collect();
    let mut conocidos: FxHashSet<&str> = o.nodos().iter().filter(|n| matches!(n.clase, Clase::Funcion | Clase::Clase | Clase::Importacion)).map(|n| n.nombre.rsplit('.').next().unwrap_or("")).collect();
    conocidos.extend(["cls", "super", "print", "sorted", "min", "max", "open", "int", "str", "dict", "sum", "enumerate", "zip", "property", "round", "type", "base", "this"]);
    // Miembros de cada lenguaje.
    let mut miembros: FxHashSet<(L, &str)> = FxHashSet::default();
    for (k, h) in m.h.iter().enumerate() { if let Some(h) = h { for (j, p) in h.papel.iter().enumerate() { if matches!(p, Papel::Miembro | Papel::Junto(_)) { miembros.insert((h.l, m.txt(k, j))); } } } }

    let mut plan = Plan::default();
    let mut nombres: Vec<(u32, String)> = vec![];
    for (id, nuevo) in pedidos {
        let mut fuera = |x: &str| no.push((id.clone(), x.to_string()));
        let Some(n) = nodo_de(id) else { fuera("ya no está en el programa"); continue };
        let nodo = &o.nodos()[n as usize];
        if nodo.clase == Clase::Importacion { fuera("es de fuera del programa: su nombre lo decide quien lo hizo"); continue }
        let Some(k) = archivo(n) else { fuera("no aparece en ningún archivo de código"); continue };
        let Some(l) = lengua(rutas[k]) else { fuera(&format!("en los archivos «{}» todavía no se pueden cambiar nombres", rutas[k].rsplit('.').next().unwrap_or(""))); continue };
        let Some(h) = m.hoja(k) else { fuera("no se puede leer su archivo"); continue };
        let (dicho, solo) = admite(l);
        if !vale(l, nuevo) { fuera(&format!("«{nuevo}» no sirve como nombre en {dicho}")); continue }
        // Qué se pide.
        let mut miembro: Option<String> = None;
        let mut pide: Vec<u32> = vec![];
        let c = corto(nodo);
        if let Some((_, x)) = de_local(id) {
            let Some(a) = m.con_nodo[k].get(&n).copied() else { fuera("no se encuentra su función en el código"); continue };
            let suyos: FxHashSet<u32> = m.con_nodo[k].values().copied().collect();
            pide = (0..h.simbolos.len() as u32).filter(|s| h.simbolos[*s as usize].nombre == x).filter(|s| {
                let mut b = h.simbolos[*s as usize].ambito;
                while b != NADA { if suyos.contains(&b) { return b == a } b = h.ambitos[b as usize].padre }
                false
            }).collect();
            if pide.is_empty() { fuera(&format!("en esa función no se declara ninguna variable «{x}»")); continue }
        } else {
            match nodo.clase {
                Clase::Clase | Clase::Funcion | Clase::Campo | Clase::Dato if l != L::Java && l != L::CSharp => {}
                _ => { fuera(&format!("en {dicho} {solo}")); continue }
            }
            let en_clase = o.ver(padres[n as usize]).is_some_and(|p| p.clase == Clase::Clase);
            match m.con_nodo[k].get(&n).and_then(|a| m.dueno(k, *a)) {
                Some(Ok(s)) => pide.push(s),
                Some(Err(x)) => miembro = Some(x),
                None if nodo.clase == Clase::Campo || en_clase => miembro = Some(c.clone()),
                None => match h.simbolo(0, &c) {
                    Some(s) => pide.push(s),
                    None if l == L::Lua => {
                        if LIBRES_LUA.contains(&c.as_str()) { fuera("es de la biblioteca de Lua"); continue }
                        let usos = |x: &str| m.h.iter().enumerate().any(|(k, h)| h.as_ref().is_some_and(|h| h.l == L::Lua && h.papel.iter().enumerate().any(|(j, p)| matches!(p, Papel::Nombre(_)) && m.txt(k, j) == x)));
                        if !usos(&c) { miembro = Some(c.clone()) } else {
                            if LIBRES_LUA.contains(&nuevo.as_str()) || usos(nuevo) || plan.globales.values().any(|x| x == nuevo) { fuera(&format!("ya se usa «{nuevo}»")); continue }
                            plan.globales.insert(c.clone(), nuevo.clone());
                            nombres.push((n, nuevo.clone()));
                            continue;
                        }
                    }
                    None if l == L::C && nodo.clase == Clase::Dato => {
                        nombres.push((n, nuevo.clone()));
                        notas.push(format!("«{nuevo}» es una dirección de la memoria: en el código sigue escrita como número"));
                        continue;
                    }
                    None => { fuera("no se encuentra dónde se declara"); continue }
                },
            }
        }
        if let Some(x) = miembro {
            let doble = |x: &str| x.starts_with("__");
            if l == L::Python && doble(&x) && x.ends_with("__") || l == L::Lua && doble(&x) { fuera(&format!("«{x}» lo busca el propio lenguaje por su nombre")); continue }
            if l == L::Python && doble(&x) != doble(nuevo) { fuera("los nombres que empiezan por dos guiones son privados de su clase: el nuevo tiene que empezar igual que el viejo"); continue }
            let de_todos = |x: &str| match l { L::Python => DE_PYTHON, L::Lua => DE_LUA, _ => &[] }.contains(&x);
            if de_todos(&x) { fuera(&format!("«{x}» también es un miembro de los objetos del lenguaje: no se sabe qué usos son del programa")); continue }
            if ajenos.contains(x.as_str()) { fuera(&format!("«{x}» también es un miembro de algo de fuera: no se sabe qué usos son del programa")); continue }
            // `function love.update()`: lo llama quien ejecuta el programa.
            if l == L::Lua && nodo.linea > 0 && let Some(a) = m.con_nodo[k].get(&n) {
                let j = h.ambitos[*a as usize].nombre as usize;
                if j >= 2 && j < h.tz.len() && h.papel[j - 2] == Papel::Nombre(None) && { let d = m.txt(k, j - 2); !m.h.iter().enumerate().any(|(q, h)| h.as_ref().is_some_and(|h| h.papel.iter().enumerate().any(|(j, p)| matches!(p, Papel::Nombre(_)) && m.txt(q, j) == d && m.txt(q, j + 1) == "="))) } { fuera("lo pone en algo de fuera, que lo busca por su nombre"); continue }
            }
            let q = (l, x.clone());
            match plan.miembros.get(&q) {
                Some(y) if y != nuevo => { fuera(&format!("otros miembros que se llaman «{x}» reciben otro nombre, y no se sabe cuál es cada uno")); continue }
                Some(_) => continue,
                None => {}
            }
            if miembros.contains(&(l, nuevo.as_str())) || de_todos(nuevo) || plan.miembros.iter().any(|p| p.0.0 == l && p.1 == nuevo) { fuera(&format!("ya hay un miembro «{nuevo}»")); continue }
            // Con los campos que una clase de Python declara se la llama por su nombre.
            for (f, h) in m.h.iter().enumerate() {
                let Some(h) = h else { continue };
                if h.l != l { continue }
                let clases: Vec<&str> = m.h.iter().enumerate().flat_map(|(q, h)| h.iter().flat_map(move |h| h.anotados.iter().map(move |a| (q, h, a)))).filter(|(_, _, a)| a.1 == x).map(|(q, h, a)| m.txt(q, h.ambitos[a.0 as usize].nombre as usize)).collect();
                for (j, p) in h.papel.iter().enumerate() {
                    if let Papel::Clave(c) = p && m.txt(f, j) == x && (l == L::Python) {
                        let quien = m.real(f, *c as usize);
                        let patron = (0..j).rev().find(|q| h.tz[*q].abre.is_some()).is_some_and(|q| m.txt(f, q) == "case");
                        if patron || !clases.is_empty() && (quien == "replace" || desciende(o, quien, &clases)) { plan.claves.insert((f, j as u32), nuevo.clone()); }
                    }
                }
            }
            if textos.iter().enumerate().any(|(q, t)| m.hoja(q).is_some_and(|h| h.l == l) && (t.contains(&format!("\"{x}\"")) || t.contains(&format!("'{x}'")))) { notas.push(format!("«{x}» también aparece como texto en el programa: si con él se busca el miembro, habrá que cambiarlo a «{nuevo}»")) }
            plan.miembros.insert(q, nuevo.clone());
            continue;
        }
        // Una variable: que nadie más se llame así donde se ve, y que nadie la busque por su nombre.
        let mut claves: Vec<((usize, u32), String)> = vec![];
        let mal = pide.iter().find_map(|s| {
            let x = &h.simbolos[*s as usize];
            if x.implicito { return Some(format!("«{}» no se declara escribiendo su nombre: lo pone el lenguaje", x.nombre)) }
            if x.nombre == *nuevo { return None }
            if l == L::Python && x.param && matches!(x.nombre.as_str(), "self" | "cls") { return Some("es el nombre que todo el mundo espera para el propio objeto".into()) }
            if h.ambitos.iter().enumerate().any(|(b, a)| a.opaco && h.dentro(b as u32, x.ambito)) { return Some("el código busca sus variables por su nombre al ejecutarse (eval, locals…)".into()) }
            if h.pre.iter().any(|p| palabra(&textos[k][p.0..p.1], &x.nombre) || palabra(&textos[k][p.0..p.1], nuevo)) { return Some("aparece en una línea del preprocesador".into()) }
            if l == L::C && m.h.iter().enumerate().any(|(q, h)| q != k && h.is_some() && rutas[q].ends_with(".h") && (palabra(textos[q], nuevo) || x.ambito == 0 && palabra(textos[q], &x.nombre))) { return Some(format!("«{nuevo}» o su nombre de ahora están en un archivo de cabecera")) }
            let choca = h.papel.iter().enumerate().any(|(j, p)| matches!(p, Papel::Nombre(_) | Papel::Junto(_) | Papel::Modulo(_) | Papel::Trae(..)) && h.dentro(h.de[j], x.ambito) && m.txt(k, j) == nuevo)
                || h.simbolos.iter().any(|y| y.nombre == *nuevo && h.dentro(y.ambito, x.ambito))
                || plan.sims.iter().any(|(q, n)| q.0 == k && n == nuevo && { let y = h.simbolos[q.1 as usize].ambito; h.dentro(y, x.ambito) || h.dentro(x.ambito, y) });
            if choca { return Some(format!("ya hay otro «{nuevo}» en el mismo sitio")) }
            // Una clase de dentro de la función con un miembro que se llama igual.
            if l == L::Python && x.ambito != 0 && h.ambitos.iter().enumerate().any(|(b, a)| a.que == A::Clase && h.dentro(b as u32, x.ambito) && h.simbolo(b as u32, &x.nombre).is_some()) { return Some("una clase de dentro tiene un miembro que se llama igual".into()) }
            // El constructor completo de un registro de Java repite los nombres de sus componentes.
            if l == L::Java && x.param && let a = &h.ambitos[x.ambito as usize] && a.que == A::Funcion && a.nombre != NADA && a.padre != NADA && let c = &h.ambitos[a.padre as usize] && c.nombre != NADA && c.nombre > 0 && m.txt(k, c.nombre as usize - 1) == "record" && m.txt(k, c.nombre as usize) == m.txt(k, a.nombre as usize) { return Some("el constructor de un registro llama a sus parámetros como a los componentes: cambia el nombre del campo".into()) }
            // Los argumentos que se dan por su nombre a algo que no se sabe qué función es.
            if x.param && matches!(l, L::Python | L::CSharp) && m.h.iter().enumerate().any(|(q, g)| g.as_ref().is_some_and(|g| g.l == l && g.papel.iter().enumerate().any(|(j, p)| matches!(p, Papel::Clave(c) if m.txt(q, j) == x.nombre && (h.ambitos[x.ambito as usize].que == A::Bloque || !conocidos.contains(m.txt(q, *c as usize)) || g.es_variable(*c)))))) { return Some(format!("a alguna función que no se sabe cuál es se le da «{}» por su nombre", x.nombre)) }
            // Y los que se dan a las que sí.
            if x.param && matches!(l, L::Python | L::CSharp) && h.ambitos[x.ambito as usize].que == A::Funcion {
                let f = h.ambitos[x.ambito as usize].nombre;
                if f == NADA { return None }
                let f = m.txt(k, f as usize);
                let clase = |a: u32| { let p = h.ambitos[a as usize].padre; (p != NADA && h.ambitos[p as usize].que == A::Clase).then(|| m.txt(k, h.ambitos[p as usize].nombre as usize)) };
                let hace = matches!(f, "__init__" | "__new__") || l == L::CSharp && clase(x.ambito) == Some(f);
                let base = [clase(x.ambito).unwrap_or(f)];
                let mut otras = false;
                for (q, g) in m.h.iter().enumerate() {
                    let Some(g) = g.as_ref().filter(|g| g.l == l) else { continue };
                    for (j, p) in g.papel.iter().enumerate() {
                        let Papel::Clave(c) = p else { continue };
                        if m.txt(q, j) != x.nombre { continue }
                        let quien = m.real(q, *c as usize);
                        if quien == f || hace && (matches!(quien, "cls" | "__init__" | "__new__" | "base" | "this") || desciende(o, quien, &base)) { claves.push(((q, j as u32), nuevo.clone())); otras = true }
                    }
                }
                let iguales = o.nodos().iter().filter(|n| n.clase == Clase::Funcion && corto(n) == f).count();
                if otras && iguales > 1 && !(hace && clase(x.ambito).is_some_and(|_| l == L::Python)) { return Some(format!("hay {iguales} funciones «{f}» y a alguna se le da «{}» por su nombre: no se sabe a cuál", x.nombre)) }
            }
            None
        });
        if let Some(x) = mal { fuera(&x); continue }
        plan.claves.extend(claves);
        for s in &pide { plan.sims.insert(Sim(k, *s), nuevo.clone()); }
        // Quien lo toma de este módulo lo conoce por el mismo nombre, si no lo tiene ya ocupado.
        if l == L::Python && de_local(id).is_none() {
            for (q, g) in m.h.iter().enumerate().filter(|x| x.0 != k) {
                let Some(g) = g else { continue };
                for p in &g.papel {
                    let Papel::Trae(d, Some(s)) = p else { continue };
                    if g.simbolos[*s as usize].nombre == h.simbolos[pide[0] as usize].nombre && m.modulo(q, &g.pide[*d as usize]) == Some(k) && !(0..g.tz.len()).any(|j| g.tz[j].q == Q::Id && m.txt(q, j) == nuevo) && !plan.sims.iter().any(|(z, n)| z.0 == q && n == nuevo) { plan.sims.insert(Sim(q, *s), nuevo.clone()); }
                }
            }
        }
        if de_local(id).is_none() { nombres.push((n, nuevo.clone())) }
    }
    // Todos los miembros que se llaman igual han cambiado a la vez.
    for (i, n) in o.nodos().iter().enumerate() {
        let i = i as u32;
        if !matches!(n.clase, Clase::Campo | Clase::Funcion | Clase::Clase) || nombres.iter().any(|x| x.0 == i) { continue }
        let Some(k) = archivo(i) else { continue };
        let Some(x) = lengua(rutas[k]).and_then(|l| plan.miembros.get(&(l, corto(n)))) else { continue };
        let es = match m.con_nodo[k].get(&i).and_then(|a| m.dueno(k, *a)) { Some(d) => d.is_err(), None => n.clase == Clase::Campo || o.ver(padres[i as usize]).is_some_and(|p| p.clase == Clase::Clase) || lengua(rutas[k]) == Some(L::Lua) };
        if es { nombres.push((i, x.clone())) }
    }
    let nuevos: Vec<Option<String>> = (0..rutas.len()).map(|k| escribir(&m, &plan, k)).collect();
    // Cada nombre tiene que referirse a lo mismo que antes.
    for (k, t) in nuevos.iter().enumerate() {
        let (Some(t), Some(h)) = (t, m.hoja(k)) else { continue };
        let g = Hoja::leer(t, h.l);
        let igual = g.tz.len() != h.tz.len() || g.papel == h.papel;
        if !igual { return (vec![None; rutas.len()], vec![], pedidos.keys().map(|i| (i.clone(), format!("en {} algún nombre pasaría a referirse a otra cosa", rutas[k]))).collect(), vec![]) }
    }
    notas.sort();
    notas.dedup();
    (nuevos, nombres, no, notas)
}

/// El ámbito de una función o de una clase del grafo.
fn ambito_de(h: &Hoja, t: &str, n: &Nodo) -> Option<u32> {
    let c = n.nombre.rsplit('.').next().unwrap_or("");
    // Dos accesores de una misma propiedad comparten ámbito, y el nombre puede llevar delante `get_`.
    let suyo = |a: &Ambito| a.nombre == NADA || h.txt(t, a.nombre as usize) == c || matches!(h.l, L::Java | L::CSharp);
    // En Python la línea puede ser la de su primer decorador.
    let mas = if h.l == L::Python { 50 } else { 0 };
    let i = h.ambitos.partition_point(|a| a.que == A::Modulo);
    h.ambitos.iter().enumerate().skip(i).filter(|a| a.1.linea >= n.linea && a.1.linea <= n.linea + mas && (a.1.que == A::Funcion || a.1.que == A::Clase && n.clase == Clase::Clase) && suyo(a.1)).min_by_key(|a| (a.1.linea, a.0)).map(|a| a.0 as u32)
}

/// Variable de una función: su id, su nombre y las líneas en que aparece.
#[derive(Clone, Debug, PartialEq)]
pub struct Variable {
    pub id: String,
    pub nombre: String,
    pub lineas: Vec<u32>,
}
/// Las variables de las funciones de un archivo que se pueden citar para cambiarles el nombre. `nodos`: los del grafo que
/// están en él. Vacío si el lenguaje no se sabe leer así.
pub fn variables<'a>(ruta: &str, t: &str, nodos: impl Iterator<Item = &'a Nodo>) -> Vec<Variable> {
    let Some(l) = lengua(ruta) else { return vec![] };
    let h = Hoja::leer(t, l);
    let mut de: FxHashMap<u32, &str> = FxHashMap::default();
    for n in nodos.filter(|n| matches!(n.clase, Clase::Funcion | Clase::Clase) && n.linea > 0) { if let Some(a) = ambito_de(&h, t, n) { de.entry(a).or_insert(if n.clase == Clase::Funcion { &n.id } else { "" }); } }
    let suyos: FxHashSet<u32> = h.ambitos.iter().enumerate().filter_map(|a| match h.papel.get(a.1.nombre as usize)? { Papel::Nombre(Some(s)) if de.contains_key(&(a.0 as u32)) => Some(*s), _ => None }).collect();
    let mut v: Vec<Variable> = vec![];
    let mut sitio: FxHashMap<(&str, &str), usize> = FxHashMap::default();
    let mut de_sim: Vec<Option<usize>> = vec![None; h.simbolos.len()];
    for (s, x) in h.simbolos.iter().enumerate() {
        if x.implicito || x.nombre == "self" && l == L::Python || suyos.contains(&(s as u32)) || l == L::Lua && x.ambito == 0 { continue }
        let mut b = x.ambito;
        while b != NADA && !de.contains_key(&b) { b = h.ambitos[b as usize].padre }
        let Some(f) = de.get(&b).filter(|f| !f.is_empty()) else { continue };
        let k = *sitio.entry((f, &x.nombre)).or_insert_with(|| { v.push(Variable { id: local(f, &x.nombre), nombre: x.nombre.clone(), lineas: vec![] }); v.len() - 1 });
        de_sim[s] = Some(k);
    }
    for (j, p) in h.papel.iter().enumerate() {
        if let Papel::Nombre(Some(s)) | Papel::Junto(Some(s)) | Papel::Modulo(Some(s)) | Papel::Trae(_, Some(s)) = p && let Some(k) = de_sim[*s as usize] && v[k].lineas.last() != Some(&h.tz[j].linea) { v[k].lineas.push(h.tz[j].linea) }
    }
    v
}

/// ¿Es `quien` una de estas clases, o hereda de ellas?
fn desciende(o: &Obra, quien: &str, clases: &[&str]) -> bool {
    if clases.contains(&quien) { return true }
    let corto = |k: u32| o.ver(k).map_or("", |n| n.nombre.rsplit('.').next().unwrap_or(""));
    let mut v: Vec<u32> = (0..o.nodos().len() as u32).filter(|k| o.nodos()[*k as usize].clase == Clase::Clase && corto(*k) == quien).collect();
    let mut i = 0;
    while i < v.len() && v.len() < 200 {
        let de = v[i];
        for a in o.aristas().iter().filter(|a| a.que == Relacion::Hereda && a.de == de) { if clases.contains(&corto(a.a)) { return true } if !v.contains(&a.a) { v.push(a.a) } }
        i += 1;
    }
    false
}
/// ¿Aparece esa palabra entera?
fn palabra(t: &str, x: &str) -> bool {
    let es = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    !x.is_empty() && t.match_indices(x).any(|(i, _)| !es(t[..i].chars().next_back()) && !es(t[i + x.len()..].chars().next()))
}

fn escribir(m: &Mesa, plan: &Plan, k: usize) -> Option<String> {
    let h = m.hoja(k)?;
    let t = m.textos[k];
    let sim = |s: Option<u32>| s.and_then(|s| plan.sims.get(&Sim(k, s))).cloned();
    // Lo que cada módulo da con otro nombre.
    let de = |q: usize, x: &str| -> Option<String> { let g = m.hoja(q)?; plan.sims.get(&Sim(q, g.simbolo(0, x)?)).cloned() };
    let hay_py = h.l == L::Python && plan.sims.keys().any(|s| s.0 != k);
    let mut c: Vec<Cambio> = vec![];
    for (j, p) in h.papel.iter().enumerate() {
        let z = h.tz[j];
        let x = &t[z.a..z.b];
        let mie = || plan.miembros.get(&(h.l, x.to_string())).cloned();
        let n = match p {
            Papel::No => None,
            Papel::Nombre(None) if h.l == L::Lua => plan.globales.get(x).cloned(),
            // `from m import *`.
            Papel::Nombre(None) if hay_py => h.estrella.iter().find_map(|d| de(m.modulo(k, &h.pide[*d as usize])?, x)),
            Papel::Nombre(s) => sim(*s),
            Papel::Miembro => match m.de_modulo(k, j) { Some(q) => de(q, x), None => mie() },
            Papel::Clave(_) => plan.claves.get(&(k, j as u32)).cloned(),
            Papel::Junto(s) => match (mie(), sim(*s)) { (None, None) => None, (a, b) => { let (a, b) = (a.unwrap_or(x.into()), b.unwrap_or(x.into())); Some(if a == b { a } else { format!("{a} = {b}") }) } },
            Papel::Modulo(s) => sim(*s).map(|n| format!("{x} as {n}")),
            Papel::Trae(d, s) => match (m.modulo(k, &h.pide[*d as usize]).and_then(|q| de(q, x)), sim(*s)) { (None, None) => None, (a, b) => { let (a, b) = (a.unwrap_or(x.into()), b.unwrap_or(x.into())); Some(if a == b { a } else { format!("{a} as {b}") }) } },
            Papel::Pide(d) => m.modulo(k, &h.pide[*d as usize]).and_then(|q| de(q, x)),
        };
        if let Some(n) = n { c.push((z.a, z.b, n)) }
    }
    if h.l == L::Python { en_listas(m, plan, k, &mut c) }
    (!c.is_empty()).then(|| aplicar(t, c))
}
/// `__all__ = ["x"]` y `__slots__ = ("x",)`: ahí los nombres van como texto.
fn en_listas(m: &Mesa, plan: &Plan, k: usize, c: &mut Vec<Cambio>) {
    let Some(h) = m.hoja(k) else { return };
    let t = m.textos[k];
    for j in 0..h.tz.len() {
        let que = m.txt(k, j);
        if !matches!(que, "__all__" | "__slots__" | "__match_args__") || !matches!(m.txt(k, j + 1), "=" | "+=") { continue }
        let fin = (j + 1..h.tz.len()).find(|x| h.tz[*x].abre.is_some()).map_or(t.len(), |x| h.tz[x].a);
        for x in j + 2..h.tz.len() {
            let z = h.tz[x];
            if z.a >= fin { break }
            if z.q != Q::Txt { continue }
            let r = &t[z.a..fin];
            let Some(q) = r.chars().next().filter(|c| *c == '"' || *c == '\'') else { continue };
            let Some(f) = r[1..].find(q) else { continue };
            let x = &r[1..1 + f];
            let n = if que == "__all__" { h.simbolo(0, x).and_then(|s| plan.sims.get(&Sim(k, s))) } else { plan.miembros.get(&(L::Python, x.to_string())) };
            if let Some(n) = n { c.push((z.a + 1, z.a + 1 + f, n.clone())) }
        }
    }
}
