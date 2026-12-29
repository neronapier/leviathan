//! Lo que se sabe de un programa, en un solo grafo: qué hay en él, cómo se relaciona y de dónde sale cada relación.
//!
//! Todos los motores rellenan el mismo modelo con una [`Obra`]. Cada nodo tiene una identidad que no cambia al repetir el
//! análisis ni al corregir un nombre: una letra que dice qué es y lo que lo distingue en su programa.
//!
//! | Id | Qué es | Nativo | Gestionado |
//! |---|---|---|---|
//! | `p@` | programa | | |
//! | `a@` | archivo de código recuperado | | ruta |
//! | `m@` | módulo, paquete o espacio de nombres | primera función | nombre completo |
//! | `t@` | clase, estructura, enumeración | dónde se ve (`lev_proyecto::Ancla`) | nombre completo |
//! | `f@` | función o método | dirección | clase, nombre y descriptor |
//! | `k@` | campo | tipo y desplazamiento | clase y nombre |
//! | `d@` | dato global | dirección | nombre |
//! | `s@` | cadena | dirección | huella del texto |
//! | `r@` | recurso | ruta | ruta |
//! | `i@` | algo de fuera: función, clase o biblioteca | nombre | nombre |
//!
//! ```
//! use lev_grafo::*;
//! let mut o = Obra::default();
//! let (a, b) = (o.nodo(Clase::Funcion, "f@10", "suma"), o.nodo(Clase::Funcion, "f@20", "total"));
//! o.une(b, Relacion::Llama, a, Certeza::Segura, Fuente::Codigo);
//! let g = o.acabar();
//! let a = g.por_id("f@10").unwrap();
//! assert_eq!(g.quien_llama(a).len(), 1);
//! ```
#![forbid(unsafe_code)]
mod consulta;
pub mod dinamico;
mod exportar;
pub mod lugares;

pub use consulta::{Paso, Uso, Vecindad};
pub use exportar::{exportar, Formato};

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;

pub const NADA: u32 = u32::MAX;

macro_rules! enumerado {
    ($(#[$m:meta])* $n:ident { $($(#[$d:meta])* $v:ident = $id:literal, $t:literal;)* }) => {
        $(#[$m])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        pub enum $n { $($(#[$d])* $v,)* }
        impl $n {
            pub const TODAS: &'static [$n] = &[$($n::$v),*];
            /// Clave en las exportaciones y en la consola.
            pub fn clave(self) -> &'static str { match self { $($n::$v => $id,)* } }
            /// Como se lee en la ventana.
            pub fn texto(self) -> &'static str { match self { $($n::$v => $t,)* } }
            pub fn de_clave(s: &str) -> Option<Self> { match s { $($id => Some($n::$v),)* _ => None } }
        }
    };
}
enumerado! { Clase {
    Programa = "programa", "Programa";
    Archivo = "archivo", "Archivo";
    Modulo = "modulo", "Módulo";
    /// Con métodos: clase, interfaz, registro.
    Clase = "clase", "Clase";
    /// Sin ellos: estructura o enumeración.
    Tipo = "tipo", "Tipo";
    Funcion = "funcion", "Función";
    Campo = "campo", "Campo";
    Dato = "dato", "Dato global";
    Cadena = "cadena", "Cadena";
    Recurso = "recurso", "Recurso";
    /// Lo que el programa usa y no lleva dentro.
    Importacion = "importacion", "De fuera";
} }
enumerado! { Relacion {
    Contiene = "contiene", "contiene";
    Llama = "llama", "llama a";
    /// Toma su dirección o la guarda: puede acabar llamándola o usándolo.
    Cita = "cita", "cita";
    Lee = "lee", "lee";
    Escribe = "escribe", "escribe";
    Usa = "usa", "usa el tipo";
    /// Una clase de otra, o un método que redefine a otro.
    Hereda = "hereda", "hereda de";
    Importa = "importa", "importa";
    /// Son lo mismo a los dos lados de una frontera: una función nativa declarada en Java o en .NET, o importada de otro programa.
    Enlaza = "enlaza", "enlaza con";
} }
enumerado! {
/// La mejor va antes.
Certeza {
    /// Está escrito en el programa.
    Segura = "segura", "segura";
    /// Se sigue de lo que está escrito, pero podría no ser así al ejecutarse.
    Deducida = "deducida", "deducida";
} }
enumerado! {
/// De dónde sale una relación.
Fuente {
    Codigo = "codigo", "una instrucción";
    Formato = "formato", "las tablas del archivo";
    Datos = "datos", "un puntero en los datos";
    Sintaxis = "sintaxis", "el código fuente";
    Accesos = "accesos", "los accesos a memoria";
    Nombre = "nombre", "la coincidencia de nombres";
    Agrupacion = "agrupacion", "el reparto en módulos";
    Usuario = "usuario", "el usuario";
} }

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Nodo {
    pub clase: Clase,
    /// Nodo del programa al que pertenece; un programa, él mismo.
    pub programa: u32,
    pub id: String,
    pub nombre: String,
    /// Nodo del archivo en que está escrito, o `NADA`.
    pub archivo: u32,
    /// Línea de ese archivo, desde 1; 0 si no se sabe.
    pub linea: u32,
}
impl Nodo {
    /// Dirección de una función, un dato o una cadena de un programa nativo.
    pub fn dir(&self) -> Option<u64> {
        let r = self.id.strip_prefix("f@").or_else(|| self.id.strip_prefix("d@")).or_else(|| self.id.strip_prefix("s@"))?;
        u64::from_str_radix(r, 16).ok()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arista {
    pub de: u32,
    pub a: u32,
    pub que: Relacion,
    pub certeza: Certeza,
    pub fuente: Fuente,
    pub veces: u32,
}

/// Ordenado: los nodos por programa e id, las aristas por origen, relación y destino.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Grafo {
    pub nodos: Vec<Nodo>,
    pub aristas: Vec<Arista>,
    /// Lo que no cabe en el grafo, dicho con claridad.
    pub notas: Vec<String>,
    #[serde(skip)]
    indice: Indice,
}
/// Dónde empiezan las aristas de cada nodo. Se rehace al leer.
#[derive(Clone, Debug, Default)]
struct Indice {
    sale: Vec<u32>,
    llega: Vec<u32>,
    /// Aristas ordenadas por destino.
    por_destino: Vec<u32>,
}
impl PartialEq for Grafo {
    fn eq(&self, o: &Self) -> bool {
        self.nodos == o.nodos && self.aristas == o.aristas && self.notas == o.notas
    }
}

impl Grafo {
    /// Prepara las consultas. Hace falta tras leerlo del disco; `false` si sus partes no encajan.
    #[must_use]
    pub fn indexar(&mut self) -> bool {
        let n = self.nodos.len();
        let bien = self.nodos.iter().all(|x| (x.programa as usize) < n && (x.archivo == NADA || (x.archivo as usize) < n))
            && self.aristas.iter().all(|a| (a.de as usize) < n && (a.a as usize) < n)
            && self.aristas.is_sorted_by_key(|a| a.de);
        if !bien { return false }
        let cuenta = |de: &dyn Fn(&Arista) -> u32| {
            let mut v = vec![0u32; n + 1];
            for a in &self.aristas { v[de(a) as usize + 1] += 1 }
            for k in 0..n { v[k + 1] += v[k] }
            v
        };
        let (sale, llega) = (cuenta(&|a| a.de), cuenta(&|a| a.a));
        let (mut sitio, mut por_destino) = (llega.clone(), vec![0; self.aristas.len()]);
        for (k, a) in self.aristas.iter().enumerate() {
            let s = &mut sitio[a.a as usize];
            por_destino[*s as usize] = k as u32;
            *s += 1;
        }
        self.indice = Indice { sale, llega, por_destino };
        true
    }
    pub fn salen(&self, n: u32) -> &[Arista] {
        let s = &self.indice.sale;
        match (s.get(n as usize), s.get(n as usize + 1)) { (Some(a), Some(b)) => &self.aristas[*a as usize..*b as usize], _ => &[] }
    }
    pub fn llegan(&self, n: u32) -> impl Iterator<Item = &Arista> {
        let s = &self.indice.llega;
        let r = match (s.get(n as usize), s.get(n as usize + 1)) { (Some(a), Some(b)) => &self.indice.por_destino[*a as usize..*b as usize], _ => &[] };
        r.iter().map(|k| &self.aristas[*k as usize])
    }
    pub fn programas(&self) -> impl Iterator<Item = u32> {
        self.nodos.iter().enumerate().filter(|(k, n)| n.programa == *k as u32).map(|x| x.0 as u32)
    }
    pub fn varios(&self) -> bool {
        self.programas().nth(1).is_some()
    }
    /// Un nodo de un programa por su id.
    pub fn en(&self, programa: u32, id: &str) -> Option<u32> {
        if self.nodos.get(programa as usize)?.id == id { return Some(programa) }
        let suyos = &self.nodos[programa as usize + 1..];
        let suyos = &suyos[..suyos.partition_point(|n| n.programa == programa)];
        suyos.binary_search_by(|n| orden(&n.id).cmp(&orden(id))).ok().map(|k| programa + 1 + k as u32)
    }
    /// Id que lo distingue en todo el grafo: `libred.so#f@1040` si hay varios programas.
    pub fn id(&self, n: u32) -> String {
        let x = &self.nodos[n as usize];
        if x.clase == Clase::Programa || !self.varios() { x.id.clone() } else { format!("{}#{}", self.nodos[x.programa as usize].nombre, x.id) }
    }
    pub fn por_id(&self, id: &str) -> Option<u32> {
        // El id de un método o de una cadena puede llevar «#»: vale el primer corte que nombre un programa.
        let entero = || { let mut v = self.programas().filter_map(|p| self.en(p, id)); v.next().filter(|_| v.next().is_none()) };
        self.programas().find_map(|p| self.en(p, id.strip_prefix(self.nodos[p as usize].nombre.as_str())?.strip_prefix('#')?)).or_else(entero)
    }
    /// Quien lo contiene, si se sabe.
    pub fn dentro_de(&self, n: u32) -> Option<u32> {
        self.llegan(n).filter(|a| a.que == Relacion::Contiene).min_by_key(|a| (a.certeza, a.de)).map(|a| a.de)
    }
}
/// La letra primero; los números en hexadecimal, por su valor: así las direcciones quedan en orden.
fn orden(id: &str) -> (&str, usize, &str) {
    let (c, r) = id.split_once('@').unwrap_or(("", id));
    (c, if matches!(c, "f" | "d" | "s") && !r.is_empty() && r.len() <= 16 && r.bytes().all(|b| b.is_ascii_hexdigit()) { r.len() } else { 0 }, r)
}

/// Huella corta de un texto, para lo que no tiene otra identidad (FNV-1a de 64 bits).
pub fn huella(t: &str) -> String {
    format!("{:016x}", t.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3)))
}

/// Algo que un programa declara y otro define.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Frontera {
    pub nodo: u32,
    /// Biblioteca que lo da, si el programa lo dice.
    pub biblioteca: String,
    /// Nombres con los que se busca, por orden.
    pub nombres: Vec<String>,
    /// Método nativo de Java: su nombre y su descriptor, por si la biblioteca lo registra ella misma.
    pub java: Option<(String, String)>,
}

/// Grafo en construcción. El orden en que se añaden las cosas no influye en el resultado.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Obra {
    nodos: Vec<Nodo>,
    aristas: Vec<Arista>,
    por_id: FxHashMap<String, u32>,
    pub fronteras: Vec<Frontera>,
    /// Lo que otros programas pueden pedirle a este: (nombre, nodo).
    pub exporta: Vec<(String, u32)>,
    /// Nombres con los que un archivo ofrece lo suyo a los demás del mismo programa: (nombre completo, nodo).
    pub publica: Vec<(String, u32)>,
    /// Llamadas a un método de un objeto del que no se sabe nada: (quién, nombre del método).
    pub por_nombre: Vec<(u32, String)>,
    /// Funciones que registra como métodos de Java: (nombre, descriptor, nodo).
    pub registra: Vec<(String, String, u32)>,
    pub notas: Vec<String>,
}
impl Obra {
    pub fn vacia(&self) -> bool {
        self.nodos.is_empty()
    }
    /// El nodo con ese id; si ya está, conserva su nombre y su clase.
    pub fn nodo(&mut self, clase: Clase, id: &str, nombre: &str) -> u32 {
        if let Some(k) = self.por_id.get(id) { return *k }
        let k = self.nodos.len() as u32;
        self.por_id.insert(id.into(), k);
        self.nodos.push(Nodo { clase, programa: NADA, id: id.into(), nombre: nombre.into(), archivo: NADA, linea: 0 });
        k
    }
    pub fn hay(&self, id: &str) -> Option<u32> {
        self.por_id.get(id).copied()
    }
    pub fn ver(&self, n: u32) -> Option<&Nodo> {
        self.nodos.get(n as usize)
    }
    pub fn nodos(&self) -> &[Nodo] {
        &self.nodos
    }
    pub fn aristas(&self) -> &[Arista] {
        &self.aristas
    }
    /// Archivo de código; `ruta` es la que lleva en la `Salida` del motor.
    pub fn archivo(&mut self, ruta: &str) -> u32 {
        self.nodo(Clase::Archivo, &format!("a@{ruta}"), ruta)
    }
    pub fn cadena(&mut self, t: &str) -> u32 {
        // El id sale del texto entero; el nombre, no: hay cadenas de megabytes.
        let n = if t.len() > 400 { let k = (0..=400).rev().find(|k| t.is_char_boundary(*k)).unwrap_or(0); format!("{}…", &t[..k]) } else { t.to_string() };
        self.nodo(Clase::Cadena, &format!("s@={}", huella(t)), &n)
    }
    pub fn de_fuera(&mut self, nombre: &str) -> u32 {
        self.nodo(Clase::Importacion, &format!("i@{nombre}"), nombre)
    }
    pub fn situar(&mut self, n: u32, archivo: u32, linea: u32) {
        if let Some(x) = self.nodos.get_mut(n as usize) { (x.archivo, x.linea) = (archivo, linea) }
    }
    pub fn une(&mut self, de: u32, que: Relacion, a: u32, certeza: Certeza, fuente: Fuente) {
        self.une_veces(de, que, a, certeza, fuente, 1)
    }
    pub fn une_veces(&mut self, de: u32, que: Relacion, a: u32, certeza: Certeza, fuente: Fuente, veces: u32) {
        self.aristas.push(Arista { de, a, que, certeza, fuente, veces })
    }
    /// Lo que contiene algo, según el propio archivo.
    pub fn contiene(&mut self, de: u32, a: u32, fuente: Fuente) {
        self.une(de, Relacion::Contiene, a, Certeza::Segura, fuente)
    }
    /// Cambia las rutas de los archivos: quien guarda la salida de un motor puede tener que ponerles otra.
    pub fn mudar(&mut self, ruta: impl Fn(&str) -> Option<String>) {
        for n in self.nodos.iter_mut().filter(|n| n.clase == Clase::Archivo) {
            if let Some(r) = ruta(&n.nombre) { (n.id, n.nombre) = (format!("a@{r}"), r) }
        }
        self.por_id = self.nodos.iter().enumerate().map(|(k, n)| (n.id.clone(), k as u32)).collect();
    }
    /// El texto ha ganado estas líneas por delante.
    pub fn bajar(&mut self, lineas: u32) {
        for n in &mut self.nodos { if n.linea > 0 { n.linea += lineas } }
    }
    /// Un módulo se llama según el sitio de su archivo, que el motor no conoce: cambia su nombre y lo que cuelga de él.
    /// Lo que pide por ruta relativa (`i@./util.leer`) se cuenta desde la carpeta de `nuevo`; `separador` es lo que va
    /// entre las partes de su nombre.
    pub fn renombrar_modulo(&mut self, viejo: &str, nuevo: &str, separador: &str) {
        let cambia = |s: &str| -> Option<String> { let r = s.strip_prefix(viejo)?; (r.is_empty() || r.starts_with(['.', '~'])).then(|| format!("{nuevo}{r}")) };
        for n in &mut self.nodos {
            let Some((c, r)) = n.id.split_once('@') else { continue };
            if matches!(c, "m" | "t" | "f" | "k" | "d") {
                if let Some(x) = cambia(r) { n.id = format!("{c}@{x}") }
                if let Some(x) = cambia(&n.nombre) { n.nombre = x }
            } else if c == "i" && (r.starts_with("./") || r.starts_with("../")) {
                let mut d: Vec<&str> = nuevo.split(separador).collect();
                d.pop();
                for p in r.split('/') { match p { "." | "" => {} ".." => { d.pop(); } p => d.push(p) } }
                n.nombre = d.join(separador);
                n.id = format!("i@{}", n.nombre);
            }
        }
        for x in &mut self.publica { if let Some(n) = cambia(&x.0) { x.0 = n } }
        self.por_id = self.nodos.iter().enumerate().map(|(k, n)| (n.id.clone(), k as u32)).collect();
    }
    /// Lo que un archivo pide a otro del mismo programa es lo que ese otro define.
    pub fn unir_archivos(&mut self) {
        // Un módulo se pide con puntos o con barras. Los métodos de Java llevan detrás su descriptor: valen si solo hay uno.
        let mut de: FxHashMap<String, Option<u32>> = FxHashMap::default();
        let mut hay = false;
        for (k, n) in self.nodos.iter().enumerate() {
            match n.id.split_once('@') {
                Some(("i", _)) => hay = true,
                Some(("m" | "t" | "f" | "k" | "d", r)) if n.dir().is_none() => { de.entry(r.split(['(', '~']).next().unwrap_or(r).replace('/', ".")).and_modify(|x| *x = None).or_insert(Some(k as u32)); }
                _ => {}
            }
        }
        let mut metodos: FxHashMap<&str, Option<u32>> = FxHashMap::default();
        if !self.por_nombre.is_empty() {
            for a in self.aristas.iter().filter(|a| a.que == Relacion::Contiene && self.nodos[a.de as usize].clase == Clase::Clase && self.nodos[a.a as usize].clase == Clase::Funcion) {
                let n = self.nodos[a.a as usize].nombre.rsplit('.').next().unwrap_or_default();
                metodos.entry(n).and_modify(|x| if *x != Some(a.a) { *x = None }).or_insert(Some(a.a));
            }
        }
        let halladas: Vec<Arista> = self.por_nombre.iter().filter_map(|(de, n)| Some(Arista { de: *de, a: metodos.get(&n[..]).copied().flatten()?, que: Relacion::Llama, certeza: Certeza::Deducida, fuente: Fuente::Nombre, veces: 1 })).collect();
        self.aristas.extend(halladas);
        self.por_nombre.clear();
        if !hay || de.is_empty() { return }
        let da: FxHashMap<String, u32> = self.publica.iter().filter(|x| x.1 != NADA).map(|(n, x)| (n.replace('/', "."), *x)).collect();
        let busca = |r: &str, hondo: bool| -> Option<u32> {
            let r = r.replace('/', ".");
            if let Some(x) = da.get(&r) { return Some(*x) }
            if let Some(Some(x)) = de.get(&r) { return Some(*x) }
            // `modulo.cosa.miembro`, donde `cosa` se llama de otra manera por dentro.
            let (a, b) = r.rsplit_once('.').filter(|_| hondo)?;
            let (_, dentro) = self.nodos[*da.get(a)? as usize].id.split_once('@')?;
            de.get(&format!("{}.{b}", dentro.replace('/', "."))).copied().flatten()
        };
        let mut es: Vec<u32> = (0..self.nodos.len() as u32).collect();
        for (k, n) in self.nodos.iter().enumerate() {
            let Some(r) = n.id.strip_prefix("i@") else { continue };
            if let Some(x) = busca(r, true) { es[k] = x }
        }
        // Lo que un archivo da puede venir a su vez de otro.
        for k in 0..es.len() { for _ in 0..8 { let x = es[es[k] as usize]; if x == es[k] { break } es[k] = x } }
        for k in 0..es.len() { if es[es[k] as usize] != es[k] { es[k] = k as u32 } }
        // Un módulo se importa entero aunque lo que dé sea una sola cosa.
        let modulos: FxHashMap<u32, u32> = self.aristas.iter().filter(|a| a.que == Relacion::Importa && es[a.a as usize] != a.a).filter_map(|a| {
            let r = self.nodos[a.a as usize].id.strip_prefix("i@")?;
            Some((a.a, de.get(&r.replace('/', ".")).copied().flatten()?))
        }).collect();
        for a in self.aristas.iter_mut().filter(|a| a.que == Relacion::Importa) { if let Some(x) = modulos.get(&a.a) { a.a = *x } }
        for a in &mut self.aristas { (a.de, a.a) = (es[a.de as usize], es[a.a as usize]) }
        // Quien crea un objeto de una clase de otro archivo la usa; si llama a la clase, llama a su constructor.
        let mut nuevas = vec![];
        for a in self.aristas.iter_mut().filter(|a| a.que == Relacion::Llama && matches!(self.nodos[a.a as usize].clase, Clase::Clase | Clase::Tipo)) {
            a.que = Relacion::Usa;
            let c = self.nodos[a.a as usize].id.get(2..).unwrap_or_default();
            if let Some(f) = ["__init__", "constructor"].iter().find_map(|x| self.por_id.get(&format!("f@{c}.{x}"))) { nuevas.push(Arista { a: *f, que: Relacion::Llama, ..a.clone() }) }
        }
        self.aristas.extend(nuevas);
        let quedan: Vec<u32> = { let mut k = 0; es.iter().enumerate().map(|(i, x)| if *x == i as u32 { k += 1; k - 1 } else { NADA }).collect() };
        self.fronteras.retain_mut(|f| { f.nodo = quedan[f.nodo as usize]; f.nodo != NADA });
        for x in &mut self.exporta { x.1 = quedan[x.1 as usize] }
        for x in &mut self.registra { x.2 = quedan[x.2 as usize] }
        for x in &mut self.publica { x.1 = quedan[x.1 as usize] }
        for a in &mut self.aristas { (a.de, a.a) = (quedan[a.de as usize], quedan[a.a as usize]) }
        let mut k = 0;
        self.nodos.retain(|_| { k += 1; quedan[k - 1] != NADA });
        for n in &mut self.nodos { if n.archivo != NADA { n.archivo = quedan[n.archivo as usize] } }
        self.por_id = self.nodos.iter().enumerate().map(|(k, n)| (n.id.clone(), k as u32)).collect();
    }
    /// Añade lo de otra obra del mismo programa; los nodos con el mismo id son el mismo.
    pub fn sumar(&mut self, o: Obra) {
        let pos: Vec<u32> = o.nodos.iter().map(|n| {
            let nuevo = !self.por_id.contains_key(&n.id);
            let k = self.nodo(n.clase, &n.id, &n.nombre);
            // Lo que un archivo da por ajeno puede estar definido en otro.
            if nuevo { self.nodos[k as usize].linea = n.linea }
            k
        }).collect();
        for (n, k) in o.nodos.iter().zip(&pos) {
            if n.archivo != NADA && self.nodos[*k as usize].archivo == NADA { self.situar(*k, pos[n.archivo as usize], n.linea) }
        }
        self.aristas.extend(o.aristas.into_iter().map(|a| Arista { de: pos[a.de as usize], a: pos[a.a as usize], ..a }));
        self.fronteras.extend(o.fronteras.into_iter().map(|f| Frontera { nodo: pos[f.nodo as usize], ..f }));
        self.exporta.extend(o.exporta.into_iter().map(|(n, k)| (n, pos[k as usize])));
        self.registra.extend(o.registra.into_iter().map(|(n, d, k)| (n, d, pos[k as usize])));
        self.por_nombre.extend(o.por_nombre.into_iter().map(|(k, n)| (pos[k as usize], n)));
        self.publica.extend(o.publica.into_iter().map(|(n, k)| (n, if k == NADA { NADA } else { pos[k as usize] })));
        self.notas.extend(o.notas);
    }
    pub fn acabar(self) -> Grafo {
        unir(vec![("programa".into(), self)])
    }
}

/// Biblioteca que pide un programa y archivo que la contiene: `red`, `libred.so.1` y `lib/x86/libred.so` son la misma.
fn misma_biblioteca(pide: &str, tiene: &str) -> bool {
    let corta = |s: &str| {
        let s = s.rsplit(['/', '\\']).next().unwrap_or(s).to_lowercase();
        let s = s.split_once(".so").map_or(s.as_str(), |x| x.0).to_string();
        let s = [".dll", ".dylib", ".exe"].iter().find_map(|e| s.strip_suffix(e)).unwrap_or(&s).to_string();
        s.strip_prefix("lib").map(String::from).unwrap_or(s)
    };
    corta(pide) == corta(tiene)
}
type Union = (usize, u32, usize, u32, Certeza);
/// Une lo que un programa declara con lo que otro define. Con varias candidatas no se elige ninguna.
fn enlazar(nombres: &[String], obras: &[Obra]) -> Vec<Union> {
    let mut exp: FxHashMap<&str, Vec<(usize, u32)>> = FxHashMap::default();
    let mut reg: FxHashMap<(&str, &str), Vec<(usize, u32)>> = FxHashMap::default();
    for (p, o) in obras.iter().enumerate() {
        for (n, k) in &o.exporta { exp.entry(n).or_default().push((p, *k)) }
        for (n, d, k) in &o.registra { reg.entry((n, d)).or_default().push((p, *k)) }
    }
    // Métodos nativos que se llaman igual en clases distintas: el registro no dice de cuál es.
    let mut iguales: FxHashMap<(&str, &str), u32> = FxHashMap::default();
    for (n, d) in obras.iter().flat_map(|o| &o.fronteras).filter_map(|f| f.java.as_ref()) { *iguales.entry((n, d)).or_default() += 1 }
    let mut r = vec![];
    for (p, o) in obras.iter().enumerate() {
        for f in &o.fronteras {
            let hallada = f.nombres.iter().find_map(|n| {
                let mut v: Vec<(usize, u32)> = exp.get(n.as_str())?.iter().filter(|x| x.0 != p && (f.biblioteca.is_empty() || misma_biblioteca(&f.biblioteca, &nombres[x.0]))).copied().collect();
                v.sort_unstable();
                v.dedup();
                (!v.is_empty()).then_some(v)
            });
            // Sin saber la biblioteca, que solo una lo exporte es un indicio, salvo en Java, donde el nombre dice la clase.
            let segura = !f.biblioteca.is_empty() || f.java.is_some();
            if let Some([x]) = hallada.as_deref() {
                r.push((p, f.nodo, x.0, x.1, if segura { Certeza::Segura } else { Certeza::Deducida }));
            } else if hallada.is_none() && let Some((n, d)) = &f.java && iguales.get(&(n.as_str(), d.as_str())) == Some(&1) && let Some([x]) = reg.get(&(n.as_str(), d.as_str())).map(|v| &v[..]) {
                r.push((p, f.nodo, x.0, x.1, Certeza::Deducida));
            }
        }
    }
    r
}

/// Reúne varios programas en un solo grafo y une lo que uno declara y otro define.
pub fn unir(obras: Vec<(String, Obra)>) -> Grafo {
    let mut vistos: FxHashMap<String, u32> = FxHashMap::default();
    let (nombres, obras): (Vec<String>, Vec<Obra>) = obras.into_iter().map(|(n, mut o)| {
        o.unir_archivos();
        let k = vistos.entry(n.clone()).or_default();
        *k += 1;
        (if *k > 1 { format!("{n} ({k})") } else { n }, o)
    }).unzip();
    let en = enlazar(&nombres, &obras);
    let (mut g, mut base) = (Grafo::default(), vec![]);
    for (nombre, o) in nombres.iter().zip(obras) {
        let p = g.nodos.len() as u32;
        g.nodos.push(Nodo { clase: Clase::Programa, programa: p, id: format!("p@{nombre}"), nombre: nombre.clone(), archivo: NADA, linea: 0 });
        // El programa va el primero de los suyos; el resto, por id.
        let mut ord: Vec<u32> = (0..o.nodos.len() as u32).collect();
        ord.sort_by(|a, b| orden(&o.nodos[*a as usize].id).cmp(&orden(&o.nodos[*b as usize].id)));
        let mut pos = vec![0; ord.len()];
        for (k, x) in ord.iter().enumerate() { pos[*x as usize] = p + 1 + k as u32 }
        let mut nodos: Vec<Option<Nodo>> = o.nodos.into_iter().map(Some).collect();
        g.nodos.extend(ord.iter().filter_map(|k| nodos[*k as usize].take()).map(|n| Nodo { programa: p, archivo: pos.get(n.archivo as usize).copied().unwrap_or(NADA), ..n }));
        g.aristas.extend(o.aristas.into_iter().map(|a| Arista { de: pos[a.de as usize], a: pos[a.a as usize], ..a }));
        // Lo que nadie contiene cuelga del programa.
        let mut suelto = vec![true; pos.len()];
        let ini = g.aristas.iter().filter(|a| a.que == Relacion::Contiene && a.a > p).map(|a| (a.a - p - 1) as usize).collect::<Vec<_>>();
        ini.into_iter().for_each(|k| suelto[k] = false);
        let sueltos: Vec<u32> = suelto.iter().enumerate().filter(|x| *x.1).map(|x| p + 1 + x.0 as u32).collect();
        for k in sueltos {
            let que = if g.nodos[k as usize].clase == Clase::Importacion { Relacion::Importa } else { Relacion::Contiene };
            g.aristas.push(Arista { de: p, a: k, que, certeza: Certeza::Segura, fuente: Fuente::Formato, veces: 1 });
        }
        g.notas.extend(o.notas);
        base.push(pos);
    }
    g.aristas.extend(en.into_iter().map(|(p, a, q, b, certeza)| Arista { de: base[p][a as usize], a: base[q][b as usize], que: Relacion::Enlaza, certeza, fuente: Fuente::Nombre, veces: 1 }));
    // De la misma relación vale la mejor razón, y las veces se suman.
    g.aristas.sort_unstable_by_key(|a| (a.de, a.que, a.a, a.certeza, a.fuente, Reverse(a.veces)));
    g.aristas.dedup_by(|x, y| {
        let igual = (x.de, x.que, x.a) == (y.de, y.que, y.a);
        if igual { y.veces = y.veces.saturating_add(x.veces) }
        igual
    });
    let bien = g.indexar();
    debug_assert!(bien);
    g
}
