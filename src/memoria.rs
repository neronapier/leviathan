//! Memoria de lo ya calculado para cada función, con la que un cambio solo repite lo que depende de él.
//!
//! # De qué depende cada resultado
//!
//! | Resultado | Depende de |
//! |---|---|
//! | Resumen (firma deducida, a quién llama, votos sobre lo que otras devuelven) | bytes, firmas de las que llama, retorno que le exigen los votos de quienes la llaman, lo que pide el usuario |
//! | Base (desensamblado y C sin tipos) | lo mismo, los datos de solo lectura que cita y las opciones |
//! | Evidencia y demostración del C sin tipos | lo mismo y ese C |
//! | Comprobación del C con tipos | lo mismo y el árbol de C que se comprueba, donde ya están los tipos que usa |
//! | Texto del C | el árbol elegido, cómo se declaran las funciones que llama y los nombres |
//! | Proyecto | el material y el texto de todas |
//!
//! Los bytes, los datos de solo lectura, las reglas, el solucionador y las opciones no se anotan función a función: son la
//! clave de toda la memoria (véase `persistencia`), y si cambia alguno se empieza de cero. Lo demás no se deduce con un
//! grafo escrito a mano, que podría olvidar una dependencia: se **anota cada pregunta** que el cálculo hace al programa
//! (`Consulta`) y la respuesta que recibió. Un resultado guardado vale solo si hoy cada pregunta recibe la misma respuesta;
//! como el cálculo es determinista, entonces daría lo mismo. Las respuestas se comparan enteras, no por su huella.
//!
//! Los nombres no intervienen en ningún cálculo: todo se hace con los del archivo y los del usuario se ponen al final, sobre
//! el texto. Los de los tipos se sustituyen por otros fijos antes de comprobar. Así, renombrar no repite ninguna prueba.
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::hash::BuildHasher;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::{Arc, Mutex, RwLock};

/// Una pregunta al programa cuya respuesta puede cambiar de un análisis a otro del mismo archivo.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Consulta {
    /// Firma de una función del programa.
    Firma(u64),
    /// Lo que los votos de quienes la llaman exigen que devuelva.
    Exigido(u64),
    /// Lo que el usuario pide para ella.
    Pedida(u64),
}
/// Qué se recuerda de una función.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Serialize, Deserialize)]
pub enum Paso {
    Resumen,
    Base,
    Comprobar,
    Comparar,
}
const PASOS: usize = 4;

/// Quien responde a las consultas.
pub trait Responde: Sized {
    /// La respuesta de ahora, codificada.
    fn respuesta(&self, c: Consulta) -> Vec<u8>;
    /// El mismo programa, que anota lo que se le pregunta.
    fn vigilado(&self) -> Self;
    fn anotadas(self) -> Vec<(Consulta, u32)>;
}

#[derive(Serialize, Deserialize)]
pub struct Entrada {
    pub lecturas: Vec<(Consulta, u32)>,
    /// Lo que el cálculo recibe además del programa, resumido con SHA-256.
    clave: [u8; 32],
    valor: Vec<u8>,
    /// Último análisis que la usó.
    uso: AtomicU32,
}

/// Respuestas distintas que se han visto, numeradas.
#[derive(Default)]
struct Respuestas {
    partes: [RwLock<FxHashMap<Box<[u8]>, u32>>; 32],
    n: AtomicU32,
}
impl Respuestas {
    fn numero(&self, r: Vec<u8>) -> u32 {
        let m = &self.partes[rustc_hash::FxBuildHasher.hash_one(&r) as usize >> 7 & 31];
        if let Some(k) = m.read().unwrap_or_else(|e| e.into_inner()).get(&r[..]) { return *k }
        *m.write().unwrap_or_else(|e| e.into_inner()).entry(r.into()).or_insert_with(|| self.n.fetch_add(1, Relaxed))
    }
}

type Tabla = RwLock<FxHashMap<u64, Vec<Arc<Entrada>>>>;
/// Lo recordado de un programa.
#[derive(Default)]
pub struct DePrograma {
    respuestas: Respuestas,
    pasos: [Tabla; PASOS],
    vuelta: AtomicU32,
    repetidas: Mutex<FxHashSet<(u64, Paso)>>,
}
/// Análisis que una entrada sobrevive sin que nadie la use: deshacer una corrección reciente no cuesta nada.
const VIDA: u32 = 16;

#[derive(Serialize, Deserialize)]
struct Guardado {
    respuestas: Vec<Vec<u8>>,
    entradas: Vec<(u8, u64, Entrada)>,
    vuelta: u32,
}

impl DePrograma {
    pub fn numero(&self, r: Vec<u8>) -> u32 {
        self.respuestas.numero(r)
    }
    /// Empieza otro análisis.
    pub fn empezar(&self) {
        self.vuelta.fetch_add(1, Relaxed);
        self.repetidas.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
    /// Funciones con algo que se ha tenido que calcular en este análisis.
    pub fn repetidas(&self) -> FxHashSet<(u64, Paso)> {
        self.repetidas.lock().unwrap_or_else(|e| e.into_inner()).clone()
    }
    /// ¿Recibe hoy cada pregunta la respuesta de entonces?
    fn vale(&self, e: &Entrada, p: &impl Responde) -> bool {
        e.lecturas.iter().all(|(c, r)| self.numero(p.respuesta(*c)) == *r)
    }
    /// El resultado guardado si sigue valiendo; si no, el de `f`, que solo puede mirar el programa que recibe, lo que
    /// no cambia mientras valga la memoria y lo que resume `clave`.
    pub fn recordar<P: Responde, T: Serialize + DeserializeOwned>(&self, paso: Paso, d: u64, clave: [u8; 32], p: &P, f: impl FnOnce(&P) -> T) -> (T, Arc<Entrada>) {
        let tabla = &self.pasos[paso as usize];
        let vuelta = self.vuelta.load(Relaxed);
        let viejas = tabla.read().unwrap_or_else(|e| e.into_inner()).get(&d).cloned().unwrap_or_default();
        for e in viejas.into_iter().rev().filter(|e| e.clave == clave) {
            if self.vale(&e, p) && let Ok(v) = postcard::from_bytes(&e.valor) {
                e.uso.store(vuelta, Relaxed);
                return (v, e);
            }
        }
        let q = p.vigilado();
        let v = f(&q);
        // Lo que no se puede codificar no se recuerda: con un valor vacío no se podrá leer.
        let e = Arc::new(Entrada { lecturas: q.anotadas(), clave, valor: postcard::to_allocvec(&v).unwrap_or_default(), uso: AtomicU32::new(vuelta) });
        self.repetidas.lock().unwrap_or_else(|e| e.into_inner()).insert((d, paso));
        if !e.valor.is_empty() {
            tabla.write().unwrap_or_else(|e| e.into_inner()).entry(d).or_default().push(e.clone());
        }
        (v, e)
    }

    pub fn guardar(&self) -> Result<Vec<u8>, postcard::Error> {
        let mut todas: Vec<(&[u8], u32)> = vec![];
        let partes: Vec<_> = self.respuestas.partes.iter().map(|m| m.read().unwrap_or_else(|e| e.into_inner())).collect();
        partes.iter().for_each(|m| todas.extend(m.iter().map(|(r, k)| (&r[..], *k))));
        todas.sort_unstable_by_key(|x| x.1);
        let vuelta = self.vuelta.load(Relaxed);
        let mut nuevo: FxHashMap<u32, u32> = FxHashMap::default();
        let mut respuestas = vec![];
        let de: FxHashMap<u32, &[u8]> = todas.iter().map(|(r, k)| (*k, *r)).collect();
        let mut entradas = vec![];
        for (k, t) in self.pasos.iter().enumerate() {
            let t = t.read().unwrap_or_else(|e| e.into_inner());
            let mut v: Vec<_> = t.iter().collect();
            v.sort_unstable_by_key(|x| *x.0);
            for (d, e) in v.into_iter().flat_map(|(d, v)| v.iter().map(move |e| (*d, e))).filter(|(_, e)| e.uso.load(Relaxed).saturating_add(VIDA) >= vuelta) {
                let lecturas = e.lecturas.iter().map(|(c, r)| (*c, *nuevo.entry(*r).or_insert_with(|| { respuestas.push(de[r].to_vec()); respuestas.len() as u32 - 1 }))).collect();
                entradas.push((k as u8, d, Entrada { lecturas, clave: e.clave, valor: e.valor.clone(), uso: AtomicU32::new(e.uso.load(Relaxed)) }));
            }
        }
        postcard::to_allocvec(&Guardado { respuestas, entradas, vuelta })
    }
    /// `None` si no se entiende: entonces se empieza de cero.
    pub fn leer(b: &[u8]) -> Option<Self> {
        let g: Guardado = postcard::from_bytes(b).ok()?;
        let r = Self::default();
        let n = g.respuestas.len() as u32;
        for (k, x) in g.respuestas.into_iter().enumerate() {
            if r.numero(x) != k as u32 { return None }
        }
        for (k, d, e) in g.entradas {
            if e.lecturas.iter().any(|l| l.1 >= n) { return None }
            r.pasos.get(k as usize)?.write().ok()?.entry(d).or_default().push(Arc::new(e));
        }
        r.vuelta.store(g.vuelta, Relaxed);
        Some(r)
    }
}

/// La memoria de todos los programas de un archivo, por la huella de su contenido.
#[derive(Default)]
pub struct Memoria(pub RwLock<FxHashMap<String, Arc<DePrograma>>>);
impl Memoria {
    pub fn de(&self, huella: &str) -> Arc<DePrograma> {
        self.0.write().unwrap_or_else(|e| e.into_inner()).entry(huella.into()).or_default().clone()
    }
}
