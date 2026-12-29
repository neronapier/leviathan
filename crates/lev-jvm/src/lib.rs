//! Decompilador propio de bytecode de la JVM y de Android a Java moderno.
#![forbid(unsafe_code)]
mod ast;
mod axml;
mod azucar;
mod canon;
mod clase;
mod clases;
mod decl;
mod dex;
mod emisor;
mod estruct;
mod grafo;
#[doc(hidden)]
pub mod indice;
mod ir;
mod irreducible;
#[cfg(feature = "libre")]
pub mod jdk;
mod jvm;
mod lector;
mod limpieza;
mod lineal;
mod metodo;
mod modelo;
mod monitores;
mod metadatos;
mod mundo;
mod pasos;
mod relaciones;
mod renombrar;
mod ssa;
mod tipador;
mod tipos;
mod zonas;

use clases::Unidad;
use lev_comun::{Archivo, Salida};
use modelo::*;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::Read;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use tipos::Nom;

#[doc(hidden)]
pub mod interno {
    pub use crate::clase::leer;
    pub use crate::decl::ident;
    pub use crate::modelo::*;
    pub use crate::tipos::*;
}

/// Pila de cada hilo: el código anidado se recorre con recursión acotada.
const PILA: usize = 256 << 20;
/// Límites frente a archivos comprimidos hostiles.
const MAX_ENTRADA: u64 = 512 << 20;
const MAX_TOTAL: u64 = 2 << 30;

/// Cifras de una decompilación, para las mediciones.
#[derive(Clone, Copy, Debug, Default)]
pub struct Cifras {
    pub clases: usize,
    pub metodos: usize,
    pub fallidos: usize,
}

/// Decompila un `.class`, un JAR/APK/AAR/JMOD o un DEX.
pub fn decompilar(bytes: &[u8]) -> Result<Salida, String> {
    decompilar_con_cifras(bytes).map(|r| r.0)
}

/// Como [`decompilar`], con los nombres que ha puesto el usuario: identidad en el grafo → nombre. Devuelve también los que no
/// se pueden aplicar, y por qué.
pub fn decompilar_con(bytes: &[u8], nombres: &Pedidos) -> Result<(Salida, Rechazos), String> {
    lev_comun::con_variables(nombres, |n| HILOS.ejecutar(|| principal(bytes, n))?.map(|r| (r.0, r.2)))
}
pub use renombrar::{Pedidos, Rechazos};
static HILOS: lev_comun::Hilos = lev_comun::Hilos::con_pila(PILA);

#[doc(hidden)]
pub fn decompilar_con_cifras(bytes: &[u8]) -> Result<(Salida, Cifras), String> {
    HILOS.ejecutar(|| principal(bytes, &Default::default()))?.map(|r| (r.0, r.1))
}

/// Motor con sus propios hilos, reutilizables: para las pruebas.
#[doc(hidden)]
pub struct Motor(rayon::ThreadPool);

impl Motor {
    pub fn nuevo(hilos: usize) -> Result<Self, String> {
        rayon::ThreadPoolBuilder::new().num_threads(hilos).stack_size(PILA).build().map(Motor).map_err(|e| e.to_string())
    }
    pub fn decompilar(&self, bytes: &[u8]) -> Result<Salida, String> {
        self.0.install(|| principal(bytes, &Default::default())).map(|r| r.0)
    }
}

#[derive(Default)]
struct Entrada {
    clases: Vec<Clase>,
    archivos: Vec<Archivo>,
    notas: Vec<String>,
}

/// Ruta relativa sin `..`, raíces ni caracteres extraños.
fn ruta_segura(r: &str) -> String {
    r.split(['/', '\\'])
        .filter(|p| !p.is_empty() && *p != "." && *p != "..")
        .map(|p| p.chars().map(|c| if c.is_control() || matches!(c, ':' | '*' | '?' | '"' | '<' | '>' | '|') { '_' } else { c }).collect::<String>())
        .collect::<Vec<_>>()
        .join("/")
}

/// El archivo se llama como la clase que declara.
fn ruta_java(n: &str) -> String {
    let p: Vec<String> = n.split('/').map(|p| if matches!(p, "package-info" | "module-info") { p.to_string() } else { decl::ident(p) }).collect();
    format!("{}.java", ruta_segura(&p.join("/")))
}

fn principal(bytes: &[u8], nombres: &Pedidos) -> Result<(Salida, Cifras, Rechazos), String> {
    let mut e = Entrada::default();
    if bytes.starts_with(&[0xCA, 0xFE, 0xBA, 0xBE]) {
        e.clases.push(clase::leer(bytes)?);
    } else if bytes.starts_with(b"dex\n") {
        leer_dex(bytes, "", &mut e)?;
    } else if bytes.starts_with(b"PK") || bytes.starts_with(b"JM\x01\0PK") {
        leer_zip(if bytes.starts_with(b"JM") { &bytes[4..] } else { bytes }, &mut e)?;
    } else {
        return Err("no es un .class, DEX, JAR ni APK".into());
    }
    if e.clases.is_empty() && e.archivos.is_empty() {
        return Err(e.notas.into_iter().next().unwrap_or_else(|| "sin clases que decompilar".into()));
    }
    dex::enlazar(&mut e.clases);
    Ok(escribir(e, nombres))
}

fn leer_dex(b: &[u8], nombre: &str, e: &mut Entrada) -> Result<(), String> {
    let (c, n) = dex::leer(b)?;
    e.clases.extend(c);
    e.notas.extend(n.into_iter().map(|n| if nombre.is_empty() { n } else { format!("{nombre}: {n}") }));
    Ok(())
}

fn leer_zip(b: &[u8], e: &mut Entrada) -> Result<(), String> {
    let mut z = zip::ZipArchive::new(std::io::Cursor::new(b)).map_err(|x| if b.windows(4).any(|w| w == b"PK\x05\x06") { format!("ZIP dañado: {x}") } else { "ZIP cortado: falta el directorio central, que va al final".to_string() })?;
    let mut total = 0u64;
    let mut datos: Vec<(String, Vec<u8>)> = vec![];
    let (mut otros, mut anidados) = (0usize, vec![]);
    for i in 0..z.len() {
        let mut f = match z.by_index(i) {
            Ok(f) => f,
            Err(x) => {
                e.notas.push(format!("entrada {i} del ZIP ilegible: {x}"));
                continue;
            }
        };
        let n = match f.name() {
            Ok(n) => n.to_string(),
            Err(x) => {
                e.notas.push(format!("entrada {i} del ZIP con nombre ilegible: {x}"));
                continue;
            }
        };
        if n.ends_with('/') {
            continue;
        }
        let texto = n == "META-INF/MANIFEST.MF" || n.starts_with("META-INF/services/");
        if n.ends_with(".jar") {
            anidados.push(n);
            continue;
        }
        if !(n.ends_with(".class") || n.ends_with(".dex") || n == "AndroidManifest.xml" || texto) {
            otros += 1;
            continue;
        }
        // El tamaño declarado no se cree: se lee con límite.
        let mut v = vec![];
        if let Err(x) = (&mut f).take(MAX_ENTRADA.min(MAX_TOTAL - total) + 1).read_to_end(&mut v) {
            e.notas.push(format!("{n}: no se pudo descomprimir ({x})"));
            continue;
        }
        total += v.len() as u64;
        if v.len() as u64 > MAX_ENTRADA || total >= MAX_TOTAL {
            e.notas.push(format!("{n}: supera el límite de tamaño, no se analiza"));
            if total >= MAX_TOTAL {
                break;
            }
            continue;
        }
        datos.push((n, v));
    }
    let leidas: Vec<(String, Result<Clase, String>)> = datos.par_iter().filter(|d| d.0.ends_with(".class")).map(|(n, v)| (n.clone(), clase::leer(v))).collect();
    let mut vistas: HashSet<Nom> = HashSet::new();
    let mut versiones = 0;
    for (n, r) in leidas {
        // En un JAR multiversión manda la versión base.
        if n.starts_with("META-INF/versions/") {
            versiones += 1;
            continue;
        }
        match r {
            Ok(c) => {
                if vistas.insert(c.nombre.0.clone()) {
                    e.clases.push(c);
                } else {
                    e.notas.push(format!("{n}: clase repetida, se ignora"));
                }
            }
            Err(x) => e.notas.push(format!("{n}: {x}")),
        }
    }
    for (n, v) in &datos {
        if n.ends_with(".dex") {
            if let Err(x) = leer_dex(v, n, e) {
                e.notas.push(format!("{n}: {x}"));
            }
        } else if n == "AndroidManifest.xml" {
            match axml::decodificar(v) {
                Ok((texto, avisos)) => {
                    e.archivos.push(Archivo { ruta: n.clone(), texto });
                    e.notas.extend(avisos.into_iter().map(|x| format!("{n}: {x}")));
                }
                Err(x) => e.notas.push(format!("AndroidManifest.xml: {x}")),
            }
        } else if !n.ends_with(".class") {
            e.archivos.push(Archivo { ruta: ruta_segura(n), texto: String::from_utf8_lossy(v).into_owned() });
        }
    }
    if versiones > 0 {
        e.notas.push(format!("JAR multiversión: {versiones} clases de META-INF/versions no se muestran"));
    }
    if !anidados.is_empty() {
        e.notas.push(format!("JAR contenidos que no se decompilan: {}", anidados.join(", ")));
    }
    if otros > 0 {
        e.notas.push(format!("{otros} recursos no se muestran"));
    }
    Ok(())
}

fn escribir(mut e: Entrada, nombres: &Pedidos) -> (Salida, Cifras, Rechazos) {
    // Antes de que `canon` cambie nada.
    let (mapa, rechazos) = renombrar::planear(&e.clases, nombres);
    let (mut obra, buscados) = relaciones::grafo(&e.clases, &mapa);
    let mapa = std::sync::Arc::new(mapa);
    if !mapa.vacio() {
        e.clases.iter_mut().for_each(|c| mapa.aplicar(c));
        for a in &mut e.archivos {
            let paquete = a.texto.split_once("package=\"").and_then(|x| x.1.split_once('"')).map(|x| x.0.to_string()).filter(|_| a.ruta == "AndroidManifest.xml");
            a.texto = mapa.escrito(&a.texto, paquete.as_deref());
            a.ruta = mapa.escrito(&a.ruta, None);
        }
    }
    {
        // ¿Alguna clase de la entrada hereda de una biblioteca un método con ese nombre y descriptor?
        let previo = mundo::Mundo::nuevo(e.clases.iter());
        let propias: HashSet<Nom> = e.clases.iter().map(|c| c.nombre.0.clone()).collect();
        let fuera = previo.supertipos_externos(&propias);
        canon::preparar(&mut e.clases, &|n, d| previo.declara(&fuera, n, d));
    }
    let mundo = mundo::Mundo::nuevo(e.clases.iter());
    let mut notas = std::mem::take(&mut e.notas);
    let mut vistas = HashSet::new();
    e.clases.retain(|c| {
        let ok = vistas.insert(c.nombre.0.clone());
        if !ok {
            notas.push(format!("{}: clase repetida, se ignora", c.nombre.0));
        }
        ok
    });
    let clases: HashMap<Nom, &Clase> = e.clases.iter().map(|c| (c.nombre.0.clone(), c)).collect();
    // Contenedora y nombre simple de cada clase miembro.
    let mut anidadas: HashMap<Nom, (Nom, Nom)> = HashMap::new();
    for i in e.clases.iter().flat_map(|c| &c.internas) {
        if let (Some(x), Some(s)) = (&i.externa, &i.simple) {
            if *x != i.nombre {
                anidadas.entry(i.nombre.clone()).or_insert_with(|| (x.clone(), s.clone()));
            }
        }
    }
    let raiz_de = |c: &Clase| -> Nom {
        let mut n = c.nombre.0.clone();
        for _ in 0..64 {
            let k = clases.get(&n);
            let ext = k.and_then(|k| k.encierra.as_ref().map(|e| e.0.clone())).or_else(|| anidadas.get(&n).map(|x| x.0.clone()));
            match ext {
                Some(x) if clases.contains_key(&x) && x != n => n = x,
                _ => break,
            }
        }
        n
    };
    let mut grupos: BTreeMap<Nom, Vec<Nom>> = BTreeMap::new();
    for c in &e.clases {
        grupos.entry(raiz_de(c)).or_default().push(c.nombre.0.clone());
    }
    let lambdas = dex::lambdas(&clases);
    // Restos de D8 que ya no hacen falta: las lambdas vuelven a su sitio y las marcas de acceso están vacías.
    let antes = grupos.len();
    grupos.retain(|r, m| m.len() > 1 || !lambdas.din.contains_key(r) && !clases.get(r).is_some_and(|c| c.dex && c.es(acc::SYNTHETIC) && c.metodos.is_empty() && c.campos.is_empty()));
    if grupos.len() < antes {
        notas.push(format!("{} clases auxiliares de D8/R8 se integran en el código que las usa", antes - grupos.len()));
    }
    let (metodos, fallidos, dudas) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let avisos: Mutex<BTreeSet<String>> = Mutex::new(BTreeSet::new());
    let grupos: Vec<(Nom, Vec<Nom>)> = grupos.into_iter().collect();
    let resultado: Vec<Archivo> = grupos
        .par_iter()
        .filter_map(|(raiz, miembros)| {
            let c = *clases.get(raiz)?;
            let u = Unidad {
                cx: metodo::Ctx { mundo: &mundo, clases: &clases, usados: Mutex::default(), notas: Mutex::default(), lambdas: &lambdas },
                anidadas: &anidadas,
                raiz: raiz.clone(),
                total: AtomicUsize::new(0),
                fallidos: AtomicUsize::new(0),
                dudas: AtomicUsize::new(0),
                escritas: Mutex::default(),
                abiertas: Mutex::default(),
                repetidos: AtomicUsize::new(0),
                relanza: Default::default(),
            };
            let texto = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| archivo(&u, c, miembros)));
            metodos.fetch_add(u.total.load(Ordering::Relaxed), Ordering::Relaxed);
            dudas.fetch_add(u.dudas.load(Ordering::Relaxed), Ordering::Relaxed);
            fallidos.fetch_add(u.fallidos.load(Ordering::Relaxed), Ordering::Relaxed);
            if let (Ok(mut a), Ok(n)) = (avisos.lock(), u.cx.notas.lock()) {
                a.extend(n.iter().cloned());
                for m in miembros {
                    a.extend(clases.get(m).into_iter().flat_map(|c| c.avisos.iter().map(|x| format!("{m}: {x}"))));
                }
            }
            match texto {
                Ok(texto) => Some(Archivo { ruta: ruta_java(raiz), texto }),
                Err(_) => {
                    if let Ok(mut a) = avisos.lock() {
                        a.insert(format!("{raiz}: error interno, no se pudo escribir la clase"));
                    }
                    None
                }
            }
        })
        .collect();
    if e.clases.iter().any(|c| c.kotlin) {
        notas.push("compilado desde Kotlin: se muestra el Java equivalente".into());
    }
    #[cfg(feature = "libre")]
    notas.push(jdk::origen());
    let dudas = dudas.into_inner();
    if dudas > 0 {
        notas.push(format!("{dudas} argumentos van a métodos de clases que no están en la entrada: no se puede comprobar qué sobrecarga elegiría el compilador"));
    }
    if let Ok(a) = avisos.lock() {
        notas.extend(a.iter().cloned());
    }
    let mut archivos = resultado;
    archivos.append(&mut e.archivos);
    archivos.sort_by(|a, b| a.ruta.cmp(&b.ruta));
    let cifras = Cifras { clases: e.clases.len(), metodos: metodos.into_inner(), fallidos: fallidos.into_inner() };
    relaciones::situar(&mut obra, &archivos, buscados, |n| ruta_java(&mapa.clase(&n.into())));
    (Salida { lenguaje: "Java", archivos, notas, grafo: obra }, cifras, rechazos)
}

fn archivo(u: &Unidad, c: &Clase, miembros: &[Nom]) -> String {
    let paquete = u.raiz.rfind('/').map(|i| u.raiz[..i].split('/').map(decl::ident).collect::<Vec<_>>().join("."));
    if let Some(m) = &c.modulo {
        let mut o = String::new();
        if m.abierto {
            o.push_str("open ");
        }
        o.push_str(&format!("module {} {{\n", m.nombre));
        m.lineas.iter().for_each(|l| o.push_str(&format!("    {l}\n")));
        o.push_str("}\n");
        return o;
    }
    let mut cuerpo = u.declarar_clase(c, &HashMap::new(), &HashSet::new(), 0, 0);
    // Clases que nadie mostró: no se omiten en silencio.
    for m in miembros {
        let Some(k) = u.cx.clases.get(m) else { continue };
        let escrita = u.escritas.lock().is_ok_and(|e| e.contains(m));
        if escrita || k.es(acc::SYNTHETIC) && u.cx.usado(m, "", "") || k.metodos.is_empty() && k.campos.is_empty() {
            continue;
        }
        u.cx.nota(format!("{m}: clase local o anónima sin uso visible; se muestra al final de {}", u.raiz));
        cuerpo.push_str("\n\n");
        cuerpo.push_str(&u.declarar_clase(k, &HashMap::new(), &HashSet::new(), 0, 0));
    }
    let info = &*c.nombre.rsplit('/').next().unwrap_or("").to_string() == "package-info";
    if info {
        let i = cuerpo.rfind("interface ").unwrap_or(0);
        cuerpo.truncate(i);
        cuerpo = cuerpo.trim_end().to_string();
    }
    let (imports, cuerpo) = clases::resolver(u, &cuerpo);
    let mut o = String::new();
    if info {
        o.push_str(&cuerpo);
        o.push_str(&format!("\npackage {};\n", paquete.unwrap_or_default()));
        imports.iter().for_each(|i| o.push_str(&format!("\nimport {i};")));
        return o;
    }
    if let Some(p) = paquete {
        o.push_str(&format!("package {p};\n\n"));
    }
    imports.iter().for_each(|i| o.push_str(&format!("import {i};\n")));
    if !imports.is_empty() {
        o.push('\n');
    }
    o.push_str(&cuerpo);
    o.push('\n');
    o
}
