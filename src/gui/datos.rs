//! Índices y anotaciones de un documento abierto.
use super::codigo::es_ident;
use super::tema::Cat;
use crate::analisis::{Contenido, Documento};
use crate::modelo::{parse_hex, sanear, Funcion, Programa};
use crate::verificar::{Informe, Nivel};
use lev_proyecto::proyecto::{Proyecto, Ref};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// Nombres y comentarios del analista. Las claves son direcciones en hexadecimal.
#[derive(Serialize, Deserialize, Default, Clone)]
#[serde(default)]
pub struct Notas {
    pub simbolos: BTreeMap<String, String>,
    /// Función -> nombre original -> nombre nuevo.
    pub locales: BTreeMap<String, BTreeMap<String, String>>,
    /// Instrucciones de las líneas donde estaba cada local. Su nombre original cambia al corregir una firma; esto, apenas.
    pub sitios: BTreeMap<String, BTreeMap<String, BTreeSet<u64>>>,
    pub comentarios: BTreeMap<String, String>,
    /// Función -> resumen propuesto por una IA que el usuario aceptó, y con qué modelo.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub resumenes: BTreeMap<String, (String, String)>,
    /// Función -> nombres de `locales` que propuso una IA.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub ia: BTreeMap<String, BTreeSet<String>>,
}
impl Notas {
    pub fn vacias(&self) -> bool {
        self.simbolos.is_empty() && self.locales.is_empty() && self.comentarios.is_empty() && self.resumenes.is_empty()
    }
}
pub fn clave(d: u64) -> String {
    format!("0x{d:x}")
}

pub struct Vista {
    pub doc: Documento,
    pub notas: Notas,
    /// Función -> nombre que tiene ahora la local -> el de `notas.locales`.
    locales: BTreeMap<String, BTreeMap<String, String>>,
    /// Nombres ya corregidos que el C aún no lleva: se está repitiendo.
    adelantados: BTreeMap<u64, String>,
    pub por_dir: HashMap<u64, usize>,
    /// En un proyecto, el nodo del grafo de cada uno de sus programas.
    pub programas: Vec<u32>,
    /// Importaciones, cadenas y secciones, listas para mostrar.
    pub importaciones: Vec<Simbolo>,
    pub cadenas: Vec<Simbolo>,
    pub secciones: Vec<Simbolo>,
    /// Archivos de código, si el programa era bytecode.
    pub archivos: Vec<PathBuf>,
    /// En un proyecto, el módulo de cada archivo.
    modulos: Vec<Option<usize>>,
}

pub struct Simbolo {
    pub texto: String,
    pub dato: String,
    pub ayuda: String,
    /// Función a la que lleva.
    pub funcion: Option<usize>,
}

/// Función preparada para mostrarse.
pub struct Abierta {
    /// Caracteres de la línea más larga.
    pub ancho: usize,
    pub lineas: Vec<String>,
    pub en_comentario: Vec<bool>,
    /// Direcciones de cada línea de C.
    pub dirs: Vec<Vec<u64>>,
}

/// Qué cambia al renombrar un identificador.
pub enum Objetivo {
    Simbolo(u64),
    Local(u64, String),
    Tipo(String),
    /// Tipo y desplazamiento.
    Campo(String, u64),
    /// De un programa que no es nativo: la carpeta de su documento, su identidad y qué es, dicho para leerlo.
    Gestionado { dir: PathBuf, id: String, que: String },
}

/// Vacío también vale: restaura el original.
fn es_de_c(n: &str) -> Result<(), String> {
    if super::codigo::reservada(n) {
        return Err(format!("{n} es una palabra reservada de C."));
    }
    if n.starts_with(|c: char| c.is_ascii_digit()) || !n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err("Usa solo letras sin tilde, números y guion bajo, sin empezar por un número.".into());
    }
    Ok(())
}
/// Parámetros y variables que declara una función.
fn declaradas(c: &str) -> HashSet<&str> {
    fn ultima(l: &str) -> Option<&str> {
        l.trim_end_matches([';', ',', ')']).split(|c| !es_ident(c)).rfind(|w| !w.is_empty() && !w.chars().all(|c| c.is_ascii_digit()))
    }
    let Some(cuerpo) = c.find('{') else { return HashSet::new() };
    let params = c[..cuerpo].split(['(', ',', ')']).skip(1).filter_map(ultima);
    params.chain(c[cuerpo..].lines().skip(1).take_while(|l| !l.trim().is_empty()).filter_map(ultima)).collect()
}
/// Instrucciones de las líneas en que aparece cada local.
fn sitios(f: &Funcion) -> HashMap<&str, BTreeSet<u64>> {
    let Some(c) = &f.c else { return HashMap::new() };
    let mut m: HashMap<&str, BTreeSet<u64>> = declaradas(c).into_iter().map(|w| (w, BTreeSet::new())).collect();
    let lineas: Vec<&str> = c.lines().collect();
    for l in &f.lineas {
        let Some(t) = l.n.checked_sub(1).and_then(|n| lineas.get(n)) else { continue };
        for w in t.split(|c| !es_ident(c)) {
            if let Some(s) = m.get_mut(w) { s.extend(l.dirs.iter().filter_map(|d| parse_hex(d))) }
        }
    }
    m
}
/// Dónde está ahora cada local renombrada: donde estaba o, si se han numerado de otra forma, en la que ocupa sus mismas
/// instrucciones. Si no está claro cuál es, no se le pone el nombre a ninguna.
fn situar(notas: &Notas, por_dir: &HashMap<u64, usize>, p: &Programa) -> BTreeMap<String, BTreeMap<String, String>> {
    notas.locales.iter().map(|(k, m)| {
        let (Some(antes), Some(f)) = (notas.sitios.get(k), parse_hex(k).and_then(|d| por_dir.get(&d)).map(|i| &p.funciones[*i])) else {
            return (k.clone(), m.keys().map(|v| (v.clone(), v.clone())).collect());
        };
        let ahora = sitios(f);
        let parecido = |a: &BTreeSet<u64>, b: &BTreeSet<u64>| a.intersection(b).count() as f32 / a.union(b).count().max(1) as f32;
        let mut r = BTreeMap::new();
        for v in m.keys() {
            let Some(s) = antes.get(v).filter(|s| !s.is_empty()) else { r.insert(v.clone(), v.clone()); continue };
            // Los parámetros no cambian de número.
            if ahora.get(&v[..]).is_some_and(|x| x == s || v.starts_with("param_")) { r.insert(v.clone(), v.clone()); continue }
            let mut c: Vec<(f32, &str)> = ahora.iter().filter(|x| !x.0.starts_with("param_")).map(|(w, x)| (parecido(s, x), *w)).filter(|x| x.0 >= 0.5).collect();
            c.sort_by(|a, b| b.0.total_cmp(&a.0));
            if c.first().is_some_and(|x| c.get(1).is_none_or(|y| y.0 < x.0)) { r.entry(c[0].1.to_string()).or_insert_with(|| v.clone()); }
        }
        (k.clone(), r)
    }).collect()
}

/// Lo que se lee de un archivo para mostrarlo.
const MAXIMO: u64 = 32 << 20;
/// Contenido de un archivo recuperado, o qué es si no es texto.
pub fn leer_texto(p: &Path) -> String {
    use std::io::Read;
    let mut b = vec![];
    let n = match std::fs::File::open(p).and_then(|f| { let n = f.metadata()?.len(); f.take(MAXIMO).read_to_end(&mut b)?; Ok(n) }) {
        Ok(n) => n,
        Err(e) => return format!("No se pudo leer el archivo: {e}"),
    };
    if b[..b.len().min(4096)].contains(&0) {
        return format!("Archivo binario de {n} bytes: {}", lev_recursos::reconocer(&b).unwrap_or("formato no reconocido"));
    }
    let t = String::from_utf8_lossy(&b).into_owned();
    if n > MAXIMO { format!("{t}\n… se muestran los primeros {} MB de {}; el archivo entero está en {}", MAXIMO >> 20, n >> 20, p.display()) } else { t }
}

fn listar(d: &Path, v: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
        match e.file_type() {
            Ok(t) if t.is_dir() => listar(&e.path(), v),
            Ok(t) if t.is_file() => v.push(e.path()),
            _ => {}
        }
    }
}

impl Vista {
    pub fn nueva(doc: Documento) -> Self {
        let notas = std::fs::read(doc.dir.join("anotaciones.json")).ok().and_then(|b| serde_json::from_slice(&b).ok()).unwrap_or_default();
        let (mut por_dir, mut programas, mut archivos) = (HashMap::new(), vec![], vec![]);
        let (mut importaciones, mut cadenas, mut secciones) = (vec![], vec![], vec![]);
        match &doc.contenido {
            Contenido::Nativo { programa, .. } => {
                (importaciones, secciones) = (simbolos_importados(programa), regiones(programa));
                por_dir = programa.funciones.iter().enumerate().map(|(i, f)| (f.dir, i)).collect();
                cadenas = textos(programa, &por_dir);
            }
            Contenido::Fuentes(_) => {
                listar(&doc.dir.join("fuentes"), &mut archivos);
                archivos.sort();
            }
            Contenido::Recursos(v) => archivos = v.iter().map(|r| doc.dir.join(&r.ruta)).collect(),
            Contenido::Proyecto { proyecto, grafo, .. } => {
                archivos = proyecto.archivos.iter().map(|a| doc.dir.join(&a.ruta)).collect();
                programas = grafo.programas().collect();
            }
            Contenido::Fallo(_) => {}
        }
        let modulos = match &doc.contenido {
            Contenido::Proyecto { proyecto: p, .. } => {
                let de: HashMap<&str, usize> = p.modulos.iter().enumerate().flat_map(|(i, m)| m.archivos.iter().map(move |a| (&a[..], i))).collect();
                p.archivos.iter().map(|a| de.get(&a.ruta[..]).copied()).collect()
            }
            _ => vec![],
        };
        let locales = match &doc.contenido { Contenido::Nativo { programa, .. } => situar(&notas, &por_dir, programa), _ => BTreeMap::new() };
        Self { doc, notas, locales, adelantados: BTreeMap::new(), por_dir, programas, importaciones, cadenas, secciones, archivos, modulos }
    }

    pub fn programa(&self) -> Option<&Programa> {
        match &self.doc.contenido {
            Contenido::Nativo { programa, .. } => Some(programa),
            _ => None,
        }
    }
    pub fn proyecto(&self) -> Option<&Proyecto> {
        match &self.doc.contenido {
            Contenido::Proyecto { proyecto, .. } => Some(proyecto),
            _ => None,
        }
    }
    /// Lo que se exporta como carpeta, y con qué nombre: el proyecto o el código de un programa que no es nativo.
    pub fn carpeta_exportable(&self) -> Option<(PathBuf, String)> {
        match &self.doc.contenido {
            Contenido::Proyecto { .. } => Some((self.doc.dir.clone(), "proyecto".into())),
            Contenido::Fuentes(_) => Some((self.doc.dir.join("fuentes"), self.doc.nombre.chars().map(|c| if c.is_alphanumeric() || "-_ .".contains(c) { c } else { '_' }).take(60).collect::<String>() + "-fuentes")),
            _ => None,
        }
    }
    /// Módulo al que pertenece un archivo del proyecto.
    pub fn modulo(&self, archivo: usize) -> Option<usize> {
        self.modulos.get(archivo).copied().flatten()
    }
    /// Función escrita en esa línea de un archivo del proyecto.
    pub fn funcion_en(&self, archivo: usize, linea: usize) -> Option<Ref> {
        let p = self.proyecto()?;
        let a = p.archivos.get(archivo)?;
        let texto = p.texto(&a.ruta)?;
        let pos = texto.split_inclusive('\n').take(linea).map(str::len).sum::<usize>() as u32;
        p.sitios.iter().find(|s| s.archivo as usize == archivo && (s.ini..s.fin).contains(&pos)).map(|s| s.de)
    }
    pub fn recurso(&self, i: usize) -> Option<&crate::recursos::Recurso> {
        match &self.doc.contenido {
            Contenido::Recursos(v) => v.get(i),
            _ => None,
        }
    }
    /// Imagen que se puede dibujar, sea un recurso o un archivo extraído.
    pub fn imagen(&self, i: usize) -> Option<&Path> {
        match self.recurso(i) {
            Some(r) => r.imagen(),
            None => self.archivos.get(i).map(PathBuf::as_path).filter(|p| p.extension().is_some_and(|e| ["png", "jpg", "jpeg", "gif", "bmp", "webp"].iter().any(|x| e.eq_ignore_ascii_case(x)))),
        }
    }
    /// Lo que se sabe de un recurso, una línea por dato.
    pub fn describir(&self, i: usize) -> Option<Vec<String>> {
        let r = self.recurso(i)?;
        let archivos = r.original.iter().map(|p| ("Original", p)).chain(r.abiertos.iter().map(|p| ("Formato abierto", p)));
        Some(
            std::iter::once(format!("Formato: {}", r.formato))
                .chain(r.metadatos.iter().map(|(k, v)| format!("{k}: {}", v.replace(['\n', '\r'], " "))))
                .chain(r.notas.iter().map(|n| format!("Nota: {n}")))
                .chain(archivos.map(|(k, p)| format!("{k}: {}", p.display())))
                .collect(),
        )
    }
    pub fn informe(&self, i: usize) -> Option<&Informe> {
        match &self.doc.contenido {
            Contenido::Nativo { informes: Some(v), .. } => v.get(i),
            _ => None,
        }
    }
    pub fn cat(&self, i: usize) -> Cat {
        match self.informe(i) {
            None => Cat::SinVerificar,
            Some(r) if r.diverge => Cat::Incorrecta,
            Some(r) => match r.nivel {
                Nivel::N3 => Cat::N3,
                Nivel::N2 => Cat::N2,
                Nivel::N1 => Cat::N1,
                Nivel::N0 => Cat::N0,
            },
        }
    }
    pub fn nombre(&self, f: &Funcion) -> String {
        self.puesto(f.dir).cloned().unwrap_or_else(|| f.nombre.clone())
    }
    /// Nombre que le ha dado el analista y que el C no lleva.
    pub(super) fn puesto(&self, d: u64) -> Option<&String> {
        self.adelantados.get(&d).or_else(|| self.notas.simbolos.get(&clave(d)))
    }
    pub fn adelantados(&self) -> impl Iterator<Item = (&u64, &String)> {
        self.adelantados.iter()
    }
    /// Muestra ya un nombre que el C aún no lleva. Vacío, deja el del C.
    pub fn adelantar(&mut self, d: u64, n: &str) -> Result<(), String> {
        if n.is_empty() { self.adelantados.remove(&d); } else { self.adelantados.insert(d, n.into()); }
        if self.notas.simbolos.remove(&clave(d)).is_some() { self.guardar() } else { Ok(()) }
    }
    pub fn anotar_nombre(&mut self, d: u64, n: &str) -> Result<(), String> {
        self.notas.simbolos.insert(clave(d), n.into());
        self.guardar()
    }

    /// Sustituciones que se aplican al texto de una función.
    fn cambios(&self, f: &Funcion) -> HashMap<String, String> {
        let k = clave(f.dir);
        let mut m: HashMap<String, String> = self.locales.get(&k).into_iter().flatten().filter_map(|(ahora, v)| Some((ahora.clone(), self.notas.locales.get(&k)?.get(v)?.clone()))).collect();
        for (n, d) in f.refs.iter().map(|r| (&r.nombre, r.dir)).chain([(&f.nombre, f.dir), (&f.id, f.dir)]) {
            if let Some(x) = self.puesto(d) {
                m.insert(n.clone(), x.clone());
                m.insert(sanear(n), x.clone());
            }
        }
        m
    }

    /// Parámetros y variables de una función, con el nombre que se ve.
    pub fn locales(&self, i: usize) -> Vec<String> {
        let Some(f) = self.programa().and_then(|p| p.funciones.get(i)) else { return vec![] };
        let m = self.cambios(f);
        let mut v: Vec<String> = f.c.as_deref().map(declaradas).into_iter().flatten().map(|n| m.get(n).cloned().unwrap_or_else(|| n.into())).collect();
        v.sort();
        v
    }
    /// El C con los nombres que se ven y sin comentarios del analista.
    pub fn codigo(&self, i: usize) -> Vec<String> {
        let Some(f) = self.programa().and_then(|p| p.funciones.get(i)) else { return vec![] };
        let m = self.cambios(f);
        f.c.as_deref().unwrap_or_default().trim().lines().map(|l| sustituir(l, &m)).collect()
    }
    /// El resumen aceptado de una función. Vacío, se quita.
    pub fn resumir(&mut self, d: u64, texto: &str, modelo: &str) -> Result<(), String> {
        let t = crate::ia::una_linea(texto, 240);
        if t.is_empty() { self.notas.resumenes.remove(&clave(d)); } else { self.notas.resumenes.insert(clave(d), (t, modelo.into())); }
        self.guardar()
    }
    /// Como `renombrar`, con un nombre que propuso una IA.
    pub fn renombrar_por_ia(&mut self, o: &Objetivo, nuevo: &str) -> Result<(), String> {
        self.renombrar(o, nuevo)?;
        if let Objetivo::Local(d, _) = o { self.notas.ia.entry(clave(*d)).or_default().insert(nuevo.into()); }
        self.guardar()
    }

    pub fn abrir(&self, i: usize) -> Abierta {
        let Some(f) = self.programa().and_then(|p| p.funciones.get(i)) else {
            return Abierta::nueva(vec![], vec![]);
        };
        let m = self.cambios(f);
        let texto = match &f.c {
            Some(c) => c.trim_end().to_string(),
            None => format!("/* No se pudo decompilar esta función: {} */", f.error.as_deref().unwrap_or("sin detalle")),
        };
        let mut lineas: Vec<String> = texto.lines().map(|l| sustituir(l, &m)).collect();
        let mut dirs = vec![vec![]; lineas.len()];
        for l in &f.lineas {
            if let Some(d) = l.n.checked_sub(1).and_then(|n| dirs.get_mut(n)) {
                *d = l.dirs.iter().filter_map(|s| parse_hex(s)).collect();
            }
        }
        for (l, ds) in lineas.iter_mut().zip(&dirs) {
            for c in ds.iter().filter_map(|d| self.notas.comentarios.get(&clave(*d))) {
                l.push_str(&format!("  // {c}"));
            }
        }
        if lineas.first().is_some_and(|l| l.is_empty()) {
            lineas.remove(0);
            dirs.remove(0);
        }
        if let Some((r, _)) = self.notas.resumenes.get(&clave(f.dir)) {
            lineas.insert(0, format!("// {}: {}", crate::ia::SIN_COMPROBAR, crate::ia::una_linea(r, 240)));
            dirs.insert(0, vec![]);
        }
        Abierta::nueva(lineas, dirs)
    }

    pub fn objetivo(&self, i: usize, palabra: &str) -> Option<Objetivo> {
        let f = self.programa()?.funciones.get(i)?;
        let m = self.cambios(f);
        let coincide = |n: &str| n == palabra || sanear(n) == palabra || m.get(n).is_some_and(|x| x == palabra);
        if coincide(&f.nombre) {
            return Some(Objetivo::Simbolo(f.dir));
        }
        if let Some(r) = f.refs.iter().find(|r| coincide(&r.nombre)) {
            return (r.dir != 0).then_some(Objetivo::Simbolo(r.dir));
        }
        // Solo son locales los nombres que la función declara: parámetros y variables.
        let original = m.iter().find(|(_, v)| *v == palabra).map_or(palabra.to_string(), |(k, _)| k.clone());
        let c = f.c.as_deref()?;
        if declaradas(c).contains(&original[..]) {
            return Some(Objetivo::Local(f.dir, original));
        }
        let tipos = &self.programa()?.tipos;
        if tipos.iter().any(|t| t.nombre == palabra) {
            return Some(Objetivo::Tipo(palabra.into()));
        }
        // Un campo, si solo lo tiene uno de los tipos que aparecen en la función.
        let palabras: HashSet<&str> = c.split(|c| !es_ident(c)).collect();
        let mut de = tipos.iter().filter(|t| palabras.contains(&t.nombre[..])).filter_map(|t| Some(Objetivo::Campo(t.nombre.clone(), t.campos.iter().find(|x| x.nombre == palabra)?.desp)));
        de.next().filter(|_| de.next().is_none())
    }
    /// ¿Es un nombre de C que aquí no usa otra cosa?
    pub fn comprobar_nombre(&self, d: u64, nuevo: &str) -> Result<(), String> {
        es_de_c(nuevo)?;
        if !nuevo.is_empty() && self.choca(d, nuevo) {
            return Err(format!("{nuevo} ya se usa donde aparece este símbolo."));
        }
        Ok(())
    }

    /// Un nombre vacío restaura el original.
    pub fn renombrar(&mut self, o: &Objetivo, nuevo: &str) -> Result<(), String> {
        let nuevo = nuevo.trim();
        es_de_c(nuevo)?;
        let (mapa, k) = match o {
            Objetivo::Simbolo(d) => {
                self.comprobar_nombre(*d, nuevo)?;
                (&mut self.notas.simbolos, clave(*d))
            }
            Objetivo::Local(f, n) => {
                let i = self.por_dir.get(f).copied().unwrap_or(usize::MAX);
                let usados: HashSet<String> = self.abrir(i).lineas.iter().flat_map(|l| l.split(|c| !es_ident(c)).map(String::from).collect::<Vec<_>>()).collect();
                if !nuevo.is_empty() && nuevo != n && usados.contains(nuevo) {
                    return Err(format!("{nuevo} ya se usa en esta función."));
                }
                self.fijar_locales(*f, n);
                (self.notas.locales.entry(clave(*f)).or_default(), n.clone())
            }
            Objetivo::Tipo(_) | Objetivo::Campo(..) | Objetivo::Gestionado { .. } => return Err("Los tipos se corrigen en el programa, no como anotación.".into()),
        };
        if nuevo.is_empty() {
            mapa.remove(&k);
        } else {
            mapa.insert(k, nuevo.into());
        }
        // Uno que pone el usuario no es de la IA, y los que ya no están tampoco.
        if let Objetivo::Local(f, _) = o {
            let puestos: BTreeSet<&String> = self.notas.locales.get(&clave(*f)).into_iter().flat_map(|m| m.values()).collect();
            if let Some(s) = self.notas.ia.get_mut(&clave(*f)) { s.retain(|n| n != nuevo && puestos.contains(n)) }
            self.notas.ia.retain(|_, s| !s.is_empty());
        }
        self.guardar()
    }
    /// Pone las locales renombradas de una función con el nombre y el sitio que tienen ahora, y prepara `n`.
    fn fijar_locales(&mut self, d: u64, n: &str) {
        let k = clave(d);
        let Some(f) = self.por_dir.get(&d).and_then(|i| self.programa()?.funciones.get(*i)) else { return };
        let ahora = sitios(f);
        let mut de = self.locales.get(&k).cloned().unwrap_or_default();
        de.entry(n.into()).or_insert_with(|| n.into());
        let viejas = self.notas.locales.get(&k).cloned().unwrap_or_default();
        let nuevas = de.iter().filter_map(|(a, v)| Some((a.clone(), viejas.get(v)?.clone()))).collect();
        let donde = de.keys().filter_map(|a| Some((a.clone(), ahora.get(&a[..])?.clone()))).collect();
        self.locales.insert(k.clone(), de.keys().map(|a| (a.clone(), a.clone())).collect());
        self.notas.locales.insert(k.clone(), nuevas);
        self.notas.sitios.insert(k, donde);
    }
    /// ¿Otro símbolo se llama así, o ya aparece ese nombre en alguna función que usa este?
    fn choca(&self, d: u64, nuevo: &str) -> bool {
        let Some(p) = self.programa() else { return false };
        let otra = p.funciones.iter().any(|f| f.dir != d && (self.nombre(f) == nuevo || f.nombre == nuevo));
        let usa = |f: &Funcion| f.dir == d || f.refs.iter().any(|r| r.dir == d);
        let aparece = |i: usize| self.abrir(i).lineas.iter().any(|l| l.split(|c| !es_ident(c)).any(|w| w == nuevo));
        let actual = p.funciones.iter().filter(|f| f.dir == d).map(|f| self.nombre(f)).chain(self.puesto(d).cloned()).any(|n| n == nuevo);
        let original = p.funciones.iter().any(|f| f.dir == d && f.nombre == nuevo) || p.funciones.iter().flat_map(|f| &f.refs).any(|r| r.dir == d && r.nombre == nuevo);
        !actual && !original && (otra || self.notas.simbolos.iter().any(|(k, v)| v == nuevo && *k != clave(d)) || (0..p.funciones.len()).any(|i| usa(&p.funciones[i]) && aparece(i)))
    }
    pub fn comentar(&mut self, d: u64, texto: &str) -> Result<(), String> {
        let t = texto.trim().replace('\n', " ");
        if t.is_empty() {
            self.notas.comentarios.remove(&clave(d));
        } else {
            self.notas.comentarios.insert(clave(d), t);
        }
        self.guardar()
    }
    fn guardar(&self) -> Result<(), String> {
        let r = serde_json::to_vec_pretty(&self.notas).map_err(anyhow::Error::from);
        r.and_then(|b| Ok(std::fs::write(self.doc.dir.join("anotaciones.json"), b)?)).map_err(|e| format!("No se pudo guardar la anotación: {e}"))
    }

    /// Función o archivo, línea y texto de cada sitio en que aparece, sin distinguir mayúsculas.
    pub fn buscar(&self, texto: &str, tope: usize) -> Vec<(usize, usize, String)> {
        let b = texto.to_lowercase();
        let mut r = vec![];
        for i in 0..self.programa().map_or(self.archivos.len(), |p| p.funciones.len()) {
            let ls = if self.programa().is_some() {
                self.abrir(i).lineas
            } else if let Some(d) = self.describir(i) {
                d
            } else {
                if self.imagen(i).is_some() { continue }
                leer_texto(&self.archivos[i]).lines().map(String::from).collect()
            };
            for (k, l) in ls.iter().enumerate().filter(|(_, l)| l.to_lowercase().contains(&b)) {
                if r.len() == tope { return r }
                r.push((i, k, l.trim().chars().take(200).collect()));
            }
        }
        r
    }

    /// Código completo con los nombres del analista.
    /// Contenido para un archivo con esa extensión: C si no es ninguna de las conocidas.
    pub fn exportar_como(&self, ext: &str) -> String {
        let (Contenido::Nativo { programa, informes, .. }, e) = (&self.doc.contenido, ext.to_ascii_lowercase()) else { return String::new() };
        crate::exportar::generar(&e, &self.doc.nombre, programa, informes.as_deref().unwrap_or_default(), &|f| self.nombre(f)).unwrap_or_else(|| self.exportar())
    }
    pub fn exportar(&self) -> String {
        let Some(p) = self.programa() else { return String::new() };
        let m = p.funciones.iter().filter_map(|f| Some((f.id.clone(), self.puesto(f.dir)?.clone()))).collect();
        let mut s = format!("/* {}: {} */\n{}", self.doc.nombre, p.formato, sustituir(&p.cabecera, &m));
        for (i, f) in p.funciones.iter().enumerate() {
            s.push_str(&format!("\n/* 0x{:x} | {} */\n{}\n", f.dir, self.cat(i).nombre(), self.abrir(i).lineas.join("\n")));
        }
        if !p.datos.is_empty() {
            s.push('\n');
            s.push_str(&sustituir_todo(&p.datos, &m));
        }
        s
    }
}

/// `sustituir` línea a línea: una comilla suelta en un comentario no afecta al resto.
fn sustituir_todo(t: &str, m: &HashMap<String, String>) -> String {
    t.lines().map(|l| sustituir(l, m) + "\n").collect()
}

/// Cambia identificadores completos, sin tocar el contenido de cadenas ni caracteres.
fn sustituir(l: &str, m: &HashMap<String, String>) -> String {
    if m.is_empty() {
        return l.into();
    }
    let mut s = String::with_capacity(l.len());
    let mut r = l;
    while let Some(c) = r.chars().next() {
        let n = if es_ident(c) {
            r.find(|x| !es_ident(x)).unwrap_or(r.len())
        } else if c == '"' || c == '\'' {
            super::codigo::fin_literal(r)
        } else {
            c.len_utf8()
        };
        s.push_str(m.get(&r[..n]).map_or(&r[..n], |x| x));
        r = &r[n..];
    }
    s
}

impl Abierta {
    pub fn nueva(lineas: Vec<String>, dirs: Vec<Vec<u64>>) -> Self {
        let ancho = lineas.iter().map(|l| l.chars().count()).max().unwrap_or(0);
        Self { ancho, en_comentario: super::codigo::comentarios(&lineas), lineas, dirs }
    }
}

fn simbolos_importados(p: &Programa) -> Vec<Simbolo> {
    let mut usa: HashMap<&str, usize> = HashMap::new();
    for (i, f) in p.funciones.iter().enumerate() {
        for r in &f.refs {
            usa.entry(&r.nombre).or_insert(i);
        }
    }
    let mut vistos = HashSet::new();
    let nuevos = p.externas.iter().filter(|s| vistos.insert(&s.nombre));
    nuevos
        .map(|s| {
            let funcion = usa.get(&s.nombre[..]).copied();
            let ayuda = if funcion.is_some() { "Ir a la primera función que la usa" } else { "Ninguna función la usa directamente" };
            Simbolo { texto: s.nombre.clone(), dato: format!("{:x}", s.dir), ayuda: ayuda.into(), funcion }
        })
        .collect()
}
fn textos(p: &Programa, por_dir: &HashMap<u64, usize>) -> Vec<Simbolo> {
    p.cadenas
        .iter()
        .map(|c| {
            let funcion = c.usos.iter().find_map(|u| por_dir.get(&parse_hex(u)?).copied());
            let e = if funcion.is_some() { "Ir a la primera función que la usa" } else { "Ninguna función la usa directamente" };
            Simbolo { texto: c.texto.clone(), dato: format!("{:x}", c.dir), ayuda: format!("{}\n{e}", c.texto.chars().take(400).collect::<String>()), funcion }
        })
        .collect()
}
fn regiones(p: &Programa) -> Vec<Simbolo> {
    p.bloques
        .iter()
        .map(|s| {
            let permisos = format!("r{}{}", if s.w { "w" } else { "-" }, if s.x { "x" } else { "-" });
            Simbolo { texto: s.nombre.clone(), dato: format!("{permisos} {:x}", s.inicio), ayuda: format!("{} bytes desde 0x{:x}", s.tam, s.inicio), funcion: None }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn renombrar_respeta_cadenas_e_identificadores_parecidos() {
        let m = HashMap::from([("main".to_string(), "inicio".to_string())]);
        assert_eq!(sustituir("main(\"main \\\" main\", 'm', main2, _main);main", &m), "inicio(\"main \\\" main\", 'm', main2, _main);inicio");
    }
}
