//! Recupera JavaScript legible. Si hay mapa de fuentes con contenido, devuelve los archivos originales;
//! si no, deshace la minificación con reglas que conservan el significado y separa los módulos de un paquete.
//!
//! Diferencia admitida: el texto de una función (`toString`) y el valor de un guion evaluado cambian al reescribirla.
#![forbid(unsafe_code)]
mod limpia;
mod mapa;
mod modulos;
mod nombres;
mod relaciones;
mod renombrar;

pub use renombrar::{renombrar, variables};

use lev_comun::{grafo::Obra, Archivo, Salida};
use oxc::allocator::Allocator;
use oxc::ast::ast::Program;
use oxc::codegen::{Codegen, CodegenOptions, IndentChar};
use oxc::parser::{ParseOptions, Parser};
use oxc::semantic::{Scoping, SemanticBuilder};
use oxc::span::SourceType;

const PILA: usize = 512 << 20;
/// Anidamiento máximo que se analiza. Medido: con 100 000 niveles la pila de arriba aún basta.
const HONDO: usize = 25_000;

pub const MAPA: &str = "Mapa de fuentes (JavaScript)";
pub const GUION: &str = "JavaScript";

fn texto(b: &[u8]) -> Option<&str> {
    let b = b.strip_prefix(b"\xef\xbb\xbf").unwrap_or(b);
    std::str::from_utf8(b).ok().filter(|t| !t.contains('\0'))
}

/// Solo mira el contenido. Un texto es JavaScript si se analiza sin errores y usa algo propio del lenguaje:
/// `print(1)` también es JavaScript válido, pero no basta para afirmarlo.
pub fn reconocer(b: &[u8]) -> Option<&'static str> {
    if mapa::es(b) {
        return Some(MAPA);
    }
    const SENAL: [&str; 11] = ["function", "=>", "===", "!==", "require(", "module.exports", "document.", "console.", "export ", "import ", "void 0"];
    let inicio = &b[..b.len().min(1 << 16)];
    if inicio.contains(&0) || !SENAL.iter().any(|s| memchr::memmem::find(inicio, s.as_bytes()).is_some()) {
        return None;
    }
    let t = texto(b)?;
    HILOS.ejecutar(|| {
        let a = Allocator::default();
        analizar(&a, t).is_ok().then_some(GUION)
    })
    .ok()?
}

static HILOS: lev_comun::Hilos = lev_comun::Hilos::con_pila(PILA);

pub fn decompilar(b: &[u8]) -> Result<Salida, String> {
    if mapa::es(b) {
        return mapa::abrir(b);
    }
    let t = texto(b).ok_or("no es texto UTF-8")?;
    let mut notas = vec![];
    if let Some(m) = mapa::incrustado(t) {
        match m.and_then(|m| mapa::abrir(&m)) {
            Ok(s) => return Ok(s),
            Err(e) => notas.push(format!("mapa de fuentes incrustado no utilizable: {e}")),
        }
    }
    HILOS.ejecutar(|| recuperar(t, notas))?
}

fn recuperar(t: &str, mut notas: Vec<String>) -> Result<Salida, String> {
    let a = Allocator::default();
    let p = analizar(&a, t)?;
    let ms = modulos::buscar(&p, t);
    if ms.is_empty() && !minificado(t) {
        // Ya es código fuente: se entrega intacto, con sus comentarios.
        return Ok(Salida { lenguaje: GUION, grafo: relaciones::de(&p, t, "programa.js", &Default::default()), archivos: vec![Archivo { ruta: "programa.js".into(), texto: t.into() }], notas });
    }
    use rayon::prelude::*;
    // Por qué archivo hay que cambiar lo que pide cada módulo.
    let sitios: rustc_hash::FxHashMap<&str, &str> = ms.iter().map(|m| (m.id.as_str(), m.ruta.as_str())).collect();
    let (todo, partes) = rayon::join(
        || legible(t, &[], false, |p, x| if ms.is_empty() { relaciones::de(p, x, "programa.js", &Default::default()) } else { Default::default() }),
        || ms.par_iter().map(|m| {
            let ruta = format!("modulos/{}", m.ruta);
            let mut pide: relaciones::Pide = sitios.iter().map(|(i, r)| (i.to_string(), format!("modulos/{r}"))).collect();
            pide.extend(m.pide.iter().filter_map(|(n, i)| Some((n.clone(), format!("modulos/{}", sitios.get(i.as_str())?)))));
            (m, legible(&m.texto, m.parametros, true, |p, x| relaciones::de(p, x, &ruta, &pide)))
        }).collect::<Vec<_>>(),
    );
    let (todo, mut grafo) = todo?;
    let mut archivos = vec![Archivo { ruta: "programa.js".into(), texto: todo }];
    for (m, r) in partes {
        match r {
            Ok((x, mut o)) => {
                archivos.push(Archivo { ruta: format!("modulos/{}", m.ruta), texto: format!("// Módulo {} del paquete ({}).\n{x}", m.id.escape_debug(), m.origen) });
                o.bajar(1);
                grafo.sumar(o);
            }
            Err(e) => notas.push(format!("módulo {}: {e}", m.id)),
        }
    }
    if !ms.is_empty() {
        notas.push(format!("{} módulos separados para leerlos; programa.js es el programa completo y es el que se ejecuta", archivos.len() - 1));
    }
    grafo.unir_archivos();
    Ok(Salida { lenguaje: GUION, archivos, notas, grafo })
}

/// Líneas muy largas, o casi sin espacios: lo que deja un minificador.
fn minificado(t: &str) -> bool {
    let codigo = t.lines().filter(|l| !l.trim_start().starts_with("//"));
    let (n, largo, max) = codigo.fold((0, 0, 0), |(n, s, m), l| (n + 1, s + l.len(), m.max(l.len())));
    n > 0 && (largo / n > 160 || max > 1000 && largo > 0 && max * 2 > largo)
}

pub(crate) fn analizar<'a>(a: &'a Allocator, t: &'a str) -> Result<Program<'a>, String> {
    analizar_tipo(a, t, None)
}
fn analizar_tipo<'a>(a: &'a Allocator, t: &'a str, tipo: Option<SourceType>) -> Result<Program<'a>, String> {
    if hondura(t) > HONDO {
        return Err(format!("anidamiento excesivo ({})", hondura(t)));
    }
    let mut fallo = String::new();
    // Lo segundo admite `return` fuera de una función, como en los módulos de Node.
    for tipo in tipo.into_iter().chain([SourceType::unambiguous(), SourceType::cjs()]) {
        let r = Parser::new(a, t, tipo).with_options(ParseOptions { preserve_parens: false, ..Default::default() }).parse();
        match r.diagnostics.first() {
            None if !r.fatal_error => return Ok(r.program),
            Some(e) if fallo.is_empty() => fallo = format!("no es JavaScript válido: {e}"),
            _ => {}
        }
    }
    Err(if fallo.is_empty() { "no es JavaScript válido".into() } else { fallo })
}

/// Cota de la profundidad del árbol: por cada paréntesis abierto, él y los operadores que lleva encadenados.
/// Se toma la mayor de dos cuentas, con y sin saltar las cadenas.
fn hondura(t: &str) -> usize {
    cuenta(t.as_bytes(), true).max(cuenta(t.as_bytes(), false))
}
fn cuenta(b: &[u8], salta: bool) -> usize {
    let (mut pila, mut suma, mut max, mut i) = (vec![0usize], 0usize, 0, 0);
    while i < b.len() {
        let c = b[i];
        match c {
            b'"' | b'\'' if salta => {
                i += 1;
                while i < b.len() && b[i] != c && b[i] != b'\n' {
                    i += 1 + (b[i] == b'\\') as usize;
                }
            }
            b'(' | b'[' | b'{' => { pila.push(1); suma += 1; }
            b')' | b']' | b'}' => if pila.len() > 1 {
                suma -= pila.pop().unwrap_or(0);
                // `f()()()` y `a[0][0]` también encadenan.
                if c != b'}' { *pila.last_mut().unwrap() += 1; suma += 1; }
            },
            b';' | b',' => { let u = pila.last_mut().unwrap(); suma -= *u; *u = 0; }
            b'!' | b'~' | b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^' | b'<' | b'>' | b'=' | b'?' | b'.' | b':' | b'`' => { *pila.last_mut().unwrap() += 1; suma += 1; }
            // Palabras que se encadenan: `typeof typeof a`, `new new A`, `else if`.
            b' ' | b'\n' | b'\t' if i > 0 && b[i - 1].is_ascii_lowercase() && [&b"typeof"[..], b"void", b"new", b"else", b"await", b"delete", b"yield", b"do", b"in", b"of", b"instanceof", b"async"].iter().any(|p| b[..i].ends_with(p)) => { *pila.last_mut().unwrap() += 1; suma += 1; }
            _ => {}
        }
        max = max.max(suma);
        i += 1;
    }
    max
}

pub(crate) fn alcances(p: &Program) -> Scoping {
    SemanticBuilder::new().build(p).semantic.into_scoping()
}

/// `cuerpo`: el texto es una sola función y se entrega lo que contiene, con esos nombres en sus parámetros.
fn legible(t: &str, parametros: &[&str], cuerpo: bool, mira: impl FnOnce(&Program, &str) -> Obra) -> Result<(String, Obra), String> {
    let a = Allocator::default();
    let mut p = analizar(&a, t)?;
    let s = alcances(&p);
    limpia::limpiar(&a, &mut p, &s);
    let mut s = alcances(&p);
    nombres::renombrar(&p, &mut s, parametros);
    if cuerpo {
        modulos::desenvolver(&a, &mut p);
    }
    let op = CodegenOptions { indent_char: IndentChar::Space, indent_width: 2, ..Default::default() };
    let r = Codegen::new().with_options(op).with_scoping(Some(s)).build(&p).code;
    // Lo que se entrega tiene que poder leerse otra vez.
    let b = Allocator::default();
    let o = mira(&analizar(&b, &r).map_err(|e| format!("el resultado no se puede volver a analizar ({e})"))?, &r);
    Ok((r, o))
}

/// El grafo de unos archivos de JavaScript o TypeScript que ya están escritos. Lo que no se puede leer no aporta nada.
pub fn grafo(v: &[Archivo]) -> Obra {
    use rayon::prelude::*;
    let partes: Vec<Obra> = HILOS.ejecutar(|| v.par_iter().filter(|a| relaciones::es(&a.ruta)).map(|a| {
        let m = Allocator::default();
        analizar_tipo(&m, &a.texto, SourceType::from_path(&a.ruta).ok()).map(|p| relaciones::de(&p, &a.texto, &a.ruta, &Default::default())).unwrap_or_default()
    }).collect()).unwrap_or_default();
    let mut o = Obra::default();
    partes.into_iter().for_each(|x| o.sumar(x));
    if v.len() > 1 { o.unir_archivos() }
    o
}
