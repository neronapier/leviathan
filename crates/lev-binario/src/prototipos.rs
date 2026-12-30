//! Firmas de las funciones de biblioteca más usadas: libc, libm, POSIX, el CRT de Microsoft y la API de Windows.
//! Los datos los genera `examples/generar_prototipos.rs`.

use rustc_hash::FxHashMap;
use std::io::Read;
use std::sync::OnceLock;

#[cfg(not(feature = "libre"))]
static DATOS: &[u8] = include_bytes!("../datos/prototipos.bin");
#[cfg(feature = "libre")]
static DATOS: &[u8] = include_bytes!("../datos/prototipos-libre.bin");

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Plataforma {
    Posix,
    Windows,
}

/// Cómo se pasa un valor, sin depender de su nombre.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaseTipo {
    Vacio,
    /// Bits y signo.
    Entero(u8, bool),
    /// Entero del tamaño del puntero en Linux y macOS (`long`, `size_t`) o en Windows (`SIZE_T`), y su signo.
    Palabra(bool),
    Flotante(u8),
    /// `long double`: 80 bits en x86, 128 en ARM64 de Linux, 64 en Windows.
    LongDouble,
    Puntero,
    /// Estructura o unión por valor.
    Agregado,
    /// `va_list`.
    ListaVariable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TipoC {
    pub texto: &'static str,
    pub clase: ClaseTipo,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prototipo {
    pub nombre: &'static str,
    /// Biblioteca que la exporta en Windows (`KERNEL32.dll`); vacía en las demás y si no se sabe.
    pub biblioteca: &'static str,
    pub retorno: TipoC,
    pub parametros: Vec<(&'static str, TipoC)>,
    pub variadica: bool,
    pub no_retorna: bool,
}

struct Base {
    tipos: Vec<TipoC>,
    bibliotecas: Vec<&'static str>,
    /// Por plataforma, el resto de la línea de cada función.
    funciones: [FxHashMap<&'static str, &'static str>; 2],
}

/// Tipos de 64 bits en cualquier equipo.
const DE_64: [&str; 7] = ["__off64_t", "off64_t", "__dev_t", "eventfd_t", "intmax_t", "uint64_t", "uintmax_t"];

fn base() -> &'static Base {
    static BASE: OnceLock<Base> = OnceLock::new();
    BASE.get_or_init(|| {
        let mut b = Base { tipos: vec![], bibliotecas: vec![""], funciones: Default::default() };
        let mut t = String::new();
        // Los datos son nuestros: si estuvieran dañados, la base quedaría vacía y la prueba lo detecta.
        if flate2::read::DeflateDecoder::new(DATOS).read_to_string(&mut t).is_err() {
            return b;
        }
        let t: &'static str = Box::leak(t.into_boxed_str());
        for l in t.lines() {
            let Some((clave, resto)) = l.split_once('\t') else { continue };
            match clave {
                "T" => {
                    if let Some((c, texto)) = resto.split_once('\t') {
                        let clase = match clase(c) {
                            // La base se generó en un equipo de 64 bits, donde son `long`; en los de 32 siguen siendo de 64.
                            ClaseTipo::Palabra(s) if DE_64.contains(&texto) => ClaseTipo::Entero(64, s),
                            c => c,
                        };
                        b.tipos.push(TipoC { texto, clase });
                    }
                }
                "L" => b.bibliotecas.push(resto),
                _ => {
                    if let Some((n, r)) = resto.split_once('\t') {
                        b.funciones[usize::from(clave == "W")].insert(n, r);
                    }
                }
            }
        }
        b
    })
}

fn clase(c: &str) -> ClaseTipo {
    let n = |c: &str| c.parse().unwrap_or(32);
    match c.split_at(1.min(c.len())) {
        ("i", r) => ClaseTipo::Entero(n(r), true),
        ("u", r) => ClaseTipo::Entero(n(r), false),
        ("f", r) => ClaseTipo::Flotante(n(r)),
        ("w", r) => ClaseTipo::Palabra(r == "i"),
        ("l", _) => ClaseTipo::LongDouble,
        ("p", _) => ClaseTipo::Puntero,
        ("s", _) => ClaseTipo::Agregado,
        ("a", _) => ClaseTipo::ListaVariable,
        _ => ClaseTipo::Vacio,
    }
}

/// Línea: `marcas biblioteca retorno [tipo:nombre ...]`; marcas `v` (variádica), `n` (no retorna) o `-`.
fn linea(nombre: &str, p: Plataforma) -> Option<(&'static str, &'static str)> {
    base().funciones[p as usize].get_key_value(nombre).map(|(n, l)| (*n, *l))
}

/// Busca por el nombre sin adornos (`nombres::sin_adorno`). `CreateFile` no existe: son `CreateFileA` y `CreateFileW`.
pub fn buscar(nombre: &str, p: Plataforma) -> Option<Prototipo> {
    let b = base();
    let (nombre, l) = linea(nombre, p)?;
    let mut c = l.split(' ');
    let (marcas, bib, ret) = (c.next()?, c.next()?, c.next()?);
    let tipo = |i: &str| b.tipos.get(i.parse::<usize>().ok()?).copied();
    let parametros = c
        .map(|p| {
            let (t, n) = p.split_once(':')?;
            Some((n, tipo(t)?))
        })
        .collect::<Option<_>>()?;
    Some(Prototipo {
        nombre,
        biblioteca: b.bibliotecas.get(bib.parse::<usize>().ok()?).copied().unwrap_or(""),
        retorno: tipo(ret)?,
        parametros,
        variadica: marcas.contains('v'),
        no_retorna: marcas.contains('n'),
    })
}

/// Recibe el nombre original, con o sin adornos.
pub fn no_retorna(n: &str, p: Plataforma) -> bool {
    let n = n.split('@').find(|t| !t.is_empty()).unwrap_or(n);
    // Funciones de libstdc++, libc++ y Rust que solo lanzan o abortan.
    if n.contains("St9terminatev") || n.contains("_throw_") && n.contains("_ZS") || n.contains("core9panicking") {
        return true;
    }
    let directa = |n: &str| linea(n, p).or_else(|| linea(n, Plataforma::Posix)).map(|l| l.1.split(' ').next().is_some_and(|m| m.contains('n')));
    directa(n).or_else(|| directa(n.strip_prefix('_')?)).unwrap_or(false)
}

/// Número de firmas de cada plataforma: (POSIX, Windows).
pub fn cuantas() -> (usize, usize) {
    let [p, w] = &base().funciones;
    (p.len(), w.len())
}
