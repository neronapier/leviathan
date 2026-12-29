//! Bytecode de V8 guardado en disco: caché de código (`cachedData`, `.jsc` de bytenode) e instantáneas de Node y Electron.
//!
//! La caché no dice su versión: solo lleva un hash de ella, que se compara con el de las versiones posibles.

mod bajar;
mod funciones;
mod memoria;
mod patrones;
mod recuperar;
mod tabla;

use crate::nucleo::ast::{Ay, Ex, St};
use crate::nucleo::escribir::{Escritor, Fun, Modulo, Nat, Tipo};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::Mutex;

/// Cabecera de una caché de código.
pub struct Cache {
    pub magia: u32,
    pub hash_version: u32,
    /// Longitud del fuente en unidades UTF-16; el bit alto indica un módulo. En las más nuevas hay en su lugar un resumen de 32 bytes.
    pub fuente: Option<u32>,
    pub hash_opciones: u32,
    /// Suma del montón de solo lectura del motor.
    suma: Option<u32>,
    /// Dónde empiezan los datos, si la longitud que declara la cabecera encaja con el archivo.
    pub datos: Option<usize>,
}

fn u32e(b: &[u8], p: usize) -> Option<u32> { Some(u32::from_le_bytes(b.get(p..p + 4)?.try_into().ok()?)) }

/// La parte alta del número mágico es fija; la baja depende del tamaño de una tabla interna de cada versión.
fn magia(b: &[u8]) -> bool { b.len() >= 24 && b[2..4] == [0xde, 0xc0] && b[1] < 0x20 }

/// Node guarda la de cada módulo (`NODE_COMPILE_CACHE`, desde la 22) tras una cabecera suya: marca, longitud del fuente,
/// longitud de la caché y las sumas de ambos.
fn sin_envoltura(b: &[u8]) -> &[u8] {
    if u32e(b, 0) == Some(0x8adf_dbb2) && u32e(b, 8).is_some_and(|n| n as usize == b.len() - 20) { &b[20..] } else { b }
}

fn cache(b: &[u8]) -> Option<Cache> {
    if !magia(b) { return None }
    // Desde V8 11 aproximadamente hay un campo más (suma de comprobación del montón de solo lectura).
    // Con el resumen del fuente (visto en la 15.6) todo lo demás va 28 bytes después.
    let forma = [(20, 32), (16, 24), (16, 32), (48, 56)].into_iter().find(|&(p, ini)| u32e(b, p).is_some_and(|n| n > 0 && (ini as u64 + n as u64..ini as u64 + n as u64 + 8).contains(&(b.len() as u64))));
    let resumen = forma == Some((48, 56));
    Some(Cache { magia: u32e(b, 0)?, hash_version: u32e(b, 4)?, fuente: if resumen { None } else { u32e(b, 8) }, hash_opciones: u32e(b, if resumen { 40 } else { 12 })?, suma: u32e(b, if resumen { 44 } else { 16 }), datos: forma.map(|x| x.1) })
}

/// Hash que V8 calcula de su número de versión (en compilaciones de 64 bits).
///
/// En las antiguas (comprobado hasta la 11.3; en la 12.4 ya no) los números se combinan del último al primero.
#[cfg(test)]
pub fn hash_version(v: [u32; 4], antigua: bool) -> u32 { let f = |s, x: &u32| combina(s, mezcla(*x)); (if antigua { v.iter().rfold(0, f) } else { v.iter().fold(0, f) }) as u32 }
fn mezcla(v: u32) -> u64 {
    let mut v = (!v).wrapping_add(v << 15);
    v ^= v >> 12;
    v = v.wrapping_add(v << 2);
    v ^= v >> 4;
    v = v.wrapping_mul(2057);
    (v ^ v >> 16) as u64
}
fn combina(s: u64, h: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    let h = h.wrapping_mul(M);
    (s ^ (h ^ h >> 47).wrapping_mul(M)).wrapping_mul(M)
}

/// Versiones cuyo hash es ese, entre todas las numeraciones razonables. Suele haber una; alguna vez, otra por azar.
pub fn versiones(hash: u32) -> Vec<[u32; 4]> {
    // Son decenas de millones de combinaciones, y cada archivo pregunta varias veces por la misma.
    static VISTAS: Mutex<Vec<(u32, Vec<[u32; 4]>)>> = Mutex::new(vec![]);
    if let Ok(v) = VISTAS.lock() && let Some(x) = v.iter().find(|x| x.0 == hash) { return x.1.clone() }
    let r = busca_versiones(hash);
    if let Ok(mut v) = VISTAS.lock() && !v.iter().any(|x| x.0 == hash) { if v.len() >= 64 { v.remove(0); } v.push((hash, r.clone())) }
    r
}

/// Hash desde la 15 (comprobado con la 15.6): los números pasan por la mezcla de rapidhash y detrás van, uno a uno, los
/// bytes de lo que añade quien integra el motor (`-electron.0`).
fn hash_nuevo(s: u64, x: u32) -> u64 {
    let p = (x as u64 ^ 0x2d35_8dcc_aa6c_78a5) as u128 * (x as u64 ^ 0x8bb8_4b93_962e_acc9) as u128;
    combina(s, (p as u64 ^ (p >> 64) as u64) as u32 as u64)
}
fn con_cola(s: u64, cola: &str) -> u32 { cola.bytes().fold(s, |s, c| combina(s, c as u64)) as u32 }

/// Versiones de V8 cuyo añadido es una huella de los parches de Electron: no se puede deducir, pero es pública.
/// (versión, hash, publicaciones de Electron).
fn huellas() -> &'static [([u32; 4], u32, &'static str)] {
    static H: std::sync::OnceLock<Vec<([u32; 4], u32, &'static str)>> = std::sync::OnceLock::new();
    H.get_or_init(|| include_str!("tablas/huellas.txt").lines().filter(|l| !l.starts_with('#')).filter_map(|l| {
        let mut c = l.split('\t');
        let v: Vec<u32> = c.next()?.split('.').filter_map(|x| x.parse().ok()).collect();
        let v: [u32; 4] = v.try_into().ok()?;
        Some((v, con_cola(v.iter().fold(0, |s, x| hash_nuevo(s, *x)), c.next()?), c.next()?))
    }).collect())
}

fn busca_versiones(hash: u32) -> Vec<[u32; 4]> {
    if let Some(h) = huellas().iter().find(|h| h.1 == hash) { return vec![h.0] }
    let mut r = vec![];
    let finales: Vec<u64> = (0..150).map(mezcla).collect();
    for a in 5..20 { for b in 0..10 {
        let s = combina(combina(0, mezcla(a)), mezcla(b));
        for c in 0..700 {
            let s = combina(s, mezcla(c));
            for (d, h) in finales.iter().enumerate() { if combina(s, *h) as u32 == hash { r.push([a, b, c, d as u32]) } }
        }
    } }
    for d in 0..150 { for c in 0..700 {
        let s = combina(combina(0, mezcla(d)), mezcla(c));
        for b in 0..10 {
            let s = combina(s, finales[b as usize]);
            for a in 5..13 { if combina(s, finales[a as usize]) as u32 == hash && !r.contains(&[a, b, c, d]) { r.push([a, b, c, d]) } }
        }
    } }
    if !r.is_empty() { return r }
    for a in 14..20 { for b in 0..10 { for c in 0..700 {
        let s = [a, b, c].iter().fold(0, |s, x| hash_nuevo(s, *x));
        for d in 0..150 { let s = hash_nuevo(s, d); if s as u32 == hash || con_cola(s, "-electron.0") == hash { r.push([a, b, c, d]) } }
    } } }
    r
}

/// Versión escrita en una instantánea de arranque: `n` contextos, reproducible o no, dos sumas y la versión en 64 bytes.
fn instantanea(b: &[u8]) -> Option<&str> {
    let v = |b: &[u8]| -> Option<usize> {
        if !(1..=64).contains(&u32e(b, 0)?) || u32e(b, 4)? > 1 { return None }
        let t = b.get(16..80)?;
        let n = t.iter().position(|x| *x == 0)?;
        let s = std::str::from_utf8(&t[..n]).ok()?;
        let num = s.split(['-', ' ']).next()?;
        let p: Vec<&str> = num.split('.').collect();
        (p.len() == 4 && p.iter().all(|x| (1..=5).contains(&x.len()) && x.bytes().all(|c| c.is_ascii_digit())) && t[n..].iter().all(|x| *x == 0) && s.bytes().all(|c| c.is_ascii_graphic())).then_some(n)
    };
    if let Some(n) = v(b) { return std::str::from_utf8(&b[16..16 + n]).ok() }
    // Node la envuelve en la suya: `node --build-snapshot`.
    if u32e(b, 0)? != 0x0143_da19 { return None }
    (4..256).find_map(|i| { let c = b.get(i..)?; v(c).and_then(|n| std::str::from_utf8(&c[16..16 + n]).ok()) })
}

pub fn es(b: &[u8]) -> bool {
    let b = sin_envoltura(b);
    instantanea(b).is_some() || cache(b).is_some_and(|c| c.datos.is_some() || !versiones(c.hash_version).is_empty())
}

/// «V8» y su versión, si se sabe con certeza.
pub fn nombre(b: &[u8]) -> String {
    let b = sin_envoltura(b);
    if let Some(v) = instantanea(b) { return format!("V8 {v}") }
    match cache(b).map(|c| versiones(c.hash_version)).as_deref() { Some([v]) => format!("V8 {}", v.map(|x| x.to_string()).join(".")), _ => "V8".into() }
}

/// Lo que se sabe del archivo, y por qué no se decompila.
pub fn explicar(b: &[u8]) -> String {
    let b = sin_envoltura(b);
    if let Some(v) = instantanea(b) {
        return format!("instantánea de arranque de V8 {v}: contiene el estado de la memoria del motor, no un programa; no se decompila");
    }
    let Some(c) = cache(b) else { return "no es bytecode de V8".into() };
    let vs: Vec<String> = versiones(c.hash_version).iter().map(|v| v.map(|x| x.to_string()).join(".")).collect();
    let v = match &vs[..] {
        [] if c.fuente.is_none() => "de una versión que no se ha podido deducir (desde la 15, Electron mezcla en ella una huella de sus parches, distinta en cada publicación: solo se reconocen las de la lista incluida)".into(),
        [] => "de una versión que no se ha podido deducir".into(),
        [v] => format!("de la versión {v}, deducida de su hash"),
        l => format!("de una de estas versiones, deducidas de su hash: {}", l.join(", ")),
    };
    let de = c.fuente.map_or(String::new(), |f| format!("; {} original de {} caracteres", if f >> 31 == 1 { "módulo" } else { "guion" }, f & 0x7fff_ffff));
    let no = match admitida(b, &c) {
        Admitida::Otra(n, m) => return format!("caché de código de V8 {v} (hash de versión {:08x}, de opciones {:08x}). Su primer objeto ocupa {n} palabras y no {m}: la escribió una compilación con otra disposición de la memoria (cambia, por ejemplo, con punteros comprimidos), que no se ha contrastado: no se decompila, para no inventar código", c.hash_version, c.hash_opciones),
        Admitida::Si(..) => "La versión se admite, pero sin los datos completos no se decompila",
        Admitida::No => "El formato cambia con cada versión de V8 y esta no se ha contrastado: no se decompila, para no inventar código",
    };
    let mal = if c.datos.is_none() { ". Además, el archivo está cortado o dañado: su tamaño no es el que declara" } else { "" };
    format!("caché de código de V8 {v} (hash de versión {:08x}, de opciones {:08x}, número mágico {:08x}{de}){mal}. {no}", c.hash_version, c.hash_opciones, c.magia)
}

/// Palabras que ocupa el primer objeto, que es siempre la función principal.
fn primer_objeto(b: &[u8], c: &Cache) -> Option<usize> {
    let mut p = c.datos?;
    if *b.get(p)? > 3 { return None }
    p += 1;
    Some(memoria::uint30(b, &mut p)? as usize)
}

/// Versión de la caché y su tabla, si está entre las admitidas. Una misma versión coloca la memoria de una forma u otra
/// según se compile (punteros comprimidos o no): la distingue lo que mide el primer objeto. Si no es ninguna, (palabras que
/// ocupa, palabras esperadas).
#[derive(Clone, Copy)]
enum Admitida { Si([u32; 4], &'static tabla::Tabla), Otra(usize, usize), No }
fn admitida(b: &[u8], c: &Cache) -> Admitida {
    let n = primer_objeto(b, c);
    let mut r = Admitida::No;
    for v in versiones(c.hash_version) { for t in tabla::Tabla::de(v) {
        let m = t.palabras("SharedFunctionInfo");
        match n { Some(n) if n != m => r = if matches!(r, Admitida::No) { Admitida::Otra(n, m) } else { r }, _ => return Admitida::Si(v, t) }
    } }
    r
}

/// ¿Se puede intentar decompilar?
pub fn legible(b: &[u8]) -> bool { let b = sin_envoltura(b); instantanea(b).is_none() && cache(b).is_some_and(|c| c.datos.is_some() && matches!(admitida(b, &c), Admitida::Si(..))) }

/// Los objetos de una caché, si su versión tiene tabla.
fn objetos(b: &[u8]) -> Result<memoria::Memoria, String> {
    let c = cache(b).ok_or("no es una caché")?;
    let Admitida::Si(v, t) = admitida(b, &c) else { return Err("versión sin tabla".into()) };
    memoria::Memoria::leer(t, b.get(c.datos.unwrap_or(b.len())..).unwrap_or(&[]), v, c.suma)
}

pub fn decompilar(b: &[u8]) -> Result<(String, Vec<String>), String> {
    let b = sin_envoltura(b);
    if !legible(b) { return Err(explicar(b)) }
    let ar = funciones::leer(objetos(b).map_err(|e| format!("{}: {e}", nombre(b)))?)?;
    let total = ar.funciones.len();
    let de = huellas().iter().find(|h| Some(h.1) == u32e(b, 4)).map_or(String::new(), |h| format!(" (Electron {})", h.2.replace(' ', ", ")));
    let mut notas = vec![format!("{}{de}, caché de código: {total} funciones", nombre(b))];
    let nombre_de = |f: &funciones::Funcion| { let n = String::from_utf16_lossy(&f.nombre); if n.is_empty() { "(sin nombre)".to_string() } else { n } };
    let faltan: Vec<String> = ar.funciones.iter().filter(|f| matches!(f.codigo, Ok(None)) && !f.clase.starts_with("kDefault")).map(|f| format!("{} [{}, {})", nombre_de(f), f.ini, f.fin)).collect();
    if !faltan.is_empty() {
        let mas = if faltan.len() > 40 { format!(" y {} más", faltan.len() - 40) } else { String::new() };
        notas.push(format!("{} funciones no están en el archivo: V8 las compila la primera vez que se llaman y al guardar la caché aún no lo había hecho. Con sus posiciones en el fuente original: {}{mas}", faltan.len(), faltan.iter().take(40).cloned().collect::<Vec<_>>().join(", ")));
    }
    let funs: Vec<Fun> = (0..total).into_par_iter().map(|i| funcion(&ar, i)).collect();
    let mut funs = funs;
    // Lo que Node envuelve alrededor de un módulo (y bytenode con él) entrega una función con estos cinco parámetros.
    let modulo = funs.first().and_then(|f| f.cuerpo.as_ref().ok()).and_then(|c| if let Some(St::Ex(Ex::Ayuda(Ay::Valor, v))) = envuelto(c) && let [Ex::Func(g, _)] = v[..] { Some(g) } else { None });
    if let Some(f) = modulo.and_then(|g| funs.get_mut(g as usize)) && f.nparam >= 5 && let Some(n) = &mut f.nat { n.params = &["exports", "require", "module", "__filename", "__dirname"] }
    let mut m = Modulo::nuevo(funs);
    m.enlazar();
    let (texto, mas) = Escritor::nuevo(&m, b.len().saturating_mul(64).clamp(16 << 20, 256 << 20)).programa(0, &[]);
    let n = ar.m.ignotas();
    if n > 0 { notas.push(format!("{n} cadenas corrientes («log», «length»…) no están en el archivo, sino en el motor que lo escribió, y esta compilación de V8 no es de las conocidas: en su lugar se pone su posición, `$lectura_<página>_<desplazamiento>`")) }
    else if !ar.m.t.con_suma() { notas.push("las cadenas corrientes se toman del Node oficial de esa versión: el archivo no permite comprobar que lo escribiera él".into()) }
    let malas = m.funs.iter().filter(|f| f.cuerpo.is_err()).count() - faltan.len();
    if malas > 0 { notas.push(format!("{malas} funciones no recuperadas: se muestran como desensamblado")) }
    let mut vistas = rustc_hash::FxHashSet::default();
    let mas: Vec<String> = mas.into_iter().filter(|n| vistas.insert(n.clone())).collect();
    let n = mas.len();
    notas.extend(mas.into_iter().take(40));
    if n > 40 { notas.push(format!("y {} avisos más", n - 40)) }
    Ok((texto, notas))
}

/// La única instrucción de un guion, esté o no dentro de un bloque.
fn envuelto(l: &[St]) -> Option<&St> { match l { [St::Ambito(_), r @ ..] => envuelto(r), [St::Bloque(_, l)] => envuelto(l), [s] => Some(s), _ => None } }

fn funcion(ar: &funciones::Archivo, i: usize) -> Fun {
    let f = &ar.funciones[i];
    let k = f.clase;
    let flecha = k.contains("Arrow");
    let mut nat = Nat { flecha, asinc: k.contains("Async") || k == "kModuleWithTopLevelAwait", gen_: k.contains("Generator"), defecto: k.starts_with("kDefault"), ..Nat::default() };
    let mut r = Fun {
        nombre: f.nombre.clone(), nparam: f.largo.min(f.formales), estricta: f.estricta,
        tipo: if k.contains("Constructor") { Tipo::Constructor } else if flecha || k.contains("Method") || k.contains("Getter") || k.contains("Setter") || k.contains("Initializer") { Tipo::Metodo } else { Tipo::Normal },
        cuerpo: Ok(vec![]), ambitos: vec![], cede: false, absorbe: false, asinc_gen: false, alias: FxHashMap::default(), defectos: FxHashMap::default(), nat: None,
    };
    let c = match &f.codigo {
        Ok(Some(c)) => c,
        // El constructor que `class` da por hecho no necesita código.
        Ok(None) if nat.defecto => { r.nat = Some(Box::new(nat)); return r }
        Ok(None) => { r.cuerpo = Err((format!("no está en la caché: V8 aún no la había compilado (posiciones {} a {} del fuente)", f.ini, f.fin), String::new())); r.nat = Some(Box::new(nat)); return r }
        Err(e) => { r.cuerpo = Err((e.clone(), String::new())); r.nat = Some(Box::new(nat)); return r }
    };
    match recuperar::recuperar(ar, f, c, i == 0) {
        Ok(x) => {
            for (a, l) in x.nombres.locales.iter().enumerate() {
                let (a, clase) = (a as u32, l.tipo == "CLASS_SCOPE");
                for (s, n) in &l.nombres {
                    let n = String::from_utf16_lossy(n);
                    if n.starts_with('#') || clase && !n.starts_with('.') { nat.fijas.insert((a, *s), n); } else if !n.starts_with('.') { nat.nombres.insert((a, *s), n); }
                }
                if let Some((Some(n), "CONTEXT", s)) = &l.funcion && !n.is_empty() && *s >= 0 { nat.fijas.insert((a, *s as u32), String::from_utf16_lossy(n)); }
            }
            nat.propia = x.propia;
            r.cuerpo = Ok(x.cuerpo);
            r.ambitos = x.ambitos;
            r.alias = x.alias;
        }
        Err(e) => r.cuerpo = Err((e, funciones::desensamblar(ar, c))),
    }
    r.nat = Some(Box::new(nat));
    r
}

/// Volcado de los objetos de una caché, para contrastar.
#[cfg(feature = "traza")]
pub fn volcar(b: &[u8]) { match objetos(b) { Ok(m) => m.vuelca(), Err(e) => eprintln!("{e}") } }

/// Desensamblado de cada función, para contrastar con `node --print-bytecode`.
#[cfg(feature = "traza")]
pub fn instrucciones(b: &[u8]) -> Result<String, String> {
    let ar = funciones::leer(objetos(b)?)?;
    let mut s = String::new();
    for f in &ar.funciones {
        s.push_str(&format!("== {} {} {} {} {:?}\n", String::from_utf16_lossy(&f.nombre), f.largo, f.formales, f.clase, (f.ini, f.fin)));
        match &f.codigo { Ok(Some(c)) => s.push_str(&funciones::desensamblar(&ar, c)), Ok(None) => s.push_str("sin compilar\n"), Err(e) => s.push_str(&format!("mal: {e}\n")) }
    }
    Ok(s)
}

/// Para `examples/lectura_v8.rs`: elementos de la matriz literal más larga que están en el montón de solo lectura (índice, página, desplazamiento).
#[cfg(feature = "traza")]
#[allow(clippy::type_complexity)]
pub fn lecturas(b: &[u8]) -> Result<(Option<u32>, Vec<(usize, u32, u32)>), String> {
    let m = objetos(b)?;
    let suma = cache(b).and_then(|c| c.suma).filter(|_| m.t.version >= [11, 4]);
    Ok((suma, m.mayor_matriz().into_iter().enumerate().filter_map(|(i, v)| if let memoria::Val::Lectura(a, b) = v { Some((i, a, b)) } else { None }).collect()))
}

#[cfg(test)]
mod pruebas {
    #[test]
    fn hash_de_version() {
        // Tomado de una caché escrita por Node 26.14.0 (V8 14.6.202.34).
        assert_eq!(super::hash_version([14, 6, 202, 34], false), 0x97ff_bd52);
        // Y por Node 18.20.8 (V8 10.2.154.26).
        assert_eq!(super::hash_version([10, 2, 154, 26], true), 0x3569_a082);
        assert!(super::versiones(0x3569_a082).contains(&[10, 2, 154, 26]));
        // Electron 45.8.2, y 45.6.1 leída de una caché ajena.
        assert_eq!(super::versiones(0x1af0_d2ff), [[15, 6, 75, 113]]);
        assert_eq!(super::versiones(0xa8f9_71f4), [[15, 6, 75, 95]]);
        assert!(super::versiones(0x97ff_bd52).contains(&[14, 6, 202, 34]));
    }
}
