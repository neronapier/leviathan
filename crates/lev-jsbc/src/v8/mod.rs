//! Bytecode de V8 guardado en disco: caché de código (`cachedData`, `.jsc` de bytenode) e instantáneas de Node y Electron.
//!
//! La caché no dice su versión: solo lleva un hash de ella, que se compara con el de las versiones posibles.

mod funciones;
mod memoria;
mod tabla;

/// Cabecera de una caché de código.
pub struct Cache {
    pub magia: u32,
    pub hash_version: u32,
    /// Longitud del fuente en unidades UTF-16; el bit alto indica un módulo.
    pub fuente: u32,
    pub hash_opciones: u32,
    /// Dónde empiezan los datos, si la longitud que declara la cabecera encaja con el archivo.
    pub datos: Option<usize>,
}

fn u32e(b: &[u8], p: usize) -> Option<u32> { Some(u32::from_le_bytes(b.get(p..p + 4)?.try_into().ok()?)) }

/// La parte alta del número mágico es fija; la baja depende del tamaño de una tabla interna de cada versión.
fn magia(b: &[u8]) -> bool { b.len() >= 24 && b[2..4] == [0xde, 0xc0] && b[1] < 0x20 }

fn cache(b: &[u8]) -> Option<Cache> {
    if !magia(b) { return None }
    // Desde V8 11 aproximadamente hay un campo más (suma de comprobación del montón de solo lectura).
    let datos = [(20, 32), (16, 24), (16, 32)].into_iter().find(|&(p, ini)| u32e(b, p).is_some_and(|n| n > 0 && (ini as u64 + n as u64..ini as u64 + n as u64 + 8).contains(&(b.len() as u64)))).map(|x| x.1);
    Some(Cache { magia: u32e(b, 0)?, hash_version: u32e(b, 4)?, fuente: u32e(b, 8)?, hash_opciones: u32e(b, 12)?, datos })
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
    instantanea(b).is_some() || cache(b).is_some_and(|c| c.datos.is_some() || !versiones(c.hash_version).is_empty())
}

/// «V8» y su versión, si se sabe con certeza.
pub fn nombre(b: &[u8]) -> String {
    if let Some(v) = instantanea(b) { return format!("V8 {v}") }
    match cache(b).map(|c| versiones(c.hash_version)).as_deref() { Some([v]) => format!("V8 {}", v.map(|x| x.to_string()).join(".")), _ => "V8".into() }
}

/// Lo que se sabe del archivo, y por qué no se decompila.
pub fn explicar(b: &[u8]) -> String {
    if let Some(v) = instantanea(b) {
        return format!("instantánea de arranque de V8 {v}: contiene el estado de la memoria del motor, no un programa; no se decompila");
    }
    let Some(c) = cache(b) else { return "no es bytecode de V8".into() };
    let vs: Vec<String> = versiones(c.hash_version).iter().map(|v| v.map(|x| x.to_string()).join(".")).collect();
    let v = match &vs[..] {
        [] => "de una versión que no se ha podido deducir".into(),
        [v] => format!("de la versión {v}, deducida de su hash"),
        l => format!("de una de estas versiones, deducidas de su hash: {}", l.join(", ")),
    };
    let largo = c.fuente & 0x7fff_ffff;
    let clase = if c.fuente >> 31 == 1 { "módulo" } else { "guion" };
    let mal = if c.datos.is_none() { ". Además, el archivo está cortado o dañado: su tamaño no es el que declara" } else { "" };
    format!("caché de código de V8 {v} (hash de versión {:08x}, de opciones {:08x}, número mágico {:08x}; {clase} original de {largo} caracteres){mal}. El formato cambia con cada versión de V8 y esta no se ha contrastado: no se decompila, para no inventar código", c.hash_version, c.hash_opciones, c.magia)
}

/// Los objetos de una caché, si su versión tiene tabla.
#[cfg(feature = "traza")]
fn objetos(b: &[u8]) -> Result<memoria::Memoria, String> {
    let c = cache(b).ok_or("no es una caché")?;
    let t = versiones(c.hash_version).into_iter().find_map(tabla::Tabla::de).ok_or("versión sin tabla")?;
    let v = versiones(c.hash_version).into_iter().find(|v| tabla::Tabla::de(*v).is_some()).unwrap_or_default();
    memoria::Memoria::leer(t, &b[c.datos.unwrap_or(b.len())..], v, u32e(b, 16))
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
pub fn lecturas(b: &[u8]) -> Result<Vec<(usize, u32, u32)>, String> {
    let m = objetos(b)?;
    let v = m.mayor_matriz();
    Ok(v.into_iter().enumerate().filter_map(|(i, v)| if let memoria::Val::Lectura(a, b) = v { Some((i, a, b)) } else { None }).collect())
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
        assert!(super::versiones(0x97ff_bd52).contains(&[14, 6, 202, 34]));
    }
}
