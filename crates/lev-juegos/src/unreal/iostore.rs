//! Contenedores IoStore (.utoc con el índice y .ucas con los datos), usados desde Unreal 4.25.
use super::pak::{descifrada, llave, montado};
use crate::util::*;
use crate::Arbol;
use lev_paquetes::clave::{Aes, NO_ES, NO_SE_SABE, aes_ecb};
use std::collections::HashMap;

pub const MARCA: &[u8; 16] = b"-==--==--==--==-";

/// Qué guarda un trozo, con el mismo sentido en todas las versiones.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Clase {
    Paquete,
    Masivo,
    Guiones,
    Cabecera,
    Otro,
}
pub struct Trozo {
    pub id: u64,
    pub clase: Clase,
    /// Vacía si el índice no la guarda.
    pub ruta: String,
    pos: u64,
    pub largo: u64,
}
pub struct Almacen {
    ruta: String,
    pub version: u8,
    pub cifrado: bool,
    /// Por qué no se puede leer: falta la clave o no es esa.
    pub cerrado: Option<String>,
    /// La clave se ha comprobado.
    pub segura: bool,
    clave: Option<Aes>,
    bloque: usize,
    parte: u64,
    bloques: Vec<[u8; 12]>,
    metodos: Vec<String>,
    pub trozos: Vec<Trozo>,
}
/// Texto con su largo delante; negativo si es UTF-16.
pub fn texto(l: &mut Lector) -> Res<String> {
    let n = l.i32()?;
    let t = if n >= 0 {
        String::from_utf8_lossy(l.bytes(n as usize)?).into_owned()
    } else {
        let b = l.bytes((n.unsigned_abs() as usize).checked_mul(2).ok_or("texto imposible")?)?;
        String::from_utf16_lossy(&b.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>())
    };
    Ok(t.trim_end_matches('\0').to_string())
}
pub fn es(c: &[u8]) -> bool {
    c.starts_with(MARCA)
}
/// Bytes del índice que bastan para saber si está cifrado.
pub fn cifrado(c: &[u8]) -> bool {
    c.get(80).is_some_and(|x| x & 2 != 0)
}
impl Almacen {
    pub fn abrir(a: &dyn Arbol, r: &str) -> Res<Self> {
        let b = a.leer(r).ok_or("no se pudo leer")?;
        let mut l = Lector::nuevo(&b, false);
        if l.bytes(16)? != MARCA {
            return Err("no es un índice de IoStore".into());
        }
        let version = l.u8()?;
        l.bytes(3)?;
        let cab = l.u32()? as usize;
        let mut n = [0usize; 8];
        for x in &mut n {
            *x = l.u32()? as usize;
        }
        let [entradas, nbloques, tam, nmetodos, lmetodo, bloque, indice, _partes] = n;
        l.bytes(24)?;
        let marcas = l.u8()?;
        l.bytes(3)?;
        let semillas = l.u32()? as usize;
        let parte = l.u64()?;
        let sin_semilla = l.u32()? as usize;
        if tam != 12 || bloque == 0 || bloque > 1 << 24 || cab < 80 {
            return Err(format!("índice de IoStore de versión {version} no reconocido"));
        }
        l.i = cab;
        let ids = l.bytes(entradas.checked_mul(12).ok_or("cuenta imposible")?)?.as_chunks::<12>().0;
        let donde = l.bytes(entradas * 10)?.as_chunks::<10>().0;
        if version >= 4 {
            l.bytes(semillas.checked_mul(4).ok_or("cuenta imposible")?)?;
        }
        if version >= 5 {
            l.bytes(sin_semilla.checked_mul(4).ok_or("cuenta imposible")?)?;
        }
        let bloques = l.bytes(nbloques.checked_mul(12).ok_or("cuenta imposible")?)?.as_chunks::<12>().0.to_vec();
        let metodos = l.bytes(nmetodos.checked_mul(lmetodo).ok_or("cuenta imposible")?)?;
        let metodos = metodos.chunks(lmetodo.max(1)).map(|m| String::from_utf8_lossy(m).trim_end_matches('\0').to_string()).collect();
        if marcas & 4 != 0 {
            // Firmas: dos de tamaño variable y una suma por bloque.
            let k = l.u32()? as usize;
            l.bytes(k.checked_mul(2).and_then(|k| k.checked_add(nbloques * 20)).ok_or("cuenta imposible")?)?;
        }
        let be = |b: &[u8]| b.iter().fold(0u64, |n, x| n << 8 | *x as u64);
        let mut trozos: Vec<Trozo> = ids.iter().zip(donde).map(|(i, d)| {
            let clase = match (i[11], version) {
                (2, ..=3) | (1, 4..) => Clase::Paquete,
                (3..=5, ..=3) | (2..=4, 4..) => Clase::Masivo,
                (5, 4..) => Clase::Guiones,
                (10, ..=3) | (6, 4..) => Clase::Cabecera,
                _ => Clase::Otro,
            };
            let mut id = [0; 8];
            id.copy_from_slice(&i[..8]);
            Trozo { id: u64::from_le_bytes(id), clase, ruta: String::new(), pos: be(&d[..5]), largo: be(&d[5..]) }
        }).collect();
        // Los trozos no comparten bloques: si suman más, el índice está dañado.
        if trozos.iter().fold(0u64, |n, t| n.saturating_add(t.largo)) > (nbloques as u64).saturating_mul(bloque as u64) {
            return Err("los trozos ocupan más que sus bloques".into());
        }
        let cifrado = marcas & 2 != 0;
        let (clave, mut cerrado) = if !cifrado { (None, None) } else { match llave(a) { Ok(k) => (Some(k), None), Err(e) => (None, Some(e)) } };
        let mut segura = false;
        if marcas & 8 != 0 && indice > 0 && cerrado.is_none() {
            let mut d = l.bytes(indice)?.to_vec();
            if let Some(k) = &clave {
                aes_ecb(k, &mut d);
                segura = montado(&d);
                if !segura { cerrado = Some(NO_ES.into()) }
            }
            for (i, r) in if cerrado.is_none() { rutas(&d)? } else { vec![] } {
                if let Some(t) = trozos.get_mut(i as usize) {
                    t.ruta = r;
                }
            }
        }
        let ruta = r.rsplit_once('.').map_or(r, |x| x.0).to_string();
        let mut x = Almacen { ruta, version, cifrado, cerrado, segura, clave, bloque, parte: if parte == 0 { u64::MAX } else { parte }, bloques, metodos, trozos };
        // Sin lista de nombres, la clave se comprueba con algo que vaya comprimido.
        if x.clave.is_some() && x.cerrado.is_none() && !x.segura {
            let v: Vec<bool> = x.trozos.iter().filter(|t| t.largo > 0 && x.comprimido(t)).take(3).map(|t| protegido(|| x.leer(a, t)).map_or_else(|e| e == SIN_OODLE, |_| true)).collect();
            x.segura = !cfg!(feature = "libre") && v.contains(&true);
            if !v.is_empty() && !v.contains(&true) { x.cerrado = Some(NO_SE_SABE.into()) }
        }
        Ok(x)
    }
    fn comprimido(&self, t: &Trozo) -> bool {
        self.bloques.get((t.pos / self.bloque as u64) as usize).is_some_and(|b| b[11] != 0)
    }
    /// Bytes que ocupan los bloques en una de las partes de los datos.
    pub fn ocupa(&self, parte: u64) -> u64 {
        let n = |b: &[u8]| b.iter().rev().fold(0u64, |n, x| n << 8 | *x as u64);
        self.bloques.iter().map(|b| (n(&b[..5]), n(&b[5..8]))).filter(|x| x.0 / self.parte == parte).map(|x| x.0 % self.parte + x.1).max().unwrap_or(0)
    }
    pub fn leer(&self, a: &dyn Arbol, t: &Trozo) -> Res<Vec<u8>> {
        if t.largo > TOPE as u64 {
            return Err("archivo demasiado grande".into());
        }
        let (largo, tam) = (t.largo as usize, self.bloque as u64);
        let mut o = vec![];
        let (mut i, mut salta) = (us(t.pos / tam)?, (t.pos % tam) as usize);
        while o.len() < largo {
            let b = self.bloques.get(i).ok_or("bloque inexistente")?;
            let n = |r: std::ops::Range<usize>| b[r].iter().rev().fold(0u64, |n, x| n << 8 | *x as u64);
            let (pos, comp, libre) = (n(0..5), n(5..8), n(8..11) as usize);
            if libre > self.bloque || libre <= salta {
                return Err("bloque imposible".into());
            }
            let (p, k) = (pos / self.parte, pos % self.parte);
            let ruta = if p == 0 { format!("{}.ucas", self.ruta) } else { format!("{}_s{p}.ucas", self.ruta) };
            let d = descifrada(a, &ruta, k, if b[11] == 0 { libre as u64 } else { comp }, self.clave.as_ref())?;
            let d = if b[11] == 0 { d } else { expande(self.metodos.get(b[11] as usize - 1).map_or("?", |m| m), &d, libre)? };
            let f = libre.min(salta + largo - o.len());
            o.extend(tramo(&d, salta, f - salta)?);
            salta = 0;
            i += 1;
        }
        Ok(o)
    }
}
pub const SIN_OODLE: &str = "comprimido con Oodle, que la edición libre de Leviathan no abre (la normal sí)";
/// Los métodos de compresión, por el nombre que les da el motor.
pub fn expande(m: &str, d: &[u8], n: usize) -> Res<Vec<u8>> {
    match m {
        "Zlib" => zlib(d, n),
        "Gzip" => leer_max(flate2::read::GzDecoder::new(d), n),
        "Zstd" => zstd(d, n),
        "LZ4" => lz4(d, n),
        #[cfg(not(feature = "libre"))]
        "Oodle" => crate::kraken::abre(d, n),
        #[cfg(feature = "libre")]
        "Oodle" => Err(SIN_OODLE.into()),
        _ => Err(format!("compresión {m} sin soporte")),
    }
}
/// Árbol de carpetas: la entrada de cada archivo y su ruta.
fn rutas(b: &[u8]) -> Res<Vec<(u32, String)>> {
    let mut l = Lector::nuevo(b, false);
    let monte = texto(&mut l)?;
    let monte = monte.trim_start_matches("../").trim_start_matches('/').to_string();
    let mut tabla = |k: usize| -> Res<Vec<Vec<u32>>> { (0..l.cuenta(4 * k)?).map(|_| (0..k).map(|_| l.u32()).collect()).collect() };
    let (dirs, archivos) = (tabla(4)?, tabla(3)?);
    let nombres = (0..l.cuenta(4)?).map(|_| texto(&mut l)).collect::<Res<Vec<_>>>()?;
    let nombre = |i: u32| nombres.get(i as usize).map_or("", |s| s);
    let mut v = vec![];
    let mut pila = vec![(0u32, monte)];
    let (mut vistos, mut letras) = (vec![false; dirs.len()], 0);
    while let Some((i, base)) = pila.pop() {
        let Some(d) = dirs.get(i as usize) else { continue };
        if std::mem::replace(&mut vistos[i as usize], true) {
            return Err("carpetas en círculo".into());
        }
        let base = if d[0] == u32::MAX { base } else { format!("{base}{}/", nombre(d[0])) };
        // La siguiente hermana parte de la misma base.
        if d[2] != u32::MAX {
            let madre = if d[0] == u32::MAX { base.clone() } else { base[..base.len() - nombre(d[0]).len() - 1].to_string() };
            pila.push((d[2], madre));
        }
        letras += base.len();
        if d[1] != u32::MAX {
            pila.push((d[1], base.clone()));
        }
        let mut f = d[3];
        while let Some(x) = archivos.get(f as usize) {
            letras += base.len() + nombre(x[0]).len();
            if v.len() >= archivos.len() || letras > 512 << 20 {
                return Err("archivos en círculo".into());
            }
            v.push((x[2], format!("{base}{}", nombre(x[0]))));
            f = x[1];
        }
    }
    Ok(v)
}
/// Lista de nombres con su suma y sus largos delante, como la guardan los paquetes de IoStore.
pub fn nombres(l: &mut Lector) -> Res<Vec<String>> {
    let n = l.cuenta(10)?;
    if n == 0 {
        return Ok(vec![]);
    }
    l.bytes(4 + 8)?;
    l.bytes(n * 8)?;
    let cab = l.bytes(n * 2)?;
    cab.as_chunks::<2>().0.iter().map(|c| {
        let n = (c[0] as usize & 0x7f) << 8 | c[1] as usize;
        Ok(if c[0] & 0x80 != 0 {
            // Los textos de 16 bits van alineados.
            l.alinea(2);
            String::from_utf16_lossy(&l.bytes(n * 2)?.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes(*c)).collect::<Vec<_>>())
        } else {
            String::from_utf8_lossy(l.bytes(n)?).into_owned()
        })
    }).collect()
}
/// Nombre con el número que lleva detrás.
pub fn numerado(n: &str, k: u32) -> String {
    if k == 0 { n.into() } else { format!("{n}_{}", k - 1) }
}
/// Clases y funciones propias del motor o del juego en C++, por su número.
pub type Guiones = HashMap<u64, (String, u64)>;
pub fn guiones(b: &[u8]) -> Res<Guiones> {
    let mut l = Lector::nuevo(b, false);
    let n = nombres(&mut l)?;
    (0..l.cuenta(32)?).map(|_| {
        let (i, k, id, fuera) = (l.u32()?, l.u32()?, l.u64()?, l.u64()?);
        l.u64()?;
        // Los dos bits altos del nombre dicen en qué tabla está.
        let nombre = numerado(n.get(i as usize & 0x3fff_ffff).ok_or("nombre inexistente")?, k);
        Ok((id, (nombre, fuera)))
    }).collect()
}
