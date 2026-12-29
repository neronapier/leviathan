//! HFS+ y la compresión transparente de macOS (decmpfs), que también usa APFS.
use crate::util::*;
use std::collections::{HashMap, HashSet};

pub fn es(b: &[u8]) -> bool {
    b.get(1024..1028).is_some_and(|m| m == b"H+\0\x04" || m == b"HX\0\x05")
}

/// Bloques seguidos: (primero, cuántos).
type Extension = (usize, usize);
struct Rama {
    largo: usize,
    ext: Vec<Extension>,
}
fn extensiones(b: &[u8], i: usize) -> Res<Vec<Extension>> {
    let v: Res<Vec<_>> = (0..8).map(|k| Ok((bu(b, i + k * 8)?, bu(b, i + k * 8 + 4)?))).collect();
    Ok(v?.into_iter().filter(|e| e.1 > 0).collect())
}
fn rama(b: &[u8], i: usize) -> Res<Rama> {
    Ok(Rama { largo: us(be64(b, i)?)?, ext: extensiones(b, i + 16)? })
}

struct Volumen<'a> {
    b: &'a [u8],
    bloque: usize,
    /// Extensiones que no caben en el catálogo: (archivo, rama, primer bloque) → lista.
    mas: HashMap<(u32, u8, u32), Vec<Extension>>,
}
impl Volumen<'_> {
    fn leer(&self, r: &Rama, id: u32, tipo: u8, queda: usize) -> Res<Vec<u8>> {
        if r.largo > queda {
            return Err(TOPE.into());
        }
        let (mut v, mut hechos, mut ext) = (vec![], 0usize, &r.ext);
        loop {
            for (p, n) in ext {
                let falta = r.largo - v.len();
                let ini = p.checked_mul(self.bloque).ok_or("extensión dañada")?;
                v.extend(tramo(self.b, ini, n.saturating_mul(self.bloque).min(falta))?);
                hechos += n;
            }
            if v.len() >= r.largo {
                return Ok(v);
            }
            ext = self.mas.get(&(id, tipo, u32::try_from(hechos).unwrap_or(0))).filter(|e| !e.is_empty()).ok_or("faltan bloques del archivo")?;
        }
    }
}

/// Registros de las hojas de un árbol B: (clave, datos).
fn hojas(t: &[u8]) -> Res<Vec<(&[u8], &[u8])>> {
    let (mut n, tam) = (bu(t, 24)?, be16(t, 32)? as usize);
    if !(512..=32768).contains(&tam) {
        return Err("árbol dañado".into());
    }
    let (mut v, mut vistos) = (vec![], HashSet::new());
    while n != 0 {
        if !vistos.insert(n) {
            return Err("árbol con ciclos".into());
        }
        let x = tramo(t, n.saturating_mul(tam), tam)?;
        if x[8] != 0xff {
            return Err("árbol dañado".into());
        }
        for k in 0..be16(x, 10)? as usize {
            let p = tam.checked_sub(2 * (k + 2)).ok_or("árbol dañado")?;
            let (a, z) = (be16(x, p + 2)? as usize, be16(x, p)? as usize);
            let r = x.get(a..z).ok_or("árbol dañado")?;
            let lc = be16(r, 0)? as usize + 2;
            v.push((r.get(..lc).ok_or("árbol dañado")?, r.get(lc.next_multiple_of(2)..).unwrap_or_default()));
        }
        n = bu(x, 0)?;
    }
    Ok(v)
}

struct Archivo {
    padre: u32,
    nombre: String,
    id: u32,
    datos: Rama,
    recursos: Rama,
    comprimido: bool,
    /// Número de inodo si es un enlace duro.
    duro: Option<u32>,
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let c = tramo(b, 1024, 512)?;
    let bloque = bu(c, 40)?;
    if !(512..=1 << 20).contains(&bloque) {
        return Err("volumen HFS+ dañado".into());
    }
    let mut vol = Volumen { b, bloque, mas: HashMap::new() };
    let r = rama(c, 192)?;
    if r.largo > 0 {
        let t = vol.leer(&r, 3, 0, b.len())?;
        for (k, d) in hojas(&t)? {
            vol.mas.insert((be32(k, 4)?, tramo(k, 2, 1)?[0], be32(k, 8)?), extensiones(d, 0)?);
        }
    }
    let t = vol.leer(&rama(c, 272)?, 4, 0, b.len())?;
    let (mut carpetas, mut archivos) = (HashMap::new(), vec![]);
    for (k, d) in hojas(&t)? {
        let padre = be32(k, 2)?;
        let nombre = || Ok::<_, String>(utf16be(tramo(k, 8, be16(k, 6)? as usize * 2)?).replace('/', ":"));
        match be16(d, 0)? {
            1 => {
                carpetas.insert(be32(d, 8)?, (padre, nombre()?));
            }
            2 => {
                let modo = be16(d, 42)?;
                // Enlaces simbólicos.
                if modo & 0xf000 == 0xa000 {
                    s.especiales += 1;
                    continue;
                }
                archivos.push(Archivo {
                    padre,
                    nombre: nombre()?,
                    id: be32(d, 8)?,
                    datos: rama(d, 88)?,
                    recursos: rama(d, 168)?,
                    comprimido: d[41] & 0x20 != 0,
                    duro: (tramo(d, 48, 8)? == b"hlnkhfs+").then(|| be32(d, 44)).transpose()?,
                });
            }
            _ => {}
        }
    }
    // Atributos en línea: aquí van los archivos comprimidos de forma transparente.
    let mut decmpfs: HashMap<u32, Vec<u8>> = HashMap::new();
    let r = rama(c, 352)?;
    if r.largo > 0 {
        let t = vol.leer(&r, 8, 0, b.len())?;
        for (k, d) in hojas(&t)? {
            if utf16be(tramo(k, 14, be16(k, 12)? as usize * 2)?) == "com.apple.decmpfs" && be32(d, 0)? == 0x10 {
                decmpfs.insert(be32(k, 4)?, tramo(d, 16, bu(d, 12)?)?.to_vec());
            }
        }
    }
    let ruta = |padre: u32, nombre: &str| {
        let (mut v, mut p) = (vec![nombre.to_string()], padre);
        // La carpeta 1 es la madre de la raíz: su única hija es el nombre del volumen.
        for _ in 0..100 {
            let Some((q, n)) = carpetas.get(&p) else { break };
            if *q == 1 {
                break;
            }
            v.push(n.clone());
            p = *q;
        }
        v.reverse();
        v.join("/")
    };
    let privada = |a: &Archivo| carpetas.get(&a.padre).is_some_and(|(q, n)| *q == 2 && n.trim_start_matches(['\0', '␀']) == "HFS+ Private Data");
    let inodos: HashMap<u32, usize> =
        archivos.iter().enumerate().filter(|(_, a)| privada(a)).filter_map(|(i, a)| Some((a.nombre.strip_prefix("iNode")?.parse().ok()?, i))).collect();
    for a in &archivos {
        if privada(a) {
            continue;
        }
        let ruta = ruta(a.padre, &a.nombre);
        let real = match a.duro {
            None => a,
            Some(n) => match inodos.get(&n) {
                Some(i) => &archivos[*i],
                None => {
                    s.aviso(format!("{ruta}: enlace a un archivo que no está"));
                    continue;
                }
            },
        };
        let d = match decmpfs.get(&real.id).filter(|_| real.comprimido) {
            Some(x) => descomprimir(x, || vol.leer(&real.recursos, real.id, 0xff, b.len()), s.queda()),
            None if real.comprimido => Err("falta su descripción de compresión".into()),
            None => vol.leer(&real.datos, real.id, 0, s.queda()),
        };
        s.intentar(&ruta, d)?;
    }
    Ok(())
}

pub fn lzfse(d: &[u8], max: usize) -> Res<Vec<u8>> {
    protegido(|| {
        // La salida crece con cada bloque: se comprueba lo declarado antes de descomprimir.
        let (mut i, mut total) = (0usize, 0usize);
        loop {
            let m = tramo(d, i, 4)?;
            if m == b"bvx$" {
                break;
            }
            let n = lu(d, i + 4)?;
            total = suma(total, n)?;
            if total > max {
                return Err("bloque LZFSE de tamaño incorrecto".into());
            }
            i += match m {
                b"bvx-" => suma(8, n)?,
                b"bvxn" => suma(12, lu(d, i + 8)?)?,
                b"bvx1" => suma(772, suma(lu(d, i + 20)?, lu(d, i + 24)?)?)?,
                b"bvx2" => {
                    let (a, c) = (le64(d, i + 8)?, le64(d, i + 16)?);
                    let lit = (a >> 20 & 0xf_ffff) as usize;
                    let lmd = (c >> 40 & 0xf_ffff) as usize;
                    suma((le64(d, i + 24)? & 0xffff_ffff) as usize, lit + lmd)?
                }
                _ => return Err("LZFSE dañado".into()),
            };
        }
        let mut v = vec![];
        lzfse_rust::LzfseRingDecoder::default().decode_bytes(d, &mut v).map_err(|e| format!("LZFSE dañado: {e}"))?;
        Ok(v)
    })
}
/// LZVN sin envoltura: se le añade la de un archivo LZFSE.
fn lzvn(d: &[u8], largo: usize) -> Res<Vec<u8>> {
    let n = |x: usize| u32::try_from(x).map(u32::to_le_bytes).map_err(|e| e.to_string());
    lzfse(&[&b"bvxn"[..], &n(largo)?, &n(d.len())?, d, b"bvx$"].concat(), largo)
}

/// Archivo con compresión transparente. `x` es el atributo com.apple.decmpfs.
pub fn descomprimir(x: &[u8], recursos: impl FnOnce() -> Res<Vec<u8>>, queda: usize) -> Res<Vec<u8>> {
    const TROZO: usize = 65536;
    if !x.starts_with(b"fpmc") {
        return Err("compresión transparente dañada".into());
    }
    let (tipo, largo, dentro) = (le32(x, 4)?, us(le64(x, 8)?)?, &x[16..]);
    if largo > queda {
        return Err(TOPE.into());
    }
    let uno = |d: &[u8], n: usize| -> Res<Vec<u8>> {
        let marca = *d.first().ok_or("bloque vacío")?;
        let v = match tipo {
            1 | 9 | 10 if tipo == 1 => d.to_vec(),
            9 | 10 => d[1..].to_vec(),
            // Un primer byte imposible en cada códec señala datos sin comprimir.
            3 | 4 if marca & 0x0f == 0x0f => d[1..].to_vec(),
            3 | 4 => zlib(d, n)?,
            7 | 8 if marca == 6 => d[1..].to_vec(),
            7 | 8 => lzvn(d, n)?,
            11 | 12 if marca == 0xff => d[1..].to_vec(),
            11 | 12 => lzfse(d, n)?,
            t => return Err(format!("compresión transparente {t} no admitida")),
        };
        exacto(v, n)
    };
    if largo == 0 {
        return Ok(vec![]);
    }
    if tipo % 2 == 1 {
        return uno(dentro, largo);
    }
    let r = recursos()?;
    let n = largo.div_ceil(TROZO);
    // zlib usa una bifurcación de recursos clásica; los demás, una tabla de posiciones.
    let (base, tabla, paso) = if tipo == 4 { (bu(&r, 0)? + 4, bu(&r, 0)? + 8, 8) } else { (0, 0, 4) };
    let mut v = vec![];
    for k in 0..n {
        let a = lu(&r, tabla + k * paso)?;
        let l = if tipo == 4 { lu(&r, tabla + k * 8 + 4)? } else { lu(&r, k * 4 + 4)?.checked_sub(a).ok_or("tabla dañada")? };
        v.extend(uno(tramo(&r, suma(base, a)?, l)?, TROZO.min(largo - v.len()))?);
    }
    exacto(v, largo)
}
