//! AssetBundle (UnityFS, UnityRaw, UnityWeb) y UnityWebData.
use crate::util::*;
use rayon::prelude::*;
use std::ops::Range;

pub struct Paquete {
    pub version: String,
    pub datos: Vec<u8>,
    pub nodos: Vec<(String, Range<usize>)>,
}

pub fn es(b: &[u8]) -> bool {
    [&b"UnityFS\0"[..], b"UnityRaw\0", b"UnityWeb\0", b"UnityWebData1.0\0", b"UnityArchive\0"].iter().any(|m| b.starts_with(m))
}
fn abrir_bloque(d: &[u8], largo: usize, modo: u32) -> Res<Vec<u8>> {
    match modo & 63 {
        0 if d.len() == largo => Ok(d.to_vec()),
        0 => Err("bloque sin comprimir de tamaño distinto".into()),
        1 => lzma(d, largo).and_then(|v| if v.len() == largo { Ok(v) } else { Err("LZMA: el tamaño no cuadra".into()) }),
        2 | 3 => lz4(d, largo),
        4 => Err("compresión LZHAM sin soporte".into()),
        n => Err(format!("compresión {n} desconocida")),
    }
}
pub fn abrir(b: &[u8]) -> Res<Paquete> {
    let mut l = Lector::nuevo(b, true);
    let firma = l.cadena0()?;
    if firma == "UnityWebData1.0" {
        l.grande = false;
        let fin = l.u32()? as usize;
        let mut nodos = vec![];
        while l.i < fin {
            let (p, n) = (l.u32()? as usize, l.u32()? as usize);
            tramo(b, p, n)?;
            nodos.push((l.texto()?, p..p + n));
        }
        return Ok(Paquete { version: String::new(), datos: b.to_vec(), nodos });
    }
    let formato = l.u32()?;
    let _generador = l.cadena0()?;
    let version = l.cadena0()?;
    if firma != "UnityFS" {
        return antiguo(b, l, formato, version, firma == "UnityWeb");
    }
    let _total = l.u64()?;
    let (cb, ub, marcas) = (l.u32()? as usize, l.u32()? as usize, l.u32()?);
    // 0x400 y 0x1000: paquetes cifrados de la edición china de Unity.
    if marcas & 0x1400 != 0 {
        return Err("el paquete está cifrado (UnityCN): no se abre".into());
    }
    if formato >= 7 {
        l.alinea(16);
    }
    let indice = if marcas & 0x80 != 0 { tramo(b, b.len().saturating_sub(cb), cb)? } else { l.bytes(cb)? };
    let indice = abrir_bloque(indice, ub, marcas).map_err(|e| format!("índice del paquete: {e}"))?;
    if marcas & 0x200 != 0 {
        l.alinea(16);
    }
    let mut x = Lector::nuevo(&indice, true);
    x.bytes(16)?;
    let mut bloques = vec![];
    let mut total = 0usize;
    for _ in 0..x.cuenta(10)? {
        let (u, c, m) = (x.u32()? as usize, x.u32()? as usize, x.u16()? as u32);
        bloques.push((l.bytes(c)?, u, m));
        total = total.checked_add(u).filter(|n| *n <= TOPE).ok_or("el paquete descomprimido es demasiado grande")?;
    }
    let trozos = bloques.par_iter().enumerate().map(|(k, (d, u, m))| {
        if m & 0x100 != 0 {
            return Err("el paquete está cifrado (UnityCN): no se abre".into());
        }
        abrir_bloque(d, *u, *m).map_err(|e| format!("bloque {k}: {e}"))
    }).collect::<Res<Vec<_>>>()?;
    let datos = trozos.concat();
    let mut nodos = vec![];
    for _ in 0..x.cuenta(21)? {
        let (p, n) = (us(x.i64()?)?, us(x.i64()?)?);
        x.u32()?;
        let ruta = x.cadena0()?;
        tramo(&datos, p, n).map_err(|e| format!("{ruta}: {e}"))?;
        nodos.push((ruta, p..p + n));
    }
    Ok(Paquete { version, datos, nodos })
}
/// Formato anterior a Unity 5.3.
fn antiguo(b: &[u8], mut l: Lector, formato: u32, version: String, comprimido: bool) -> Res<Paquete> {
    if formato >= 4 {
        l.bytes(20)?;
    }
    l.u32()?;
    let cabecera = l.u32()? as usize;
    l.u32()?;
    let n = l.u32()? as usize;
    if n == 0 || n > 1024 {
        return Err("número de niveles imposible".into());
    }
    l.bytes((n - 1) * 8)?;
    let (c, u) = (l.u32()? as usize, l.u32()? as usize);
    let d = tramo(b, cabecera, c)?;
    if u > TOPE {
        return Err("el paquete descomprimido es demasiado grande".into());
    }
    // LZMA con su cabecera completa: propiedades, diccionario y largo de 8 bytes.
    let datos = if comprimido { lzma(&[tramo(d, 0, 5)?, d.get(13..).ok_or("LZMA truncado")?].concat(), u)? } else { d.to_vec() };
    let mut x = Lector::nuevo(&datos, true);
    let mut nodos = vec![];
    for _ in 0..x.cuenta(9)? {
        let ruta = x.cadena0()?;
        let (p, n) = (x.u32()? as usize, x.u32()? as usize);
        tramo(&datos, p, n)?;
        nodos.push((ruta, p..p + n));
    }
    Ok(Paquete { version, nodos, datos })
}
