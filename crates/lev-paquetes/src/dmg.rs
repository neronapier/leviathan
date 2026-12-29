//! Imagen de disco de macOS (UDIF): bloques comprimidos que forman particiones HFS+ o APFS.
use crate::{apfs, hfs, util::*};
use rayon::prelude::*;

const CIFRADA: &[u8] = b"encrcdsa";

pub fn es(b: &[u8]) -> bool {
    b.starts_with(CIFRADA) || cola(b).is_some()
}
fn cola(b: &[u8]) -> Option<&[u8]> {
    b.get(b.len().checked_sub(512)?..).filter(|k| k.starts_with(b"koly"))
}

fn base64(t: &str) -> Res<Vec<u8>> {
    let (mut v, mut acu, mut bits) = (vec![], 0u32, 0);
    for c in t.bytes().filter(|c| !c.is_ascii_whitespace() && *c != b'=') {
        let x = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return Err("base64 dañado".into()),
        };
        acu = (acu << 6 | x as u32) & 0xff_ffff;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            v.push((acu >> bits) as u8);
        }
    }
    Ok(v)
}
fn entre<'a>(t: &'a str, a: &str, b: &str) -> Option<(&'a str, &'a str)> {
    let r = &t[t.find(a)? + a.len()..];
    let f = r.find(b)?;
    Some((&r[..f], &r[f + b.len()..]))
}

/// Compresión ADC, la de los DMG antiguos.
fn adc(d: &[u8], largo: usize) -> Res<Vec<u8>> {
    let (mut v, mut i) = (Vec::new(), 0);
    while v.len() < largo && i < d.len() {
        let c = d[i] as usize;
        if c & 0x80 != 0 {
            let n = (c & 0x7f) + 1;
            v.extend(tramo(d, i + 1, n)?);
            i += 1 + n;
            continue;
        }
        let (n, atras) = if c & 0x40 != 0 {
            i += 3;
            ((c & 0x3f) + 4, be16(d, i - 2)? as usize)
        } else {
            i += 2;
            ((c >> 2) + 3, (c & 3) << 8 | tramo(d, i - 1, 1)?[0] as usize)
        };
        let ini = v.len().checked_sub(atras + 1).ok_or("ADC dañado")?;
        for k in 0..n {
            v.push(v[ini + k]);
        }
    }
    Ok(v)
}

fn trozo(b: &[u8], tipo: u32, base: usize, pos: u64, comp: u64, largo: usize) -> Res<Vec<u8>> {
    let d = tramo(b, suma(base, us(pos)?)?, us(comp)?)?;
    let v = match tipo {
        1 => d.to_vec(),
        0x8000_0004 => adc(d, largo)?,
        0x8000_0005 => zlib(d, largo)?,
        0x8000_0006 => bzip2(d, largo)?,
        0x8000_0007 => hfs::lzfse(d, largo)?,
        0x8000_0008 => xz(d, largo)?,
        t => return Err(format!("compresión 0x{t:x} no admitida")),
    };
    // Un bloque sin comprimir puede acabar antes que su último sector.
    if v.len() > largo || v.is_empty() && largo > 0 { Err("bloque de tamaño incorrecto".into()) } else { Ok(v) }
}

/// Reconstruye una partición a partir de su tabla «mish».
fn particion(b: &[u8], base: usize, m: &[u8], queda: usize) -> Res<Vec<u8>> {
    if !m.starts_with(b"mish") {
        return Err("tabla de bloques dañada".into());
    }
    let largo = us(be64(m, 16)?.checked_mul(512).ok_or("tamaño imposible")?)?;
    if largo > queda {
        return Err(TOPE.into());
    }
    let base = suma(base, us(be64(m, 24)?)?)?;
    let (mut tareas, mut fin) = (vec![], 0usize);
    for k in 0..bu(m, 200)? {
        let i = 204 + k * 40;
        let tipo = be32(m, i)?;
        if tipo == 0xffff_ffff {
            break;
        }
        let ini = us(be64(m, i + 8)?.checked_mul(512).ok_or("tamaño imposible")?)?;
        let n = us(be64(m, i + 16)?.checked_mul(512).ok_or("tamaño imposible")?)?;
        // 0 y 2 son ceros, y 0x7ffffffe, un comentario.
        if matches!(tipo, 0 | 2 | 0x7fff_fffe) || n == 0 {
            continue;
        }
        // En orden y sin solaparse: así cada byte se escribe una vez.
        if ini < fin || suma(ini, n)? > largo {
            return Err("tabla de bloques dañada".into());
        }
        fin = ini + n;
        tareas.push((tipo, ini, n, be64(m, i + 24)?, be64(m, i + 32)?));
    }
    let mut v = vec![0; largo];
    let mut destinos = vec![];
    let (mut resto, mut pos) = (&mut v[..], 0);
    for t in tareas {
        let (_, r) = resto.split_at_mut(t.1 - pos);
        let (d, r) = r.split_at_mut(t.2);
        (resto, pos) = (r, t.1 + t.2);
        destinos.push((t, d));
    }
    destinos.into_par_iter().try_for_each(|((tipo, _, n, p, c), d)| -> Res<()> {
        let x = protegido(|| trozo(b, tipo, base, p, c, n))?;
        d[..x.len()].copy_from_slice(&x);
        Ok(())
    })?;
    Ok(v)
}

/// Extrae un volumen si su sistema de archivos se conoce.
fn volumen(v: &[u8], s: &mut Salida) -> Res<bool> {
    if hfs::es(v) {
        hfs::abrir(v, s)?;
    } else if apfs::es(v) {
        apfs::abrir(v, s)?;
    } else if crate::iso::es(v) {
        crate::iso::abrir(v, s)?;
    } else if v.get(512..520) == Some(b"EFI PART") {
        let (ini, n, t) = (us(le64(v, 512 + 72)?)?, lu(v, 512 + 80)?.min(256), lu(v, 512 + 84)?);
        let mut algo = false;
        for k in 0..n {
            let e = suma(ini.saturating_mul(512), k.saturating_mul(t))?;
            let (a, z) = (us(le64(v, suma(e, 32)?)?)?, us(le64(v, suma(e, 40)?)?)?);
            if a > 0 && z >= a && let Ok(p) = tramo(v, a.saturating_mul(512), (z - a + 1).saturating_mul(512)) && p.get(512..520) != Some(b"EFI PART") {
                algo |= volumen(p, s)?;
            }
        }
        return Ok(algo);
    } else {
        return Ok(false);
    }
    Ok(true)
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    if b.starts_with(CIFRADA) {
        return Err("está cifrada con contraseña".into());
    }
    let k = cola(b).ok_or("falta el final de la imagen")?;
    let base = us(be64(k, 24)?)?;
    let xml = tramo(b, us(be64(k, 216)?)?, us(be64(k, 224)?)?)?;
    if xml.is_empty() {
        return Err("imagen antigua sin índice XML, no admitida".into());
    }
    let xml = String::from_utf8_lossy(xml);
    let (_, mut t) = entre(&xml, "<key>blkx</key>", "<array>").ok_or("falta la tabla de particiones")?;
    t = &t[..t.find("</array>").unwrap_or(t.len())];
    let (mut hecho, mut otras) = (false, vec![]);
    while let Some((d, r)) = entre(t, "<dict>", "</dict>") {
        t = r;
        let nombre = entre(d, "<key>Name</key>", "</string>").map_or("", |x| x.0.trim().trim_start_matches("<string>"));
        let tabla = base64(entre(d, "<data>", "</data>").ok_or("tabla de particiones dañada")?.0)?;
        // Tablas de particiones y huecos: no tienen archivos.
        if ["Apple_Free", "Partition Map", "Partition Table", "Master Boot Record", "GPT Header", "GPT Partition Data", "Driver Descriptor", "Apple_partition_map"].iter().any(|x| nombre.contains(x)) {
            continue;
        }
        match particion(b, base, &tabla, s.queda()) {
            Ok(v) => {
                s.gastar(v.len())?;
                if volumen(&v, s)? { hecho = true } else { otras.push(nombre.to_string()) }
            }
            Err(e) if e == TOPE => return Err(e),
            Err(e) => s.aviso(format!("partición {nombre:?}: {e}")),
        }
    }
    if !hecho && s.vacia() {
        s.aviso("ninguna partición HFS+, APFS o ISO legible");
    }
    for o in otras {
        s.aviso(format!("partición {o:?}: sistema de archivos no admitido"));
    }
    Ok(())
}
