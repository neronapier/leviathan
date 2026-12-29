//! Cabinet de Microsoft: MSZIP, LZX y sin comprimir.
use crate::util::*;

pub fn es(b: &[u8]) -> bool {
    b.starts_with(b"MSCF\0\0\0\0")
}

/// Datos descomprimidos de una carpeta: bloques de hasta 32 KiB que comparten historial.
fn carpeta(b: &[u8], mut i: usize, bloques: usize, metodo: u16, reserva: usize, queda: usize) -> Res<Vec<u8>> {
    use lzxd::{Lzxd, WindowSize};
    let mut v: Vec<u8> = vec![];
    let mut lzx = match (metodo & 15, metodo >> 8) {
        (3, n) => Some(Lzxd::new(match n {
            15 => WindowSize::KB32,
            16 => WindowSize::KB64,
            17 => WindowSize::KB128,
            18 => WindowSize::KB256,
            19 => WindowSize::KB512,
            20 => WindowSize::MB1,
            21 => WindowSize::MB2,
            _ => return Err("ventana LZX inválida".into()),
        })),
        (0 | 1, _) => None,
        (2, _) => return Err("compresión Quantum no admitida".into()),
        _ => return Err("compresión desconocida".into()),
    };
    for _ in 0..bloques {
        let (comp, largo) = (le16(b, i + 4)? as usize, le16(b, i + 6)? as usize);
        let d = tramo(b, i + 8 + reserva, comp)?;
        i += 8 + reserva + comp;
        if v.len() + largo > queda {
            return Err(TOPE.into());
        }
        if largo == 0 {
            return Err("repartido en varios archivos .cab".into());
        }
        let ini = v.len();
        match (&mut lzx, metodo & 15) {
            (Some(l), _) => {
                let d = protegido(|| l.decompress_next(d, largo).map(<[u8]>::to_vec).map_err(|e| format!("LZX dañado: {e}")))?;
                v.extend(d);
            }
            (_, 0) => v.extend(d),
            _ => {
                let d = d.strip_prefix(b"CK").ok_or("bloque MSZIP dañado")?;
                let mut z = flate2::Decompress::new(false);
                // El diccionario inicial es el bloque anterior.
                let previo = &v[ini.saturating_sub(32768)..];
                let mut sal = vec![0; largo];
                inflar_con_historial(&mut z, previo, d, &mut sal)?;
                v.extend(sal);
            }
        }
        if v.len() - ini != largo {
            return Err("bloque de tamaño incorrecto".into());
        }
    }
    Ok(v)
}

/// miniz_oxide no admite un diccionario inicial: se le da antes el historial como bloque sin comprimir.
fn inflar_con_historial(z: &mut flate2::Decompress, previo: &[u8], d: &[u8], sal: &mut [u8]) -> Res<()> {
    use flate2::FlushDecompress::None as Sigue;
    let mal = |e: flate2::DecompressError| format!("MSZIP dañado: {e}");
    if !previo.is_empty() {
        let n = previo.len() as u16;
        let bloque = [&[0u8][..], &n.to_le_bytes(), &(!n).to_le_bytes(), previo].concat();
        let mut nada = vec![0; previo.len()];
        z.decompress(&bloque, &mut nada, Sigue).map_err(mal)?;
        if z.total_out() != previo.len() as u64 || z.total_in() != bloque.len() as u64 {
            return Err("MSZIP: no se pudo cargar el historial".into());
        }
    }
    let (e0, s0) = (z.total_in(), z.total_out());
    loop {
        let (e, s) = ((z.total_in() - e0) as usize, (z.total_out() - s0) as usize);
        let r = z.decompress(&d[e..], &mut sal[s..], Sigue).map_err(mal)?;
        let (e2, s2) = ((z.total_in() - e0) as usize, (z.total_out() - s0) as usize);
        if s2 == sal.len() {
            return Ok(());
        }
        if r == flate2::Status::StreamEnd || (e2, s2) == (e, s) {
            return Err("MSZIP truncado".into());
        }
    }
}

/// Archivos del cabinet: nombre y datos, o el motivo del fallo.
pub fn leer(b: &[u8], queda: usize) -> Res<Vec<(String, Res<Vec<u8>>)>> {
    let (nc, na, op) = (le16(b, 26)? as usize, le16(b, 28)? as usize, le16(b, 30)?);
    let mut i = 36;
    let (mut res_c, mut res_d) = (0, 0);
    if op & 4 != 0 {
        (res_c, res_d) = (tramo(b, 38, 1)?[0] as usize, tramo(b, 39, 1)?[0] as usize);
        i = 40 + le16(b, 36)? as usize;
    }
    // Nombres del cabinet anterior y del siguiente.
    for m in [1, 2] {
        if op & m != 0 {
            for _ in 0..2 {
                i += b.get(i..).unwrap_or_default().iter().position(|c| *c == 0).ok_or("truncado")? + 1;
            }
        }
    }
    let (mut datos, mut gastado) = (vec![], 0);
    for _ in 0..nc {
        let r = carpeta(b, lu(b, i)?, le16(b, i + 4)? as usize, le16(b, i + 6)?, res_d, queda - gastado);
        if r.as_ref().is_err_and(|e| e == TOPE) {
            return Err(TOPE.into());
        }
        gastado += r.as_ref().map_or(0, Vec::len);
        datos.push(r);
        i += 8 + res_c;
    }
    let (mut j, mut v, mut total) = (lu(b, 16)?, vec![], 0usize);
    for _ in 0..na {
        let (tam, pos, c, at) = (lu(b, j)?, lu(b, j + 4)?, le16(b, j + 8)? as usize, le16(b, j + 14)?);
        let nb = b.get(j + 16..).unwrap_or_default();
        let nl = nb.iter().position(|c| *c == 0).ok_or("truncado")?;
        // Sin la marca UTF-8 usa la página de códigos del autor: se lee como Latin-1.
        let n = if at & 0x80 != 0 { String::from_utf8_lossy(&nb[..nl]).into_owned() } else { nb[..nl].iter().map(|c| *c as char).collect() };
        j += 17 + nl;
        let d = match datos.get(c) {
            None => Err("repartido en varios archivos .cab".into()),
            Some(Err(e)) => Err(e.clone()),
            Some(Ok(d)) => tramo(d, pos, tam).and_then(|x| {
                total += x.len();
                if total > queda { Err(TOPE.into()) } else { Ok(x.to_vec()) }
            }),
        };
        v.push((n, d));
    }
    Ok(v)
}
pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    for (n, d) in leer(b, s.queda())? {
        s.intentar(&n, d)?;
    }
    Ok(())
}
