//! Hojas de imágenes de GameMaker (PNG o su QOI propio, con o sin BZip2) y recorte de cada sprite.
use super::Datos;
use crate::util::*;
use crate::Informe;
use std::collections::HashMap;

pub struct Hoja {
    pub ancho: usize,
    pub alto: usize,
    pub rgba: Vec<u8>,
}
/// Píxeles de una hoja: 16384 de lado es el máximo del motor.
const PIXELES: usize = 16384 * 16384;

/// QOI de GameMaker: anterior al publicado, con otras marcas y diferencias en complemento a dos.
fn qoi(b: &[u8]) -> Res<Hoja> {
    let mut l = Lector::nuevo(b, false);
    if l.bytes(4)? != b"fioq" {
        return Err("no es una hoja QOI".into());
    }
    let (ancho, alto) = (l.u16()? as usize, l.u16()? as usize);
    let n = l.u32()? as usize;
    let d = tramo(b, 12, n.min(b.len().saturating_sub(12)))?;
    // Cada byte da como mucho unos miles de píxeles.
    let total = ancho * alto;
    if total > PIXELES || total / 4200 > d.len() {
        return Err("tamaño de hoja imposible".into());
    }
    let mut o = Vec::with_capacity(total * 4);
    let mut tabla = [[0u8; 4]; 64];
    let mut p = [0u8, 0, 0, 255];
    let (mut i, mut repite) = (0, 0usize);
    // Extiende el signo de un campo de `n` bits.
    let s = |x: u32, n: u32| ((x << (32 - n)) as i32 >> (32 - n)) as u8;
    let lee = |i: &mut usize| { let x = d.get(*i).copied().unwrap_or(0) as u32; *i += 1; x };
    for _ in 0..total {
        if repite > 0 {
            repite -= 1;
        } else if i < d.len() {
            let a = lee(&mut i);
            if a & 0xc0 == 0 {
                p = tabla[a as usize];
            } else if a & 0xe0 == 0x40 {
                repite = (a & 31) as usize;
            } else if a & 0xe0 == 0x60 {
                repite = ((a & 31) << 8 | lee(&mut i)) as usize + 32;
            } else if a & 0xc0 == 0x80 {
                p = [p[0].wrapping_add(s(a >> 4 & 3, 2)), p[1].wrapping_add(s(a >> 2 & 3, 2)), p[2].wrapping_add(s(a & 3, 2)), p[3]];
            } else if a & 0xe0 == 0xc0 {
                let x = a << 8 | lee(&mut i);
                p = [p[0].wrapping_add(s(x >> 8 & 31, 5)), p[1].wrapping_add(s(x >> 4 & 15, 4)), p[2].wrapping_add(s(x & 15, 4)), p[3]];
            } else if a & 0xf0 == 0xe0 {
                let x = a << 16 | lee(&mut i) << 8 | lee(&mut i);
                p = [p[0].wrapping_add(s(x >> 15 & 31, 5)), p[1].wrapping_add(s(x >> 10 & 31, 5)), p[2].wrapping_add(s(x >> 5 & 31, 5)), p[3].wrapping_add(s(x & 31, 5))];
            } else {
                for (k, c) in p.iter_mut().enumerate() {
                    if a & (8 >> k) != 0 {
                        *c = lee(&mut i) as u8;
                    }
                }
            }
            tabla[((p[0] ^ p[1] ^ p[2] ^ p[3]) & 63) as usize] = p;
        }
        o.extend(p);
    }
    Ok(Hoja { ancho, alto, rgba: o })
}
/// Una hoja en cualquiera de sus formas. `b` puede tener bytes de más.
pub fn hoja(b: &[u8]) -> Res<Hoja> {
    if b.starts_with(b"\x89PNG\r\n\x1a\n") {
        let mut r = image::ImageReader::with_format(std::io::Cursor::new(b), image::ImageFormat::Png);
        let mut m = image::Limits::default();
        m.max_alloc = Some(2 << 30);
        r.limits(m);
        let x = r.decode().map_err(|e| e.to_string())?.into_rgba8();
        return Ok(Hoja { ancho: x.width() as usize, alto: x.height() as usize, rgba: x.into_raw() });
    }
    if b.starts_with(b"fioq") {
        return qoi(b);
    }
    if b.starts_with(b"2zoq") {
        // Desde 2022.5 hay un campo más con el tamaño: los datos de BZip2 empiezan por «BZh».
        let i = if b.get(8..11) == Some(b"BZh") { 8 } else { 12 };
        let max = le32(b, 4).map(|x| (x & 0xffff) as usize * (x >> 16) as usize)?.min(PIXELES) * 5 + 64;
        let d = leer_max(bzip2::read::BzDecoder::new(b.get(i..).ok_or("hoja truncada")?), max)?;
        return qoi(&d);
    }
    Err("formato de hoja desconocido".into())
}
/// Posición de cada hoja dentro de la sección TXTR, en orden.
pub fn buscar(d: &Datos) -> Vec<usize> {
    let Some(r) = d.partes.get(b"TXTR") else { return vec![] };
    let es = |p: usize| d.b.get(p..p + 4).is_some_and(|m| m == b"\x89PNG" || m == b"fioq" || m == b"2zoq");
    // Cada ficha termina con la posición de su contenido; su tamaño depende de la versión.
    d.lista(b"TXTR").iter().filter_map(|f| (1..8).filter_map(|k| le32(d.b, f + 4 * k).ok()).map(|x| x as usize).find(|p| r.contains(p) && es(*p))).collect()
}
/// Recorta cada imagen de cada sprite de su hoja.
pub fn sprites(d: &Datos, hojas: &[Option<Hoja>], inf: &mut Informe, pon: &mut dyn FnMut(String, Vec<u8>)) {
    let mut raros = 0;
    let mut usados: HashMap<String, usize> = HashMap::new();
    // Un archivo dañado podría pedir la misma imagen enorme muchas veces.
    let mut queda = 4usize << 30;
    let mut externas = 0;
    for f in d.lista(b"SPRT") {
        let Some(v) = imagenes(d, f) else { raros += 1; continue };
        let n = nombre_seguro(&le32(d.b, f).ok().and_then(|x| d.texto(x)).unwrap_or_default());
        let k = usados.entry(n.to_lowercase()).or_insert(0);
        *k += 1;
        let n = if *k > 1 { format!("{n}~{k}") } else { n };
        let h: Vec<_> = {
            use rayon::prelude::*;
            let mut lotes = vec![];
            for (i, p) in v.iter().enumerate() {
                let Some(c) = campos(d.b, *p) else { raros += 1; continue };
                let area = c[8] as usize * c[9] as usize * 4;
                if area == 0 || area > queda { continue }
                queda -= area;
                lotes.push((i, c));
            }
            lotes.into_par_iter().map(|(i, c)| (i, c[10], hojas.get(c[10] as usize).and_then(|h| h.as_ref()).map(|h| recorta(h, &c)))).collect()
        };
        for (i, _, r) in h {
            match r {
                Some(Ok(b)) => pon(format!("sprites/{n}/{i}.png"), b),
                Some(Err(_)) => raros += 1,
                None => externas += 1,
            }
        }
    }
    if externas > 0 {
        inf.nota(format!("{externas} imágenes de sprites están en hojas que no se pudieron abrir"));
    }
    if raros > 0 {
        inf.nota(format!("{raros} sprites o imágenes de forma no reconocida (vectoriales, Spine o dañados) no se recortan"));
    }
}
/// Origen, tamaño, destino, tamaño, marco y hoja.
fn campos(b: &[u8], p: usize) -> Option<[u16; 11]> {
    let t = tramo(b, p, 22).ok()?;
    let mut c = [0; 11];
    t.as_chunks::<2>().0.iter().zip(&mut c).for_each(|(x, c)| *c = u16::from_le_bytes(*x));
    Some(c)
}
fn imagenes(d: &Datos, f: usize) -> Option<Vec<usize>> {
    let x = |k: usize| le32(d.b, f.checked_add(4 * k)?).ok();
    // Nombre y trece campos; en Studio 2 sigue una marca -1 con la versión de la ficha.
    let mut k = 14;
    if x(k)? == u32::MAX {
        let v = x(k + 1)?;
        if x(k + 2)? != 0 || v > 3 {
            return None;
        }
        k += 5 + (v >= 2) as usize + (v >= 3) as usize;
    }
    let n = x(k)? as usize;
    if n > 100_000 {
        return None;
    }
    (1..=n).map(|i| x(k + i).map(|p| p as usize)).collect()
}
fn recorta(h: &Hoja, c: &[u16; 11]) -> Res<Vec<u8>> {
    let c = c.map(|x| x as usize);
    let [sx, sy, sw, sh, tx, ty, tw, th, ba, bh, _] = c;
    if sx + sw > h.ancho || sy + sh > h.alto || tx + tw > ba || ty + th > bh {
        return Err("recorte fuera de la hoja".into());
    }
    let mut o = vec![0; ba * bh * 4];
    for y in 0..th {
        for x in 0..tw {
            // La hoja puede guardar la imagen reducida.
            let (u, v) = (sx + x * sw / tw, sy + y * sh / th);
            let (a, b) = ((v * h.ancho + u) * 4, ((ty + y) * ba + tx + x) * 4);
            o[b..b + 4].copy_from_slice(&h.rgba[a..a + 4]);
        }
    }
    png(ba, bh, &o)
}
