//! Imágenes: dimensiones y metadatos; a PNG las que no abre un navegador.
use crate::util::*;
use crate::{Clase, Formato, Recurso};
use image::ImageFormat as F;

pub fn formato(b: &[u8]) -> Option<Formato> {
    let i = Clase::Imagen;
    let marca = b.get(8..12).filter(|_| b.get(4..8) == Some(b"ftyp"));
    Some(match b {
        _ if b.starts_with(b"\x89PNG\r\n\x1a\n") => ("PNG", i, |b, r| comun(b, r, F::Png)),
        _ if b.starts_with(b"\xff\xd8\xff") => ("JPEG", i, |b, r| comun(b, r, F::Jpeg)),
        _ if b.starts_with(b"GIF87a") || b.starts_with(b"GIF89a") => ("GIF", i, |b, r| comun(b, r, F::Gif)),
        _ if b.starts_with(b"BM") && matches!(le32(b, 14), Ok(12 | 40 | 52 | 56 | 64 | 108 | 124)) => ("BMP", i, |b, r| comun(b, r, F::Bmp)),
        _ if es_icono(b, 1) => ("ICO", i, iconos),
        _ if es_icono(b, 2) => ("CUR", i, iconos),
        _ if b.starts_with(b"II*\0") || b.starts_with(b"MM\0*") => ("TIFF", i, |b, r| comun(b, r, F::Tiff)),
        _ if b.starts_with(b"RIFF") && b.get(8..12) == Some(b"WEBP") => ("WebP", i, |b, r| comun(b, r, F::WebP)),
        _ if b.starts_with(b"qoif") => ("QOI", i, |b, r| comun(b, r, F::Qoi)),
        _ if b.starts_with(b"v/1\x01") => ("OpenEXR", i, |b, r| comun(b, r, F::OpenExr)),
        _ if b.starts_with(b"#?RADIANCE") || b.starts_with(b"#?RGBE") => ("Radiance HDR", i, |b, r| comun(b, r, F::Hdr)),
        _ if b.len() > 8 && b[0] == b'P' && (b'1'..=b'7').contains(&b[1]) && b[2].is_ascii_whitespace() && b[3..8].iter().any(u8::is_ascii_digit) => ("PNM", i, |b, r| comun(b, r, F::Pnm)),
        _ if b.starts_with(b"8BPS\0\x01") || b.starts_with(b"8BPS\0\x02") => ("Photoshop PSD", i, psd),
        _ if matches!(marca, Some(b"avif" | b"avis")) => ("AVIF", i, heif),
        _ if matches!(marca, Some(b"heic" | b"heix" | b"hevc" | b"mif1" | b"msf1")) => ("HEIF", i, heif),
        _ if b.starts_with(b"\xff\x0a") || b.starts_with(b"\0\0\0\x0cJXL \r\n\x87\n") => ("JPEG XL", i, jxl),
        _ if b.len() > 44 && b.ends_with(b"TRUEVISION-XFILE.\0") => ("TGA", i, |b, r| comun(b, r, F::Tga)),
        _ if es_svg(b) => ("SVG", i, svg),
        _ if es_tga(b) => ("TGA", i, |b, r| comun(b, r, F::Tga)),
        _ => return None,
    })
}

fn es_icono(b: &[u8], tipo: u8) -> bool {
    b.starts_with(&[0, 0, tipo, 0])
        && le16(b, 4).is_ok_and(|n| (1..=1000).contains(&n))
        // Cada entrada debe apuntar a datos que existen.
        && (0..le16(b, 4).unwrap_or(0) as usize).all(|k| matches!((lu(b, 14 + k * 16), lu(b, 18 + k * 16)), (Ok(n), Ok(p)) if n > 0 && p >= 22 && tramo(b, p, n).is_ok()))
}

fn decodificar(b: &[u8], f: F) -> Res<image::DynamicImage> {
    let mut l = image::ImageReader::with_format(std::io::Cursor::new(b), f);
    let mut lim = image::Limits::default();
    lim.max_alloc = Some(TOPE as u64);
    lim.max_image_width = Some(65_536);
    lim.max_image_height = Some(65_536);
    l.limits(lim);
    l.decode().map_err(|e| e.to_string())
}

fn comun(b: &[u8], r: &mut Recurso, f: F) -> Res<()> {
    let mut etiquetas = (None, None);
    if let Ok(e) = exif::Reader::new().read_from_container(&mut std::io::Cursor::new(b)) {
        let n = |t| e.get_field(t, exif::In::PRIMARY).and_then(|f| f.value.get_uint(0));
        etiquetas = (n(exif::Tag::ImageWidth), n(exif::Tag::ImageLength));
        for c in e.fields().take(300) {
            let v: String = c.display_value().with_unit(&e).to_string().chars().take(300).collect();
            r.meta(format!("EXIF {}", c.tag), v);
        }
    }
    if f == F::Png {
        trozos_png(b, r)?;
    }
    let dim = image::ImageReader::with_format(std::io::Cursor::new(b), f).into_dimensions();
    let dim = match (dim, etiquetas) {
        (Ok(d), _) => d,
        // Variante de TIFF que la biblioteca no abre: sus etiquetas bastan para los metadatos.
        (Err(_), (Some(a), Some(h))) if f == F::Tiff => (a, h),
        (Err(e), _) => return Err(e.to_string()),
    };
    r.metadatos.splice(0..0, [("ancho".into(), dim.0.to_string()), ("alto".into(), dim.1.to_string())]);
    match decodificar(b, f) {
        Ok(m) => {
            r.meta("color", format!("{:?}", m.color()));
            if !matches!(f, F::Png | F::Jpeg | F::Gif | F::WebP) {
                // El PNG no admite coma flotante: se recorta a 0..1.
                let real = matches!(m, image::DynamicImage::ImageRgb32F(_) | image::DynamicImage::ImageRgba32F(_));
                let m = if real { image::DynamicImage::ImageRgba16(m.to_rgba16()) } else { m };
                let mut v = std::io::Cursor::new(vec![]);
                m.write_to(&mut v, F::Png).map_err(|e| e.to_string())?;
                r.abierto("imagen.png", v.into_inner());
                if real {
                    r.nota("imagen de alto rango: el PNG recorta los valores a 0..1");
                }
            }
        }
        Err(e) => r.nota(format!("no se pudieron leer los píxeles: {e}")),
    }
    Ok(())
}

fn trozos_png(b: &[u8], r: &mut Recurso) -> Res<()> {
    let mut i = 8;
    while let (Ok(n), Ok(t)) = (bu(b, i), tramo(b, i + 4, 4)) {
        let Ok(d) = tramo(b, i + 8, n) else {
            r.nota("PNG truncado");
            break;
        };
        match t {
            b"tEXt" | b"zTXt" | b"iTXt" => {
                let (k, v) = d.split_at(d.iter().position(|c| *c == 0).unwrap_or(d.len()));
                let v = v.get(1..).unwrap_or_default();
                let t = match t {
                    b"tEXt" => v.iter().map(|c| *c as char).collect(),
                    b"zTXt" => zlib(v.get(1..).unwrap_or_default(), 1 << 20)?.iter().map(|c| *c as char).collect(),
                    _ => {
                        // Compresión (2 bytes), idioma y clave traducida.
                        let q = v.get(2..).unwrap_or_default();
                        let q = q.splitn(3, |c| *c == 0).nth(2).unwrap_or_default();
                        let q = if v.first() == Some(&1) { zlib(q, 1 << 20)? } else { q.to_vec() };
                        String::from_utf8_lossy(&q).into_owned()
                    }
                };
                r.meta(cadena(k), t);
            }
            b"acTL" => r.meta("fotogramas", be32(d, 0)?),
            b"pHYs" if d.last() == Some(&1) => r.meta("puntos por metro", be32(d, 0)?),
            b"IEND" => break,
            _ => {}
        }
        i += 12 + n;
    }
    Ok(())
}

fn iconos(b: &[u8], r: &mut Recurso) -> Res<()> {
    let n = le16(b, 4)? as usize;
    r.meta("imágenes", n);
    for k in 0..n {
        let e = tramo(b, 6 + k * 16, 16)?;
        let d = tramo(b, lu(e, 12)?, lu(e, 8)?)?;
        // Una sola imagen por archivo, para que se decodifique esa y no la mayor.
        let mut uno = vec![0, 0, 1, 0, 1, 0];
        uno.extend(&e[..12]);
        if b[2] == 2 {
            uno[10..14].fill(0);
            r.meta(format!("punto activo {}", k + 1), format!("{}, {}", le16(e, 4)?, le16(e, 6)?));
        }
        uno.extend(22u32.to_le_bytes());
        uno.extend(d);
        match decodificar(&uno, F::Ico) {
            Ok(m) => {
                r.meta(format!("imagen {}", k + 1), format!("{}x{}", m.width(), m.height()));
                r.abierto(format!("{}_{}x{}.png", k + 1, m.width(), m.height()), png(m.width() as usize, m.height() as usize, &m.to_rgba8())?);
            }
            Err(e) => r.nota(format!("imagen {}: {e}", k + 1)),
        }
    }
    Ok(())
}

fn psd(b: &[u8], r: &mut Recurso) -> Res<()> {
    let grande = b[5] == 2;
    let (canales, alto, ancho, bits, modo) = (be16(b, 12)? as usize, bu(b, 14)?, bu(b, 18)?, be16(b, 22)?, be16(b, 24)?);
    r.meta("ancho", ancho);
    r.meta("alto", alto);
    r.meta("canales", canales);
    r.meta("bits por canal", bits);
    r.meta("modo", ["mapa de bits", "grises", "indexado", "RGB", "CMYK", "?", "?", "multicanal", "duotono", "Lab"].get(modo as usize).copied().unwrap_or("?"));
    let mut i = 26 + 4 + bu(b, 26)?;
    i += 4 + bu(b, i)?;
    let (cab, largo) = if grande { (8, us(be64(b, i)?)?) } else { (4, bu(b, i)?) };
    if largo > 0 {
        r.meta("capas", (be16(b, i + 2 * cab)? as i16).unsigned_abs());
    }
    i = i.checked_add(cab).and_then(|x| x.checked_add(largo)).ok_or("capas dañadas")?;
    // La imagen ya combinada va al final, un canal tras otro.
    let comp = be16(b, i)?;
    i += 2;
    let puntos = ancho.checked_mul(alto).filter(|n| *n > 0 && *n < TOPE / 8).ok_or("dimensiones imposibles")?;
    let utiles = match (modo, bits) {
        (1, 8 | 16) => 1,
        (3, 8 | 16) => 3,
        _ => {
            r.nota("solo se convierten los de 8 o 16 bits en RGB o grises");
            return Ok(());
        }
    };
    if canales < utiles || canales > 56 {
        return Err("número de canales imposible".into());
    }
    let mut planos: Vec<Vec<u8>> = vec![];
    let filas = canales * alto;
    let bytes = bits as usize / 8;
    let fila = ancho * bytes;
    let ancho_c = if grande { 4 } else { 2 };
    let mut p = i + filas * ancho_c;
    for c in 0..utiles {
        let mut v = vec![];
        match comp {
            0 => v.extend(tramo(b, i + c * puntos * bytes, puntos * bytes)?),
            1 => {
                for f in 0..alto {
                    let k = i + (c * alto + f) * ancho_c;
                    let n = if grande { bu(b, k)? } else { be16(b, k)? as usize };
                    let ini = v.len();
                    desempaquetar(tramo(b, p, n)?, fila, &mut v);
                    if v.len() != ini + fila {
                        return Err("fila comprimida dañada".into());
                    }
                    p += n;
                }
            }
            x => return Err(format!("compresión {x} no admitida")),
        }
        // De los 16 bits basta el byte alto.
        planos.push(if bytes == 2 { v.as_chunks::<2>().0.iter().map(|c| c[0]).collect() } else { v });
    }
    let mut s = Vec::with_capacity(puntos * 4);
    for k in 0..puntos {
        s.extend([planos[0][k], planos[if utiles == 3 { 1 } else { 0 }][k], planos[utiles - 1][k], 255]);
    }
    r.abierto("imagen.png", png(ancho, alto, &s)?);
    Ok(())
}
/// PackBits, sin pasar de `ancho` bytes.
fn desempaquetar(d: &[u8], ancho: usize, v: &mut Vec<u8>) {
    let fin = v.len() + ancho;
    let mut i = 0;
    while i < d.len() && v.len() < fin {
        let n = d[i] as i8;
        i += 1;
        if n >= 0 {
            let t = &d[i..(i + n as usize + 1).min(d.len())];
            v.extend(t);
            i += t.len();
        } else if n != -128 && i < d.len() {
            v.resize((v.len() + 1 + n.unsigned_abs() as usize).min(fin), d[i]);
            i += 1;
        }
    }
}

/// Cajas de un archivo ISO BMFF: (tipo, contenido).
pub fn cajas(b: &[u8]) -> Vec<([u8; 4], &[u8])> {
    let (mut v, mut i) = (vec![], 0usize);
    while let (Ok(n), Ok(t)) = (bu(b, i), tramo(b, i + 4, 4)) {
        let (cab, n) = match n {
            0 => (8, b.len() - i),
            1 => match be64(b, i + 8).and_then(us) {
                Ok(n) => (16, n),
                Err(_) => break,
            },
            n => (8, n),
        };
        if n < cab {
            break;
        }
        let fin = i.saturating_add(n).min(b.len());
        v.push(([t[0], t[1], t[2], t[3]], b.get(i + cab..fin).unwrap_or_default()));
        i = fin;
    }
    v
}
pub fn caja<'a>(b: &'a [u8], camino: &[&[u8; 4]]) -> Option<&'a [u8]> {
    camino.iter().try_fold(b, |b, t| cajas(b).into_iter().find(|c| c.0 == **t).map(|c| c.1))
}

fn heif(b: &[u8], r: &mut Recurso) -> Res<()> {
    r.meta("marca", cadena(tramo(b, 8, 4)?));
    let meta = caja(b, &[b"meta"]).and_then(|m| m.get(4..)).ok_or("falta la caja «meta»")?;
    let p = caja(meta, &[b"iprp", b"ipco"]).ok_or("faltan las propiedades")?;
    // La imagen principal es la mayor; las demás son miniaturas, teselas o máscaras.
    let d = cajas(p).into_iter().filter(|c| &c.0 == b"ispe").filter_map(|c| Some((be32(c.1, 4).ok()?, be32(c.1, 8).ok()?))).max_by_key(|d| d.0 as u64 * d.1 as u64);
    let d = d.ok_or("no declara dimensiones")?;
    // Un recorte con el origen centrado da el tamaño visible.
    let recorte = cajas(p).into_iter().find(|c| &c.0 == b"clap").and_then(|c| Some((be32(c.1, 0).ok()? / be32(c.1, 4).ok()?.max(1), be32(c.1, 8).ok()? / be32(c.1, 12).ok()?.max(1))));
    let d = recorte.filter(|c| (1..=d.0).contains(&c.0) && (1..=d.1).contains(&c.1)).unwrap_or(d);
    r.meta("ancho", d.0);
    r.meta("alto", d.1);
    r.nota("los píxeles no se decodifican (AV1 o HEVC)");
    Ok(())
}

fn jxl(b: &[u8], r: &mut Recurso) -> Res<()> {
    let c = if b.starts_with(b"\xff\x0a") { b } else { cajas(b).into_iter().find_map(|c| match &c.0 { b"jxlc" => Some(c.1), b"jxlp" => c.1.get(4..), _ => None }).ok_or("falta la imagen")? };
    let mut t = [0; 16];
    let d = c.get(2..).ok_or("truncado")?;
    let n = d.len().min(16);
    t[..n].copy_from_slice(&d[..n]);
    let v = u128::from_le_bytes(t);
    let mut i = 0;
    let mut bits = |n: u32| {
        i += n;
        (v >> (i - n) & ((1 << n) - 1)) as u64
    };
    let chica = bits(1) == 1;
    let lado = |bits: &mut dyn FnMut(u32) -> u64| {
        if chica { (bits(5) + 1) * 8 } else { let n = [9, 13, 18, 30][bits(2) as usize]; bits(n) + 1 }
    };
    let alto = lado(&mut bits);
    let ancho = match bits(3) {
        0 => lado(&mut bits),
        k => { let (a, b) = [(1, 1), (12, 10), (4, 3), (3, 2), (16, 9), (5, 4), (2, 1)][k as usize - 1]; alto * a / b }
    };
    r.meta("ancho", ancho);
    r.meta("alto", alto);
    r.nota("los píxeles no se decodifican");
    Ok(())
}

/// TGA sin firma: la cabecera debe cuadrar con el tamaño exacto de los datos.
fn es_tga(b: &[u8]) -> bool {
    let Some(c) = b.get(..18) else { return false };
    let (tipo, bits) = (c[2], c[16] as usize);
    let paleta = match (c[1], tipo) {
        (0, 2 | 3 | 10 | 11) => 0,
        (1, 1 | 9) => (c[5] as usize | (c[6] as usize) << 8) * (c[7] as usize).div_ceil(8),
        _ => return false,
    };
    let puntos = (c[12] as usize | (c[13] as usize) << 8) * (c[14] as usize | (c[15] as usize) << 8);
    if puntos == 0 || !matches!(bits, 8 | 15 | 16 | 24 | 32) || c[17] & 0xc0 != 0 {
        return false;
    }
    let (n, ini) = (bits.div_ceil(8), 18 + c[0] as usize + paleta);
    if tipo < 9 {
        return ini + puntos * n == b.len();
    }
    // Comprimido: los tramos deben sumar todos los puntos y acabar con el archivo.
    let (mut i, mut p) = (ini, 0);
    while p < puntos {
        let Some(x) = b.get(i) else { return false };
        let k = (x & 127) as usize + 1;
        i += 1 + if x & 128 != 0 { n } else { k * n };
        p += k;
    }
    p == puntos && i == b.len()
}

fn es_svg(b: &[u8]) -> bool {
    let c = b.strip_prefix(b"\xef\xbb\xbf").unwrap_or(b);
    let c = &c[..c.len().min(4096)];
    c.trim_ascii_start().starts_with(b"<") && c.windows(4).any(|w| w == b"<svg") && !c.windows(5).any(|w| w.eq_ignore_ascii_case(b"<html"))
}
fn svg(b: &[u8], r: &mut Recurso) -> Res<()> {
    let t = String::from_utf8_lossy(b);
    let c = t.split_once("<svg").and_then(|x| x.1.split_once('>')).ok_or("etiqueta sin cerrar")?.0;
    for (a, n) in [(" width=", "ancho"), (" height=", "alto"), (" viewBox=", "área visible")] {
        let c = c.replace(['\n', '\t', '\r'], " ");
        if let Some(v) = c.split_once(a).and_then(|x| x.1.get(1..)).and_then(|x| x.split(['"', '\'']).next()) {
            r.meta(n, v);
        }
    }
    for (e, n) in [("<title>", "título"), ("<desc>", "descripción")] {
        if let Some(v) = t.split_once(e).and_then(|x| x.1.split('<').next()) {
            r.meta(n, v.trim());
        }
    }
    if t.contains("<script") {
        r.nota("contiene guiones");
    }
    Ok(())
}
