//! Imágenes BLP de Warcraft III y World of Warcraft, a PNG, y modelos MDX, que por ahora solo se describen.
use crate::textura::{BGRA8, Pixel, decodificar};
use crate::util::*;
use crate::{Clase, Formato, Recurso};

pub fn formato(b: &[u8]) -> Option<Formato> {
    Some(match b {
        _ if b.starts_with(b"BLP0") => ("BLP0", Clase::Textura, blp),
        _ if b.starts_with(b"BLP1") => ("BLP1", Clase::Textura, blp),
        _ if b.starts_with(b"BLP2") => ("BLP2", Clase::Textura, blp2),
        _ if b.starts_with(b"MDLX") => ("Modelo MDX de Warcraft III", Clase::Malla, mdx),
        _ => return None,
    })
}
fn dimensiones(b: &[u8], i: usize, r: &mut Recurso) -> Res<(usize, usize)> {
    let (a, h) = (lu(b, i)?, lu(b, i + 4)?);
    if !(1..=65_536).contains(&a) || !(1..=65_536).contains(&h) || a * h > TOPE / 4 {
        return Err("dimensiones imposibles".into());
    }
    r.meta("ancho", a);
    r.meta("alto", h);
    Ok((a, h))
}
/// Paleta de 256 colores en BGRA; detrás de los índices, la opacidad de cada punto con los bits que se digan.
fn con_paleta(paleta: &[u8], d: &[u8], a: usize, h: usize, bits: usize) -> Res<Vec<u8>> {
    let n = a * h;
    let (indices, resto) = (tramo(d, 0, n).map_err(|_| "faltan datos de la imagen")?, &d[n..]);
    let opaco = match bits {
        1 | 4 | 8 => Some(tramo(resto, 0, (n * bits).div_ceil(8)).map_err(|_| "falta la opacidad de la imagen")?),
        _ => None,
    };
    let tope = (1u32 << bits.clamp(1, 8)) - 1;
    Ok(indices.iter().enumerate().flat_map(|(i, c)| {
        let c = &paleta[*c as usize * 4..][..4];
        let o = opaco.map_or(255, |o| (o[i * bits / 8] as u32 >> (i * bits % 8) & tope) * 255 / tope);
        [c[2], c[1], c[0], o as u8]
    }).collect())
}
/// Los cuatro canales van tal cual en azul, verde, rojo y opacidad, sin el paso a luz y color de un JPEG corriente.
fn jpeg(d: &[u8], opaco: bool) -> Res<(usize, usize, Vec<u8>)> {
    use zune_core::{bytestream::ZCursor, colorspace::ColorSpace, options::DecoderOptions};
    let abre = |c: ColorSpace| -> Res<_> {
        let o = DecoderOptions::default().set_strict_mode(false).set_max_width(65_536).set_max_height(65_536).jpeg_set_out_colorspace(c);
        let mut j = zune_jpeg::JpegDecoder::new_with_options(ZCursor::new(d), o);
        j.decode_headers().map_err(|e| format!("{e:?}"))?;
        Ok(j)
    };
    let mut j = abre(ColorSpace::CMYK)?;
    let cuatro = j.input_colorspace() == Some(ColorSpace::CMYK);
    if !cuatro { j = abre(ColorSpace::RGB)? }
    let (a, h) = j.dimensions().ok_or("sin dimensiones")?;
    if a * h > TOPE / 4 {
        return Err("dimensiones imposibles".into());
    }
    let v = j.decode().map_err(|e| format!("{e:?}"))?;
    let v: Vec<u8> = v.chunks_exact(if cuatro { 4 } else { 3 }).flat_map(|p| [p[2], p[1], p[0], if opaco || !cuatro { 255 } else { p[3] }]).collect();
    if v.len() != a * h * 4 { Err("faltan datos de la imagen".into()) } else { Ok((a, h, v)) }
}
fn blp(b: &[u8], r: &mut Recurso) -> Res<()> {
    let (clase, bits) = (le32(b, 4)?, lu(b, 8)?);
    let (a, h) = dimensiones(b, 12, r)?;
    r.meta("contenido", match clase { 0 => "JPEG", 1 => "paleta de 256 colores", _ => return Err(format!("contenido de clase {clase} desconocido")) });
    r.meta("bits de opacidad", bits);
    if b.starts_with(b"BLP0") {
        r.nota("la imagen está en archivos aparte (.b00 a .b15): no se convierte");
        return Ok(());
    }
    // Del nivel más grande al más pequeño; el primero que se lea bien basta.
    let niveles: Vec<(usize, usize)> = (0..16).map_while(|i| Some((lu(b, 28 + i * 4).ok()?, lu(b, 92 + i * 4).ok()?))).take_while(|x| x.1 > 0).collect();
    r.meta("niveles", niveles.len());
    let (pos, n) = *niveles.first().ok_or("sin imagen")?;
    // Algún programa apunta un tamaño que pasa del final.
    let d = b.get(pos..).map(|d| &d[..n.min(d.len())]).ok_or("la imagen está fuera del archivo")?;
    let (a, h, v) = if clase == 0 {
        let comun = tramo(b, 160, lu(b, 156)?)?;
        let x = jpeg(&[comun, d].concat(), bits == 0)?;
        if (x.0, x.1) != (a, h) { r.nota(format!("la cabecera dice {a}×{h} y la imagen es de {}×{}", x.0, x.1)) }
        x
    } else {
        // El tamaño anotado puede no contar la opacidad.
        (a, h, con_paleta(tramo(b, 156, 1024)?, &b[pos..], a, h, bits)?)
    };
    r.abierto("imagen.png", png(a, h, &v)?);
    Ok(())
}
fn blp2(b: &[u8], r: &mut Recurso) -> Res<()> {
    let (codigo, bits, opacidad) = (u8e(b, 8)?, u8e(b, 9)? as usize, u8e(b, 10)?);
    let (a, h) = dimensiones(b, 12, r)?;
    let (pos, n) = (lu(b, 20)?, lu(b, 84)?);
    let d = tramo(b, pos, n)?;
    let (nombre, v) = match (codigo, opacidad) {
        (1, _) => ("paleta de 256 colores", con_paleta(tramo(b, 148, 1024)?, d, a, h, bits)?),
        (2, 1) if bits > 1 => ("BC2", decodificar(Pixel::Bc2, a, h, d)?),
        (2, 7) if bits > 1 => ("BC3", decodificar(Pixel::Bc3, a, h, d)?),
        (2, _) => ("BC1", decodificar(Pixel::Bc1, a, h, d)?),
        (3 | 4, _) => ("BGRA", decodificar(BGRA8, a, h, d)?),
        _ => return Err(format!("codificación {codigo} desconocida")),
    };
    r.meta("contenido", nombre);
    r.meta("bits de opacidad", bits);
    r.abierto("imagen.png", png(a, h, &if bits == 0 { v.as_chunks::<4>().0.iter().flat_map(|p| [p[0], p[1], p[2], 255]).collect() } else { v })?);
    Ok(())
}

/// Texto de largo fijo, en la codificación que sea.
fn fijo(b: &[u8]) -> String {
    let b = &b[..b.iter().position(|c| *c == 0).unwrap_or(b.len())];
    std::str::from_utf8(b).map_or_else(|_| b.iter().map(|c| *c as char).collect(), Into::into)
}
/// Piezas de un bloque que llevan delante su tamaño, contándolo. `cola` es lo que sigue a cada una sin contar.
fn piezas(b: &[u8], cola: usize) -> Vec<&[u8]> {
    let (mut i, mut v) = (0, vec![]);
    while let Ok(n) = lu(b, i) {
        let Some(d) = (n >= 4).then(|| b.get(i..i.checked_add(n)?)).flatten() else { break };
        v.push(d);
        i += n + cola;
    }
    v
}
fn mdx(b: &[u8], r: &mut Recurso) -> Res<()> {
    let mut i = 4;
    let (mut puntos, mut caras, mut partes) = (0, 0, 0);
    let mut texturas = vec![];
    while i + 8 <= b.len() {
        let (marca, n) = (&b[i..i + 4], lu(b, i + 4)?);
        let Ok(d) = tramo(b, i + 8, n) else {
            r.nota(format!("el bloque {} se sale del archivo", String::from_utf8_lossy(marca)));
            break;
        };
        i += 8 + n;
        match marca {
            b"VERS" => r.meta("versión", le32(d, 0)?),
            b"MODL" => r.meta("nombre", fijo(&d[..d.len().min(80)])),
            b"SEQS" => {
                let v: Vec<String> = d.chunks_exact(132).map(|s| Ok(format!("{} ({})", fijo(&s[..80]), duracion(le32(s, 84)?.saturating_sub(le32(s, 80)?) as f64 / 1000.0)))).collect::<Res<_>>()?;
                r.meta("animaciones", format!("{}: {}", v.len(), v.join(", ")));
            }
            b"TEXS" => texturas = d.chunks_exact(268).map(|t| match (fijo(&t[4..264]), le32(t, 0).unwrap_or(0)) { (n, 0) => n, (_, k) => format!("la que ponga el juego ({k})") }).collect(),
            b"BONE" => r.meta("huesos", piezas(d, 8).len()),
            b"GEOS" => for g in piezas(d, 0) {
                partes += 1;
                let mut k = 4;
                for (marca, ancho) in [(b"VRTX", 12), (b"NRMS", 12), (b"PTYP", 4), (b"PCNT", 4), (b"PVTX", 2)] {
                    if g.get(k..k + 4) != Some(&marca[..]) { break }
                    let n = lu(g, k + 4)?;
                    match marca { b"VRTX" => puntos += n, b"PVTX" => caras += n / 3, _ => {} }
                    k = n.checked_mul(ancho).and_then(|x| x.checked_add(k + 8)).filter(|k| *k <= g.len()).ok_or("geometría truncada")?;
                }
            },
            _ => {}
        }
    }
    r.meta("partes", partes);
    r.meta("vértices", puntos);
    r.meta("triángulos", caras);
    if !texturas.is_empty() { r.meta("texturas", texturas.join(", ")) }
    r.nota("la malla solo se describe: todavía no se convierte a un formato abierto");
    Ok(())
}
