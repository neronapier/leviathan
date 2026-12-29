//! Audio y vídeo: contenedor, pistas, códecs, duración y etiquetas. No se decodifica la señal.
use crate::imagen::{caja, cajas};
use crate::util::*;
use crate::{Clase, Formato, Recurso};

pub fn formato(b: &[u8]) -> Option<Formato> {
    use Clase::{Audio as A, Video as V};
    let es = |m: &[u8]| b.starts_with(m);
    let riff = |t: &[u8]| (es(b"RIFF") || es(b"RIFX")) && b.get(8..12) == Some(t);
    Some(match b {
        _ if riff(b"WAVE") => ("WAV", A, wav),
        _ if riff(b"AVI ") => ("AVI", V, avi),
        _ if es(b"FORM") && matches!(b.get(8..12), Some(b"AIFF" | b"AIFC")) => ("AIFF", A, aiff),
        _ if es(b".snd") && b.len() > 24 => ("AU", A, au),
        _ if es(b"fLaC") => ("FLAC", A, flac),
        _ if es(b"OggS") => ("Ogg", A, ogg),
        _ if es(b"MThd\0\0\0\x06") => ("MIDI", A, midi),
        _ if b.get(4..8) == Some(b"ftyp") || matches!(b.get(4..8), Some(b"moov" | b"mdat" | b"wide")) && caja(b, &[b"moov"]).is_some() => ("MP4/QuickTime", V, mp4),
        _ if es(b"\x1a\x45\xdf\xa3") => ("Matroska/WebM", V, matroska),
        _ if es(b"FLV\x01") => ("FLV", V, flv),
        _ if es(b"\x30\x26\xb2\x75\x8e\x66\xcf\x11") => ("ASF (WMA/WMV)", V, asf),
        _ if es(b"\0\0\x01\xba") => ("MPEG-PS", V, |b, r| flujo(b, r, "programa")),
        _ if b.len() >= 564 && [0, 188, 376].iter().all(|i| b[*i] == 0x47) => ("MPEG-TS", V, |b, r| flujo(b, r, "transporte")),
        _ if es(b"Extended Module: ") => ("Módulo XM", A, |b, r| modulo(b, r, 17, 20)),
        _ if es(b"IMPM") => ("Módulo IT", A, |b, r| modulo(b, r, 4, 26)),
        _ if b.get(44..48) == Some(b"SCRM") => ("Módulo S3M", A, |b, r| modulo(b, r, 0, 28)),
        _ if es(b"ID3") || primer_mp3(b, 0).is_some() => ("MP3", A, mp3),
        _ if adts(b, 0).and_then(|a| adts(b, a.2)).is_some() => ("AAC (ADTS)", A, aac),
        _ => return None,
    })
}

fn audio(r: &mut Recurso, codec: &str, hz: u32, canales: u32, segundos: Option<f64>) {
    r.meta("códec", codec);
    r.meta("frecuencia", hz);
    r.meta("canales", canales);
    if let Some(s) = segundos.filter(|s| s.is_finite()) {
        r.meta("duración", duracion(s));
    }
}

fn trozos(b: &[u8], mut i: usize, grande: bool) -> Vec<(&[u8], &[u8], bool)> {
    let mut v = vec![];
    while let (Ok(t), Ok(n)) = (tramo(b, i, 4), if grande { bu(b, i + 4) } else { lu(b, i + 4) }) {
        let d = b.get(i + 8..(i + 8).saturating_add(n).min(b.len())).unwrap_or_default();
        v.push((t, d, d.len() == n));
        i = i.saturating_add(8).saturating_add(n.saturating_add(n & 1));
    }
    v
}
const ETIQUETAS_RIFF: [(&[u8], &str); 7] = [(b"INAM", "título"), (b"IART", "artista"), (b"IPRD", "álbum"), (b"ICRD", "fecha"), (b"ISFT", "programa"), (b"ICMT", "comentario"), (b"ICOP", "derechos")];
fn info_riff(d: &[u8], r: &mut Recurso) {
    for (t, d, _) in trozos(d, 4, false) {
        if let Some(e) = ETIQUETAS_RIFF.iter().find(|e| e.0 == t) {
            r.meta(e.1, cadena(d));
        }
    }
}
fn codec_wav(n: u16) -> String {
    match n {
        1 => "PCM",
        2 => "ADPCM de Microsoft",
        3 => "PCM de coma flotante",
        6 => "A-law",
        7 => "µ-law",
        0x11 => "ADPCM IMA",
        0x50 => "MPEG capa 2",
        0x55 => "MP3",
        0xff => "AAC",
        0x161 => "WMA 2",
        0x162 => "WMA Pro",
        0x166 => "XMA2",
        0x2000 => "AC-3",
        0xffff => "Vorbis de Wwise",
        _ => return format!("0x{n:04x}"),
    }
    .into()
}
fn wav(b: &[u8], r: &mut Recurso) -> Res<()> {
    let g = b.starts_with(b"RIFX");
    let (d16, d32) = if g { (be16 as fn(&[u8], usize) -> Res<u16>, be32 as fn(&[u8], usize) -> Res<u32>) } else { (le16 as _, le32 as _) };
    let (mut bps, mut hecho, mut muestras) = (0, false, None);
    for (t, d, entero) in trozos(b, 12, g) {
        match t {
            b"fmt " => {
                let mut c = d16(d, 0)?;
                if c == 0xfffe {
                    // Extensible: el códec es el principio de un GUID.
                    c = d16(d, 24)?;
                }
                bps = d32(d, 8)?;
                audio(r, &codec_wav(c), d32(d, 4)?, d16(d, 2)? as u32, None);
                r.meta("bits por muestra", d16(d, 14)?);
                hecho = true;
            }
            b"fact" => muestras = d32(d, 0).ok(),
            b"data" => {
                if !entero {
                    r.nota("los datos de audio están truncados");
                }
                let hz: f64 = r.dato("frecuencia").and_then(|x| x.parse().ok()).unwrap_or(0.0);
                let pcm = matches!(r.dato("códec"), Some("PCM" | "PCM de coma flotante"));
                match muestras {
                    Some(n) if !pcm && hz > 0.0 && n > 0 => r.meta("duración", duracion(n as f64 / hz)),
                    _ if bps > 0 => r.meta("duración", duracion(d.len() as f64 / bps as f64)),
                    _ => {}
                }
            }
            b"LIST" if d.starts_with(b"INFO") => info_riff(d, r),
            b"smpl" if d32(d, 28)? > 0 => r.meta("bucle", format!("{} a {}", d32(d, 44)?, d32(d, 48)?)),
            _ => {}
        }
    }
    if hecho { Ok(()) } else { Err("falta la descripción del formato".into()) }
}

fn escribir_wav(canales: u16, hz: u32, bits: u16, datos: &[u8]) -> Vec<u8> {
    let marco = canales * bits.div_ceil(8);
    let mut v = b"RIFF".to_vec();
    v.extend((36 + datos.len() as u32).to_le_bytes());
    v.extend(b"WAVEfmt \x10\0\0\0\x01\0");
    v.extend(canales.to_le_bytes());
    v.extend(hz.to_le_bytes());
    v.extend((hz.saturating_mul(marco as u32)).to_le_bytes());
    v.extend(marco.to_le_bytes());
    v.extend(bits.to_le_bytes());
    v.extend(b"data");
    v.extend((datos.len() as u32).to_le_bytes());
    v.extend(datos);
    v
}
/// PCM con el byte alto primero, a WAV. En WAV, las muestras de 8 bits no llevan signo.
fn pcm_a_wav(r: &mut Recurso, canales: u16, hz: u32, bits: u16, d: &[u8], invertir: bool) {
    let n = bits.div_ceil(8) as usize;
    if !(1..=4).contains(&n) || canales == 0 || canales > 64 || d.len() > TOPE {
        return r.nota("no se convierte a WAV");
    }
    let v: Vec<u8> = match n {
        1 => d.iter().map(|x| x ^ 0x80).collect(),
        _ if invertir => d.chunks_exact(n).flat_map(|c| c.iter().rev()).copied().collect(),
        _ => d.to_vec(),
    };
    r.abierto("audio.wav", escribir_wav(canales, hz, n as u16 * 8, &v));
}
fn aiff(b: &[u8], r: &mut Recurso) -> Res<()> {
    let v = trozos(b, 12, true);
    let c = v.iter().find(|t| t.0 == b"COMM").ok_or("falta la descripción del formato")?.1;
    let (canales, marcos, bits) = (be16(c, 0)?, be32(c, 2)?, be16(c, 6)?);
    // La frecuencia va en coma flotante de 80 bits.
    let hz = (be64(c, 10)? as f64 * 2f64.powi((be16(c, 8)? & 0x7fff) as i32 - 16383 - 63)) as u32;
    let codec = if b.get(8..12) == Some(b"AIFC") { tramo(c, 18, 4)? } else { b"NONE" };
    audio(r, if matches!(codec, b"NONE" | b"sowt" | b"twos") { "PCM".into() } else { cadena(codec) }.as_str(), hz, canales as u32, (hz > 0).then(|| marcos as f64 / hz as f64));
    r.meta("bits por muestra", bits);
    for (t, d, _) in &v {
        match *t {
            b"NAME" => r.meta("título", cadena(d)),
            b"AUTH" => r.meta("artista", cadena(d)),
            _ => {}
        }
    }
    if let (Some(d), b"NONE" | b"sowt" | b"twos") = (v.iter().find(|t| t.0 == b"SSND"), codec) {
        let ini = 8 + bu(d.1, 0)?;
        pcm_a_wav(r, canales, hz, bits, d.1.get(ini..).ok_or("audio fuera del archivo")?, codec != b"sowt");
    }
    Ok(())
}
fn au(b: &[u8], r: &mut Recurso) -> Res<()> {
    let (ini, n, cod, hz, canales) = (bu(b, 4)?, bu(b, 8)?, be32(b, 12)?, be32(b, 16)?, be32(b, 20)?);
    let (nombre, bits) = match cod {
        1 => ("µ-law", 8),
        2..=5 => ("PCM", (cod - 1) * 8),
        6 => ("PCM de coma flotante", 32),
        7 => ("PCM de coma flotante", 64),
        27 => ("A-law", 8),
        _ => ("desconocido", 0),
    };
    let d = b.get(ini..).ok_or("audio fuera del archivo")?;
    let d = &d[..n.min(d.len())];
    let bps = hz as f64 * canales as f64 * bits as f64 / 8.0;
    audio(r, nombre, hz, canales, (bps > 0.0).then(|| d.len() as f64 / bps));
    if nombre == "PCM" {
        pcm_a_wav(r, canales as u16, hz, bits as u16, d, true);
    }
    Ok(())
}

/// Comentarios de Vorbis: los usan también FLAC, Opus y Theora.
fn comentarios(d: &[u8], r: &mut Recurso) -> Res<()> {
    r.meta("codificador", String::from_utf8_lossy(tramo(d, 4, lu(d, 0)?)?));
    let mut i = 4 + lu(d, 0)?;
    let n = lu(d, i)?;
    i += 4;
    for _ in 0..n.min(1000) {
        let t = String::from_utf8_lossy(tramo(d, i + 4, lu(d, i)?)?);
        i += 4 + lu(d, i)?;
        if let Some((k, v)) = t.split_once('=') {
            if k.eq_ignore_ascii_case("METADATA_BLOCK_PICTURE") {
                r.meta("carátula", "sí");
            } else {
                r.meta(etiqueta(k), v);
            }
        }
    }
    Ok(())
}
fn etiqueta(k: &str) -> String {
    match k.to_ascii_uppercase().as_str() {
        "TITLE" => "título".into(),
        "ARTIST" => "artista".into(),
        "ALBUM" => "álbum".into(),
        "DATE" | "YEAR" => "fecha".into(),
        "GENRE" => "género".into(),
        "COMMENT" | "DESCRIPTION" => "comentario".into(),
        "TRACKNUMBER" => "número de pista".into(),
        x => x.to_string(),
    }
}
fn info_flac(d: &[u8], r: &mut Recurso) -> Res<()> {
    let x = be64(d, 10)?;
    let (hz, canales, bits, n) = ((x >> 44) as u32, (x >> 41 & 7) as u32 + 1, (x >> 36 & 31) + 1, x & 0xf_ffff_ffff);
    audio(r, "FLAC", hz, canales, (hz > 0 && n > 0).then(|| n as f64 / hz as f64));
    r.meta("bits por muestra", bits);
    Ok(())
}
fn flac(b: &[u8], r: &mut Recurso) -> Res<()> {
    let mut i = 4;
    loop {
        let c = be32(b, i)?;
        let d = tramo(b, i + 4, (c & 0xff_ffff) as usize)?;
        match c >> 24 & 127 {
            0 => info_flac(d, r)?,
            4 => comentarios(d, r).unwrap_or_else(|e| r.nota(format!("comentarios: {e}"))),
            6 => {
                let t = bu(d, 4)?;
                let k = 8 + t + 4 + bu(d, 8 + t)? + 16;
                let p = tramo(d, k + 4, bu(d, k)?)?.to_vec();
                let e = if p.starts_with(b"\x89PNG") { "png" } else { "jpg" };
                r.abierto(format!("caratula_{}.{e}", r.abiertos.len() + 1), p);
            }
            _ => {}
        }
        if c >> 31 == 1 {
            return Ok(());
        }
        i += 4 + d.len();
    }
}

fn ogg(b: &[u8], r: &mut Recurso) -> Res<()> {
    // Por cada flujo: número, frecuencia de su reloj, muestras previas y última posición.
    let mut v: Vec<(u32, f64, u64, u64, &str)> = vec![];
    let mut paquetes: Vec<(u32, Vec<u8>, usize)> = vec![];
    let mut i = 0;
    let (mut video, mut reparto) = (false, 0u32);
    while tramo(b, i, 4).is_ok_and(|m| m == b"OggS") {
        let (pos, serie, n) = (le64(b, i + 6)?, le32(b, i + 14)?, u8e(b, i + 26)? as usize);
        let lazos = tramo(b, i + 27, n)?;
        let largo: usize = lazos.iter().map(|x| *x as usize).sum();
        let Ok(d) = tramo(b, i + 27 + n, largo) else {
            r.nota("Ogg truncado");
            break;
        };
        i += 27 + n + largo;
        // Los dos primeros paquetes de cada flujo: identificación y comentarios.
        let k = match paquetes.iter().position(|p| p.0 == serie) {
            Some(k) => k,
            None if paquetes.len() < 64 => {
                paquetes.push((serie, vec![], 0));
                paquetes.len() - 1
            }
            None => continue,
        };
        let mut q = 0;
        for l in lazos {
            if paquetes[k].2 >= 2 {
                break;
            }
            paquetes[k].1.extend(&d[q..q + *l as usize]);
            q += *l as usize;
            if *l < 255 {
                let p = std::mem::take(&mut paquetes[k].1);
                paquetes[k].2 += 1;
                if paquetes[k].2 == 1 {
                    v.push(cabecera_ogg(&p, serie, r, &mut video)?);
                    if let Some(k) = r.metadatos.iter().position(|m| m.0 == "bits de la posición") {
                        reparto = r.metadatos.remove(k).1.parse().unwrap_or(0);
                    }
                } else {
                    let c = match v.iter().find(|x| x.0 == serie).map_or("", |x| x.4) {
                        "Vorbis" | "Theora" => p.get(7..),
                        "Opus" => p.get(8..),
                        "FLAC" => p.get(4..),
                        _ => None,
                    };
                    if let Some(c) = c {
                        comentarios(c, r).unwrap_or_else(|e| r.nota(format!("comentarios: {e}")));
                    }
                }
            }
        }
        if let Some(f) = v.iter_mut().find(|x| x.0 == serie).filter(|_| pos != u64::MAX) {
            let pos = if f.4 == "Theora" { (pos >> reparto) + (pos & ((1 << reparto) - 1)) } else { pos };
            f.3 = f.3.max(pos);
        }
    }
    if v.is_empty() {
        return Err("sin flujos".into());
    }
    r.clase = if video { Clase::Video } else { Clase::Audio };
    let s = v.iter().filter(|f| f.1 > 0.0).map(|f| f.3.saturating_sub(f.2) as f64 / f.1).fold(0.0, f64::max);
    r.meta("duración", duracion(s));
    Ok(())
}
fn cabecera_ogg<'a>(p: &[u8], serie: u32, r: &mut Recurso, video: &mut bool) -> Res<(u32, f64, u64, u64, &'a str)> {
    Ok(if p.starts_with(b"\x01vorbis") {
        audio(r, "Vorbis", le32(p, 12)?, u8e(p, 11)? as u32, None);
        (serie, le32(p, 12)? as f64, 0, 0, "Vorbis")
    } else if p.starts_with(b"OpusHead") {
        // Opus siempre cuenta a 48 kHz.
        audio(r, "Opus", 48000, u8e(p, 9)? as u32, None);
        (serie, 48000.0, le16(p, 10)? as u64, 0, "Opus")
    } else if p.starts_with(b"\x7fFLAC") {
        info_flac(p.get(17..).ok_or("truncado")?, r)?;
        (serie, r.dato("frecuencia").and_then(|x| x.parse().ok()).unwrap_or(0.0), 0, 0, "FLAC")
    } else if p.starts_with(b"\x80theora") {
        *video = true;
        let (n, d) = (be32(p, 22)?, be32(p, 26)?);
        r.meta("códec de vídeo", "Theora");
        r.meta("ancho", be32(p, 13)? & 0xff_ffff);
        r.meta("alto", be32(p, 16)? & 0xff_ffff);
        r.meta("fotogramas por segundo", format!("{:.3}", n as f64 / d.max(1) as f64));
        // La posición de Theora se reparte entre el último fotograma clave y los que lo siguen.
        r.meta("bits de la posición", be16(p, 40)? >> 5 & 31);
        (serie, n as f64 / d.max(1) as f64, 0, 0, "Theora")
    } else {
        r.meta("flujo", format!("desconocido {:?}", String::from_utf8_lossy(&p[..p.len().min(8)])));
        (serie, 0.0, 0, 0, "")
    })
}

/// Cabecera de un marco MPEG: (capa, kb/s, Hz, canales, bytes, muestras).
fn marco(b: &[u8], i: usize) -> Option<(u32, u32, u32, u32, usize, u32)> {
    let h = be32(b, i).ok()?;
    let (v, capa, kb, hz) = (h >> 19 & 3, 4 - (h >> 17 & 3), (h >> 12 & 15) as usize, (h >> 10 & 3) as usize);
    if h >> 21 != 0x7ff || v == 1 || capa == 4 || kb == 0 || kb == 15 || hz == 3 {
        return None;
    }
    const T: [[u16; 14]; 5] = [
        [32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448],
        [32, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384],
        [32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320],
        [32, 48, 56, 64, 80, 96, 112, 128, 144, 160, 176, 192, 224, 256],
        [8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160],
    ];
    let uno = v == 3;
    let kbs = T[if uno { capa as usize - 1 } else if capa == 1 { 3 } else { 4 }][kb - 1] as u32;
    let f = [44100, 48000, 32000][hz] >> match v { 3 => 0, 2 => 1, _ => 2 };
    let relleno = h >> 9 & 1;
    let (n, muestras) = match (capa, uno) {
        (1, _) => ((12000 * kbs / f + relleno) * 4, 384),
        (3, false) => (72000 * kbs / f + relleno, 576),
        _ => (144_000 * kbs / f + relleno, 1152),
    };
    Some((capa, kbs, f, if h >> 6 & 3 == 3 { 1 } else { 2 }, n as usize, muestras))
}
/// Primer marco cuyo siguiente también es válido.
fn primer_mp3(b: &[u8], i: usize) -> Option<(u32, u32, u32, u32, usize, u32)> {
    let m = marco(b, i)?;
    let s = marco(b, i + m.4)?;
    (s.0 == m.0 && s.2 == m.2).then_some(m)
}
fn mp3(b: &[u8], r: &mut Recurso) -> Res<()> {
    let mut i = 0;
    if b.starts_with(b"ID3") {
        let n = |i: usize| -> Res<usize> { Ok(tramo(b, i, 4)?.iter().fold(0, |a, x| a << 7 | (*x & 127) as usize)) };
        let fin = 10 + n(6)?;
        let v = b[3];
        i = 10;
        while v >= 3 && i + 10 < fin.min(b.len()) && b[i].is_ascii_uppercase() {
            let l = if v == 4 { n(i + 4)? } else { bu(b, i + 4)? };
            let Ok(d) = tramo(b, i + 10, l) else { break };
            let t = &b[i..i + 4];
            if t[0] == b'T' && t != b"TXXX" && !d.is_empty() {
                let nombre = match t {
                    b"TIT2" => "título",
                    b"TPE1" => "artista",
                    b"TALB" => "álbum",
                    b"TYER" | b"TDRC" => "fecha",
                    b"TRCK" => "número de pista",
                    b"TCON" => "género",
                    b"TSSE" => "codificador",
                    _ => "",
                };
                let x = match d[0] {
                    0 => d[1..].iter().take_while(|c| **c != 0).map(|c| *c as char).collect(),
                    1 if d.get(1..3) == Some(b"\xfe\xff") => String::from_utf16_lossy(&d[3..].as_chunks::<2>().0.iter().map(|c| u16::from_be_bytes([c[0], c[1]])).collect::<Vec<_>>()),
                    1 => utf16le(d.get(3..).unwrap_or_default()),
                    2 => String::from_utf16_lossy(&d[1..].as_chunks::<2>().0.iter().map(|c| u16::from_be_bytes([c[0], c[1]])).collect::<Vec<_>>()),
                    _ => cadena(&d[1..]),
                };
                r.meta(if nombre.is_empty() { cadena(t) } else { nombre.into() }, x.trim_end_matches('\0'));
            } else if t == b"APIC" {
                r.meta("carátula", "sí");
            }
            i += 10 + l;
        }
        i = fin;
    }
    // Puede haber relleno entre la etiqueta y el audio.
    let ini = (i..b.len().min(i.saturating_add(65536))).find(|i| primer_mp3(b, *i).is_some()).ok_or("no se encontró audio MPEG")?;
    let m = marco(b, ini).ok_or("no se encontró audio MPEG")?;
    let (mut p, mut muestras, mut bytes, mut marcos) = (ini, 0u64, 0u64, 0u64);
    // El primer marco puede ser un índice sin sonido (Xing, Info o VBRI).
    let cab = tramo(b, ini, m.4.min(200))?;
    if [&b"Xing"[..], b"Info", b"VBRI"].iter().any(|t| cab.windows(4).any(|w| w == *t)) {
        p += m.4;
    }
    while let Some(x) = marco(b, p).filter(|x| x.0 == m.0 && x.2 == m.2) {
        muestras += x.5 as u64;
        bytes += x.4 as u64;
        marcos += 1;
        p += x.4;
    }
    let s = muestras as f64 / m.2 as f64;
    audio(r, &format!("MPEG capa {}", m.0), m.2, m.3, Some(s));
    if marcos > 0 {
        r.meta("kb/s", format!("{:.0}", bytes as f64 * 8.0 / s / 1000.0));
    }
    Ok(())
}
/// Marco ADTS: (Hz, canales, bytes).
fn adts(b: &[u8], i: usize) -> Option<(u32, u32, usize)> {
    let c = b.get(i..i + 7)?;
    if c[0] != 0xff || c[1] & 0xf6 != 0xf0 {
        return None;
    }
    let hz = *[96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050, 16000, 12000, 11025, 8000, 7350].get((c[2] >> 2 & 15) as usize)?;
    let n = ((c[3] & 3) as usize) << 11 | (c[4] as usize) << 3 | (c[5] >> 5) as usize;
    (n > 7).then_some((hz, ((c[2] & 1) << 2 | c[3] >> 6) as u32, n))
}
fn aac(b: &[u8], r: &mut Recurso) -> Res<()> {
    let a = adts(b, 0).ok_or("no es ADTS")?;
    let (mut i, mut n) = (0, 0u64);
    while let Some(x) = adts(b, i) {
        i += x.2;
        n += 1;
    }
    audio(r, "AAC", a.0, a.1, Some(n as f64 * 1024.0 / a.0 as f64));
    Ok(())
}

fn midi(b: &[u8], r: &mut Recurso) -> Res<()> {
    let (tipo, pistas, div) = (be16(b, 8)?, be16(b, 10)?, be16(b, 12)?);
    r.meta("formato MIDI", tipo);
    r.meta("pistas", pistas);
    // Cambios de tempo de todas las pistas, para convertir pulsos en segundos.
    let (mut tempos, mut fin, mut notas) = (vec![(0u64, 500_000u32)], 0u64, 0u64);
    for (t, d, _) in trozos_midi(b) {
        if t != b"MTrk" {
            continue;
        }
        let (mut i, mut ahora, mut estado) = (0, 0u64, 0u8);
        let var = |i: &mut usize| -> Option<u64> {
            let mut v = 0u64;
            for _ in 0..4 {
                let x = *d.get(*i)?;
                *i += 1;
                v = v << 7 | (x & 127) as u64;
                if x < 128 {
                    return Some(v);
                }
            }
            None
        };
        while let Some(dt) = var(&mut i) {
            ahora += dt;
            let Some(&x) = d.get(i) else { break };
            if x >= 128 {
                estado = x;
                i += 1;
            }
            match estado {
                0xff => {
                    let Some(&k) = d.get(i) else { break };
                    i += 1;
                    let Some(n) = var(&mut i) else { break };
                    let Ok(e) = tramo(d, i, n as usize) else { break };
                    match k {
                        3 => r.meta("nombre de pista", String::from_utf8_lossy(e)),
                        2 => r.meta("derechos", String::from_utf8_lossy(e)),
                        0x51 if e.len() == 3 => tempos.push((ahora, (e[0] as u32) << 16 | (e[1] as u32) << 8 | e[2] as u32)),
                        _ => {}
                    }
                    i += n as usize;
                    if k == 0x2f {
                        break;
                    }
                }
                0xf0 | 0xf7 => {
                    let Some(n) = var(&mut i) else { break };
                    i = i.saturating_add(n as usize);
                }
                0x80..=0xef => {
                    if estado >> 4 == 9 && d.get(i + 1).is_some_and(|v| *v > 0) {
                        notas += 1;
                    }
                    i += if matches!(estado >> 4, 12 | 13) { 1 } else { 2 };
                }
                _ => break,
            }
        }
        fin = fin.max(ahora);
    }
    r.meta("notas", notas);
    if div & 0x8000 == 0 && div > 0 {
        tempos.sort_by_key(|t| t.0);
        let mut us = 0.0;
        for (k, t) in tempos.iter().enumerate() {
            let h = tempos.get(k + 1).map_or(fin, |x| x.0).min(fin);
            us += h.saturating_sub(t.0) as f64 * t.1 as f64 / div as f64;
        }
        r.meta("duración", duracion(us / 1e6));
    }
    Ok(())
}
/// Como `trozos`, pero sin relleno a tamaño par.
fn trozos_midi(b: &[u8]) -> Vec<(&[u8], &[u8], bool)> {
    let (mut v, mut i) = (vec![], 0usize);
    while let (Ok(t), Ok(n)) = (tramo(b, i, 4), bu(b, i + 4)) {
        let fin = (i + 8).saturating_add(n).min(b.len());
        v.push((t, &b[i + 8..fin], true));
        i = fin;
    }
    v
}

fn modulo(b: &[u8], r: &mut Recurso, pos: usize, largo: usize) -> Res<()> {
    r.meta("título", cadena(tramo(b, pos, largo)?).trim());
    if b.starts_with(b"Ext") {
        r.meta("canales", le16(b, 68)?);
        r.meta("patrones", le16(b, 70)?);
        r.meta("instrumentos", le16(b, 72)?);
    } else {
        r.meta("instrumentos", le16(b, 34)?);
        r.meta("patrones", if b.starts_with(b"IMPM") { le16(b, 38)? } else { le16(b, 36)? });
    }
    Ok(())
}

fn nombre_codec(c: &[u8]) -> String {
    match c {
        b"avc1" | b"avc3" | b"H264" | b"h264" | b"X264" => "H.264".into(),
        b"hvc1" | b"hev1" | b"HEVC" => "H.265".into(),
        b"av01" | b"AV01" => "AV1".into(),
        b"vp08" | b"VP80" => "VP8".into(),
        b"vp09" | b"VP90" => "VP9".into(),
        b"mp4v" | b"XVID" | b"DIVX" | b"FMP4" => "MPEG-4 parte 2".into(),
        b"mp4a" => "AAC".into(),
        b"MJPG" | b"jpeg" => "Motion JPEG".into(),
        b"Opus" => "Opus".into(),
        b"fLaC" => "FLAC".into(),
        b"alac" => "ALAC".into(),
        b"ac-3" => "AC-3".into(),
        b".mp3" => "MP3".into(),
        b"apch" | b"apcn" | b"apcs" | b"apco" | b"ap4h" => "ProRes".into(),
        _ => cadena(c),
    }
}

fn mp4(b: &[u8], r: &mut Recurso) -> Res<()> {
    if b.get(4..8) == Some(b"ftyp") {
        r.meta("marca", cadena(tramo(b, 8, 4)?).trim());
    }
    let moov = caja(b, &[b"moov"]).ok_or("falta la caja «moov»: archivo incompleto")?;
    // Escala y duración, en 32 o 64 bits según la versión.
    let tiempo = |d: &[u8]| -> Res<(f64, f64)> {
        let (e, t) = if u8e(d, 0)? == 1 { (be32(d, 20)?, be64(d, 24)?) } else { (be32(d, 12)?, be32(d, 16)? as u64) };
        Ok((e as f64, t as f64 / e.max(1) as f64))
    };
    if let Some(m) = caja(moov, &[b"mvhd"]) {
        r.meta("duración", duracion(tiempo(m)?.1));
    }
    let (mut hay_video, mut k) = (false, 0);
    for (_, t) in cajas(moov).into_iter().filter(|c| &c.0 == b"trak") {
        k += 1;
        let Some(mdia) = caja(t, &[b"mdia"]) else { continue };
        let tipo = caja(mdia, &[b"hdlr"]).and_then(|h| h.get(8..12)).unwrap_or(b"????");
        let stsd = caja(mdia, &[b"minf", b"stbl", b"stsd"]).and_then(|s| cajas(s.get(8..)?).into_iter().next());
        let Some((codec, e)) = stsd else { continue };
        match tipo {
            b"vide" => {
                hay_video = true;
                let stts = caja(mdia, &[b"minf", b"stbl", b"stts"]);
                let marcos: u64 = stts.map_or(0, |s| s.get(8..).unwrap_or_default().as_chunks::<8>().0.iter().map(|c| be32(c, 0).unwrap_or(0) as u64).sum());
                let s = caja(mdia, &[b"mdhd"]).map(tiempo).transpose()?.map_or(0.0, |t| t.1);
                let fps = if s > 0.0 { format!(", {:.3} fotogramas/s", marcos as f64 / s) } else { String::new() };
                r.meta(format!("pista {k}"), format!("vídeo {}, {}x{}{fps}", nombre_codec(&codec), be16(e, 24)?, be16(e, 26)?));
            }
            b"soun" => r.meta(format!("pista {k}"), format!("audio {}, {} Hz, {} canales", nombre_codec(&codec), be32(e, 24)? >> 16, be16(e, 16)?)),
            x => r.meta(format!("pista {k}"), format!("{} {}", cadena(x), cadena(&codec))),
        }
    }
    if !hay_video {
        r.clase = Clase::Audio;
    }
    let lista = caja(moov, &[b"udta", b"meta"]).and_then(|m| if m.get(4..8) == Some(b"hdlr") { Some(m) } else { m.get(4..) }).and_then(|m| caja(m, &[b"ilst"]));
    for (t, d) in lista.map(cajas).unwrap_or_default() {
        let n = match &t {
            b"\xa9nam" => "título",
            b"\xa9ART" => "artista",
            b"\xa9alb" => "álbum",
            b"\xa9day" => "fecha",
            b"\xa9too" => "codificador",
            b"\xa9cmt" => "comentario",
            _ => continue,
        };
        if let Some(v) = caja(d, &[b"data"]).and_then(|v| v.get(8..)) {
            r.meta(n, String::from_utf8_lossy(v));
        }
    }
    Ok(())
}

/// Elemento EBML: (identificador, principio de los datos, fin).
fn ebml(b: &[u8], i: usize, fin: usize) -> Option<(u32, usize, usize)> {
    let c = *b.get(i)?;
    let n = c.leading_zeros() as usize + 1;
    if n > 4 || i + n >= fin {
        return None;
    }
    let id = b[i..i + n].iter().fold(0, |a, x| a << 8 | *x as u32);
    let i = i + n;
    let c = *b.get(i)?;
    let n = c.leading_zeros() as usize + 1;
    if n > 8 || i + n > fin {
        return None;
    }
    let v = b[i + 1..i + n].iter().fold((c as u64) & ((1u64 << (8 - n)) - 1), |a, x| a << 8 | *x as u64);
    let i = i + n;
    // Todo unos: tamaño desconocido, hasta el final.
    let z = if v == (1u64 << (7 * n)) - 1 { fin } else { i.saturating_add(usize::try_from(v).ok()?).min(fin) };
    Some((id, i, z))
}
fn elementos(b: &[u8], mut i: usize, fin: usize) -> Vec<(u32, usize, usize)> {
    let mut v = vec![];
    while let Some(e) = ebml(b, i, fin) {
        i = e.2;
        v.push(e);
    }
    v
}
fn matroska(b: &[u8], r: &mut Recurso) -> Res<()> {
    let ent = |e: &(u32, usize, usize)| b[e.1..e.2].iter().take(8).fold(0u64, |a, x| a << 8 | *x as u64);
    let real = |e: &(u32, usize, usize)| if e.2 - e.1 == 8 { bef64(b, e.1) } else { bef32(b, e.1).map(|x| x as f64) };
    let txt = |e: &(u32, usize, usize)| cadena(&b[e.1..e.2]);
    let cab = ebml(b, 0, b.len()).ok_or("cabecera dañada")?;
    if let Some(d) = elementos(b, cab.1, cab.2).iter().find(|e| e.0 == 0x4282) {
        r.meta("tipo", txt(d));
    }
    let seg = ebml(b, cab.2, b.len()).filter(|s| s.0 == 0x1853_8067).ok_or("falta el segmento")?;
    let (mut video, mut escala, mut dur) = (false, 1_000_000u64, 0.0);
    for e in elementos(b, seg.1, seg.2) {
        match e.0 {
            0x1549_a966 => {
                for x in elementos(b, e.1, e.2) {
                    match x.0 {
                        0x2a_d7b1 => escala = ent(&x),
                        0x4489 => dur = real(&x)?,
                        0x7ba9 => r.meta("título", txt(&x)),
                        0x5741 => r.meta("codificador", txt(&x)),
                        _ => {}
                    }
                }
                if dur > 0.0 {
                    r.meta("duración", duracion(dur * escala as f64 / 1e9));
                }
            }
            0x1654_ae6b => {
                for (k, p) in elementos(b, e.1, e.2).iter().filter(|p| p.0 == 0xae).enumerate() {
                    let (mut codec, mut t, mut extra) = (String::new(), 0, String::new());
                    for x in elementos(b, p.1, p.2) {
                        match x.0 {
                            0x86 => codec = txt(&x),
                            0x83 => t = ent(&x),
                            0xe0 => {
                                let v = elementos(b, x.1, x.2);
                                let n = |id| v.iter().find(|e| e.0 == id).map_or(0, ent);
                                extra = format!(", {}x{}", n(0xb0), n(0xba));
                            }
                            0xe1 => {
                                let v = elementos(b, x.1, x.2);
                                let hz = v.iter().find(|e| e.0 == 0xb5).map(real).transpose()?.unwrap_or(8000.0);
                                extra = format!(", {hz} Hz, {} canales", v.iter().find(|e| e.0 == 0x9f).map_or(1, ent));
                            }
                            _ => {}
                        }
                    }
                    let tipo = match t {
                        1 => "vídeo",
                        2 => "audio",
                        17 => "subtítulos",
                        _ => "otra",
                    };
                    video |= t == 1;
                    r.meta(format!("pista {}", k + 1), format!("{tipo} {codec}{extra}"));
                }
            }
            0x1043_a770 => r.meta("capítulos", "sí"),
            0x1941_a469 => {
                for a in elementos(b, e.1, e.2) {
                    let v = elementos(b, a.1, a.2);
                    if let (Some(n), Some(d)) = (v.iter().find(|x| x.0 == 0x466e), v.iter().find(|x| x.0 == 0x465c)) {
                        r.meta("adjunto", txt(n));
                        r.abierto(format!("adjuntos/{}", nombre_seguro(&txt(n))), &b[d.1..d.2]);
                    }
                }
            }
            _ => {}
        }
    }
    if !video {
        r.clase = Clase::Audio;
    }
    Ok(())
}

fn avi(b: &[u8], r: &mut Recurso) -> Res<()> {
    let v = trozos(b, 12, false);
    let h = v.iter().find(|t| t.0 == b"LIST" && t.1.starts_with(b"hdrl")).ok_or("falta la cabecera")?.1;
    let (mut k, mut largo) = (0, 0.0f64);
    for (t, d, _) in trozos(h, 4, false) {
        if t == b"avih" {
            largo = le32(d, 0)? as f64 * le32(d, 16)? as f64 / 1e6;
        } else if t == b"LIST" && d.starts_with(b"strl") {
            k += 1;
            let p = trozos(d, 4, false);
            let (Some(sh), Some(sf)) = (p.iter().find(|x| x.0 == b"strh"), p.iter().find(|x| x.0 == b"strf")) else { continue };
            let desc = match tramo(sh.1, 0, 4)? {
                b"vids" => format!("vídeo {}, {}x{}, {:.3} fotogramas/s", nombre_codec(tramo(sf.1, 16, 4)?), le32(sf.1, 4)?, (le32(sf.1, 8)? as i32).unsigned_abs(), le32(sh.1, 24)? as f64 / le32(sh.1, 20)?.max(1) as f64),
                b"auds" => format!("audio {}, {} Hz, {} canales", codec_wav(le16(sf.1, 0)?), le32(sf.1, 4)?, le16(sf.1, 2)?),
                x => cadena(x),
            };
            r.meta(format!("pista {k}"), desc);
            largo = largo.max(le32(sh.1, 32)? as f64 * le32(sh.1, 20)? as f64 / le32(sh.1, 24)?.max(1) as f64);
        }
    }
    r.meta("duración", duracion(largo));
    v.iter().filter(|t| t.0 == b"LIST" && t.1.starts_with(b"INFO")).for_each(|t| info_riff(t.1, r));
    Ok(())
}

fn flv(b: &[u8], r: &mut Recurso) -> Res<()> {
    let m = u8e(b, 4)?;
    r.meta("audio", if m & 4 != 0 { "sí" } else { "no" });
    r.meta("vídeo", if m & 1 != 0 { "sí" } else { "no" });
    let (mut i, mut fin) = (bu(b, 5)? + 4, 0);
    let (mut va, mut vv) = (false, false);
    while let (Ok(c), Ok(ts)) = (be32(b, i), be32(b, i + 4)) {
        let (tipo, n) = (c >> 24 & 31, (c & 0xff_ffff) as usize);
        let ms = ts >> 8 | (ts & 0xff) << 24;
        let Ok(d) = tramo(b, i + 11, n) else { break };
        fin = fin.max(ms);
        if tipo == 18 {
            // Números del objeto «onMetaData»: clave, tipo 0 y coma flotante de 64 bits.
            for (c, n) in [(&b"\0\x05width\0"[..], "ancho"), (b"\0\x06height\0", "alto"), (b"\0\x0faudiosamplerate\0", "frecuencia"), (b"\0\x09framerate\0", "fotogramas por segundo")] {
                if let Some(x) = d.windows(c.len()).position(|w| w == c).and_then(|p| bef64(d, p + c.len()).ok()) {
                    r.meta(n, x);
                }
            }
        }
        if tipo == 8 && !va && !d.is_empty() {
            va = true;
            r.meta("códec de audio", match d[0] >> 4 { 2 => "MP3", 10 => "AAC", 11 => "Speex", 1 => "ADPCM", 0 | 3 => "PCM", _ => "otro" });
        }
        if tipo == 9 && !vv && !d.is_empty() {
            vv = true;
            r.meta("códec de vídeo", match d[0] & 15 { 2 => "H.263 de Sorenson", 4 | 5 => "VP6", 7 => "H.264", 12 => "H.265", _ => "otro" });
        }
        i += 15 + n;
    }
    r.meta("duración", duracion(fin as f64 / 1000.0));
    Ok(())
}

fn asf(b: &[u8], r: &mut Recurso) -> Res<()> {
    let fin = us(le64(b, 16)?)?.min(b.len());
    let (mut i, mut video, mut k) = (30, false, 0);
    while let (Ok(g), Ok(n)) = (le32(b, i), le64(b, i + 16).and_then(us)) {
        if n < 24 || i >= fin {
            break;
        }
        let d = b.get(i + 24..i.saturating_add(n).min(b.len())).unwrap_or_default();
        match g {
            0x8cab_dca1 => r.meta("duración", duracion((le64(d, 40)? as f64 / 1e7) - le64(d, 56)? as f64 / 1000.0)),
            0xb7dc_0791 => {
                k += 1;
                if le32(d, 0)? == 0xbc19_efc0 {
                    video = true;
                    r.meta(format!("pista {k}"), format!("vídeo {}, {}x{}", nombre_codec(tramo(d, 54 + 11 + 16, 4)?), le32(d, 54)?, le32(d, 58)?));
                } else {
                    r.meta(format!("pista {k}"), format!("audio {}, {} Hz, {} canales", codec_wav(le16(d, 54)?), le32(d, 58)?, le16(d, 56)?));
                }
            }
            0x75b2_2633 => {
                let mut p = 10;
                for (q, n) in ["título", "artista", "derechos", "comentario"].iter().enumerate() {
                    let l = le16(d, q * 2)? as usize;
                    let t = utf16le(tramo(d, p, l)?);
                    let t = t.trim_end_matches('\0');
                    if !t.is_empty() {
                        r.meta(*n, t);
                    }
                    p += l;
                }
            }
            _ => {}
        }
        i += n;
    }
    if !video {
        r.clase = Clase::Audio;
    }
    Ok(())
}

/// Principios de paquete de audio o vídeo con cabecera de MPEG-2.
fn memchr_pes(b: &[u8]) -> impl Iterator<Item = usize> {
    b.windows(7).enumerate().filter(|(_, w)| w[..3] == [0, 0, 1] && (0xc0..=0xef).contains(&w[3]) && w[6] & 0xc0 == 0x80).map(|x| x.0)
}
/// MPEG de programa o de transporte: tipos de flujo declarados.
fn flujo(b: &[u8], r: &mut Recurso, tipo: &str) -> Res<()> {
    r.meta("flujo", tipo);
    // Marcas de tiempo de las cabeceras PES, a 90 kHz.
    let (mut min, mut max) = (u64::MAX, 0);
    for i in memchr_pes(b) {
        let Some(c) = b.get(i + 7..i + 14).filter(|c| c[0] & 0x80 != 0) else { continue };
        let t = (c[2] as u64 >> 1 & 7) << 30 | (c[3] as u64) << 22 | (c[4] as u64 >> 1) << 15 | (c[5] as u64) << 7 | c[6] as u64 >> 1;
        (min, max) = (min.min(t), max.max(t));
    }
    if max > min {
        r.meta("duración aproximada", duracion((max - min) as f64 / 90000.0));
    }
    // Tamaño de imagen de la primera cabecera de secuencia de MPEG-1 o 2.
    let z = &b[..b.len().min(1 << 20)];
    if let Some(i) = z.windows(4).position(|w| w == [0, 0, 1, 0xb3]) {
        let x = be32(b, i + 4)?;
        r.meta("ancho", x >> 20);
        r.meta("alto", x >> 8 & 0xfff);
    }
    if tipo == "programa" {
        r.meta("versión de MPEG", if u8e(b, 4)? >> 6 == 1 { 2 } else { 1 });
        return Ok(());
    }
    let mut pmt = None;
    for p in b.as_chunks::<188>().0.iter().take(100_000) {
        let pid = be16(p, 1)? & 0x1fff;
        if p[0] != 0x47 || p[1] & 0x40 == 0 || p[3] & 0x10 == 0 || (pid != 0 && Some(pid) != pmt) {
            continue;
        }
        let mut i = 4 + if p[3] & 0x20 != 0 { 1 + p[4] as usize } else { 0 };
        i += 1 + u8e(p, i)? as usize;
        let fin = (i + 3 + (be16(p, i + 1)? & 0xfff) as usize).min(188).saturating_sub(4);
        if pid == 0 {
            let mut k = i + 8;
            while k + 4 <= fin {
                if be16(p, k)? != 0 {
                    pmt = Some(be16(p, k + 2)? & 0x1fff);
                    break;
                }
                k += 4;
            }
        } else {
            let mut k = i + 12 + (be16(p, i + 10)? & 0xfff) as usize;
            while k + 5 <= fin {
                let n = match p[k] {
                    1 | 2 => "vídeo MPEG-1/2",
                    3 | 4 => "audio MPEG",
                    0x0f | 0x11 => "audio AAC",
                    0x1b => "vídeo H.264",
                    0x24 => "vídeo H.265",
                    0x81 => "audio AC-3",
                    _ => "otro",
                };
                r.meta("pista", n);
                k += 5 + (be16(p, k + 3)? & 0xfff) as usize;
            }
            return Ok(());
        }
    }
    r.nota("no se encontró la tabla de programas");
    Ok(())
}
