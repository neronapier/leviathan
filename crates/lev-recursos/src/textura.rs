//! Texturas comprimidas: contenedores DDS, KTX, KTX2, PVR, ASTC y PKM, y sus formatos de píxel.
use crate::util::*;
use crate::{Clase, Formato, Recurso};
use texture2ddecoder as t2;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Pixel {
    Bc1,
    Bc2,
    Bc3,
    Bc4,
    Bc5,
    Bc6h { signo: bool },
    Bc7,
    Etc1,
    Etc2,
    Etc2A1,
    Etc2A8,
    EacR { signo: bool },
    EacRg { signo: bool },
    Astc(u8, u8),
    Pvrtc2,
    Pvrtc4,
    /// Sin comprimir: tipo de canal y destino (0 a 3: R, G, B, A; 4: gris) de cada uno en memoria.
    Plano(Canal, &'static [u8]),
    /// Empaquetado en 16 bits: (desplazamiento, bits) de R, G, B y A.
    P16([(u8, u8); 4]),
    /// Empaquetado en 32 bits.
    P32([(u8, u8); 4]),
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Canal {
    U8,
    U16,
    F16,
    F32,
}
use Pixel::*;

pub const RGBA8: Pixel = Plano(Canal::U8, &[0, 1, 2, 3]);
pub const BGRA8: Pixel = Plano(Canal::U8, &[2, 1, 0, 3]);
pub const RGB565: Pixel = P16([(11, 5), (5, 6), (0, 5), (0, 0)]);

impl Pixel {
    /// Tamaño del bloque en píxeles y en bytes.
    pub fn bloque(self) -> (usize, usize, usize) {
        match self {
            Bc1 | Bc4 | Etc1 | Etc2 | Etc2A1 | EacR { .. } => (4, 4, 8),
            Bc2 | Bc3 | Bc5 | Bc6h { .. } | Bc7 | Etc2A8 | EacRg { .. } => (4, 4, 16),
            Astc(a, h) => (a as usize, h as usize, 16),
            Pvrtc2 => (8, 4, 8),
            Pvrtc4 => (4, 4, 8),
            Plano(c, v) => (1, 1, v.len() * match c { Canal::U8 => 1, Canal::U16 | Canal::F16 => 2, Canal::F32 => 4 }),
            P16(_) => (1, 1, 2),
            P32(_) => (1, 1, 4),
        }
    }
    /// Bytes de una imagen.
    pub fn tamano(self, ancho: usize, alto: usize) -> Res<usize> {
        let (a, h, n) = self.bloque();
        let (mut x, mut y) = (ancho.div_ceil(a), alto.div_ceil(h));
        if matches!(self, Pvrtc2 | Pvrtc4) {
            (x, y) = (x.max(2), y.max(2));
        }
        x.checked_mul(y).and_then(|k| k.checked_mul(n)).ok_or_else(|| "dimensiones imposibles".into())
    }
}

fn mitad(h: u16) -> f32 {
    let (s, e, m) = ((h >> 15) as u32, (h >> 10 & 31) as u32, (h & 1023) as u32);
    let v = match e {
        0 => m as f32 / 16_777_216.0,
        31 => return if m > 0 { 0.0 } else if s == 1 { f32::NEG_INFINITY } else { f32::INFINITY },
        _ => f32::from_bits((e + 112) << 23 | m << 13),
    };
    if s == 1 { -v } else { v }
}
fn a8(x: f32) -> u8 {
    (x.clamp(0.0, 1.0) * 255.0).round() as u8
}

/// Imagen en RGBA de 8 bits. Las de coma flotante se recortan a 0..1.
pub fn decodificar(f: Pixel, ancho: usize, alto: usize, datos: &[u8]) -> Res<Vec<u8>> {
    let puntos = ancho.checked_mul(alto).filter(|n| *n > 0 && *n <= TOPE / 4).ok_or("dimensiones imposibles")?;
    let d = tramo(datos, 0, f.tamano(ancho, alto)?).map_err(|_| "faltan datos de la imagen")?;
    let expandir = |v: u32, (pos, n): (u8, u8)| if n == 0 { 255 } else { ((v >> pos & ((1 << n) - 1)) * 255 / ((1u32 << n) - 1)) as u8 };
    let mut s = vec![255u8; puntos * 4];
    match f {
        Plano(c, orden) => {
            let paso = f.bloque().2;
            for (e, p) in d.chunks_exact(paso).zip(s.chunks_exact_mut(4)) {
                // Los canales de color que faltan valen cero.
                if orden[0] != 4 {
                    p[..3].fill(0);
                }
                for (k, o) in orden.iter().enumerate() {
                    let x = match c {
                        Canal::U8 => e[k],
                        Canal::U16 => e[k * 2 + 1],
                        Canal::F16 => a8(mitad(u16::from_le_bytes([e[k * 2], e[k * 2 + 1]]))),
                        Canal::F32 => a8(lef32(e, k * 4)?),
                    };
                    if *o == 4 { p[..3].fill(x) } else { p[*o as usize] = x }
                }
            }
            return Ok(s);
        }
        P16(m) => {
            for (e, p) in d.as_chunks::<2>().0.iter().zip(s.chunks_exact_mut(4)) {
                let v = u16::from_le_bytes([e[0], e[1]]) as u32;
                p.copy_from_slice(&m.map(|c| expandir(v, c)));
            }
            return Ok(s);
        }
        P32(m) => {
            for (e, p) in d.as_chunks::<4>().0.iter().zip(s.chunks_exact_mut(4)) {
                let v = u32::from_le_bytes([e[0], e[1], e[2], e[3]]);
                p.copy_from_slice(&m.map(|c| expandir(v, c)));
            }
            return Ok(s);
        }
        Bc1 | Bc2 | Bc3 | Bc4 | Bc5 => {
            bloques(f, ancho, d, &mut s);
            return Ok(s);
        }
        Bc6h { signo } => {
            let (t, x4) = (crate::bc6::Tabla::nueva(), ancho.div_ceil(4));
            for (k, b) in d.as_chunks::<16>().0.iter().enumerate() {
                for (i, c) in t.bloque(b, signo).iter().enumerate() {
                    let (x, y) = (k % x4 * 4 + i % 4, k / x4 * 4 + i / 4);
                    if x < ancho && y < alto {
                        let q = (y * ancho + x) * 4;
                        s[q..q + 3].copy_from_slice(&c.map(|h| a8(mitad(h))));
                    }
                }
            }
            return Ok(s);
        }
        _ => {}
    }
    let mut v = vec![0u32; puntos];
    let i = &mut v[..];
    match f {
        Bc7 => t2::decode_bc7(d, ancho, alto, i),
        Etc1 => t2::decode_etc1(d, ancho, alto, i),
        Etc2 => t2::decode_etc2_rgb(d, ancho, alto, i),
        Etc2A1 => t2::decode_etc2_rgba1(d, ancho, alto, i),
        Etc2A8 => t2::decode_etc2_rgba8(d, ancho, alto, i),
        EacR { signo: false } => t2::decode_eacr(d, ancho, alto, i),
        EacR { signo: true } => t2::decode_eacr_signed(d, ancho, alto, i),
        EacRg { signo: false } => t2::decode_eacrg(d, ancho, alto, i),
        EacRg { signo: true } => t2::decode_eacrg_signed(d, ancho, alto, i),
        Astc(a, h) => t2::decode_astc(d, ancho, alto, a as usize, h as usize, i),
        Pvrtc2 => t2::decode_pvrtc_2bpp(d, ancho, alto, i),
        Pvrtc4 => t2::decode_pvrtc_4bpp(d, ancho, alto, i),
        Bc1 | Bc2 | Bc3 | Bc4 | Bc5 | Bc6h { .. } | Plano(..) | P16(_) | P32(_) => Ok(()),
    }?;
    bgra(&v, &mut s);
    Ok(s)
}
/// BC1 a BC5. En BC2 y BC3 el bloque de color nunca usa el modo de tres colores.
fn bloques(f: Pixel, ancho: usize, d: &[u8], s: &mut [u8]) {
    let (n, x4) = (f.bloque().2, ancho.div_ceil(4));
    for (k, b) in d.chunks_exact(n).enumerate() {
        let mut p = [[0u8, 0, 0, 255]; 16];
        match f {
            Bc1 => color(b, true, &mut p),
            Bc2 => {
                color(&b[8..], false, &mut p);
                p.iter_mut().enumerate().for_each(|(i, p)| p[3] = (b[i / 2] >> (i % 2 * 4) & 15) * 17);
            }
            Bc3 => {
                color(&b[8..], false, &mut p);
                rampa(b, 3, &mut p);
            }
            Bc4 => rampa(b, 0, &mut p),
            _ => {
                rampa(b, 0, &mut p);
                rampa(&b[8..], 1, &mut p);
            }
        }
        for (i, c) in p.iter().enumerate() {
            let (x, y) = (k % x4 * 4 + i % 4, k / x4 * 4 + i / 4);
            if x < ancho && let Some(q) = s.get_mut((y * ancho + x) * 4..(y * ancho + x) * 4 + 4) {
                q.copy_from_slice(c);
            }
        }
    }
}
fn color(b: &[u8], tres: bool, p: &mut [[u8; 4]; 16]) {
    let c = [u16::from_le_bytes([b[0], b[1]]), u16::from_le_bytes([b[2], b[3]])];
    let e = c.map(|c| {
        let (r, g, b) = ((c >> 11) as u32, (c >> 5 & 63) as u32, (c & 31) as u32);
        [r << 3 | r >> 2, g << 2 | g >> 4, b << 3 | b >> 2]
    });
    let mezcla = |a: u32, b: u32| -> [u8; 4] { let v = |i: usize| ((e[0][i] * a + e[1][i] * b) / (a + b)) as u8; [v(0), v(1), v(2), 255] };
    let t = if tres && c[0] <= c[1] { [mezcla(1, 0), mezcla(0, 1), mezcla(1, 1), [0; 4]] } else { [mezcla(1, 0), mezcla(0, 1), mezcla(2, 1), mezcla(1, 2)] };
    let i = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
    p.iter_mut().enumerate().for_each(|(k, p)| *p = t[(i >> (k * 2) & 3) as usize]);
}
fn rampa(b: &[u8], canal: usize, p: &mut [[u8; 4]; 16]) {
    let (a, z) = (b[0] as u32, b[1] as u32);
    let i = b[2..8].iter().rev().fold(0u64, |v, x| v << 8 | *x as u64);
    for (k, p) in p.iter_mut().enumerate() {
        p[canal] = match (i >> (k * 3) & 7) as u32 {
            0 => a,
            1 => z,
            n if a > z => ((8 - n) * a + (n - 1) * z) / 7,
            6 => 0,
            7 => 255,
            n => ((6 - n) * a + (n - 1) * z) / 5,
        } as u8;
    }
}
/// La biblioteca entrega BGRA.
fn bgra(v: &[u32], s: &mut [u8]) {
    for (x, p) in v.iter().zip(s.chunks_exact_mut(4)) {
        let [b, g, r, a] = x.to_le_bytes();
        p.copy_from_slice(&[r, g, b, a]);
    }
}
/// Texturas Crunch; `unity` elige la variante de ese motor.
pub fn crunch(datos: &[u8], ancho: usize, alto: usize, unity: bool) -> Res<Vec<u8>> {
    let puntos = ancho.checked_mul(alto).filter(|n| *n > 0 && *n <= TOPE / 4).ok_or("dimensiones imposibles")?;
    protegido(|| {
        let mut v = vec![0u32; puntos];
        if unity { t2::decode_unity_crunch(datos, ancho, alto, &mut v)? } else { t2::decode_crunch(datos, ancho, alto, &mut v)? };
        let mut s = vec![0; puntos * 4];
        bgra(&v, &mut s);
        Ok(s)
    })
}

pub(crate) fn formato(b: &[u8]) -> Option<Formato> {
    let c = Clase::Textura;
    Some(match b {
        _ if b.starts_with(b"DDS ") && le32(b, 4) == Ok(124) => ("DDS", c, dds),
        _ if b.starts_with(b"\xabKTX 11\xbb\r\n\x1a\n") => ("KTX", c, ktx),
        _ if b.starts_with(b"\xabKTX 20\xbb\r\n\x1a\n") => ("KTX2", c, ktx2),
        _ if b.starts_with(b"\x13\xab\xa1\x5c") => ("ASTC", c, astc),
        _ if b.starts_with(b"PKM 10") || b.starts_with(b"PKM 20") => ("PKM", c, pkm),
        _ if b.starts_with(b"PVR\x03") && b.len() > 52 => ("PVR", c, pvr),
        _ => return None,
    })
}

/// Lo común a todos los contenedores.
#[derive(Default)]
struct Datos {
    ancho: usize,
    alto: usize,
    fondo: usize,
    niveles: usize,
    capas: usize,
    caras: usize,
}
fn describir(r: &mut Recurso, d: &Datos, nombre: String) {
    r.meta("ancho", d.ancho);
    r.meta("alto", d.alto);
    if d.fondo > 1 {
        r.meta("profundidad", d.fondo);
    }
    r.meta("formato de píxel", nombre);
    r.meta("niveles", d.niveles);
    if d.capas > 1 {
        r.meta("capas", d.capas);
    }
    if d.caras > 1 {
        r.meta("caras", d.caras);
    }
}
fn guardar(r: &mut Recurso, ruta: &str, f: Pixel, a: usize, h: usize, d: &[u8]) {
    if r.abiertos.len() >= 256 {
        return r.nota("hay más imágenes que las 256 convertidas");
    }
    if matches!(f, Bc6h { .. } | Plano(Canal::F16 | Canal::F32, _)) && r.notas.is_empty() {
        r.nota("textura de alto rango: el PNG recorta los valores a 0..1");
    }
    match decodificar(f, a, h, d).and_then(|x| png(a, h, &x)) {
        Ok(p) => r.abierto(ruta, p),
        Err(e) => r.nota(format!("{ruta}: {e}")),
    }
}
fn nombre(cara: usize, caras: usize, capa: usize, capas: usize) -> String {
    let mut n = String::from("textura");
    if capas > 1 {
        n += &format!("_capa{capa}");
    }
    if caras > 1 {
        n += ["_+x", "_-x", "_+y", "_-y", "_+z", "_-z"].get(cara).copied().unwrap_or("_?");
    }
    n + ".png"
}

/// Formato de Direct3D (DXGI).
pub fn de_dxgi(n: u32) -> Option<Pixel> {
    Some(match n {
        2 => Plano(Canal::F32, &[0, 1, 2, 3]),
        6 => Plano(Canal::F32, &[0, 1, 2]),
        10 => Plano(Canal::F16, &[0, 1, 2, 3]),
        11 => Plano(Canal::U16, &[0, 1, 2, 3]),
        16 => Plano(Canal::F32, &[0, 1]),
        24 => P32([(0, 10), (10, 10), (20, 10), (30, 2)]),
        27..=29 => RGBA8,
        34 => Plano(Canal::F16, &[0, 1]),
        35 => Plano(Canal::U16, &[0, 1]),
        41 => Plano(Canal::F32, &[0]),
        49 => Plano(Canal::U8, &[0, 1]),
        54 => Plano(Canal::F16, &[0]),
        56 => Plano(Canal::U16, &[0]),
        61 => Plano(Canal::U8, &[0]),
        70..=72 => Bc1,
        73..=75 => Bc2,
        76..=78 => Bc3,
        79 | 80 => Bc4,
        82 | 83 => Bc5,
        85 => RGB565,
        86 => P16([(10, 5), (5, 5), (0, 5), (15, 1)]),
        87 | 90 | 91 => BGRA8,
        88 | 92 | 93 => P32([(16, 8), (8, 8), (0, 8), (0, 0)]),
        94 | 95 => Bc6h { signo: false },
        96 => Bc6h { signo: true },
        97..=99 => Bc7,
        115 => P16([(8, 4), (4, 4), (0, 4), (12, 4)]),
        _ => return None,
    })
}
fn dds(b: &[u8], r: &mut Recurso) -> Res<()> {
    let marcas = le32(b, 8)?;
    let mut d = Datos { alto: lu(b, 12)?, ancho: lu(b, 16)?, fondo: 1, niveles: if marcas & 0x20000 != 0 { lu(b, 28)?.max(1) } else { 1 }, capas: 1, caras: 1 };
    let caps2 = le32(b, 112)?;
    if caps2 & 0x20_0000 != 0 {
        d.fondo = lu(b, 24)?.max(1);
    }
    if caps2 & 0x200 != 0 {
        d.caras = (caps2 >> 10 & 63).count_ones() as usize;
    }
    let (pf, cc) = (le32(b, 80)?, tramo(b, 84, 4)?);
    let bits = le32(b, 88)?;
    let m = [le32(b, 92)?, le32(b, 96)?, le32(b, 100)?, if pf & 1 != 0 { le32(b, 104)? } else { 0 }];
    let mut ini = 128;
    let (f, n) = if pf & 4 != 0 {
        if cc == b"DX10" {
            ini = 148;
            let x = le32(b, 128)?;
            d.capas = lu(b, 140)?.max(1);
            if le32(b, 136)? & 4 != 0 {
                d.caras = 6;
            }
            (de_dxgi(x), format!("DXGI {x}"))
        } else {
            let f = match cc {
                b"DXT1" => Some(Bc1),
                b"DXT2" | b"DXT3" => Some(Bc2),
                b"DXT4" | b"DXT5" => Some(Bc3),
                b"ATI1" | b"BC4U" => Some(Bc4),
                b"ATI2" | b"BC5U" => Some(Bc5),
                b"ETC1" => Some(Etc1),
                [36, 0, 0, 0] => de_dxgi(11),
                [111, 0, 0, 0] => de_dxgi(54),
                [112, 0, 0, 0] => de_dxgi(34),
                [113, 0, 0, 0] => de_dxgi(10),
                [114, 0, 0, 0] => de_dxgi(41),
                [115, 0, 0, 0] => de_dxgi(16),
                [116, 0, 0, 0] => de_dxgi(2),
                _ => None,
            };
            if matches!(cc, b"DXT2" | b"DXT4") {
                r.nota("el color está multiplicado por la transparencia");
            }
            (f, if cc[3] == 0 { format!("D3DFMT {}", cc[0]) } else { cadena(cc) })
        }
    } else {
        // Máscaras de bits contiguos.
        let p = m.map(|x| if x == 0 { (0, 0) } else { (x.trailing_zeros() as u8, x.count_ones() as u8) });
        let gris = pf & 0x20000 != 0;
        let f = match bits {
            32 => Some(P32(p)),
            16 if gris => Some(Plano(Canal::U8, &[4, 3])),
            16 => Some(P16(p)),
            24 if m[0] == 0xff => Some(Plano(Canal::U8, &[0, 1, 2])),
            24 => Some(Plano(Canal::U8, &[2, 1, 0])),
            8 if pf & 2 != 0 => Some(Plano(Canal::U8, &[3])),
            8 => Some(Plano(Canal::U8, if gris { &[4] } else { &[0] })),
            _ => None,
        };
        (f, format!("{bits} bits, máscaras {:x}/{:x}/{:x}/{:x}", m[0], m[1], m[2], m[3]))
    };
    describir(r, &d, n);
    let Some(f) = f else {
        r.nota("formato de píxel sin conversión");
        return Ok(());
    };
    let mut total = 0usize;
    for k in 0..d.niveles.min(32) {
        total = total.saturating_add(f.tamano((d.ancho >> k).max(1), (d.alto >> k).max(1))?.saturating_mul((d.fondo >> k).max(1)));
    }
    let uno = f.tamano(d.ancho, d.alto)?;
    'fuera: for capa in 0..d.capas {
        for cara in 0..d.caras {
            for z in 0..d.fondo {
                let p = (capa * d.caras + cara).saturating_mul(total).saturating_add(z * uno).saturating_add(ini);
                let ruta = if d.fondo > 1 { format!("textura_z{z}.png") } else { nombre(cara, d.caras, capa, d.capas) };
                guardar(r, &ruta, f, d.ancho, d.alto, b.get(p..).unwrap_or_default());
                if r.notas.len() > 8 || r.abiertos.len() >= 256 {
                    break 'fuera;
                }
            }
        }
    }
    Ok(())
}

const TAMANOS_ASTC: [(u8, u8); 14] = [(4, 4), (5, 4), (5, 5), (6, 5), (6, 6), (8, 5), (8, 6), (8, 8), (10, 5), (10, 6), (10, 8), (10, 10), (12, 10), (12, 12)];

/// Formato interno de OpenGL.
pub fn de_gl(n: u32) -> Option<Pixel> {
    Some(match n {
        0x83f0 | 0x83f1 | 0x8c4c | 0x8c4d => Bc1,
        0x83f2 | 0x8c4e => Bc2,
        0x83f3 | 0x8c4f => Bc3,
        0x8dbb => Bc4,
        0x8dbd => Bc5,
        0x8e8c | 0x8e8d => Bc7,
        0x8e8e => Bc6h { signo: true },
        0x8e8f => Bc6h { signo: false },
        0x8d64 => Etc1,
        0x9270 => EacR { signo: false },
        0x9271 => EacR { signo: true },
        0x9272 => EacRg { signo: false },
        0x9273 => EacRg { signo: true },
        0x9274 | 0x9275 => Etc2,
        0x9276 | 0x9277 => Etc2A1,
        0x9278 | 0x9279 => Etc2A8,
        0x8c00 | 0x8c02 | 0x8a55 | 0x8a57 => Pvrtc4,
        0x8c01 | 0x8c03 | 0x8a54 | 0x8a56 => Pvrtc2,
        0x93b0..=0x93bd => { let (a, h) = TAMANOS_ASTC[n as usize - 0x93b0]; Astc(a, h) }
        0x93d0..=0x93dd => { let (a, h) = TAMANOS_ASTC[n as usize - 0x93d0]; Astc(a, h) }
        0x8058 | 0x8c43 | 0x1908 => RGBA8,
        0x8051 | 0x8c41 | 0x1907 => Plano(Canal::U8, &[0, 1, 2]),
        0x8229 => Plano(Canal::U8, &[0]),
        0x822b => Plano(Canal::U8, &[0, 1]),
        0x1909 | 0x8040 => Plano(Canal::U8, &[4]),
        0x190a | 0x8045 => Plano(Canal::U8, &[4, 3]),
        0x8d62 => RGB565,
        0x881a => Plano(Canal::F16, &[0, 1, 2, 3]),
        0x8814 => Plano(Canal::F32, &[0, 1, 2, 3]),
        0x881b => Plano(Canal::F16, &[0, 1, 2]),
        0x8815 => Plano(Canal::F32, &[0, 1, 2]),
        0x822d => Plano(Canal::F16, &[0]),
        0x822e => Plano(Canal::F32, &[0]),
        0x822f => Plano(Canal::F16, &[0, 1]),
        0x8230 => Plano(Canal::F32, &[0, 1]),
        _ => return None,
    })
}
fn ktx(b: &[u8], r: &mut Recurso) -> Res<()> {
    let grande = match le32(b, 12)? {
        0x0403_0201 => false,
        0x0102_0304 => true,
        _ => return Err("orden de bytes dañado".into()),
    };
    let n = |i| if grande { bu(b, i) } else { lu(b, i) };
    let interno = n(28)? as u32;
    let d = Datos { ancho: n(36)?, alto: n(40)?.max(1), fondo: n(44)?, capas: n(48)?.max(1), caras: n(52)?.max(1), niveles: n(56)?.max(1) };
    describir(r, &d, format!("GL 0x{interno:x}"));
    let kv = n(60)?;
    let z = tramo(b, 64, kv)?;
    let mut i = 0;
    while let Ok(x) = if grande { bu(z, i) } else { lu(z, i) } {
        let Ok(e) = tramo(z, i + 4, x) else { break };
        let (k, v) = e.split_at(e.iter().position(|c| *c == 0).unwrap_or(e.len()));
        r.meta(cadena(k), cadena(v.get(1..).unwrap_or_default()));
        i += 4 + x.next_multiple_of(4);
    }
    let Some(f) = de_gl(interno) else {
        r.nota("formato de píxel sin conversión");
        return Ok(());
    };
    if grande && !matches!(f.bloque(), (4.., ..)) && !matches!(f, Plano(Canal::U8, _)) {
        r.nota("píxeles en orden de bytes inverso, sin conversión");
        return Ok(());
    }
    if d.capas > 256 || d.caras > 6 {
        return Err("número de capas o caras imposible".into());
    }
    let ini = 64 + kv + 4;
    let uno = f.tamano(d.ancho, d.alto)?;
    let paso = if d.caras == 6 && d.capas == 1 { n(64 + kv)? } else { uno }.next_multiple_of(4);
    // Sin comprimir, cada fila ocupa un múltiplo de cuatro.
    if f.bloque().0 == 1 && !(d.ancho * f.bloque().2).is_multiple_of(4) {
        let fila = d.ancho * f.bloque().2;
        let v: Vec<u8> = b.get(ini..).unwrap_or_default().chunks(fila.next_multiple_of(4)).take(d.alto).flat_map(|x| &x[..fila.min(x.len())]).copied().collect();
        guardar(r, "textura.png", f, d.ancho, d.alto, &v);
        return Ok(());
    }
    for capa in 0..d.capas {
        for cara in 0..d.caras {
            let p = ini.saturating_add((capa * d.caras + cara).saturating_mul(paso));
            guardar(r, &nombre(cara, d.caras, capa, d.capas), f, d.ancho, d.alto, b.get(p..).unwrap_or_default());
        }
    }
    Ok(())
}

/// Formato de Vulkan.
pub fn de_vk(n: u32) -> Option<Pixel> {
    Some(match n {
        4 => RGB565,
        9 | 15 => Plano(Canal::U8, &[0]),
        16 | 22 => Plano(Canal::U8, &[0, 1]),
        23 | 29 => Plano(Canal::U8, &[0, 1, 2]),
        30 | 36 => Plano(Canal::U8, &[2, 1, 0]),
        37 | 43 => RGBA8,
        44 | 50 => BGRA8,
        76 => Plano(Canal::F16, &[0]),
        83 => Plano(Canal::F16, &[0, 1]),
        91 => Plano(Canal::U16, &[0, 1, 2, 3]),
        97 => Plano(Canal::F16, &[0, 1, 2, 3]),
        109 => Plano(Canal::F32, &[0, 1, 2, 3]),
        131..=134 => Bc1,
        135 | 136 => Bc2,
        137 | 138 => Bc3,
        139 => Bc4,
        141 => Bc5,
        143 => Bc6h { signo: false },
        144 => Bc6h { signo: true },
        145 | 146 => Bc7,
        147 | 148 => Etc2,
        149 | 150 => Etc2A1,
        151 | 152 => Etc2A8,
        153 => EacR { signo: false },
        154 => EacR { signo: true },
        155 => EacRg { signo: false },
        156 => EacRg { signo: true },
        157..=184 => { let (a, h) = TAMANOS_ASTC[(n as usize - 157) / 2]; Astc(a, h) }
        _ => return None,
    })
}
fn ktx2(b: &[u8], r: &mut Recurso) -> Res<()> {
    let vk = le32(b, 12)?;
    let d = Datos { ancho: lu(b, 20)?, alto: lu(b, 24)?.max(1), fondo: lu(b, 28)?, capas: lu(b, 32)?.max(1), caras: lu(b, 36)?.max(1), niveles: lu(b, 40)?.max(1) };
    let comp = le32(b, 44)?;
    describir(r, &d, if vk == 0 { "Basis Universal".into() } else { format!("VK {vk}") });
    r.meta("compresión añadida", ["ninguna", "BasisLZ", "Zstandard", "zlib"].get(comp as usize).copied().unwrap_or("desconocida"));
    let z = tramo(b, lu(b, 56)?, lu(b, 60)?)?;
    let mut i = 0;
    while let Ok(x) = lu(z, i) {
        let Ok(e) = tramo(z, i + 4, x) else { break };
        let (k, v) = e.split_at(e.iter().position(|c| *c == 0).unwrap_or(e.len()));
        r.meta(cadena(k), cadena(v.get(1..).unwrap_or_default()));
        i += 4 + x.next_multiple_of(4);
    }
    let Some(f) = de_vk(vk) else {
        r.nota(if vk == 0 { "Basis Universal (ETC1S o UASTC) sin conversión" } else { "formato de píxel sin conversión" });
        return Ok(());
    };
    if d.capas > 256 || d.caras > 6 {
        return Err("número de capas o caras imposible".into());
    }
    let (p, n, total) = (us(le64(b, 80)?)?, us(le64(b, 88)?)?, us(le64(b, 96)?)?);
    let c = tramo(b, p, n)?;
    let uno = f.tamano(d.ancho, d.alto)?;
    let max = uno.saturating_mul(d.capas * d.caras * d.fondo.max(1)).min(TOPE);
    let x = match comp {
        0 => c.to_vec(),
        2 | 3 if total > max => return Err("tamaño descomprimido imposible".into()),
        2 => leer_max(ruzstd::decoding::StreamingDecoder::new(c).map_err(|e| format!("Zstandard dañado: {e}"))?, total)?,
        3 => zlib(c, total)?,
        _ => {
            r.nota("compresión añadida sin admitir");
            return Ok(());
        }
    };
    for capa in 0..d.capas {
        for cara in 0..d.caras {
            let p = (capa * d.caras + cara).saturating_mul(uno.saturating_mul(d.fondo.max(1)));
            guardar(r, &nombre(cara, d.caras, capa, d.capas), f, d.ancho, d.alto, x.get(p..).unwrap_or_default());
        }
    }
    Ok(())
}

fn astc(b: &[u8], r: &mut Recurso) -> Res<()> {
    let c = tramo(b, 0, 16)?;
    let n = |i: usize| c[i] as usize | (c[i + 1] as usize) << 8 | (c[i + 2] as usize) << 16;
    let d = Datos { ancho: n(7), alto: n(10), fondo: n(13), niveles: 1, ..Default::default() };
    describir(r, &d, format!("ASTC {}x{}x{}", c[4], c[5], c[6]));
    if !TAMANOS_ASTC.contains(&(c[4], c[5])) || c[6] != 1 {
        r.nota("tamaño de bloque sin conversión");
        return Ok(());
    }
    guardar(r, "textura.png", Astc(c[4], c[5]), d.ancho, d.alto, &b[16..]);
    Ok(())
}
fn pkm(b: &[u8], r: &mut Recurso) -> Res<()> {
    let tipo = be16(b, 6)?;
    let d = Datos { ancho: be16(b, 12)? as usize, alto: be16(b, 14)? as usize, niveles: 1, ..Default::default() };
    let f = match tipo {
        0 => Some(Etc1),
        1 | 9 => Some(Etc2),
        3 | 10 => Some(Etc2A8),
        4 | 11 => Some(Etc2A1),
        5 => Some(EacR { signo: false }),
        6 => Some(EacRg { signo: false }),
        7 => Some(EacR { signo: true }),
        8 => Some(EacRg { signo: true }),
        _ => None,
    };
    describir(r, &d, f.map_or(format!("ETC {tipo}"), |f| format!("{f:?}")));
    match f {
        Some(f) => guardar(r, "textura.png", f, d.ancho, d.alto, tramo(b, 16, b.len() - 16)?),
        None => r.nota("formato de píxel sin conversión"),
    }
    Ok(())
}
fn pvr(b: &[u8], r: &mut Recurso) -> Res<()> {
    let p = le64(b, 8)?;
    let d = Datos { alto: lu(b, 24)?, ancho: lu(b, 28)?, fondo: lu(b, 32)?, capas: lu(b, 36)?, caras: lu(b, 40)?, niveles: lu(b, 44)? };
    let f = match p {
        0 | 1 => Some(Pvrtc2),
        2 | 3 => Some(Pvrtc4),
        6 => Some(Etc1),
        7 => Some(Bc1),
        9 => Some(Bc2),
        11 => Some(Bc3),
        12 => Some(Bc4),
        13 => Some(Bc5),
        14 => Some(Bc6h { signo: false }),
        15 => Some(Bc7),
        22 => Some(Etc2),
        23 => Some(Etc2A8),
        24 => Some(Etc2A1),
        25 => Some(EacR { signo: false }),
        26 => Some(EacRg { signo: false }),
        27..=40 => { let (a, h) = TAMANOS_ASTC[p as usize - 27]; Some(Astc(a, h)) }
        0x0808_0808_6162_6772 => Some(RGBA8),
        0x0808_0808_6172_6762 => Some(BGRA8),
        0x0008_0808_0062_6772 => Some(Plano(Canal::U8, &[0, 1, 2])),
        0x0005_0605_0062_6772 => Some(RGB565),
        _ => None,
    };
    describir(r, &d, f.map_or(format!("PVR 0x{p:x}"), |f| format!("{f:?}")));
    let Some(f) = f else {
        r.nota("formato de píxel sin conversión");
        return Ok(());
    };
    let ini = 52usize.checked_add(lu(b, 48)?).ok_or("cabecera dañada")?;
    let uno = f.tamano(d.ancho, d.alto)?;
    if d.capas > 256 || d.caras > 6 {
        return Err("número de capas o caras imposible".into());
    }
    for k in 0..d.capas.max(1) * d.caras.max(1) {
        // Con varias capas o caras, cada nivel las lleva todas seguidas; el mayor va primero.
        let (capa, cara) = (k / d.caras.max(1), k % d.caras.max(1));
        guardar(r, &nombre(cara, d.caras, capa, d.capas), f, d.ancho, d.alto, b.get(ini.saturating_add(k.saturating_mul(uno))..).unwrap_or_default());
    }
    Ok(())
}
