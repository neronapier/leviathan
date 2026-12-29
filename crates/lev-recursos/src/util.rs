//! Lectura comprobada y ayudas comunes.
use std::io::Read;

pub type Res<T> = Result<T, String>;

/// Tope de cualquier resultado descomprimido o decodificado.
pub const TOPE: usize = 1 << 30;

pub fn tramo(b: &[u8], pos: usize, largo: usize) -> Res<&[u8]> {
    pos.checked_add(largo).and_then(|f| b.get(pos..f)).ok_or_else(|| "datos truncados o desplazamiento fuera del archivo".into())
}
macro_rules! numeros {
    ($($n:ident $t:ty, $de:ident;)*) => {$(
        pub fn $n(b: &[u8], i: usize) -> Res<$t> {
            const N: usize = size_of::<$t>();
            let mut a = [0; N];
            a.copy_from_slice(tramo(b, i, N)?);
            Ok(<$t>::$de(a))
        }
    )*};
}
numeros! {
    le16 u16, from_le_bytes; le32 u32, from_le_bytes; le64 u64, from_le_bytes;
    be16 u16, from_be_bytes; be32 u32, from_be_bytes; be64 u64, from_be_bytes;
    lef32 f32, from_le_bytes; lef64 f64, from_le_bytes; bef32 f32, from_be_bytes; bef64 f64, from_be_bytes;
}
/// u32 como índice.
pub fn lu(b: &[u8], i: usize) -> Res<usize> {
    le32(b, i).map(|x| x as usize)
}
pub fn bu(b: &[u8], i: usize) -> Res<usize> {
    be32(b, i).map(|x| x as usize)
}
pub fn us(x: u64) -> Res<usize> {
    usize::try_from(x).map_err(|_| "número demasiado grande".into())
}
pub fn u8e(b: &[u8], i: usize) -> Res<u8> {
    b.get(i).copied().ok_or_else(|| "datos truncados".into())
}
/// Texto hasta el primer cero.
pub fn cadena(b: &[u8]) -> String {
    let n = b.iter().position(|c| *c == 0).unwrap_or(b.len());
    String::from_utf8_lossy(&b[..n]).into_owned()
}
pub fn utf16le(b: &[u8]) -> String {
    let v: Vec<u16> = b.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes([c[0], c[1]])).collect();
    String::from_utf16_lossy(&v)
}
pub fn leer_max(r: impl Read, max: usize) -> Res<Vec<u8>> {
    let mut v = vec![];
    r.take(max as u64 + 1).read_to_end(&mut v).map_err(|e| format!("datos comprimidos dañados: {e}"))?;
    if v.len() > max { Err("supera el tamaño máximo permitido".into()) } else { Ok(v) }
}
pub fn zlib(b: &[u8], max: usize) -> Res<Vec<u8>> {
    leer_max(flate2::read::ZlibDecoder::new(b), max)
}
/// Alguna biblioteca podría fallar con `panic` ante datos dañados: aquí es un error más.
pub fn protegido<T>(f: impl FnOnce() -> Res<T>) -> Res<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or_else(|_| Err("datos dañados".into()))
}
/// PNG de 8 bits por canal, RGBA.
pub fn png(ancho: usize, alto: usize, rgba: &[u8]) -> Res<Vec<u8>> {
    let (a, h) = (u32::try_from(ancho).map_err(|e| e.to_string())?, u32::try_from(alto).map_err(|e| e.to_string())?);
    let mut v = std::io::Cursor::new(vec![]);
    image::write_buffer_with_format(&mut v, rgba, a, h, image::ExtendedColorType::Rgba8, image::ImageFormat::Png).map_err(|e| e.to_string())?;
    Ok(v.into_inner())
}
/// Parte de una ruta: sin separadores ni caracteres que Windows no admite.
pub fn nombre_seguro(t: &str) -> String {
    let v: String = t.chars().take(80).map(|c| if c.is_control() || "/\\:*?\"<>|".contains(c) { '_' } else { c }).collect();
    let v = v.trim().trim_matches('.').to_string();
    if v.is_empty() { "sin_nombre".into() } else { v }
}
/// Segundos como «h:mm:ss.mmm».
pub fn duracion(s: f64) -> String {
    let ms = (s.clamp(0.0, 1e12) * 1000.0).round() as u64;
    format!("{}:{:02}:{:02}.{:03}", ms / 3_600_000, ms / 60_000 % 60, ms / 1000 % 60, ms % 1000)
}
