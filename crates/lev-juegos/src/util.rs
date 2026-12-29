//! Lectura comprobada y ayudas comunes.
use std::io::Read;

pub type Res<T> = Result<T, String>;

/// Tope de cualquier resultado descomprimido.
pub const TOPE: usize = 2 << 30;

pub fn tramo(b: &[u8], pos: usize, largo: usize) -> Res<&[u8]> {
    pos.checked_add(largo).and_then(|f| b.get(pos..f)).ok_or_else(|| "datos truncados o desplazamiento fuera del archivo".into())
}
pub fn le32(b: &[u8], i: usize) -> Res<u32> {
    tramo(b, i, 4).map(|x| u32::from_le_bytes([x[0], x[1], x[2], x[3]]))
}
pub fn us(x: impl TryInto<usize>) -> Res<usize> {
    x.try_into().map_err(|_| "número imposible".into())
}

/// Lector secuencial con el orden de bytes elegido.
#[derive(Clone)]
pub struct Lector<'a> {
    pub b: &'a [u8],
    pub i: usize,
    pub grande: bool,
}
macro_rules! numeros {
    ($($n:ident $t:ty;)*) => {$(
        pub fn $n(&mut self) -> Res<$t> {
            let mut a = [0; size_of::<$t>()];
            a.copy_from_slice(self.bytes(size_of::<$t>())?);
            Ok(if self.grande { <$t>::from_be_bytes(a) } else { <$t>::from_le_bytes(a) })
        }
    )*};
}
impl<'a> Lector<'a> {
    pub fn nuevo(b: &'a [u8], grande: bool) -> Self {
        Lector { b, i: 0, grande }
    }
    numeros! { u8 u8; u16 u16; i16 i16; u32 u32; i32 i32; u64 u64; i64 i64; f32 f32; f64 f64; }
    pub fn bytes(&mut self, n: usize) -> Res<&'a [u8]> {
        let v = tramo(self.b, self.i, n)?;
        self.i += n;
        Ok(v)
    }
    pub fn queda(&self) -> usize {
        self.b.len().saturating_sub(self.i)
    }
    pub fn alinea(&mut self, n: usize) {
        self.i = self.i.next_multiple_of(n);
    }
    /// Cuenta de 32 bits; cada elemento ocupa al menos `min` bytes, así que no puede superar lo que queda.
    pub fn cuenta(&mut self, min: usize) -> Res<usize> {
        let n = us(self.i32()?)?;
        if n.saturating_mul(min.max(1)) > self.queda() { Err("cuenta imposible".into()) } else { Ok(n) }
    }
    /// Bytes precedidos de su largo.
    pub fn bloque(&mut self) -> Res<&'a [u8]> {
        let n = self.cuenta(1)?;
        self.bytes(n)
    }
    pub fn texto(&mut self) -> Res<String> {
        self.bloque().map(|b| String::from_utf8_lossy(b).into_owned())
    }
    pub fn cadena0(&mut self) -> Res<String> {
        let r = self.b.get(self.i..).unwrap_or_default();
        let n = memchr::memchr(0, r).ok_or("texto sin final")?;
        self.i += n + 1;
        Ok(String::from_utf8_lossy(&r[..n]).into_owned())
    }
}

pub fn leer_max(r: impl Read, max: usize) -> Res<Vec<u8>> {
    let mut v = vec![];
    r.take(max as u64 + 1).read_to_end(&mut v).map_err(|e| format!("datos comprimidos dañados: {e}"))?;
    if v.len() > max { Err("supera el tamaño máximo permitido".into()) } else { Ok(v) }
}
pub fn zlib(b: &[u8], max: usize) -> Res<Vec<u8>> {
    leer_max(flate2::read::ZlibDecoder::new(b), max)
}
pub fn zstd(b: &[u8], max: usize) -> Res<Vec<u8>> {
    protegido(|| leer_max(ruzstd::decoding::StreamingDecoder::new(b).map_err(|e| e.to_string())?, max))
}
/// LZMA sin cabecera, con las propiedades y el diccionario delante (5 bytes).
pub fn lzma(b: &[u8], largo: usize) -> Res<Vec<u8>> {
    protegido(|| {
        let p = *b.first().ok_or("LZMA truncado")? as u32;
        let dic = le32(b, 1)?.clamp(4096, 256 << 20);
        if p >= 225 {
            return Err("propiedades de LZMA imposibles".into());
        }
        leer_max(lzma_rust2::LzmaReader::new(&b[5..], largo as u64, p % 9, p / 9 % 5, p / 45, dic, None).map_err(|e| e.to_string())?, largo)
    })
}
/// Bloque LZ4 de tamaño conocido.
pub fn lz4(b: &[u8], largo: usize) -> Res<Vec<u8>> {
    // Cada byte de LZ4 da como mucho 255: evita reservar de más.
    if largo > TOPE || largo / 255 > b.len() {
        return Err("tamaño descomprimido imposible".into());
    }
    let mut v = vec![0; largo];
    let n = lz4_flex::block::decompress_into(b, &mut v).map_err(|e| format!("LZ4 dañado: {e}"))?;
    if n != largo { Err("LZ4: el tamaño no cuadra".into()) } else { Ok(v) }
}
/// Alguna biblioteca podría fallar con `panic` ante datos dañados: aquí es un error más.
pub fn protegido<T>(f: impl FnOnce() -> Res<T>) -> Res<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or_else(|_| Err("datos dañados".into()))
}

/// Un componente de ruta: sin separadores ni caracteres que Windows no admite.
pub fn nombre_seguro(t: &str) -> String {
    let v: String = t.chars().take(120).map(|c| if c.is_control() || "/\\:*?\"<>|".contains(c) { '_' } else { c }).collect();
    let v = v.trim().trim_end_matches('.');
    if v.is_empty() || v == ".." { "_".into() } else { v.into() }
}
/// Ruta relativa con «/», sin «..», raíz ni unidades.
pub fn ruta_segura(t: &str) -> String {
    let v: Vec<String> = t.split(['/', '\\']).filter(|c| !c.is_empty() && *c != ".").map(nombre_seguro).collect();
    if v.is_empty() { "_".into() } else { v.join("/") }
}
/// Ruta de un archivo vista desde la carpeta de otro.
pub fn relativa(desde: &str, a: &str) -> String {
    let (d, v): (Vec<&str>, Vec<&str>) = (desde.split('/').collect(), a.split('/').collect());
    let iguales = d[..d.len() - 1].iter().zip(&v[..v.len() - 1]).take_while(|(x, y)| x == y).count();
    "../".repeat(d.len() - 1 - iguales) + &v[iguales..].join("/")
}
pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
pub fn png(ancho: usize, alto: usize, rgba: &[u8]) -> Res<Vec<u8>> {
    let mut v = std::io::Cursor::new(vec![]);
    image::write_buffer_with_format(&mut v, rgba, ancho as u32, alto as u32, image::ExtendedColorType::Rgba8, image::ImageFormat::Png).map_err(|e| e.to_string())?;
    Ok(v.into_inner())
}
/// Completa un mapa de normales que solo trae x en el rojo e y en el verde: el vector mide uno y mira hacia fuera.
pub fn normales(rgba: &mut [u8]) {
    for p in rgba.as_chunks_mut::<4>().0 {
        let [x, y] = [p[0], p[1]].map(|c| c as f32 / 127.5 - 1.0);
        p[2] = (((1.0 - x * x - y * y).max(0.0).sqrt() + 1.0) * 127.5).round() as u8;
    }
}
/// Texto entre comillas de CSV.
pub fn csv(t: &str) -> String {
    if t.contains([',', '"', '\n', '\r']) { format!("\"{}\"", t.replace('"', "\"\"")) } else { t.into() }
}
/// Grupos de hasta 64 archivos que caben en memoria a la vez.
pub fn lotes<T>(v: &[T], tam: impl Fn(&T) -> u64) -> Vec<&[T]> {
    const JUNTOS: u64 = 512 << 20;
    let (mut o, mut i, mut n) = (vec![], 0, 0u64);
    for (k, x) in v.iter().enumerate() {
        if k > i && (k - i == 64 || n.saturating_add(tam(x)) > JUNTOS) {
            o.push(&v[i..k]);
            (i, n) = (k, 0);
        }
        n = n.saturating_add(tam(x));
    }
    o.push(&v[i..]);
    o
}
