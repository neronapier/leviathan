//! Lectura comprobada, descompresión acotada y acumulador de resultados.
use crate::{Clave, Entrada, Limites, Pega};
use std::collections::{BTreeMap, HashMap};
use std::io::Read;

pub type Res<T> = Result<T, String>;

pub fn tramo(b: &[u8], pos: usize, largo: usize) -> Res<&[u8]> {
    pos.checked_add(largo).and_then(|f| b.get(pos..f)).ok_or_else(|| "datos truncados o desplazamiento fuera del archivo".into())
}
macro_rules! enteros {
    ($($n:ident $t:ty, $de:ident;)*) => {$(
        pub fn $n(b: &[u8], i: usize) -> Res<$t> {
            const N: usize = size_of::<$t>();
            let mut a = [0; N];
            a.copy_from_slice(tramo(b, i, N)?);
            Ok(<$t>::$de(a))
        }
    )*};
}
enteros! {
    le16 u16, from_le_bytes; le32 u32, from_le_bytes; le64 u64, from_le_bytes;
    be16 u16, from_be_bytes; be32 u32, from_be_bytes; be64 u64, from_be_bytes;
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
pub fn suma(a: usize, b: usize) -> Res<usize> {
    a.checked_add(b).ok_or_else(|| "número demasiado grande".into())
}
/// Texto hasta el primer cero.
pub fn cadena(b: &[u8]) -> String {
    let n = b.iter().position(|c| *c == 0).unwrap_or(b.len());
    String::from_utf8_lossy(&b[..n]).into_owned()
}
pub fn utf16be(b: &[u8]) -> String {
    let v: Vec<u16> = b.chunks_exact(2).map(|c| u16::from_be_bytes([c[0], c[1]])).collect();
    String::from_utf16_lossy(&v)
}

/// Lee hasta `max` bytes; más es un error, no un recorte silencioso.
pub fn leer_max(r: impl Read, max: usize) -> Res<Vec<u8>> {
    let mut v = vec![];
    r.take(max as u64 + 1).read_to_end(&mut v).map_err(|e| format!("datos comprimidos dañados: {e}"))?;
    if v.len() > max {
        return Err(TOPE.into());
    }
    Ok(v)
}
pub const TOPE: &str = "supera el tamaño máximo permitido";

/// Memoria de diccionario que se acepta, en KiB.
const DICCIONARIO: u32 = 1 << 20;

pub fn inflar(b: &[u8], max: usize) -> Res<Vec<u8>> {
    leer_max(flate2::read::DeflateDecoder::new(b), max)
}
pub fn inflar64(b: &[u8], max: usize) -> Res<Vec<u8>> {
    leer_max(deflate64::Deflate64Decoder::new(b), max)
}
pub fn zlib(b: &[u8], max: usize) -> Res<Vec<u8>> {
    leer_max(flate2::read::ZlibDecoder::new(b), max)
}
pub fn gzip(b: &[u8], max: usize) -> Res<Vec<u8>> {
    leer_max(flate2::read::MultiGzDecoder::new(b), max)
}
pub fn bzip2(b: &[u8], max: usize) -> Res<Vec<u8>> {
    leer_max(bzip2::read::MultiBzDecoder::new(b), max)
}
pub fn xz(b: &[u8], max: usize) -> Res<Vec<u8>> {
    protegido(|| leer_max(lzma_rust2::XzReader::new_mem_limit(b, true, DICCIONARIO), max))
}
/// Formato .lzma antiguo, con su cabecera de 13 bytes.
pub fn lzma(b: &[u8], max: usize) -> Res<Vec<u8>> {
    protegido(|| leer_max(lzma_rust2::LzmaReader::new_mem_limit(b, DICCIONARIO, None).map_err(|e| e.to_string())?, max))
}
/// LZMA sin cabecera, de tamaño final conocido.
pub fn lzma_crudo(b: &[u8], largo: usize, props: (u32, u32, u32)) -> Res<Vec<u8>> {
    let (lc, lp, pb) = props;
    if lc > 8 || lp > 4 || pb > 4 {
        return Err("parámetros de LZMA inválidos".into());
    }
    let dic = u32::try_from(largo.clamp(4096, 1 << 30)).map_err(|e| e.to_string())?;
    protegido(|| {
        let v = leer_max(lzma_rust2::LzmaReader::new(b, largo as u64, lc, lp, pb, dic, None).map_err(|e| e.to_string())?, largo)?;
        exacto(v, largo)
    })
}
pub fn zstd(mut b: &[u8], max: usize) -> Res<Vec<u8>> {
    protegido(|| {
        let mut v = vec![];
        // Puede haber varias tramas seguidas, y tramas que se saltan.
        while b.len() >= 4 {
            if (0x184d_2a50..=0x184d_2a5f).contains(&le32(b, 0)?) {
                b = b.get(8usize.saturating_add(lu(b, 4)?)..).ok_or("zstd truncado")?;
                continue;
            }
            let d = ruzstd::decoding::StreamingDecoder::new_with_max_window_size(&mut b, 1 << 30).map_err(|e| format!("zstd dañado: {e}"))?;
            v.extend(leer_max(d, max - v.len())?);
        }
        Ok(v)
    })
}
pub fn exacto(v: Vec<u8>, largo: usize) -> Res<Vec<u8>> {
    if v.len() == largo { Ok(v) } else { Err(format!("se esperaban {largo} bytes y salieron {}", v.len())) }
}

/// Algunas bibliotecas de códecs usan `assert!` con datos corruptos: aquí es un error más.
pub fn protegido<T>(f: impl FnOnce() -> Res<T>) -> Res<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or_else(|_| Err("datos dañados: el descompresor los rechazó".into()))
}

/// Ruta relativa sin «..», unidades ni caracteres de control. Nada se descarta: se renombra.
pub fn sanear(ruta: &str) -> String {
    let mut v: Vec<String> = vec![];
    for c in ruta.split(['/', '\\']) {
        let c: String = c.chars().map(|x| if x.is_control() || x == ':' { '_' } else { x }).collect();
        let c = c.trim();
        if c.is_empty() || c == "." || c == ".." {
            continue;
        }
        let mut n = c.len().min(200);
        while !c.is_char_boundary(n) {
            n -= 1;
        }
        v.push(c[..n].to_string());
        if v.len() == 100 {
            break;
        }
    }
    if v.is_empty() { "sin_nombre".into() } else { v.join("/") }
}

pub struct Salida {
    entradas: Vec<Entrada>,
    /// Veces que se repite cada nombre y posición de su entrada.
    vistos: HashMap<String, (u32, usize)>,
    avisos: Vec<String>,
    omitidos: usize,
    /// Enlaces simbólicos, dispositivos y tuberías: no llevan datos y no se siguen.
    pub especiales: usize,
    queda: u64,
    lim: Limites,
    pub clave: Option<Clave>,
    /// La clave ha abierto algo que se pudo comprobar: lo que falle después está dañado.
    pub clave_buena: bool,
    /// Lo que se queda cifrado: por cada motivo, cuántos y el primero.
    cifrados: BTreeMap<Pega, (usize, String, String)>,
}
impl Salida {
    pub fn nueva(lim: Limites, clave: Option<Clave>) -> Self {
        Salida { entradas: vec![], vistos: HashMap::new(), avisos: vec![], omitidos: 0, especiales: 0, queda: lim.bytes, lim, clave, clave_buena: false, cifrados: BTreeMap::new() }
    }
    /// Lo que aún se puede descomprimir.
    pub fn queda(&self) -> usize {
        usize::try_from(self.queda).unwrap_or(usize::MAX - 1).min(usize::MAX - 1)
    }
    /// Descuenta del límite un resultado intermedio.
    pub fn gastar(&mut self, n: usize) -> Res<()> {
        self.queda = self.queda.checked_sub(n as u64).ok_or(TOPE)?;
        Ok(())
    }
    pub fn poner(&mut self, ruta: &str, datos: Vec<u8>) -> Res<()> {
        self.gastar(datos.len())?;
        if self.entradas.len() >= self.lim.entradas {
            return Err("contiene demasiadas entradas".into());
        }
        let limpia = sanear(ruta);
        if ruta.split(['/', '\\']).any(|c| c == "..") {
            self.aviso(format!("ruta peligrosa {ruta:?} cambiada por {limpia:?}"));
        }
        let mut unica = limpia.clone();
        while self.vistos.contains_key(&unica) {
            let n = self.vistos.entry(limpia.clone()).or_insert((1, 0));
            n.0 += 1;
            unica = format!("{limpia}~{}", n.0);
        }
        self.vistos.insert(unica.clone(), (1, self.entradas.len()));
        self.entradas.push(Entrada { ruta: unica, datos });
        Ok(())
    }
    pub fn copiar(&mut self, ruta: &str, datos: &[u8]) -> Res<()> {
        if datos.len() > self.queda() {
            return Err(TOPE.into());
        }
        self.poner(ruta, datos.to_vec())
    }
    /// Una entrada dañada no impide recuperar las demás; agotar el límite sí lo detiene todo.
    pub fn intentar(&mut self, ruta: &str, datos: Res<Vec<u8>>) -> Res<()> {
        match datos {
            Ok(d) => self.poner(ruta, d),
            Err(e) if e == TOPE => Err(e),
            Err(e) if let Some(p) = Pega::de(&e) => {
                self.cifrados.entry(p).or_insert_with(|| (0, sanear(ruta), e)).0 += 1;
                Ok(())
            }
            Err(e) => {
                self.aviso(format!("{}: {e}", sanear(ruta)));
                Ok(())
            }
        }
    }
    pub fn aviso(&mut self, a: impl Into<String>) {
        if self.avisos.len() < 50 {
            self.avisos.push(a.into());
        } else {
            self.omitidos += 1;
        }
    }
    pub fn vacia(&self) -> bool {
        self.entradas.is_empty()
    }
    /// Bytes de una entrada ya extraída.
    pub fn buscar(&self, ruta: &str) -> Option<&[u8]> {
        self.vistos.get(ruta).map(|v| &self.entradas[v.1].datos[..])
    }
    pub fn terminar(mut self) -> (Vec<Entrada>, Vec<String>, Option<Pega>) {
        let mut pega = None;
        for (p, (n, primero, texto)) in std::mem::take(&mut self.cifrados) {
            let texto = if p == Pega::NoSeSabe && self.clave_buena { "está dañado: la clave sí abre lo demás" } else { pega = pega.max(Some(p)); &texto };
            self.avisos.push(format!("{primero}{}: {texto}", if n > 1 { format!(" y {} más", n - 1) } else { String::new() }));
        }
        if self.especiales > 0 {
            self.avisos.push(format!("{} enlaces simbólicos o archivos especiales omitidos", self.especiales));
        }
        if self.omitidos > 0 {
            self.avisos.push(format!("y {} avisos más", self.omitidos));
        }
        (self.entradas, self.avisos, pega)
    }
}
