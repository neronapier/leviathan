//! Recursos dentro de los paquetes: texturas, sonidos Ogg y tablas de textos. Cada formato se acepta solo si cuadra entero.
use super::iostore::texto;
use super::paquete::{Exporta, Paquete};
use crate::util::*;
use lev_recursos::textura::{BGRA8, Canal, Pixel, RGB565, RGBA8, decodificar};

/// Archivo que acompaña al paquete, por su extensión.
pub type Vecino<'a> = &'a dyn Fn(&str) -> Option<Vec<u8>>;

fn pixel(n: &str) -> Option<Pixel> {
    use Pixel::*;
    Some(match n {
        "DXT1" => Bc1,
        "DXT3" => Bc2,
        "DXT5" => Bc3,
        "BC4" => Bc4,
        "BC5" => Bc5,
        "BC6H" => Bc6h { signo: false },
        "BC7" => Bc7,
        "B8G8R8A8" => BGRA8,
        "R8G8B8A8" => RGBA8,
        "R5G6B5_UNORM" => RGB565,
        "G8" | "A8" | "L8" => Plano(Canal::U8, &[4]),
        "G16" => Plano(Canal::U16, &[4]),
        "R16F" => Plano(Canal::F16, &[4]),
        "FloatRGBA" => Plano(Canal::F16, &[0, 1, 2, 3]),
        "A32B32G32R32F" => Plano(Canal::F32, &[0, 1, 2, 3]),
        "ETC1" => Etc1,
        "ETC2_RGB" => Etc2,
        "ETC2_RGBA" => Etc2A8,
        _ => {
            let (a, b) = n.strip_prefix("ASTC_")?.split_once('x')?;
            let l = |t: &str| t.parse::<u8>().ok().filter(|n| (4..=12).contains(n));
            Astc(l(a)?, l(b)?)
        }
    })
}
/// Datos que pueden ir en el sitio, en otro archivo o según una ficha de la cabecera.
struct Masivo<'a> {
    aqui: Option<&'a [u8]>,
    marcas: u32,
    pos: u64,
    largo: usize,
}
fn masivo<'a>(l: &mut Lector<'a>, p: &Paquete, ficha: bool) -> Res<Masivo<'a>> {
    let (marcas, largo, pos) = if ficha {
        let (pos, largo, marcas) = *p.masivos.get(l.u32()? as usize).ok_or("ficha inexistente")?;
        (marcas, us(largo)?, pos)
    } else {
        let marcas = l.u32()?;
        let largo = if marcas & 0x2000 != 0 { l.i64()?; us(l.i64()?)? } else { l.u32()?; l.u32()? as usize };
        let pos = l.i64()?;
        if marcas & 0x8000 != 0 {
            l.bytes(if marcas & 0x2000 != 0 { 20 } else { 16 })?;
        }
        // Hasta 4.2x la posición cuenta desde el final del paquete, antes de su marca de cierre.
        let pos = if pos < 0 || marcas & 0x10000 == 0 && marcas & 0x100 != 0 { pos.saturating_add(p.b.len() as i64 - 4).max(0) } else { pos };
        (marcas, largo, pos as u64)
    };
    let fuera = marcas & (0x1 | 0x100 | 0x800) != 0 && marcas & 0x40 == 0;
    Ok(Masivo { aqui: if fuera { None } else { Some(l.bytes(largo)?) }, marcas, pos, largo })
}
/// Imagen del nivel más grande que esté al alcance.
pub fn textura(p: &Paquete, e: &Exporta, vecino: Vecino) -> Res<Vec<u8>> {
    let (x, y, v) = pixeles(p, e, vecino, false)?;
    png(x, y, &v)
}
/// ¿Es transparente del todo? Basta mirar un nivel pequeño, que va dentro del paquete.
pub fn alfa_vacio(p: &Paquete) -> Option<bool> {
    let e = p.exporta.iter().find(|e| p.nombre_de(e.clase).ends_with("Texture2D"))?;
    Some(pixeles(p, e, &|_| None, true).ok()?.2.chunks_exact(4).all(|c| c[3] <= 4))
}
type Imagen = (usize, usize, Vec<u8>);
fn pixeles(p: &Paquete, e: &Exporta, vecino: Vecino, chica: bool) -> Res<Imagen> {
    let b = p.datos(e);
    let mut fallo = String::from("no se reconoce la textura");
    for i in memchr::memmem::find_iter(b, b"PF_").take(8) {
        let Some(ini) = i.checked_sub(16) else { continue };
        // Las versiones varían en si los datos van por ficha, si cada nivel dice que está preparado y si lleva fondo.
        for k in (0..8).filter(|k| k & 1 != 0 || !p.masivos.is_empty()) {
            match una(p, b, ini, (k & 1 == 0, k & 2 == 0, k & 4 == 0), vecino, chica) {
                Ok(v) => return Ok(v),
                Err(Falla::Otra) => {}
                Err(Falla::Dicha(e)) => fallo = e,
            }
        }
    }
    Err(fallo)
}
enum Falla {
    /// La forma supuesta no cuadra.
    Otra,
    Dicha(String),
}
impl From<String> for Falla {
    fn from(_: String) -> Self {
        Falla::Otra
    }
}
impl From<&str> for Falla {
    fn from(_: &str) -> Self {
        Falla::Otra
    }
}
fn una(p: &Paquete, b: &[u8], i: usize, (ficha, cocida, fondo): (bool, bool, bool), vecino: Vecino, chica: bool) -> Result<Imagen, Falla> {
    let mut l = Lector::nuevo(b, false);
    l.i = i;
    let (ancho, alto, junto) = (l.u32()? as usize, l.u32()? as usize, l.u32()?);
    let formato = texto(&mut l)?;
    let formato = formato.strip_prefix("PF_").ok_or(Falla::Otra)?;
    if !(1..=16384).contains(&ancho) || !(1..=16384).contains(&alto) {
        return Err(Falla::Otra);
    }
    if junto & 1 << 30 != 0 {
        l.bytes(8)?;
    }
    l.i32()?;
    let n = l.cuenta(16)?;
    if !(1..=16).contains(&n) {
        return Err(Falla::Otra);
    }
    let mut niveles = vec![];
    for _ in 0..n {
        if cocida && l.u32()? > 1 {
            return Err(Falla::Otra);
        }
        let m = masivo(&mut l, p, ficha)?;
        let (x, y) = (l.u32()? as usize, l.u32()? as usize);
        if fondo && l.u32()? == 0 {
            return Err(Falla::Otra);
        }
        // Cada nivel mide la mitad que el anterior, hasta un píxel.
        if let Some((_, a, h)) = niveles.last() {
            if x > (*a as usize).max(1) || y > (*h as usize).max(1) || x < a / 2 || y < h / 2 {
                return Err(Falla::Otra);
            }
        } else if x > ancho || y > alto || x == 0 || y == 0 {
            return Err(Falla::Otra);
        }
        niveles.push((m, x, y));
    }
    let f = pixel(formato).ok_or_else(|| Falla::Dicha(format!("formato de textura {formato} sin conversión")))?;
    if chica && let Some(k) = niveles.iter().rposition(|(m, x, y)| m.aqui.is_some() && *x.max(y) >= 16) { niveles.drain(..k); }
    for (m, x, y) in &niveles {
        let t = f.tamano(*x, *y)?;
        let propio;
        let d = match m.aqui {
            Some(d) => d,
            None => {
                let ext = if m.marcas & 0x800 != 0 { "uptnl" } else { "ubulk" };
                let Some(b) = vecino(ext) else { continue };
                let Some(d) = usize::try_from(m.pos).ok().and_then(|i| tramo(&b, i, m.largo).ok()) else { continue };
                propio = d.to_vec();
                &propio
            }
        };
        if d.len() < t {
            continue;
        }
        let mut v = decodificar(f, *x, *y, &d[..t]).map_err(Falla::Dicha)?;
        // Unreal solo usa este formato en los mapas de normales, y guarda dos de sus tres componentes.
        if formato == "BC5" { normales(&mut v) }
        return Ok((*x, *y, v));
    }
    Err(Falla::Dicha("los píxeles no están en el juego o van en otro contenedor".into()))
}
/// Sonido Ogg entero, página a página.
pub fn ogg(b: &[u8]) -> Option<Vec<u8>> {
    let i = memchr::memmem::find(b, b"OggS")?;
    let mut j = i;
    while b.get(j..j + 4) == Some(b"OggS") {
        let n = *b.get(j + 26)? as usize;
        let k = b.get(j + 27..j + 27 + n)?.iter().map(|x| *x as usize).sum::<usize>();
        let f = j + 27 + n + k;
        let ultima = b.get(j + 5)? & 4 != 0;
        b.get(j..f)?;
        j = f;
        if ultima {
            return Some(b[i..j].to_vec());
        }
    }
    None
}
/// Tabla de textos: claves y valores que el juego muestra.
pub fn tabla_textos(p: &Paquete, e: &Exporta) -> Option<String> {
    let b = p.datos(e);
    (4..b.len().min(64)).find_map(|i| {
        let mut l = Lector::nuevo(b, false);
        l.i = i;
        let espacio = texto(&mut l).ok()?;
        let n = l.cuenta(8).ok().filter(|n| *n > 0)?;
        let mut t = String::from("espacio,clave,texto\n");
        for _ in 0..n {
            t += &format!("{},{},{}\n", csv(&espacio), csv(&texto(&mut l).ok()?), csv(&texto(&mut l).ok()?));
        }
        // Detrás solo quedan notas sobre las claves, casi siempre ninguna.
        (l.queda() <= 4 || l.u32().is_ok_and(|k| k as usize <= n)).then_some(t)
    })
}
/// Traducciones (.locres).
pub fn locres(b: &[u8]) -> Res<String> {
    const MARCA: [u8; 16] = [0x0e, 0x14, 0x74, 0x75, 0x67, 0x4a, 0x03, 0xfc, 0x4a, 0x15, 0x90, 0x9d, 0xc3, 0x37, 0x7f, 0x1b];
    let mut l = Lector::nuevo(b, false);
    if l.bytes(16)? != MARCA {
        return Err("traducción de una versión antigua".into());
    }
    let v = l.u8()?;
    if !(1..=3).contains(&v) {
        return Err(format!("traducción de versión {v} sin soporte"));
    }
    let i = us(l.i64()?)?;
    let mut m = Lector::nuevo(b, false);
    m.i = i;
    let textos = (0..m.cuenta(4)?).map(|_| {
        let t = texto(&mut m)?;
        if v >= 2 {
            m.i32()?;
        }
        Ok(t)
    }).collect::<Res<Vec<_>>>()?;
    if v >= 2 {
        l.u32()?;
    }
    let clave = |l: &mut Lector| -> Res<String> {
        if v >= 2 {
            l.u32()?;
        }
        texto(l)
    };
    let mut t = String::from("espacio,clave,texto\n");
    for _ in 0..l.cuenta(8)? {
        let e = clave(&mut l)?;
        for _ in 0..l.cuenta(12)? {
            let k = clave(&mut l)?;
            l.u32()?;
            let x = textos.get(l.u32()? as usize).ok_or("texto inexistente")?;
            t += &format!("{},{},{}\n", csv(&e), csv(&k), csv(x));
            if t.len() > 256 << 20 {
                return Err("traducción demasiado grande".into());
            }
        }
    }
    Ok(t)
}
