//! Mallas de Unity: vértices repartidos en flujos o comprimidos, a OBJ.
use super::clases::Campos;
use super::formas::Revision;
use crate::util::*;
use serde_json::Value;
use std::fmt::Write;

/// Los vértices, cada dato con su número de componentes.
#[derive(Default)]
pub struct Vertices {
    pub n: usize,
    pub posiciones: Vec<f32>,
    pub normales: Vec<f32>,
    /// Hasta ocho juegos: componentes por vértice y valores.
    pub uv: Vec<(usize, Vec<f32>)>,
    pub colores: (usize, Vec<f32>),
}
struct Canal {
    flujo: usize,
    pos: usize,
    formato: i64,
    comp: usize,
}
/// Bytes de cada componente. Los formatos cambiaron de número en 2017 y en 2019.
fn tamano(formato: i64, v: Revision, color: usize) -> Res<usize> {
    Ok(if v >= (2019, 0, 0) {
        match formato { 0 | 10 | 11 => 4, 1 | 4 | 5 | 8 | 9 => 2, 2 | 3 | 6 | 7 => 1, _ => return Err("formato de vértice desconocido".into()) }
    } else if v >= (2017, 0, 0) {
        match formato { 0 | 11 | 12 => 4, 1 | 5 | 6 | 9 | 10 => 2, 2 => color, 3 | 4 | 7 | 8 => 1, _ => return Err("formato de vértice desconocido".into()) }
    } else {
        match formato { 0 | 4 => 4, 1 => 2, 2 => color, 3 => 1, _ => return Err("formato de vértice desconocido".into()) }
    })
}
fn medio(x: u16) -> f32 {
    let (s, e, m) = (x >> 15, (x >> 10 & 31) as i32, (x & 1023) as f32);
    let v = match e { 0 => m * 2f32.powi(-24), 31 => f32::NAN, e => (1.0 + m / 1024.0) * 2f32.powi(e - 15) };
    if s == 1 { -v } else { v }
}
fn valor(b: &[u8], formato: i64, v: Revision, grande: bool) -> f32 {
    let mut l = Lector::nuevo(b, grande);
    // Con signo y normalizados: el menor de todos también vale -1.
    match (formato, b.len()) {
        (0, 4) => l.f32().unwrap_or_default(),
        (1, 2) => l.u16().map(medio).unwrap_or_default(),
        (_, 4) => l.u32().unwrap_or_default() as f32,
        (f, 2) => match if v >= (2019, 0, 0) { f } else { f - 1 } {
            4 => l.u16().unwrap_or_default() as f32 / 65535.0,
            5 => (l.i16().unwrap_or_default() as f32 / 32767.0).max(-1.0),
            _ => l.u16().unwrap_or_default() as f32,
        },
        (f, _) => match if v >= (2019, 0, 0) || f == 2 { f } else { f - 1 } {
            2 => l.u8().unwrap_or_default() as f32 / 255.0,
            3 => (l.u8().unwrap_or_default() as i8 as f32 / 127.0).max(-1.0),
            _ => l.u8().unwrap_or_default() as f32,
        },
    }
}
fn num(v: &Value, k: &str) -> Res<i64> {
    v[k].as_i64().ok_or_else(|| format!("falta el campo {k}"))
}
/// `VertexData`, con los datos en el propio objeto o en `fuera`.
pub fn vertices(c: &Campos, d: &Value, fuera: Option<&[u8]>, v: Revision, grande: bool) -> Res<Vertices> {
    let n = us(num(d, "m_VertexCount")?)?;
    let dentro = c.crudo(&d["m_DataSize"]).unwrap_or_default();
    let b = fuera.unwrap_or(dentro);
    let mut o = Vertices { n, ..Default::default() };
    if n == 0 || b.is_empty() { return Ok(Vertices::default()) }
    let canales = d["m_Channels"].as_array().ok_or("falta el campo m_Channels")?.iter().map(|x| {
        Ok(Canal { flujo: us(num(x, "stream")?)?, pos: us(num(x, "offset")?)?, formato: num(x, "format")?, comp: us(num(x, "dimension")?)? & 15 })
    }).collect::<Res<Vec<_>>>()?;
    // El color antiguo se guarda de dos modos; vale el que cuadra con el tamaño total.
    let mut plan = Err(String::from("los vértices no cuadran con su tamaño"));
    for color in [1, 4] {
        let mut pasos = [0usize; 16];
        for x in canales.iter().filter(|x| x.comp > 0) {
            *pasos.get_mut(x.flujo).ok_or("flujo de vértices imposible")? += x.comp * tamano(x.formato, v, color)?;
        }
        let (mut pos, mut fin) = ([0usize; 16], 0usize);
        for (k, p) in pasos.iter().enumerate().filter(|x| *x.1 > 0) {
            pos[k] = fin.next_multiple_of(16);
            fin = p.checked_mul(n).and_then(|t| t.checked_add(pos[k])).ok_or("demasiados vértices")?;
        }
        if fin <= b.len() && b.len() - fin < 32 {
            plan = Ok((pasos, pos, color));
            break;
        }
    }
    let (pasos, pos, color) = plan?;
    let leer = |k: usize| -> Res<(usize, Vec<f32>)> {
        let Some(x) = canales.get(k).filter(|x| x.comp > 0) else { return Ok((0, vec![])) };
        let t = tamano(x.formato, v, color)?;
        // Un color de cuatro bytes en un solo componente son cuatro.
        let (t, comp) = if t == 4 && x.formato == 2 && v < (2019, 0, 0) { (1, 4) } else { (t, x.comp) };
        let mut o = Vec::with_capacity(n * comp);
        for i in 0..n {
            let q = tramo(b, pos[x.flujo] + i * pasos[x.flujo] + x.pos, comp * t)?;
            o.extend(q.chunks_exact(t).map(|q| valor(q, x.formato, v, grande)));
        }
        Ok((comp, o))
    };
    let nuevo = v >= (2018, 0, 0);
    let tres = |(k, x): (usize, Vec<f32>)| if k == 3 { x } else if k > 3 { x.chunks_exact(k).flat_map(|q| [q[0], q[1], q[2]]).collect() } else { x.chunks_exact(k.max(1)).flat_map(|q| [q[0], q.get(1).copied().unwrap_or(0.0), 0.0]).collect() };
    (o.posiciones, o.normales) = (tres(leer(0)?), tres(leer(1)?));
    o.colores = leer(if nuevo { 3 } else { 2 })?;
    o.uv = if nuevo { 4..12 } else { 3..7 }.map(leer).collect::<Res<_>>()?;
    Ok(o)
}

struct Bits<'a> {
    n: usize,
    ancho: u32,
    b: &'a [u8],
    base: f32,
    escala: f32,
}
impl<'a> Bits<'a> {
    fn de(c: &Campos<'a, '_>, v: &Value) -> Res<Self> {
        let (n, ancho) = (us(num(v, "m_NumItems")?)?, num(v, "m_BitSize")? as u32);
        let b = c.crudo(&v["m_Data"]).unwrap_or_default();
        let decimal = |k: &str| v[k].as_f64().unwrap_or(0.0) as f32;
        // Sin bits, todos valen lo mismo; aun así no puede haber más que índices de vértice creíbles.
        if ancho > 32 || n.saturating_mul(ancho as usize) > b.len().saturating_mul(8) || ancho == 0 && n > 1 << 22 {
            return Err("datos comprimidos de la malla dañados".into());
        }
        let tope = ((1u64 << ancho) - 1).max(1) as f32;
        Ok(Bits { n, ancho, b, base: decimal("m_Start"), escala: decimal("m_Range") / tope })
    }
    fn entero(&self, i: usize) -> u32 {
        let (p, mut x) = (i * self.ancho as usize, 0u64);
        for k in 0..5 {
            x |= (self.b.get(p / 8 + k).copied().unwrap_or(0) as u64) << (8 * k);
        }
        ((x >> (p % 8)) & ((1u64 << self.ancho) - 1)) as u32
    }
    fn decimal(&self, i: usize) -> f32 {
        self.base + self.entero(i) as f32 * self.escala
    }
}
/// Lo comprimido sustituye a lo que falte sin comprimir. Devuelve también los índices, si van así.
fn comprimidos(c: &Campos, o: &mut Vertices) -> Res<Vec<u32>> {
    let m = &c.v["m_CompressedMesh"];
    let bits = |k: &str| Bits::de(c, &m[k]);
    let p = bits("m_Vertices")?;
    if p.n > 0 {
        o.n = p.n / 3;
        o.posiciones = (0..o.n * 3).map(|i| p.decimal(i)).collect();
    }
    let u = bits("m_UV")?;
    if u.n > 0 && o.n > 0 {
        let info = m["m_UVInfo"].as_u64().unwrap_or(0);
        let mut i = 0;
        o.uv = (0..8).map(|k| {
            let x = info >> (4 * k) & 15;
            // Sin esa ficha son uno o dos juegos de dos componentes.
            let comp = if info == 0 { if u.n >= (k + 1) * 2 * o.n { 2 } else { 0 } } else if x & 4 != 0 { 1 + (x & 3) as usize } else { 0 };
            let n = (comp * o.n).min(u.n - i);
            let v = (i..i + n).map(|i| u.decimal(i)).collect::<Vec<_>>();
            i += n;
            if v.len() == comp * o.n { (comp, v) } else { (0, vec![]) }
        }).collect();
    }
    let (x, s) = (bits("m_Normals")?, bits("m_NormalSigns")?);
    if x.n > 0 && x.n / 2 == o.n && s.n >= o.n {
        o.normales = (0..o.n).flat_map(|i| {
            let (a, b) = (x.decimal(2 * i), x.decimal(2 * i + 1));
            let z = 1.0 - a * a - b * b;
            let r = if z >= 0.0 { [a, b, z.sqrt()] } else { let l = (a * a + b * b).sqrt(); [a / l, b / l, 0.0] };
            [r[0], r[1], if s.entero(i) == 0 { -r[2] } else { r[2] }]
        }).collect();
    }
    let t = bits("m_Triangles")?;
    Ok((0..t.n).map(|i| t.entero(i)).collect())
}
/// Cada parte de la malla, con sus caras de dos, tres o cuatro vértices.
type Partes = Vec<Vec<Vec<u32>>>;
pub fn partes(submallas: &Value, indices: &[u32], ancho: usize, n: usize) -> Res<Partes> {
    // Las partes no se repiten los índices: si suman mucho más de los que hay, el objeto está dañado.
    let mut saldo = indices.len().saturating_mul(4).saturating_add(1000);
    submallas.as_array().ok_or("falta el campo m_SubMeshes")?.iter().map(|s| {
        let (ini, cuantos) = (us(num(s, "firstByte")?)? / ancho, us(num(s, "indexCount")?)?);
        saldo = saldo.checked_sub(cuantos).ok_or("la malla cita demasiados índices")?;
        let base = s["baseVertex"].as_u64().unwrap_or(0);
        let v: Vec<u32> = indices.get(ini..ini.saturating_add(cuantos)).ok_or("la malla cita índices que no están")?.iter().map(|i| u32::try_from(*i as u64 + base).unwrap_or(u32::MAX)).collect();
        if v.iter().any(|i| *i as usize >= n) { return Err("la malla cita vértices que no están".into()) }
        let trozos = |k: usize| v.chunks_exact(k).map(<[u32]>::to_vec).collect();
        Ok(match num(s, "topology")? {
            0 => trozos(3),
            // Tira: cada vértice cierra un triángulo con los dos anteriores, y el sentido alterna.
            1 => v.windows(3).enumerate().filter(|(_, t)| t[0] != t[1] && t[1] != t[2] && t[0] != t[2]).map(|(k, t)| if k % 2 == 0 { t.to_vec() } else { vec![t[1], t[0], t[2]] }).collect(),
            2 => trozos(4),
            3 => trozos(2),
            4 => v.windows(2).map(<[u32]>::to_vec).collect(),
            _ => trozos(1),
        })
    }).collect()
}
pub fn indices(b: &[u8], ancho: usize, grande: bool) -> Vec<u32> {
    b.chunks_exact(ancho).map(|x| match (x, grande) {
        ([a, b], false) => u16::from_le_bytes([*a, *b]) as u32,
        ([a, b], true) => u16::from_be_bytes([*a, *b]) as u32,
        ([a, b, c, d], false) => u32::from_le_bytes([*a, *b, *c, *d]),
        ([a, b, c, d], true) => u32::from_be_bytes([*a, *b, *c, *d]),
        _ => 0,
    }).collect()
}
/// `m_IndexFormat` existe desde 2017.3; antes los índices eran siempre de 16 bits.
pub fn ancho(v: &Value) -> usize {
    if v["m_IndexFormat"].as_i64() == Some(1) { 4 } else { 2 }
}

/// La malla en OBJ. Unity usa ejes de mano izquierda y OBJ, de mano derecha: se cambia el signo de X y el sentido de las caras.
pub fn obj(c: &Campos, fuera: Option<&[u8]>, v: Revision, grande: bool, materiales: &[Option<&str>]) -> Res<Option<String>> {
    let mut o = vertices(c, &c.v["m_VertexData"], fuera, v, grande)?;
    let triangulos = comprimidos(c, &mut o)?;
    let a = ancho(c.v);
    let ind = if triangulos.is_empty() { indices(c.crudo(&c.v["m_IndexBuffer"]).unwrap_or_default(), a, grande) } else { triangulos };
    if o.n == 0 || o.posiciones.len() < o.n * 3 { return Ok(None) }
    let p = partes(&c.v["m_SubMeshes"], &ind, a, o.n)?;
    let nombre = nombre_seguro(&c.txt("m_Name")).replace(char::is_whitespace, "_");
    // La primera vale como «vt»; OBJ no admite más.
    let (cu, uv) = o.uv.iter().find(|x| x.0 >= 2 && x.1.len() >= o.n * x.0).map_or((0, &[][..]), |x| (x.0, &x.1[..]));
    let (con_uv, con_n) = (cu > 0, o.normales.len() >= o.n * 3);
    let (cc, color) = (o.colores.0, &o.colores.1);
    let con_color = cc >= 3 && color.len() >= o.n * cc;
    // Un número que no lo es no se puede escribir en OBJ.
    let f = |x: f32| if x.is_finite() { x } else { 0.0 };
    let mut s = String::with_capacity(o.n * 90);
    let _ = writeln!(s, "# {} vértices, {} partes\no {nombre}", o.n, p.len());
    for i in 0..o.n {
        let q = &o.posiciones[3 * i..];
        let _ = write!(s, "v {} {} {}", f(-q[0]), f(q[1]), f(q[2]));
        if con_color { let k = &color[cc * i..]; let _ = write!(s, " {:.4} {:.4} {:.4}", f(k[0]), f(k[1]), f(k[2])); }
        s.push('\n');
    }
    if con_uv { for q in uv.chunks_exact(cu).take(o.n) { let _ = writeln!(s, "vt {} {}", f(q[0]), f(q[1])); } }
    if con_n { for q in o.normales.as_chunks::<3>().0.iter().take(o.n) { let _ = writeln!(s, "vn {} {} {}", f(-q[0]), f(q[1]), f(q[2])); } }
    for (k, caras) in p.iter().enumerate() {
        let _ = writeln!(s, "g {nombre}_{k}");
        if let Some(Some(m)) = materiales.get(k) { let _ = writeln!(s, "usemtl {m}"); }
        for c in caras {
            s.push_str(match c.len() { 1 => "p", 2 => "l", _ => "f" });
            for i in c.iter().rev() {
                let i = i + 1;
                let _ = match (c.len() > 2 && con_uv, c.len() > 2 && con_n) {
                    (true, true) => write!(s, " {i}/{i}/{i}"),
                    (true, false) => write!(s, " {i}/{i}"),
                    (false, true) => write!(s, " {i}//{i}"),
                    _ => write!(s, " {i}"),
                };
            }
            s.push('\n');
        }
    }
    Ok(Some(s))
}
