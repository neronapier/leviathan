//! Valores de Godot: lectura de sus dos codificaciones binarias y escritura con la sintaxis de los archivos de texto.
use crate::util::*;
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub enum Var {
    Nulo,
    Logico(bool),
    Entero(i64),
    Simple(f32),
    Doble(f64),
    Texto(String),
    Nombre(String),
    Ruta(String),
    /// Vectores, colores y matrices: constructor y componentes.
    Reales(&'static str, Vec<f32>),
    RealesD(&'static str, Vec<f64>),
    Enteros(&'static str, Vec<i64>),
    Textos(&'static str, Vec<String>),
    Lista(Vec<Var>),
    Mapa(Vec<(Var, Var)>),
    Externo(String),
    Interno(String),
    /// Objeto en línea (los eventos de entrada del proyecto): clase y propiedades.
    Objeto(String, Vec<(String, Var)>),
}
use Var::*;

pub fn comillas(t: &str) -> String {
    let mut s = String::with_capacity(t.len() + 2);
    s.push('"');
    for c in t.chars() {
        match c {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            _ => s.push(c),
        }
    }
    s.push('"');
    s
}
pub fn simple(x: f32) -> String {
    if x.is_nan() { "nan".into() } else if x.is_infinite() { if x > 0.0 { "inf" } else { "-inf" }.into() } else if x != 0.0 && !(1e-5..1e15).contains(&x.abs()) { format!("{x:e}") } else { x.to_string() }
}
pub fn doble(x: f64) -> String {
    if x.is_nan() { "nan".into() } else if x.is_infinite() { if x > 0.0 { "inf" } else { "-inf" }.into() } else if x != 0.0 && !(1e-5..1e15).contains(&x.abs()) { format!("{x:e}") } else { x.to_string() }
}
fn con_punto(t: String) -> String {
    if t.contains(['.', 'e', 'n']) { t } else { t + ".0" }
}
impl Var {
    pub fn texto(&self) -> String {
        let mut s = String::new();
        self.escribir(&mut s);
        s
    }
    fn escribir(&self, s: &mut String) {
        fn junta(s: &mut String, c: &str, v: impl Iterator<Item = String>) {
            _ = write!(s, "{c}({})", v.collect::<Vec<_>>().join(", "));
        }
        match self {
            Nulo => s.push_str("null"),
            Logico(x) => _ = write!(s, "{x}"),
            Entero(x) => _ = write!(s, "{x}"),
            Simple(x) => s.push_str(&con_punto(simple(*x))),
            Doble(x) => s.push_str(&con_punto(doble(*x))),
            Texto(t) => s.push_str(&comillas(t)),
            Nombre(t) => _ = write!(s, "&{}", comillas(t)),
            Ruta(t) => _ = write!(s, "NodePath({})", comillas(t)),
            Reales(c, v) => junta(s, c, v.iter().map(|x| simple(*x))),
            RealesD(c, v) => junta(s, c, v.iter().map(|x| doble(*x))),
            Enteros(c, v) => junta(s, c, v.iter().map(i64::to_string)),
            Textos(c, v) => junta(s, c, v.iter().map(|x| comillas(x).replace('\n', "\\n").replace('\r', "\\r").replace('\t', "\\t"))),
            Lista(v) => {
                s.push('[');
                for (k, x) in v.iter().enumerate() {
                    if k > 0 {
                        s.push_str(", ");
                    }
                    x.escribir(s);
                }
                s.push(']');
            }
            Mapa(v) => {
                s.push('{');
                for (k, (a, b)) in v.iter().enumerate() {
                    s.push_str(if k > 0 { ",\n" } else { "\n" });
                    a.escribir(s);
                    s.push_str(": ");
                    b.escribir(s);
                }
                s.push_str(if v.is_empty() { "}" } else { "\n}" });
            }
            Externo(i) => _ = write!(s, "ExtResource({i})"),
            Interno(i) => _ = write!(s, "SubResource({i})"),
            Objeto(c, p) => {
                _ = write!(s, "Object({c}");
                for (k, v) in p {
                    _ = write!(s, ",{}:", comillas(k));
                    v.escribir(s);
                }
                s.push(')');
            }
        }
    }
}

/// Reales de 32 bits, o de 64 si el motor se compiló con doble precisión.
fn reales(l: &mut Lector, c: &'static str, n: usize, d: bool) -> Res<Var> {
    if n.saturating_mul(if d { 8 } else { 4 }) > l.queda() {
        return Err("cuenta imposible".into());
    }
    if d { (0..n).map(|_| l.f64()).collect::<Res<_>>().map(|v| RealesD(c, v)) } else { (0..n).map(|_| l.f32()).collect::<Res<_>>().map(|v| Reales(c, v)) }
}
fn enteros(l: &mut Lector, c: &'static str, n: usize, largo: bool) -> Res<Var> {
    if n.saturating_mul(if largo { 8 } else { 4 }) > l.queda() {
        return Err("cuenta imposible".into());
    }
    (0..n).map(|_| if largo { l.i64() } else { l.i32().map(Into::into) }).collect::<Res<_>>().map(|v| Enteros(c, v))
}
/// El relleno depende del largo del dato y no de su posición; al final del archivo puede faltar.
fn relleno(l: &mut Lector, n: usize) {
    l.i += (n.wrapping_neg() & 3).min(l.queda());
}
fn crudos(l: &mut Lector, c: &'static str) -> Res<Var> {
    let b = l.bloque()?;
    relleno(l, b.len());
    Ok(Enteros(c, b.iter().map(|x| *x as i64).collect()))
}

// ------------------------------------------------------------------ project.binary y constantes de los guiones

/// `encode_variant`: la codificación que usan la red, el proyecto y los guiones compilados.
pub fn leer(l: &mut Lector, cuatro: bool, prof: usize) -> Res<Var> {
    if prof > 64 {
        return Err("valor demasiado anidado".into());
    }
    let cab = l.u32()?;
    let largo = cab & 0x1_0000 != 0;
    let t = cab & 0xff;
    // Se numeran con los tipos de Godot 4; los de Godot 3 se traducen.
    let t = if cuatro { t } else { *[0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 15, 16, 17, 18, 20, 22, 23, 24, 27, 28, 29, 30, 32, 34, 35, 36, 37].get(t as usize).ok_or("tipo de valor desconocido")? };
    let n = |a: &'static str, b: &'static str| if cuatro { a } else { b };
    let txt = |l: &mut Lector| -> Res<String> {
        let b = l.bloque()?;
        relleno(l, b.len());
        Ok(String::from_utf8_lossy(b).into_owned())
    };
    let cuenta = |l: &mut Lector, min| -> Res<usize> {
        let n = (l.u32()? & 0x7fff_ffff) as usize;
        if n.saturating_mul(min) > l.queda() { Err("cuenta imposible".into()) } else { Ok(n) }
    };
    Ok(match t {
        0 => Nulo,
        1 => Logico(l.u32()? != 0),
        2 => Entero(if largo { l.i64()? } else { l.i32()? as i64 }),
        3 => if largo { Doble(l.f64()?) } else { Simple(l.f32()?) },
        4 => Texto(txt(l)?),
        5 => reales(l, "Vector2", 2, largo)?,
        6 => enteros(l, "Vector2i", 2, false)?,
        7 => reales(l, "Rect2", 4, largo)?,
        8 => enteros(l, "Rect2i", 4, false)?,
        9 => reales(l, "Vector3", 3, largo)?,
        10 => enteros(l, "Vector3i", 3, false)?,
        11 => reales(l, "Transform2D", 6, largo)?,
        12 => reales(l, "Vector4", 4, largo)?,
        13 => enteros(l, "Vector4i", 4, false)?,
        14 => reales(l, "Plane", 4, largo)?,
        15 => reales(l, n("Quaternion", "Quat"), 4, largo)?,
        16 => reales(l, "AABB", 6, largo)?,
        17 => reales(l, "Basis", 9, largo)?,
        18 => reales(l, n("Transform3D", "Transform"), 12, largo)?,
        19 => reales(l, "Projection", 16, largo)?,
        20 => reales(l, "Color", 4, false)?,
        21 => Nombre(txt(l)?),
        22 => {
            let c = l.u32()?;
            if c >> 31 == 0 {
                l.i -= 4;
                return Ok(Ruta(txt(l)?));
            }
            let (a, b, m) = ((c & 0x7fff_ffff) as usize, l.u32()? as usize, l.u32()?);
            if a.saturating_add(b) > l.queda() / 4 {
                return Err("cuenta imposible".into());
            }
            let p: Vec<String> = (0..a).map(|_| txt(l)).collect::<Res<_>>()?;
            let mut s = format!("{}{}", if m & 1 != 0 { "/" } else { "" }, p.join("/"));
            for _ in 0..b {
                _ = write!(s, ":{}", txt(l)?);
            }
            Ruta(s)
        }
        24 => {
            if largo {
                l.u64()?;
                return Ok(Nulo);
            }
            let c = txt(l)?;
            if c.is_empty() {
                return Ok(Nulo);
            }
            let n = cuenta(l, 8)?;
            Objeto(c, (0..n).map(|_| Ok((txt(l)?, leer(l, cuatro, prof + 1)?))).collect::<Res<_>>()?)
        }
        27 => {
            // Diccionario con tipos: dos bits para la clave y dos para el valor.
            for k in [cab >> 16 & 3, cab >> 18 & 3] {
                contenido(l, k)?;
            }
            let n = cuenta(l, 8)?;
            Mapa((0..n).map(|_| Ok((leer(l, cuatro, prof + 1)?, leer(l, cuatro, prof + 1)?))).collect::<Res<_>>()?)
        }
        28 => {
            contenido(l, cab >> 16 & 3)?;
            let n = cuenta(l, 4)?;
            Lista((0..n).map(|_| leer(l, cuatro, prof + 1)).collect::<Res<_>>()?)
        }
        29 => crudos(l, n("PackedByteArray", "PoolByteArray"))?,
        30 => { let k = cuenta(l, 4)?; enteros(l, n("PackedInt32Array", "PoolIntArray"), k, false)? }
        31 => { let k = cuenta(l, 8)?; enteros(l, "PackedInt64Array", k, true)? }
        32 => { let k = cuenta(l, 4)?; reales(l, n("PackedFloat32Array", "PoolRealArray"), k, false)? }
        33 => { let k = cuenta(l, 8)?; reales(l, "PackedFloat64Array", k, true)? }
        34 => { let k = cuenta(l, 4)?; Textos(n("PackedStringArray", "PoolStringArray"), (0..k).map(|_| txt(l).map(|t| t.trim_end_matches('\0').to_string())).collect::<Res<_>>()?) }
        35 => { let k = cuenta(l, 8)?; reales(l, n("PackedVector2Array", "PoolVector2Array"), k * 2, largo)? }
        36 => { let k = cuenta(l, 12)?; reales(l, n("PackedVector3Array", "PoolVector3Array"), k * 3, largo)? }
        37 => { let k = cuenta(l, 16)?; reales(l, n("PackedColorArray", "PoolColorArray"), k * 4, false)? }
        38 => { let k = cuenta(l, 16)?; reales(l, "PackedVector4Array", k * 4, largo)? }
        n => return Err(format!("tipo de valor {n} sin soporte")),
    })
}
/// Tipo de los elementos de una colección: ninguno, nativo, clase o guion. No cambia los valores.
fn contenido(l: &mut Lector, k: u32) -> Res<()> {
    match k {
        1 => _ = l.u32()?,
        2 | 3 => {
            let n = l.bloque()?.len();
            relleno(l, n);
        }
        _ => {}
    }
    Ok(())
}

// ------------------------------------------------------------------ recursos binarios

/// Contexto de un archivo RSRC.
pub struct Recurso<'a> {
    pub textos: &'a [String],
    pub cuatro: bool,
    pub doble: bool,
    /// Identificador de cada recurso externo e interno, tal como se cita.
    pub externos: &'a [String],
    pub internos: &'a [String],
}
impl Recurso<'_> {
    pub fn cadena(l: &mut Lector) -> Res<String> {
        l.texto().map(|t| t.trim_end_matches('\0').to_string())
    }
    /// Texto por índice o, con el bit alto, en línea.
    pub fn nombre(&self, l: &mut Lector) -> Res<String> {
        let n = l.u32()?;
        if n >> 31 == 0 {
            return self.textos.get(n as usize).cloned().ok_or("nombre fuera de la tabla".into());
        }
        Ok(String::from_utf8_lossy(l.bytes((n & 0x7fff_ffff) as usize)?).trim_end_matches('\0').to_string())
    }
    pub fn valor(&self, l: &mut Lector, prof: usize) -> Res<Var> {
        if prof > 64 {
            return Err("valor demasiado anidado".into());
        }
        let (c, d) = (self.cuatro, self.doble);
        let n = |a: &'static str, b: &'static str| if c { a } else { b };
        Ok(match l.u32()? {
            1 => Nulo,
            2 => Logico(l.u32()? != 0),
            3 => Entero(l.i32()? as i64),
            4 => Simple(l.f32()?),
            5 => Texto(Self::cadena(l)?),
            10 => reales(l, "Vector2", 2, d)?,
            11 => reales(l, "Rect2", 4, d)?,
            12 => reales(l, "Vector3", 3, d)?,
            13 => reales(l, "Plane", 4, d)?,
            14 => reales(l, n("Quaternion", "Quat"), 4, d)?,
            15 => reales(l, "AABB", 6, d)?,
            16 => reales(l, "Basis", 9, d)?,
            17 => reales(l, n("Transform3D", "Transform"), 12, d)?,
            18 => reales(l, "Transform2D", 6, d)?,
            20 => reales(l, "Color", 4, false)?,
            22 => {
                let (a, b) = (l.u16()? as usize, l.u16()?);
                let p: Vec<String> = (0..a).map(|_| self.nombre(l)).collect::<Res<_>>()?;
                let mut s = format!("{}{}", if b & 0x8000 != 0 { "/" } else { "" }, p.join("/"));
                for _ in 0..b & 0x7fff {
                    _ = write!(s, ":{}", self.nombre(l)?);
                }
                Ruta(s)
            }
            23 => {
                l.u32()?;
                Nulo
            }
            24 => match l.u32()? {
                0 => Nulo,
                1 => {
                    let (t, p) = (Self::cadena(l)?, Self::cadena(l)?);
                    Externo(format!("{} {}", comillas(&t), comillas(&p)))
                }
                2 => {
                    let k = l.u32()? as usize;
                    Interno(self.internos.get(if c { k } else { k.wrapping_sub(1) }).cloned().ok_or("recurso interno inexistente")?)
                }
                3 => Externo(self.externos.get(l.u32()? as usize).cloned().ok_or("recurso externo inexistente")?),
                n => return Err(format!("clase de objeto {n} desconocida")),
            },
            26 => {
                let n = (l.u32()? & 0x7fff_ffff) as usize;
                if n > l.queda() / 8 {
                    return Err("cuenta imposible".into());
                }
                Mapa((0..n).map(|_| Ok((self.valor(l, prof + 1)?, self.valor(l, prof + 1)?))).collect::<Res<_>>()?)
            }
            30 => {
                let n = (l.u32()? & 0x7fff_ffff) as usize;
                if n > l.queda() / 4 {
                    return Err("cuenta imposible".into());
                }
                Lista((0..n).map(|_| self.valor(l, prof + 1)).collect::<Res<_>>()?)
            }
            31 => crudos(l, n("PackedByteArray", "PoolByteArray"))?,
            32 => { let k = l.cuenta(4)?; enteros(l, n("PackedInt32Array", "PoolIntArray"), k, false)? }
            33 => { let k = l.cuenta(4)?; reales(l, n("PackedFloat32Array", "PoolRealArray"), k, false)? }
            34 => { let k = l.cuenta(4)?; Textos(n("PackedStringArray", "PoolStringArray"), (0..k).map(|_| Self::cadena(l)).collect::<Res<_>>()?) }
            35 => { let k = l.cuenta(12)?; reales(l, n("PackedVector3Array", "PoolVector3Array"), k * 3, d)? }
            36 => { let k = l.cuenta(16)?; reales(l, n("PackedColorArray", "PoolColorArray"), k * 4, false)? }
            37 => { let k = l.cuenta(8)?; reales(l, n("PackedVector2Array", "PoolVector2Array"), k * 2, d)? }
            40 => Entero(l.i64()?),
            41 => Doble(l.f64()?),
            42 | 43 => Nulo,
            44 => Nombre(Self::cadena(l)?),
            45 => enteros(l, "Vector2i", 2, false)?,
            46 => enteros(l, "Rect2i", 4, false)?,
            47 => enteros(l, "Vector3i", 3, false)?,
            48 => { let k = l.cuenta(8)?; enteros(l, "PackedInt64Array", k, true)? }
            49 => { let k = l.cuenta(8)?; reales(l, "PackedFloat64Array", k, true)? }
            50 => reales(l, "Vector4", 4, d)?,
            51 => enteros(l, "Vector4i", 4, false)?,
            52 => reales(l, "Projection", 16, d)?,
            53 => { let k = l.cuenta(16)?; reales(l, "PackedVector4Array", k * 4, d)? }
            n => return Err(format!("tipo de valor {n} sin soporte")),
        })
    }
}
