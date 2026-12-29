//! Valores guardados con su nombre y su tipo. Los juegos preparados con IoStore no los llevan: solo se entienden
//! con las clases del ejecutable, y así se dice.
use super::iostore::texto;
use super::paquete::{Exporta, Paquete};
use crate::util::*;
use serde_json::{Map, Value, json};

const HONDO: usize = 40;

struct Tipo {
    nombre: String,
    dentro: Vec<Tipo>,
}
struct Marca {
    nombre: String,
    tipo: Tipo,
    largo: usize,
    indice: i32,
    logico: bool,
}
fn tipo(p: &Paquete, l: &mut Lector, h: usize) -> Res<Tipo> {
    if h > 12 {
        return Err("tipo demasiado anidado".into());
    }
    let nombre = p.nombre_en(l)?;
    let n = l.cuenta(12)?;
    if n > 8 {
        return Err("tipo imposible".into());
    }
    Ok(Tipo { nombre, dentro: (0..n).map(|_| tipo(p, l, h + 1)).collect::<Res<_>>()? })
}
fn marca(p: &Paquete, l: &mut Lector) -> Res<Option<Marca>> {
    let nombre = p.nombre_en(l)?;
    if nombre == "None" {
        return Ok(None);
    }
    if p.version.ue5 >= 1012 {
        let tipo = tipo(p, l, 0)?;
        let largo = us(l.i32()?)?;
        let m = l.u8()?;
        let indice = if m & 1 != 0 { l.i32()? } else { 0 };
        if m & 2 != 0 { l.bytes(16)?; }
        if m & 4 != 0 { extra(l)?; }
        return Ok(Some(Marca { nombre, tipo, largo, indice, logico: m & 0x10 != 0 }));
    }
    let t = p.nombre_en(l)?;
    let (largo, indice) = (us(l.i32()?)?, l.i32()?);
    let mut logico = false;
    let hoja = |n: String| Tipo { nombre: n, dentro: vec![] };
    let mut dentro = vec![];
    match &*t {
        "StructProperty" => { dentro.push(hoja(p.nombre_en(l)?)); l.bytes(16)?; }
        "BoolProperty" => logico = l.u8()? != 0,
        "ByteProperty" | "EnumProperty" | "ArrayProperty" | "SetProperty" | "OptionalProperty" => dentro.push(hoja(p.nombre_en(l)?)),
        "MapProperty" => { dentro.push(hoja(p.nombre_en(l)?)); dentro.push(hoja(p.nombre_en(l)?)); }
        _ => {}
    }
    if l.u8()? != 0 {
        l.bytes(16)?;
    }
    if p.version.ue5 >= 1011 {
        extra(l)?;
    }
    Ok(Some(Marca { nombre, tipo: Tipo { nombre: t, dentro }, largo, indice, logico }))
}
fn extra(l: &mut Lector) -> Res<()> {
    if l.u8()? & 2 != 0 { l.bytes(5).map(|_| ()) } else { Ok(()) }
}
/// Propiedades hasta su final. Las que no se entienden dicen cuántos bytes ocupan.
pub fn lista(p: &Paquete, l: &mut Lector, h: usize) -> Res<Map<String, Value>> {
    if h > HONDO {
        return Err("propiedades demasiado anidadas".into());
    }
    let mut m = Map::new();
    while let Some(k) = marca(p, l)? {
        let b = l.bytes(k.largo)?;
        let v = if k.tipo.nombre == "BoolProperty" { json!(k.logico) } else {
            let mut d = Lector::nuevo(b, false);
            match valor(p, &mut d, &k.tipo, h + 1, true) {
                Ok(v) if d.queda() == 0 => v,
                _ => json!({ "sin interpretar": k.tipo.nombre, "bytes": b.len() }),
            }
        };
        m.insert(if k.indice > 0 { format!("{}[{}]", k.nombre, k.indice) } else { k.nombre }, v);
    }
    Ok(m)
}
fn valor(p: &Paquete, l: &mut Lector, t: &Tipo, h: usize, suelto: bool) -> Res<Value> {
    if h > HONDO {
        return Err("propiedades demasiado anidadas".into());
    }
    let dentro = |i: usize| t.dentro.get(i).ok_or("tipo ausente");
    let refe = |l: &mut Lector| -> Res<Value> {
        let i = l.i32()?;
        if !p.vale(i) { return Err("referencia inexistente".into()); }
        Ok(if i == 0 { Value::Null } else { json!(format!("{}'{}'", p.clase_de(i), p.ruta_de(i))) })
    };
    Ok(match &*t.nombre {
        "IntProperty" => json!(l.i32()?),
        "Int8Property" => json!(l.u8()? as i8),
        "Int16Property" => json!(l.i16()?),
        "Int64Property" => json!(l.i64()?),
        "UInt16Property" => json!(l.u16()?),
        "UInt32Property" => json!(l.u32()?),
        "UInt64Property" => json!(l.u64()?),
        "FloatProperty" => json!(l.f32()?),
        "DoubleProperty" => json!(l.f64()?),
        "BoolProperty" => json!(l.u8()? != 0),
        // Con enumeración, un nombre; sin ella, un byte.
        "ByteProperty" if suelto && l.queda() == 1 || !suelto && t.dentro.is_empty() => json!(l.u8()?),
        "ByteProperty" | "EnumProperty" | "NameProperty" => json!(p.nombre_en(l)?),
        "StrProperty" => json!(texto(l)?),
        "ObjectProperty" | "ClassProperty" | "WeakObjectProperty" | "LazyObjectProperty" | "InterfaceProperty" => refe(l)?,
        "SoftObjectProperty" | "SoftClassProperty" => ruta_blanda(p, l)?,
        "TextProperty" => texto_visible(l)?,
        "DelegateProperty" => json!([refe(l)?, p.nombre_en(l)?]),
        "StructProperty" => estructura(p, l, &t.dentro.first().ok_or("tipo ausente")?.nombre, h)?,
        "ArrayProperty" | "SetProperty" => {
            let de = dentro(0)?;
            if t.nombre == "SetProperty" && l.i32()? != 0 {
                return Err("conjunto con bajas".into());
            }
            let n = l.cuenta(1)?;
            let mut propio = None;
            if de.nombre == "StructProperty" && p.version.ue5 < 1012 && t.nombre == "ArrayProperty" {
                // Antes de 5.4 la lista repite la ficha de su estructura.
                let k = marca(p, l)?.ok_or("ficha ausente")?;
                propio = k.tipo.dentro.into_iter().next().map(|x| x.nombre);
            }
            let mut v = vec![];
            for _ in 0..n {
                v.push(match &propio { Some(s) => estructura(p, l, s, h + 1)?, None => valor(p, l, de, h + 1, false)? });
            }
            Value::Array(v)
        }
        "MapProperty" => {
            if l.i32()? != 0 {
                return Err("tabla con bajas".into());
            }
            let (a, b) = (dentro(0)?, dentro(1)?);
            Value::Array((0..l.cuenta(2)?).map(|_| Ok(json!({ "clave": valor(p, l, a, h + 1, false)?, "valor": valor(p, l, b, h + 1, false)? }))).collect::<Res<_>>()?)
        }
        x => return Err(format!("tipo {x} sin soporte")),
    })
}
fn ruta_blanda(p: &Paquete, l: &mut Lector) -> Res<Value> {
    if p.version.ue5 >= 1008 {
        // La ruta está en una lista de la cabecera que aquí no se lee.
        return Err("ruta en la cabecera".into());
    }
    let n = if p.version.ue5 >= 1007 { format!("{}.{}", p.nombre_en(l)?, p.nombre_en(l)?) } else { p.nombre_en(l)? };
    let s = texto(l)?;
    Ok(json!(if s.is_empty() { n } else { format!("{n}:{s}") }))
}
fn texto_visible(l: &mut Lector) -> Res<Value> {
    l.u32()?;
    Ok(match l.u8()? {
        0 => { texto(l)?; texto(l)?; json!(texto(l)?) }
        255 => if l.queda() >= 4 && l.u32()? != 0 { json!(texto(l)?) } else { json!("") },
        11 => { let i = l.u32()?; l.u32()?; json!({ "tabla": i, "clave": texto(l)? }) }
        _ => return Err("texto de otra clase".into()),
    })
}
fn estructura(p: &Paquete, l: &mut Lector, n: &str, h: usize) -> Res<Value> {
    let doble = p.version.ue5 >= 1004;
    let reales = |l: &mut Lector, v: &[&str]| -> Res<Value> {
        let mut m = Map::new();
        for k in v {
            m.insert(k.to_string(), if doble { json!(l.f64()?) } else { json!(l.f32()?) });
        }
        Ok(Value::Object(m))
    };
    Ok(match n {
        "Vector" => reales(l, &["X", "Y", "Z"])?,
        "Rotator" => reales(l, &["Pitch", "Yaw", "Roll"])?,
        "Vector2D" => reales(l, &["X", "Y"])?,
        "Quat" | "Vector4" => reales(l, &["X", "Y", "Z", "W"])?,
        "LinearColor" => json!({ "R": l.f32()?, "G": l.f32()?, "B": l.f32()?, "A": l.f32()? }),
        "Color" => { let c = l.bytes(4)?; json!(format!("#{:02x}{:02x}{:02x}{:02x}", c[2], c[1], c[0], c[3])) }
        "Guid" => json!(hex(l.bytes(16)?)),
        "IntPoint" => json!({ "X": l.i32()?, "Y": l.i32()? }),
        "IntVector" => json!({ "X": l.i32()?, "Y": l.i32()?, "Z": l.i32()? }),
        "DateTime" | "Timespan" => json!(l.i64()?),
        "FrameNumber" => json!(l.i32()?),
        "SoftObjectPath" | "SoftClassPath" => ruta_blanda(p, l)?,
        "GameplayTagContainer" => Value::Array((0..l.cuenta(8)?).map(|_| p.nombre_en(l).map(Value::String)).collect::<Res<_>>()?),
        _ => Value::Object(lista(p, l, h + 1)?),
    })
}
/// Propiedades de una exportación y, si es una tabla de datos, sus filas.
pub fn exportacion(p: &Paquete, e: &Exporta) -> Res<Value> {
    let mut l = Lector::nuevo(p.datos(e), false);
    let c = p.nombre_de(e.clase);
    // Cada objeto (no las estructuras que lleva dentro) empieza diciendo si trae cambios sobre su plantilla.
    if p.version.ue5 >= 1011 && l.u8()? & 2 != 0 {
        l.u8()?;
    }
    let mut m = lista(p, &mut l, 0)?;
    if c.ends_with("DataTable") {
        let filas = |l: &mut Lector| -> Res<Value> {
            if l.u32()? != 0 {
                l.bytes(16)?;
            }
            let mut f = Map::new();
            for _ in 0..l.cuenta(16)? {
                f.insert(p.nombre_en(l)?, Value::Object(lista(p, l, 1)?));
            }
            Ok(Value::Object(f))
        };
        m.insert("Rows".into(), filas(&mut l).unwrap_or_else(|x| json!({ "sin interpretar": x })));
    }
    Ok(Value::Object(m))
}
/// Nombre y paquete de lo citado: `Material'/Game/Roca.Roca'`.
pub fn cita(v: &Value) -> Option<(String, String)> {
    let r = v.as_str()?.split('\'').nth(1)?;
    let (paquete, nombre) = r.split_once(['.', ':'])?;
    Some((nombre.rsplit(['.', ':']).next()?.into(), paquete.into()))
}
