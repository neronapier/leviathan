//! Cómo se mezcla una superficie con lo que tiene detrás y si se ve por las dos caras, según su material.
//!
//! En los juegos terminados las propiedades van numeradas, y su número cambia con cada versión del motor. Aquí están solo los
//! de la 5.9, observados en las fichas de clases de un ejecutable de esa versión; en las demás no se adivina.
use super::paquete::{Exporta, Paquete};
use crate::Arbol;
use crate::util::*;
use serde_json::Value;

/// Lo que un material cambia sobre aquel del que hereda.
#[derive(Debug, Default, Clone, Copy, PartialEq)]
pub struct Superficie {
    /// 0 opaca, 1 recortada, 2 translúcida, 3 aditiva, 4 multiplicada, 5 y 6 con el alfa ya compuesto.
    pub mezcla: Option<u8>,
    /// Alfa por debajo del cual no se ve nada, si es recortada.
    pub corte: Option<f32>,
    pub dos_caras: Option<bool>,
}
impl Superficie {
    pub fn o(self, padre: Superficie) -> Self {
        Superficie { mezcla: self.mezcla.or(padre.mezcla), corte: self.corte.or(padre.corte), dos_caras: self.dos_caras.or(padre.dos_caras) }
    }
}
const MEZCLAS: [&str; 7] = ["BLEND_Opaque", "BLEND_Masked", "BLEND_Translucent", "BLEND_Additive", "BLEND_Modulate", "BLEND_AlphaComposite", "BLEND_AlphaHoldout"];
/// El umbral de los materiales que no lo cambian.
const CORTE: f32 = 0.3333;

/// ¿Es un proyecto del motor 5.9? Lo dice su `.uproject`, suelto o dentro de un `.pak`. Con un motor propio pone otra cosa.
pub fn conocida(a: &dyn Arbol) -> bool {
    let es = |b: &[u8]| serde_json::from_slice::<Value>(b.strip_prefix(b"\xef\xbb\xbf").unwrap_or(b)).is_ok_and(|v| v["EngineAssociation"] == "5.9");
    let proyecto = |r: &str| r.to_lowercase().ends_with(".uproject");
    let todas = || a.rutas().iter().chain(a.vecinos());
    let mut v: Vec<bool> = todas().filter(|r| proyecto(r)).filter_map(|r| a.leer(r)).map(|b| es(&b)).collect();
    for r in todas().filter(|r| r.to_lowercase().ends_with(".pak")) {
        let _ = protegido(|| {
            let Some(p) = super::pak::pie(a, r).filter(|p| !p.cifrado) else { return Ok(()) };
            for e in p.indice(a, r)?.iter().filter(|e| proyecto(&e.ruta) && !e.cifrada) { v.push(es(&p.contenido(a, r, e)?)) }
            Ok(())
        });
    }
    !v.is_empty() && v.iter().all(|x| *x)
}
/// Números de las propiedades presentes y si valen cero, que entonces no ocupan nada.
fn presentes(l: &mut Lector) -> Res<Vec<(usize, bool)>> {
    let (mut v, mut k) = (vec![], 0);
    let mut con_ceros = vec![];
    loop {
        let x = l.u16()? as usize;
        k += x & 0x7f;
        for _ in 0..x >> 9 {
            if x & 0x80 != 0 { con_ceros.push(v.len()) }
            v.push((k, false));
            k += 1;
        }
        if x & 0x100 != 0 { break }
        if k > 4096 || x == 0 { return Err("propiedades imposibles".into()) }
    }
    let n = con_ceros.len();
    let m = l.bytes(match n { 0 => 0, 1..=8 => 1, 9..=16 => 2, _ => n.div_ceil(32) * 4 })?;
    for (i, j) in con_ceros.into_iter().enumerate() { v[j].1 = m[i / 8] >> (i % 8) & 1 != 0 }
    Ok(v)
}
fn logico(l: &mut Lector) -> Res<bool> {
    match l.u8()? { 0 => Ok(false), 1 => Ok(true), _ => Err("no es un sí o un no".into()) }
}
fn mezcla(l: &mut Lector) -> Res<u8> {
    Some(l.u8()?).filter(|x| (*x as usize) < MEZCLAS.len()).ok_or_else(|| "mezcla imposible".into())
}
fn corte(l: &mut Lector) -> Res<f32> {
    Some(l.f32()?).filter(|x| x.is_finite() && x.abs() <= 16.0).ok_or_else(|| "umbral imposible".into())
}
fn entero(l: &mut Lector) -> Res<Superficie> {
    // Lo que no aparece vale lo de siempre.
    let mut s = Superficie { mezcla: Some(0), corte: Some(CORTE), dos_caras: Some(false) };
    for (k, cero) in presentes(l)?.into_iter().take_while(|x| x.0 <= 26) {
        match (k, cero) {
            (12, _) => s.mezcla = Some(if cero { 0 } else { mezcla(l)? }),
            (21, _) => s.corte = Some(if cero { 0.0 } else { corte(l)? }),
            (26, _) => s.dos_caras = Some(!cero && logico(l)?),
            (_, true) => {}
            (0..=9, _) => { l.i32()?; }
            (10, _) => { let n = l.cuenta(4)?; l.bytes(n * 4)?; }
            (11 | 13 | 14 | 18, _) => { l.u8()?; }
            (19 | 22..=25, _) => { logico(l)?; }
            (20, _) => for (k, cero) in presentes(l)? {
                if k != 0 { return Err("modelos de luz desconocidos".into()) }
                if !cero { l.u16()?; }
            },
            _ => return Err("propiedad que no se sabe saltar".into()),
        }
    }
    Ok(s)
}
/// Un parámetro cambiado: su nombre, dónde se aplica, su valor (de `ancho` bytes) y un identificador.
fn parametro(l: &mut Lector, ancho: usize) -> Res<()> {
    for (k, cero) in presentes(l)? {
        match (k, cero) {
            (0..=2, true) => {}
            (0, _) => for (k, cero) in presentes(l)? {
                let n = *[8, 1, 4].get(k).ok_or("parámetro desconocido")?;
                if !cero { l.bytes(n)?; }
            },
            (1, _) => { l.bytes(ancho)?; }
            (2, _) => { l.bytes(16)?; }
            _ => return Err("parámetro desconocido".into()),
        }
    }
    Ok(())
}
fn derivado(l: &mut Lector) -> Res<Superficie> {
    let v = presentes(l)?;
    if !v.iter().any(|x| x.0 == 34 && !x.1) { return Ok(Superficie::default()) }
    for (k, cero) in v.into_iter().take_while(|x| x.0 < 34) {
        match (k, cero) {
            (_, true) => {}
            (0..=10 | 12 | 13 | 22, _) => { l.i32()?; }
            (14..=20, _) => { logico(l)?; }
            (21, _) => { l.u8()?; }
            (23 | 24 | 26, _) => for _ in 0..l.cuenta(2)? { parametro(l, if k == 24 { 16 } else { 4 })? },
            _ => return Err("propiedad que no se sabe saltar".into()),
        }
    }
    // Primero, qué se cambia; después, por qué valor.
    let mut cambia = [false; 16];
    let mut s = Superficie { mezcla: Some(0), corte: Some(0.0), dos_caras: Some(false) };
    for (k, cero) in presentes(l)?.into_iter().take_while(|x| x.0 <= 27) {
        match (k, cero) {
            (0..=14, _) => cambia[k] = !cero && logico(l)?,
            (16, _) => s.dos_caras = Some(!cero && logico(l)?),
            (25, _) => s.mezcla = Some(if cero { 0 } else { mezcla(l)? }),
            (27, _) => s.corte = Some(if cero { 0.0 } else { corte(l)? }),
            (_, true) => {}
            (15, _) => { l.u32()?; }
            (17..=24, _) => { logico(l)?; }
            (26, _) => { l.u8()?; }
            _ => return Err("propiedad que no se sabe saltar".into()),
        }
    }
    Ok(Superficie { mezcla: s.mezcla.filter(|_| cambia[1]), corte: s.corte.filter(|_| cambia[0]), dos_caras: s.dos_caras.filter(|_| cambia[5]) })
}
/// Con las propiedades numeradas. `None` si algo no cuadra: entonces no se sabe.
pub fn numerada(p: &Paquete, e: &Exporta) -> Option<Superficie> {
    let mut l = Lector::nuevo(p.datos(e), false);
    protegido(|| if p.nombre_de(e.clase) == "Material" { entero(&mut l) } else { derivado(&mut l) }).ok()
}
/// Con las propiedades por su nombre: no depende de la versión.
pub fn nombrada(v: &Value, es_entero: bool) -> Option<Superficie> {
    let m = |v: &Value| match v {
        Value::Null => Some(0),
        v => MEZCLAS.iter().position(|x| v.as_str().is_some_and(|v| v.rsplit(':').next() == Some(x))).map(|x| x as u8),
    };
    let si = |v: &Value| v.as_bool().unwrap_or(false);
    let c = |v: &Value| v.as_f64().map(|x| x as f32);
    if es_entero {
        return Some(Superficie { mezcla: Some(m(&v["BlendMode"])?), corte: Some(c(&v["OpacityMaskClipValue"]).unwrap_or(CORTE)), dos_caras: Some(si(&v["TwoSided"])) });
    }
    let b = &v["BasePropertyOverrides"];
    let mut s = Superficie::default();
    if si(&b["bOverride_BlendMode"]) { s.mezcla = Some(m(&b["BlendMode"])?) }
    // El valor de fábrica de un umbral cambiado no consta: entonces no se sabe.
    if si(&b["bOverride_OpacityMaskClipValue"]) { s.corte = Some(c(&b["OpacityMaskClipValue"])?) }
    if si(&b["bOverride_TwoSided"]) { s.dos_caras = Some(si(&b["TwoSided"])) }
    Some(s)
}
