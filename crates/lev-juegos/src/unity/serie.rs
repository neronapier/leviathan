//! SerializedFile: el archivo de objetos de Unity (.assets, level*, globalgamemanagers, CAB-*).
use super::arbol::Nodo;
use crate::util::*;
use std::ops::Range;

#[derive(Default)]
pub struct Tipo {
    pub clase: i32,
    /// Para MonoBehaviour: posición de su MonoScript en `guiones`.
    pub guion: i16,
    pub arbol: Vec<Nodo>,
}
pub struct Objeto {
    pub id: i64,
    pub clase: i32,
    pub tipo: usize,
    pub datos: Range<usize>,
}
/// Referencia a un objeto: archivo (0 es este mismo; n es el externo n-1) e identificador.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ref {
    pub archivo: i32,
    pub id: i64,
}
pub struct Serie {
    pub formato: u32,
    pub version: String,
    pub plataforma: i32,
    pub grande: bool,
    pub tipos: Vec<Tipo>,
    pub objetos: Vec<Objeto>,
    pub guiones: Vec<Ref>,
    pub externos: Vec<String>,
}

/// Los formatos comprobados con archivos reales van de 15 a 26; los anteriores al 9 no se abren.
fn cabecera(b: &[u8]) -> Option<(u32, usize, bool, usize)> {
    let mut l = Lector::nuevo(b, true);
    let (_, mut fin, formato, mut datos) = (l.u32().ok()?, l.u32().ok()? as u64, l.u32().ok()?, l.u32().ok()? as u64);
    if !(9..=30).contains(&formato) {
        return None;
    }
    let grande = l.u8().ok()?;
    if grande > 1 || l.bytes(3).ok()? != [0, 0, 0] {
        return None;
    }
    if formato >= 22 {
        l.u32().ok()?;
        fin = l.u64().ok()?;
        datos = l.u64().ok()?;
        l.u64().ok()?;
    }
    // El tamaño declarado debe cuadrar: es la única marca del formato.
    (fin == b.len() as u64 && datos <= fin).then_some((formato, datos as usize, grande == 1, l.i))
}
pub fn es(b: &[u8]) -> bool {
    cabecera(b).is_some_and(|(_, _, _, i)| b.get(i).is_some_and(u8::is_ascii_digit))
}
pub fn abrir(b: &[u8]) -> Res<Serie> {
    let (formato, base, grande, i) = cabecera(b).ok_or("no es un SerializedFile completo de Unity 3.5 o posterior")?;
    let mut l = Lector { b, i, grande };
    let version = l.cadena0()?;
    let plataforma = l.i32()?;
    let con_arbol = formato < 13 || l.u8()? != 0;
    let mut tipos = vec![];
    for _ in 0..l.cuenta(4)? {
        tipos.push(tipo(&mut l, formato, con_arbol)?);
    }
    let ids_largos = formato >= 14 || (7..14).contains(&formato) && l.i32()? != 0;
    let id = |l: &mut Lector| -> Res<i64> {
        if formato >= 14 {
            l.alinea(4);
        }
        if ids_largos { l.i64() } else { l.i32().map(Into::into) }
    };
    let mut objetos = vec![];
    for _ in 0..l.cuenta(12)? {
        let id = id(&mut l)?;
        let p = if formato >= 22 { us(l.i64()?)? } else { l.u32()? as usize };
        let n = l.u32()? as usize;
        let t = l.i32()?;
        let (clase, tipo) = if formato < 16 {
            let clase = l.u16()? as i32;
            (clase, tipos.iter().position(|x| x.clase == t).unwrap_or(usize::MAX))
        } else {
            let t = us(t)?;
            (tipos.get(t).ok_or("objeto con un tipo que no existe")?.clase, t)
        };
        if formato < 11 {
            l.u16()?;
        }
        if (11..17).contains(&formato) {
            l.i16()?;
        }
        if matches!(formato, 15 | 16) {
            l.u8()?;
        }
        let p = base.checked_add(p).ok_or("objeto fuera del archivo")?;
        tramo(b, p, n).map_err(|_| format!("el objeto {id} se sale del archivo"))?;
        objetos.push(Objeto { id, clase, tipo, datos: p..p + n });
    }
    let mut guiones = vec![];
    if formato >= 11 {
        for _ in 0..l.cuenta(8)? {
            guiones.push(Ref { archivo: l.i32()?, id: id(&mut l)? });
        }
    }
    let mut externos = vec![];
    for _ in 0..l.cuenta(21)? {
        l.cadena0()?;
        l.bytes(20)?;
        externos.push(l.cadena0()?);
    }
    Ok(Serie { formato, version, plataforma, grande, tipos, objetos, guiones, externos })
}
fn tipo(l: &mut Lector, formato: u32, con_arbol: bool) -> Res<Tipo> {
    let clase = l.i32()?;
    if formato >= 16 {
        l.u8()?;
    }
    let guion = if formato >= 17 { l.i16()? } else { -1 };
    if formato >= 13 {
        if formato < 16 && clase < 0 || formato >= 16 && clase == 114 {
            l.bytes(16)?;
        }
        l.bytes(16)?;
    }
    let mut arbol = vec![];
    if con_arbol {
        arbol = super::arbol::leer(l, formato)?;
        if formato >= 21 {
            let n = l.cuenta(4)?;
            l.bytes(n * 4)?;
        }
    }
    Ok(Tipo { clase, guion, arbol })
}
