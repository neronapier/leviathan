//! `pclntab` de Go: enumera todas las funciones con su nombre, también en binarios sin símbolos.

use crate::carga::Carga;
use crate::lectura::{cadena, trozo, u32, u64};
use crate::modelo::*;
use rayon::prelude::*;

pub struct Funcion {
    pub dir: u64,
    pub fin: u64,
    pub nombre: String,
}

#[derive(Clone, Copy, PartialEq)]
enum Version {
    V12,
    V116,
    V118,
    V120,
}

pub fn pclntab(c: &mut Carga) -> Vec<Funcion> {
    let ancho = c.bin.arquitectura.bytes_puntero();
    let con_nombre = c.bin.regiones.iter().filter(|r| r.nombre.contains("gopclntab"));
    let otras = c.bin.regiones.iter().filter(|r| !r.nombre.contains("gopclntab") && !r.x);
    for r in con_nombre.chain(otras) {
        for p in (0..r.datos.len()).step_by(4) {
            let v = match u32(&r.datos, p) {
                Some(0xffff_fffb) => Version::V12,
                Some(0xffff_fffa) => Version::V116,
                Some(0xffff_fff0) => Version::V118,
                Some(0xffff_fff1) => Version::V120,
                _ => continue,
            };
            let t = &r.datos[p..];
            if t.get(4..6) != Some(&[0, 0]) || !matches!(t.get(6), Some(1 | 4)) || t.get(7) != Some(&(ancho as u8)) {
                continue;
            }
            if let Some(f) = leer(&c.bin, r.dir + p as u64, t, v, ancho).filter(|f| !f.is_empty()) {
                let v = match v {
                    Version::V12 => "1.2 a 1.15",
                    Version::V116 => "1.16 o 1.17",
                    Version::V118 => "1.18 o 1.19",
                    Version::V120 => "1.20 o posterior",
                };
                c.bin.go = Some(v.into());
                return f;
            }
        }
    }
    vec![]
}

fn leer(bin: &Binario, dir: u64, t: &[u8], v: Version, ancho: usize) -> Option<Vec<Funcion>> {
    let pal = |p: usize| if ancho == 8 { u64(t, p) } else { u32(t, p).map(u64::from) };
    let campo = |i: usize| pal(8 + i * ancho);
    let n = usize::try_from(campo(0)?).ok()?;
    let (nombres, tabla, mut texto) = match v {
        Version::V12 => (0, 8 + ancho, 0),
        Version::V116 => (campo(2)? as usize, campo(6)? as usize, 0),
        _ => (campo(3)? as usize, campo(7)? as usize, campo(2)?),
    };
    let nuevo = matches!(v, Version::V118 | Version::V120);
    let paso = if nuevo { 8 } else { 2 * ancho };
    // Las posiciones de las funciones son relativas a la tabla, o a toda la pclntab en las versiones antiguas.
    let origen = if v == Version::V12 { 0 } else { tabla };
    let tab = trozo(t, tabla as u64, (n as u64).checked_add(1)?.checked_mul(paso as u64)?);
    if n == 0 || tab.len() < n * paso + paso / 2 {
        return None;
    }
    let entrada = |i: usize| -> Option<(u64, u64)> {
        let p = i * paso;
        Some(if nuevo { (u32(tab, p)?.into(), u32(tab, p + 4).unwrap_or(0).into()) } else if ancho == 8 { (u64(tab, p)?, u64(tab, p + 8).unwrap_or(0)) } else { (u32(tab, p)?.into(), u32(tab, p + 4).unwrap_or(0).into()) })
    };
    if nuevo && !bin.es_codigo(texto) {
        // Go moderno deja a cero el inicio del texto: es el de la sección, tras el código de arranque de C si lo hay.
        texto = inicio_texto(bin, dir, entrada(0)?.0)?;
    }
    let f: Vec<Funcion> = (0..n)
        .into_par_iter()
        .filter_map(|i| {
            let (e, pos) = entrada(i)?;
            let sig = entrada(i + 1)?.0;
            let q = origen.checked_add(usize::try_from(pos).ok()?)?;
            let nom = u32(t, q.checked_add(if nuevo { 4 } else { ancho })?)? as usize;
            let dir = texto.wrapping_add(e);
            Some(Funcion { dir, fin: texto.wrapping_add(sig), nombre: cadena(t, nombres.checked_add(nom)?).unwrap_or_default() })
        })
        .filter(|f| bin.es_codigo(f.dir) && f.fin > f.dir)
        .collect();
    (f.len() * 10 >= n * 9).then_some(f)
}

/// Inicio del texto de Go según `moduledata`: su primer campo apunta a la pclntab, `minpc` es la primera función
/// y `text` el origen que se busca. Con enlazador externo no coincide con el de la sección.
fn inicio_texto(bin: &Binario, tabla: u64, primera: u64) -> Option<u64> {
    let ancho = bin.arquitectura.bytes_puntero();
    let aguja = &tabla.to_le_bytes()[..ancho];
    for r in bin.regiones.iter().filter(|r| r.w) {
        for (i, _) in r.datos.chunks_exact(ancho).enumerate().filter(|(_, x)| *x == aguja) {
            let campo = |k: usize| bin.puntero(r.dir + ((i + k) * ancho) as u64);
            if let (Some(minimo), Some(texto)) = (campo(20), campo(22))
                && texto.wrapping_add(primera) == minimo
                && bin.es_codigo(texto)
            {
                return Some(texto);
            }
        }
    }
    bin.regiones.iter().filter(|r| r.x).find(|r| matches!(r.nombre.as_str(), ".text" | "__text")).map(|r| r.dir)
}
