//! Ejecutables de archivo único (`PublishSingleFile`) y lanzadores nativos (apphost) de .NET.
//!
//! El paquete va detrás del lanzador nativo, así que da igual si este es PE, ELF o Mach-O: basta la firma.

use crate::pe::{u8_en, u32_en, u64_en};
use std::collections::HashSet;

/// SHA-256 de «.net core bundle»; los 8 bytes anteriores guardan la posición de la cabecera (0 si no hay paquete).
const FIRMA: [u8; 32] = [
    0x8b, 0x12, 0x02, 0xb9, 0x6a, 0x61, 0x20, 0x38, 0x72, 0x7b, 0x93, 0x02, 0x14, 0xd7, 0xa0, 0x32, 0x13, 0xf5, 0xb9, 0xe6, 0xef, 0xae, 0x33, 0x18,
    0xee, 0x3b, 0x2d, 0xce, 0x24, 0xb3, 0x6a, 0xae,
];
/// Mitad de la marca que el lanzador compara para saber si le han escrito el nombre de su DLL.
const MARCA_LANZADOR: &[u8] = b"c3ab8ff13720e8ad9047dd39466b3c89";
const MARCA_ENTERA: &[u8] = b"c3ab8ff13720e8ad9047dd39466b3c8974e592c2fa383d4a3960714caef0c4f2";

const MAX_ARCHIVOS: u32 = 50_000;
const MAX_ARCHIVO: u64 = 512 << 20;
const MAX_TOTAL: u64 = 2 << 30;

struct Entrada {
    pos: usize,
    tam: usize,
    /// Tamaño en el paquete si va comprimida.
    comprimido: Option<usize>,
    ruta: String,
}

/// Archivos de un ejecutable de archivo único. `None` si los bytes no son uno.
///
/// Las rutas son relativas, con «/», sin «..» y sin repetir.
pub fn paquete(d: &[u8]) -> Option<Result<Vec<(String, Vec<u8>)>, String>> {
    let cab = cabecera(d)?;
    Some(entradas(d, cab).and_then(|v| extraer(d, v)))
}

/// Posición de la cabecera del paquete.
fn cabecera(d: &[u8]) -> Option<usize> {
    let mut desde = 0;
    while let Some(i) = buscar(d, &FIRMA, desde) {
        if let Some(c) = i.checked_sub(8).and_then(|p| u64_en(d, p)) {
            // La cabecera va siempre detrás de la firma.
            if c > i as u64 && c < d.len() as u64 && matches!(u32_en(d, c as usize), Some(1..=64)) {
                return Some(c as usize);
            }
        }
        desde = i + 1;
    }
    None
}

fn entradas(d: &[u8], cab: usize) -> Result<Vec<Entrada>, String> {
    let mal = || "la lista de archivos del paquete está dañada".to_string();
    let version = u32_en(d, cab).ok_or_else(mal)?;
    if !matches!(version, 1 | 2 | 6) {
        return Err(format!("paquete de archivo único de una versión desconocida ({version})"));
    }
    let n = u32_en(d, cab + 8).ok_or_else(mal)?;
    if n > MAX_ARCHIVOS {
        return Err(format!("el paquete declara demasiados archivos ({n})"));
    }
    let mut p = cab + 12;
    cadena(d, &mut p).ok_or_else(mal)?;
    if version >= 2 {
        // Posición y tamaño de los dos .json, y banderas.
        p += 40;
    }
    let mut v = Vec::new();
    let mut vistas: HashSet<String> = HashSet::new();
    for _ in 0..n {
        let mut largo = || {
            let x = u64_en(d, p);
            p += 8;
            x
        };
        let pos = largo().ok_or_else(mal)?;
        let tam = largo().ok_or_else(mal)?;
        let comprimido = if version >= 6 { largo().ok_or_else(mal)? } else { 0 };
        p += 1; // Clase de archivo: no aporta nada que no diga su nombre.
        let nombre = cadena(d, &mut p).ok_or_else(mal)?;
        let ocupa = if comprimido != 0 { comprimido } else { tam };
        if pos.checked_add(ocupa).is_none_or(|f| f > d.len() as u64) {
            return Err(format!("«{}» apunta fuera del paquete", nombre.escape_debug()));
        }
        if tam > MAX_ARCHIVO {
            return Err(format!("«{}» declara un tamaño excesivo ({tam} bytes)", nombre.escape_debug()));
        }
        let segura = ruta_segura(&nombre);
        let mut ruta = segura.clone();
        let mut k = 1;
        while !vistas.insert(ruta.to_lowercase()) {
            k += 1;
            let corte = segura.rfind('.').filter(|i| *i > segura.rfind('/').map_or(0, |j| j + 1)).unwrap_or(segura.len());
            ruta = format!("{}_{k}{}", &segura[..corte], &segura[corte..]);
        }
        v.push(Entrada { pos: pos as usize, tam: tam as usize, comprimido: (comprimido != 0).then_some(comprimido as usize), ruta });
    }
    // Dos archivos no comparten bytes: así una entrada pequeña no puede multiplicarse.
    let mut orden: Vec<(usize, usize)> = v.iter().map(|e| (e.pos, e.pos + e.comprimido.unwrap_or(e.tam))).filter(|x| x.0 < x.1).collect();
    orden.sort_unstable();
    if orden.windows(2).any(|w| w[0].1 > w[1].0) {
        return Err("el paquete tiene archivos solapados".into());
    }
    // Un paquete real se comprime a la mitad o la tercera parte; lo que crece mucho más es una bomba.
    let tope = MAX_TOTAL.min((256 << 20) + 8 * d.len() as u64);
    if v.iter().map(|e| e.tam as u64).sum::<u64>() > tope {
        return Err(format!("el contenido del paquete pasa del límite de {} MiB", tope >> 20));
    }
    Ok(v)
}

fn extraer(d: &[u8], v: Vec<Entrada>) -> Result<Vec<(String, Vec<u8>)>, String> {
    use rayon::prelude::*;
    let uno = |e: Entrada| {
        let b = &d[e.pos..e.pos + e.comprimido.unwrap_or(e.tam)];
        let b = match e.comprimido {
            None => b.to_vec(),
            Some(_) => miniz_oxide::inflate::decompress_to_vec_with_limit(b, e.tam).ok().filter(|x| x.len() == e.tam).ok_or_else(|| format!("no se pudo descomprimir «{}»", e.ruta))?,
        };
        Ok((e.ruta, b))
    };
    crate::HILOS.ejecutar(|| v.into_par_iter().map(uno).collect())?
}

/// Cadena de .NET: largo en grupos de 7 bits y texto UTF-8.
fn cadena(d: &[u8], p: &mut usize) -> Option<String> {
    let mut n = 0usize;
    for i in 0..3 {
        let b = u8_en(d, *p)?;
        *p += 1;
        n |= ((b & 0x7f) as usize) << (7 * i);
        if b & 0x80 == 0 {
            let s = d.get(*p..p.checked_add(n)?)?;
            *p += n;
            return Some(String::from_utf8_lossy(s).into_owned());
        }
    }
    None
}

fn ruta_segura(s: &str) -> String {
    let partes: Vec<String> = s
        .split(['/', '\\'])
        .filter(|p| !p.is_empty() && p.trim_matches(['.', ' ']) != "")
        .map(|p| p.chars().take(200).map(|c| if c.is_control() || matches!(c, ':' | '*' | '?' | '"' | '<' | '>' | '|') { '_' } else { c }).collect())
        .collect();
    if partes.is_empty() { "sin_nombre".into() } else { partes.join("/") }
}

/// Si es el lanzador nativo corriente de una aplicación .NET (apphost), la DLL que carga. No lleva código propio.
/// Un ejecutable de archivo único no lo es: su código va dentro (`paquete`).
pub fn lanzador(d: &[u8]) -> Option<String> {
    if cabecera(d).is_some() {
        return None;
    }
    buscar(d, MARCA_LANZADOR, 0)?;
    // El nombre ocupa un hueco de 1024 bytes relleno de ceros.
    const HUECO: usize = 1024;
    let mut desde = 0;
    while let Some(i) = buscar_dll(d, desde) {
        let fin = i + 4;
        desde = fin;
        let ini = d[..i].iter().rev().take(HUECO).position(|b| *b == 0).map_or(0, |k| i - k);
        let Some(resto) = d.get(fin..ini + HUECO) else { continue };
        if !resto.iter().all(|b| *b == 0) {
            continue;
        }
        if let Ok(s) = std::str::from_utf8(&d[ini..fin]) {
            if s.len() > 4 && !s.chars().any(char::is_control) {
                return Some(s.to_string());
            }
        }
    }
    None
}

/// ¿Es un apphost al que aún no se le ha escrito el nombre de la DLL (plantilla del SDK)?
pub(crate) fn es_plantilla(d: &[u8]) -> bool {
    buscar(d, MARCA_ENTERA, 0).is_some()
}

fn buscar_dll(d: &[u8], desde: usize) -> Option<usize> {
    let mut p = desde;
    loop {
        let i = buscar(d, b"\0", p)?;
        if i >= 4 && i >= desde + 4 && d[i - 4..i].eq_ignore_ascii_case(b".dll") {
            return Some(i - 4);
        }
        // Las rachas de ceros se saltan de una vez.
        p = i + d[i..].iter().take_while(|b| **b == 0).count();
    }
}

/// Primera aparición de `que` desde `desde`.
pub(crate) fn buscar(d: &[u8], que: &[u8], desde: usize) -> Option<usize> {
    let (a, resto) = que.split_first()?;
    let mut p = desde;
    loop {
        let i = p + d.get(p..)?.iter().position(|b| b == a)?;
        if d[i + 1..].starts_with(resto) {
            return Some(i);
        }
        p = i + 1;
    }
}

#[cfg(test)]
mod pruebas {
    use super::*;

    fn paquete_de(archivos: &[(&str, &[u8], bool)]) -> Vec<u8> {
        let mut d = b"MZ lanzador".to_vec();
        let hueco = d.len();
        d.extend([0; 8]);
        d.extend(FIRMA);
        let mut lista = Vec::new();
        for (n, b, z) in archivos {
            let pos = d.len() as u64;
            let c = if *z { miniz_oxide::deflate::compress_to_vec(b, 6) } else { b.to_vec() };
            d.extend(&c);
            lista.extend(pos.to_le_bytes());
            lista.extend((b.len() as u64).to_le_bytes());
            lista.extend((if *z { c.len() as u64 } else { 0 }).to_le_bytes());
            lista.push(1);
            lista.push(n.len() as u8);
            lista.extend(n.as_bytes());
        }
        let cab = d.len() as u64;
        d[hueco..hueco + 8].copy_from_slice(&cab.to_le_bytes());
        d.extend(6u32.to_le_bytes());
        d.extend(0u32.to_le_bytes());
        d.extend((archivos.len() as u32).to_le_bytes());
        d.push(2);
        d.extend(b"id");
        d.extend([0; 40]);
        d.extend(lista);
        d
    }

    #[test]
    fn rutas_y_compresion() {
        let v = paquete(&paquete_de(&[("../../etc/a.dll", b"uno", false), ("C:\\b\\..\\c.dll", &[7; 5000], true), ("etc/A.dll", b"dos", false), ("..", b"", false)])).unwrap().unwrap();
        let n: Vec<&str> = v.iter().map(|x| x.0.as_str()).collect();
        assert_eq!(n, ["etc/a.dll", "C_/b/c.dll", "etc/A_2.dll", "sin_nombre"]);
        assert_eq!(v[1].1, vec![7; 5000]);
    }

    #[test]
    fn bomba_de_descompresion() {
        // Muchos archivos que, sumados, crecen sin proporción.
        let bomba = vec![0u8; 40 << 20];
        let d = paquete_de(&["a", "b", "c", "d", "e", "f", "g"].map(|n| (n, &bomba[..], true)));
        assert!(d.len() < 1 << 20);
        assert!(paquete(&d).unwrap().unwrap_err().contains("límite"));
    }

    #[test]
    fn dañados() {
        let d = paquete_de(&[("a.dll", &[7; 5000], true), ("b.dll", b"dos", false)]);
        for i in 0..d.len() {
            let _ = paquete(&d[..i]);
            for x in [0, 0x7f, 0xff] {
                let mut e = d.clone();
                e[i] = x;
                let _ = paquete(&e);
            }
        }
        assert!(paquete(b"").is_none() && paquete(&FIRMA).is_none());
        // Tamaño descomprimido mentiroso y archivos solapados.
        let mut e = d.clone();
        let q = d.len() - (25 + 6) * 2;
        e[q + 8..q + 16].copy_from_slice(&9000u64.to_le_bytes());
        assert!(paquete(&e).unwrap().is_err());
        let mut e = d.clone();
        let (a, b) = (q, q + 31);
        let pos: Vec<u8> = e[a..a + 8].to_vec();
        e[b..b + 8].copy_from_slice(&pos);
        assert!(paquete(&e).unwrap().unwrap_err().contains("solapados"));
    }
}
