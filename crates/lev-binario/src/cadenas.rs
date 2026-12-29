//! Cadenas de texto en las regiones de datos.

use crate::lectura::Orden;
use crate::modelo::*;
use rayon::prelude::*;
use rustc_hash::FxHashSet;

const MINIMO: usize = 4;
const TROZO: usize = 1 << 20;

pub fn buscar(b: &Binario) -> Vec<Cadena> {
    let regiones: Vec<&Region> = b.regiones.iter().filter(|r| !r.x && !r.datos.is_empty() && !de_sistema(&r.nombre)).collect();
    let utf16 = matches!(b.formato, Formato::Pe | Formato::Coff);
    let trozos: Vec<(&Region, usize)> = regiones.iter().flat_map(|r| (0..r.datos.len()).step_by(TROZO).map(|p| (*r, p))).collect();
    let mut v: Vec<Cadena> = trozos
        .par_iter()
        .flat_map_iter(|(r, p)| {
            let mut v = vec![];
            en_c(r, *p, &mut v);
            if utf16 {
                anchas(r, b.orden(), *p, &mut v);
            }
            v
        })
        .collect();
    v.extend(con_longitud(b, &regiones));
    v.par_sort_by(|a, b| (a.dir, a.clase as u8, a.texto.len()).cmp(&(b.dir, b.clase as u8, b.texto.len())));
    v.dedup_by(|a, b| a.dir == b.dir && a.texto == b.texto);
    v
}

fn de_sistema(n: &str) -> bool {
    [".eh_frame", ".rela", ".rel.", ".gnu.", ".dynsym", ".dynstr", ".hash", ".gcc_except", ".pdata", ".xdata", ".reloc", ".gopclntab", "__gopclntab", "__unwind_info", "__eh_frame", "cabeceras", ".note"]
        .iter()
        .any(|p| n.starts_with(p))
}

fn imprimible(t: &str) -> bool {
    t.chars().all(|c| !c.is_control() || matches!(c, '\n' | '\r' | '\t' | '\x1b'))
}

/// Texto UTF-8 terminado en cero. Cada trozo se ocupa de las cadenas que empiezan en él.
fn en_c(r: &Region, desde: usize, v: &mut Vec<Cadena>) {
    let d = &r.datos;
    let fin = (desde + TROZO).min(d.len());
    // Lo que venía del trozo anterior ya lo ha tratado él.
    let mut p = if desde == 0 || d[desde - 1] == 0 { desde } else { d[desde..fin].iter().position(|c| *c == 0).map_or(fin, |n| desde + n + 1) };
    while p < fin {
        let Some(n) = d[p..].iter().position(|c| *c == 0) else { break };
        let t = &d[p..p + n];
        if n >= MINIMO {
            // Tras datos binarios puede quedar una cadena válida: se toma el final imprimible.
            let mut ini = t.iter().rposition(|c| *c < 0x20 && !matches!(c, 9 | 10 | 13 | 27) || *c == 0x7f).map_or(0, |i| i + 1);
            while let Err(e) = std::str::from_utf8(&t[ini..]) {
                ini += e.valid_up_to() + e.error_len().unwrap_or(t.len() - ini - e.valid_up_to());
            }
            if let Ok(s) = std::str::from_utf8(&t[ini..])
                && s.len() >= MINIMO
                && imprimible(s)
            {
                v.push(Cadena { dir: r.dir + (p + ini) as u64, texto: s.to_string(), clase: ClaseCadena::C });
            }
        }
        p += n + 1;
    }
}

/// UTF-16 terminado en cero, alineado a dos bytes.
fn anchas(r: &Region, o: Orden, desde: usize, v: &mut Vec<Cadena>) {
    let d = &r.datos;
    let fin = (desde + TROZO).min(d.len());
    let u = |p: usize| o.u16(d, p);
    let valida = |c: u16| (0x20..0x7f).contains(&c) || matches!(c, 9 | 10 | 13) || (0xa0..0x2000).contains(&c) || (0x3000..0xd7a4).contains(&c);
    let mut p = desde;
    if desde >= 2 {
        while p < fin && u(p - 2).is_some_and(valida) {
            p += 2;
        }
    }
    while p < fin {
        let mut q = p;
        while u(q).is_some_and(valida) {
            q += 2;
        }
        let n = (q - p) / 2;
        if n >= MINIMO && u(q) == Some(0) {
            let t: Vec<u16> = (p..q).step_by(2).filter_map(u).collect();
            // Bytes ASCII leídos de dos en dos parecen ideogramas: se exige que predomine el texto latino o un mismo bloque.
            let latinas = t.iter().filter(|c| **c < 0x250).count();
            let bloque = t.iter().filter(|c| **c >> 12 == t[0] >> 12).count();
            let ascii = d[p..q].iter().all(|c| (0x20..0x7f).contains(c));
            if latinas * 2 >= n || (!ascii && bloque * 4 >= n * 3) {
                v.push(Cadena { dir: r.dir + p as u64, texto: String::from_utf16_lossy(&t), clase: ClaseCadena::Utf16 });
            }
        }
        p = q + 2;
    }
}

/// Pares (puntero, longitud) en datos: así guardan sus textos constantes Rust, Go y Swift.
fn con_longitud(b: &Binario, regiones: &[&Region]) -> Vec<Cadena> {
    let n = b.arquitectura.bytes_puntero();
    let o = b.orden();
    let leer = |d: &[u8], p: usize| if n == 8 { o.u64(d, p) } else { o.u32(d, p).map(u64::from) };
    let pares: FxHashSet<(u64, u64)> = regiones
        .par_iter()
        .flat_map_iter(|r| {
            let salto = (r.dir.wrapping_neg() % n as u64) as usize;
            (salto..r.datos.len().saturating_sub(2 * n - 1)).step_by(n).filter_map(move |p| {
                let (d, l) = (leer(&r.datos, p)?, leer(&r.datos, p + n)?);
                (d >= b.base && (MINIMO as u64..=4096).contains(&l)).then_some((d, l))
            })
        })
        .collect();
    let mut pares: Vec<_> = pares.into_iter().collect();
    pares.par_sort_unstable();
    // Muchos pares falsos podrían citar el mismo texto con longitudes distintas: el total se acota.
    let mut quedan = regiones.iter().map(|r| r.datos.len() as u64).sum::<u64>() * 4;
    pares.retain(|p| {
        quedan = quedan.saturating_sub(p.1);
        quedan > 0
    });
    pares
        .par_iter()
        .filter_map(|&(d, l)| {
            let r = b.region(d).filter(|r| !r.x && !r.w)?;
            let p = (d - r.dir) as usize;
            let t = std::str::from_utf8(r.datos.get(p..p + l as usize)?).ok()?;
            imprimible(t).then(|| Cadena { dir: d, texto: t.to_string(), clase: ClaseCadena::ConLongitud })
        })
        .collect()
}
