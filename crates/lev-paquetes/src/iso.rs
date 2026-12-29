//! ISO 9660 con nombres de Rock Ridge o Joliet.
use crate::util::*;
use std::collections::HashSet;

const SEC: usize = 2048;

pub fn es(b: &[u8]) -> bool {
    b.get(16 * SEC + 1..16 * SEC + 6) == Some(b"CD001")
}

struct Reg<'a> {
    sector: usize,
    largo: usize,
    marcas: u8,
    nombre: &'a [u8],
    susp: &'a [u8],
}
fn registro(d: &[u8]) -> Res<Reg<'_>> {
    let n = *d.first().ok_or("registro vacío")? as usize;
    let r = d.get(..n).filter(|r| r.len() >= 34).ok_or("registro de carpeta dañado")?;
    let ln = r[32] as usize;
    let nombre = tramo(r, 33, ln)?;
    let i = 33 + ln + (ln + 1) % 2;
    Ok(Reg { sector: lu(r, 2)?, largo: lu(r, 10)?, marcas: r[25], nombre, susp: r.get(i..).unwrap_or_default() })
}

#[derive(Default)]
struct RockRidge {
    nombre: Option<Vec<u8>>,
    enlace: bool,
    carpeta: Option<usize>,
}
fn rock_ridge<'a>(b: &'a [u8], mut a: &'a [u8]) -> RockRidge {
    let mut r = RockRidge::default();
    // Las áreas de continuación podrían formar un ciclo.
    for _ in 0..16 {
        let mut sigue = None;
        while a.len() >= 4 && a[2] >= 4 {
            let Some(e) = a.get(..a[2] as usize) else { break };
            match &e[..2] {
                b"NM" if e.len() > 5 && e[4] & 6 == 0 => r.nombre.get_or_insert_default().extend(&e[5..]),
                b"SL" => r.enlace = true,
                b"CL" => r.carpeta = lu(e, 4).ok(),
                b"CE" => {
                    if let (Ok(s), Ok(p), Ok(l)) = (lu(e, 4), lu(e, 12), lu(e, 20)) {
                        sigue = s.checked_mul(SEC).and_then(|x| tramo(b, x.checked_add(p)?, l).ok());
                    }
                }
                b"ST" => break,
                _ => {}
            }
            a = &a[e.len()..];
        }
        match sigue {
            Some(x) => a = x,
            None => break,
        }
    }
    r
}

/// Imágenes de arranque (El Torito): a menudo no figuran en ninguna carpeta.
fn imagenes_de_arranque(b: &[u8], catalogo: usize, s: &mut Salida) -> Res<()> {
    let c = tramo(b, catalogo.saturating_mul(SEC), SEC)?;
    for (k, e) in c.chunks_exact(32).skip(1).enumerate() {
        // 0x88: entrada arrancable. Las demás son cabeceras de sección o están vacías.
        if e[0] != 0x88 {
            continue;
        }
        let largo = match e[1] & 15 {
            1 => 1_228_800,
            2 => 1_474_560,
            3 => 2_949_120,
            _ => le16(e, 6)? as usize * 512,
        };
        match tramo(b, lu(e, 8)?.saturating_mul(SEC), largo) {
            Ok(d) => s.copiar(&format!("[arranque]/{}.img", k + 1), d)?,
            Err(e) => s.aviso(format!("imagen de arranque {}: {e}", k + 1)),
        }
    }
    Ok(())
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let (mut pri, mut joliet, mut arranque) = (None, None, None);
    for i in 16..64 {
        let d = tramo(b, i * SEC, SEC)?;
        match d[0] {
            _ if &d[1..6] != b"CD001" => break,
            1 if pri.is_none() => pri = Some(registro(&d[156..190])?),
            2 if d[88] == b'%' && d[89] == b'/' && matches!(d[90], b'@' | b'C' | b'E') => joliet = Some(registro(&d[156..190])?),
            0 if d[7..].starts_with(b"EL TORITO") => arranque = Some(lu(d, 71)?),
            255 => break,
            _ => {}
        }
    }
    let pri = pri.ok_or("falta el descriptor principal")?;
    // Rock Ridge se anuncia en la primera entrada de la carpeta raíz.
    let con_rr = tramo(b, pri.sector.saturating_mul(SEC), SEC).and_then(registro).is_ok_and(|r| r.susp.windows(2).any(|w| w == b"SP"));
    let (raiz, es_joliet) = match joliet {
        Some(j) if !con_rr => (j, true),
        _ => (pri, false),
    };
    let mut vistas = HashSet::new();
    let mut pila = vec![(String::new(), raiz.sector, raiz.largo)];
    while let Some((dir, sector, largo)) = pila.pop() {
        if !vistas.insert(sector) {
            s.aviso(format!("{dir}: carpeta repetida en un ciclo"));
            continue;
        }
        let Ok(d) = tramo(b, sector.saturating_mul(SEC), largo) else {
            s.aviso(format!("{dir}: carpeta fuera de la imagen"));
            continue;
        };
        let mut i = 0;
        let mut partes: Vec<u8> = vec![];
        while i < d.len() {
            if d[i] == 0 {
                // Los registros no cruzan sectores.
                i = (i / SEC + 1) * SEC;
                continue;
            }
            let r = match registro(&d[i..]) {
                Ok(r) => r,
                Err(e) => {
                    s.aviso(format!("{dir}: {e}"));
                    break;
                }
            };
            i += d[i] as usize;
            if r.nombre == [0] || r.nombre == [1] {
                continue;
            }
            let rr = if con_rr { rock_ridge(b, r.susp) } else { RockRidge::default() };
            let n = match (&rr.nombre, es_joliet) {
                (Some(n), _) => String::from_utf8_lossy(n).into_owned(),
                (None, true) => utf16be(r.nombre),
                (None, false) => String::from_utf8_lossy(r.nombre).into_owned(),
            };
            let n = if rr.nombre.is_none() { n.split(';').next().unwrap_or_default().trim_end_matches('.').to_string() } else { n };
            let ruta = format!("{dir}/{n}");
            if let Some(c) = rr.carpeta {
                // Carpeta reubicada: su tamaño está en su propia primera entrada.
                if let Ok(x) = tramo(b, c.saturating_mul(SEC), SEC).and_then(registro) {
                    pila.push((ruta, c, x.largo));
                }
            } else if r.marcas & 2 != 0 {
                if n != "rr_moved" {
                    pila.push((ruta, r.sector, r.largo));
                }
            } else if rr.enlace {
                s.especiales += 1;
            } else {
                let datos = tramo(b, r.sector.saturating_mul(SEC), r.largo);
                if r.marcas & 0x80 != 0 {
                    // Archivo de más de 4 GB, en varios tramos.
                    let x = datos?;
                    if partes.len() + x.len() > s.queda() {
                        return Err(TOPE.into());
                    }
                    partes.extend(x);
                } else if partes.is_empty() {
                    match datos {
                        Ok(x) => s.copiar(&ruta, x)?,
                        Err(e) => s.aviso(format!("{ruta}: {e}")),
                    }
                } else {
                    partes.extend(datos?);
                    s.poner(&ruta, std::mem::take(&mut partes))?;
                }
            }
        }
    }
    if let Some(c) = arranque {
        imagenes_de_arranque(b, c, s)?;
    }
    Ok(())
}
