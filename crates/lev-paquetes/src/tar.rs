//! TAR, CPIO, ar, DEB y compresores de un solo flujo.
use crate::util::*;

pub fn es_gz(b: &[u8]) -> bool {
    b.starts_with(&[0x1f, 0x8b, 8])
}
pub fn es_xz(b: &[u8]) -> bool {
    b.starts_with(b"\xfd7zXZ\0")
}
pub fn es_zst(b: &[u8]) -> bool {
    b.starts_with(&[0x28, 0xb5, 0x2f, 0xfd])
}
pub fn es_bz2(b: &[u8]) -> bool {
    b.starts_with(b"BZh") && b.get(3).is_some_and(|c| (b'1'..=b'9').contains(c)) && b.get(4..10).is_some_and(|m| m == b"1AY&SY" || m == b"\x17\x72\x45\x38\x50\x90")
}

/// Descomprime según el contenido; sin compresión reconocida lo devuelve igual.
pub fn descomprimir(b: &[u8], max: usize) -> Res<Vec<u8>> {
    if es_gz(b) {
        gzip(b, max)
    } else if es_xz(b) {
        xz(b, max)
    } else if es_zst(b) {
        zstd(b, max)
    } else if es_bz2(b) {
        bzip2(b, max)
    } else if b.len() > 13 && b[0] == 0x5d && b[1..3] == [0, 0] {
        lzma(b, max)
    } else if b.len() > max {
        Err(TOPE.into())
    } else {
        Ok(b.to_vec())
    }
}

/// Un flujo comprimido casi siempre envuelve un TAR o un CPIO; si no, es un único archivo.
fn flujo(d: Vec<u8>, nombre: &str, s: &mut Salida) -> Res<()> {
    if es(&d) {
        s.gastar(d.len())?;
        abrir(&d, s)
    } else if es_cpio(&d) {
        s.gastar(d.len())?;
        abrir_cpio(&d, s)
    } else {
        s.poner(nombre, d)
    }
}
pub fn abrir_gz(b: &[u8], s: &mut Salida) -> Res<()> {
    let nombre = flate2::read::GzDecoder::new(b).header().and_then(|h| h.filename()).map(|n| String::from_utf8_lossy(n).into_owned());
    flujo(gzip(b, s.queda())?, nombre.as_deref().unwrap_or("contenido"), s)
}
pub fn abrir_xz(b: &[u8], s: &mut Salida) -> Res<()> {
    flujo(xz(b, s.queda())?, "contenido", s)
}
pub fn abrir_zst(b: &[u8], s: &mut Salida) -> Res<()> {
    flujo(zstd(b, s.queda())?, "contenido", s)
}
pub fn abrir_bz2(b: &[u8], s: &mut Salida) -> Res<()> {
    flujo(bzip2(b, s.queda())?, "contenido", s)
}

// ------------------------------------------------------------------ TAR

fn octal(c: &[u8]) -> Option<u64> {
    // Los números grandes van en binario, con el primer bit a uno.
    if c[0] & 0x80 != 0 {
        return c[1..].iter().try_fold((c[0] & 0x3f) as u64, |a, x| a.checked_mul(256)?.checked_add(*x as u64));
    }
    let t: Vec<u8> = c.iter().copied().skip_while(|x| *x == b' ').take_while(|x| x.is_ascii_digit()).collect();
    if t.is_empty() {
        return Some(0);
    }
    u64::from_str_radix(std::str::from_utf8(&t).ok()?, 8).ok()
}
fn cabecera_valida(h: &[u8]) -> bool {
    let suma: u64 = h.iter().enumerate().map(|(i, x)| if (148..156).contains(&i) { 32 } else { *x as u64 }).sum();
    h[0] != 0 && octal(&h[148..156]) == Some(suma)
}
pub fn es(b: &[u8]) -> bool {
    b.get(..512).is_some_and(cabecera_valida)
}

pub fn abrir(b: &[u8], s: &mut Salida) -> Res<()> {
    let (mut i, mut largo_n, mut pax_ruta, mut pax_tam) = (0usize, None::<String>, None::<String>, None::<u64>);
    while let Some(h) = b.get(i..i + 512) {
        if h.iter().all(|x| *x == 0) {
            break;
        }
        if !cabecera_valida(h) {
            s.aviso(format!("cabecera dañada en la posición {i}: lo que sigue no se leyó"));
            break;
        }
        let tam = us(pax_tam.take().or_else(|| octal(&h[124..136])).ok_or("tamaño inválido")?)?;
        i += 512;
        let tipo = h[156];
        // Los enlaces y carpetas no llevan datos, aunque declaren tamaño.
        let tam = if matches!(tipo, b'1'..=b'6') { 0 } else { tam };
        let Ok(d) = tramo(b, i, tam) else {
            s.aviso(format!("{}: truncado", sanear(&cadena(&h[..100]))));
            break;
        };
        i = suma(i, tam)?.checked_next_multiple_of(512).ok_or("número demasiado grande")?;
        match tipo {
            b'L' => largo_n = Some(cadena(d)),
            b'K' | b'g' => {}
            b'x' => {
                let mut r = d;
                // Cada registro: «largo clave=valor\n».
                while let Some(e) = r.iter().position(|c| *c == b' ') {
                    let n = std::str::from_utf8(&r[..e]).ok().and_then(|x| x.parse::<usize>().ok()).unwrap_or(0);
                    let Some(kv) = r.get(e + 1..n.saturating_sub(1)) else { break };
                    if let Some(v) = kv.strip_prefix(b"path=") {
                        pax_ruta = Some(String::from_utf8_lossy(v).into_owned());
                    } else if let Some(v) = kv.strip_prefix(b"size=") {
                        pax_tam = std::str::from_utf8(v).ok().and_then(|x| x.parse().ok());
                    }
                    r = r.get(n..).unwrap_or_default();
                }
            }
            _ => {
                let mut n = cadena(&h[..100]);
                if &h[257..263] == b"ustar\0" && h[345] != 0 {
                    n = format!("{}/{n}", cadena(&h[345..500]));
                }
                let n = pax_ruta.take().or(largo_n.take()).unwrap_or(n);
                match tipo {
                    b'5' => {}
                    0 | b'0' | b'7' if n.ends_with('/') => {}
                    0 | b'0' | b'7' => s.copiar(&n, d)?,
                    b'1' => {
                        // Un enlace duro es otra ruta para un archivo anterior.
                        let destino = sanear(&cadena(&h[157..257]));
                        match s.buscar(&destino).map(<[u8]>::len) {
                            Some(l) if l > s.queda() => return Err(TOPE.into()),
                            Some(_) => {
                                let v = s.buscar(&destino).unwrap_or_default().to_vec();
                                s.poner(&n, v)?;
                            }
                            None => s.aviso(format!("{}: enlace a un archivo que no está", sanear(&n))),
                        }
                    }
                    // Enlaces simbólicos y dispositivos: no contienen datos.
                    b'2' | b'3' | b'4' | b'6' => s.especiales += 1,
                    t => s.aviso(format!("{}: tipo de entrada {:?} no admitido", sanear(&n), t as char)),
                }
            }
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ CPIO

pub fn es_cpio(b: &[u8]) -> bool {
    [&b"070701"[..], b"070702", b"070707"].iter().any(|m| b.starts_with(m))
}
pub fn abrir_cpio(b: &[u8], s: &mut Salida) -> Res<()> {
    let num = |i: usize, n: usize, base: u32| -> Res<usize> {
        let t = std::str::from_utf8(tramo(b, i, n)?).map_err(|_| "cabecera CPIO dañada")?;
        usize::from_str_radix(t, base).map_err(|_| "cabecera CPIO dañada".into())
    };
    let mut i = 0usize;
    // En el formato nuevo, los datos de un archivo con varios nombres van solo en el último.
    let mut pendientes: std::collections::HashMap<(usize, usize, usize), Vec<String>> = Default::default();
    loop {
        let nuevo = !b.get(i..).unwrap_or_default().starts_with(b"070707");
        if !es_cpio(b.get(i..).unwrap_or_default()) {
            s.aviso("el CPIO está truncado");
            return Ok(());
        }
        let al = |x: usize| if nuevo { x.next_multiple_of(4) } else { x };
        let (inodo, modo, tam, ln, cab) = if nuevo {
            ((num(i + 62, 8, 16)?, num(i + 70, 8, 16)?, num(i + 6, 8, 16)?), num(i + 14, 8, 16)?, num(i + 54, 8, 16)?, num(i + 94, 8, 16)?, 110)
        } else {
            ((num(i + 6, 6, 8)?, 0, num(i + 12, 6, 8)?), num(i + 18, 6, 8)?, num(i + 65, 11, 8)?, num(i + 59, 6, 8)?, 76)
        };
        let nombre = cadena(tramo(b, i + cab, ln)?);
        if nombre == "TRAILER!!!" {
            break;
        }
        let ini = al(i + cab + ln);
        let Ok(d) = tramo(b, ini, tam) else {
            s.aviso(format!("{}: truncado", sanear(&nombre)));
            return Ok(());
        };
        if modo & 0o170000 == 0o100000 {
            if tam == 0 && nuevo && num(i + 38, 8, 16)? > 1 {
                pendientes.entry(inodo).or_default().push(nombre);
            } else {
                s.copiar(&nombre, d)?;
                for n in pendientes.remove(&inodo).unwrap_or_default() {
                    s.copiar(&n, d)?;
                }
            }
        } else if modo & 0o170000 != 0o040000 {
            s.especiales += 1;
        }
        i = al(ini + tam);
    }
    let mut resto: Vec<_> = pendientes.into_values().flatten().collect();
    resto.sort();
    for n in resto {
        s.poner(&n, vec![])?;
    }
    Ok(())
}

// ------------------------------------------------------------------ ar y DEB

pub fn es_ar(b: &[u8]) -> bool {
    b.starts_with(b"!<arch>\n")
}
pub fn es_deb(b: &[u8]) -> bool {
    b.starts_with(b"!<arch>\ndebian-binary")
}
fn miembros(b: &[u8]) -> Res<Vec<(String, &[u8])>> {
    let (mut v, mut i, mut largos) = (vec![], 8usize, &b""[..]);
    while i + 60 <= b.len() {
        let h = tramo(b, i, 60)?;
        let texto = |r: std::ops::Range<usize>| String::from_utf8_lossy(&h[r]).trim().to_string();
        let tam: usize = texto(48..58).parse().map_err(|_| "cabecera ar dañada")?;
        let mut d = tramo(b, i + 60, tam)?;
        i = i + 60 + tam + tam % 2;
        let mut n = texto(0..16);
        if n == "//" {
            largos = d;
            continue;
        }
        if n == "/" || n == "/SYM64/" || n.starts_with("__.SYMDEF") {
            continue;
        }
        if let Some(l) = n.strip_prefix("#1/").and_then(|x| x.parse::<usize>().ok()) {
            n = cadena(d.get(..l).ok_or("cabecera ar dañada")?);
            d = &d[l..];
        } else if let Some(p) = n.strip_prefix('/').and_then(|x| x.parse::<usize>().ok()) {
            n = largos.get(p..).unwrap_or_default().iter().take_while(|c| **c != b'\n').map(|c| *c as char).collect();
        }
        v.push((n.trim_end_matches('/').to_string(), d));
    }
    Ok(v)
}
pub fn abrir_ar(b: &[u8], s: &mut Salida) -> Res<()> {
    for (n, d) in miembros(b)? {
        s.copiar(&n, d)?;
    }
    Ok(())
}
/// Los archivos que instala, y los guiones y metadatos del paquete en `DEBIAN/`.
pub fn abrir_deb(b: &[u8], s: &mut Salida) -> Res<()> {
    let m = miembros(b)?;
    for (n, d) in &m {
        if n.starts_with("control.tar") || n.starts_with("data.tar") {
            let t = descomprimir(d, s.queda())?;
            s.gastar(t.len())?;
            if n.starts_with("data") {
                abrir(&t, s)?;
            } else {
                let mut c = Salida::nueva(crate::Limites { bytes: s.queda() as u64, entradas: 1000 }, s.clave.clone());
                abrir(&t, &mut c)?;
                let (e, avisos, _) = c.terminar();
                for e in e {
                    s.poner(&format!("DEBIAN/{}", e.ruta), e.datos)?;
                }
                avisos.into_iter().for_each(|a| s.aviso(a));
            }
        }
    }
    if !m.iter().any(|(n, _)| n.starts_with("data.tar")) {
        s.aviso("falta data.tar");
    }
    Ok(())
}
