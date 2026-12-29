//! Source: archivos VPK y GMA, mapas BSP, texturas VTF y guiones de Squirrel y Lua.
use crate::deteccion::parte;
use crate::util::*;
use crate::{Arbol, Extraido, Informe, catalogo, guiones};
use lev_recursos::textura::{BGRA8, Canal, Pixel, RGB565, RGBA8, decodificar};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashSet};

pub const VPK: [u8; 4] = 0x55aa_1234u32.to_le_bytes();

fn hoja(r: &str) -> &str {
    r.rsplit('/').next().unwrap_or(r)
}
fn ext(r: &str) -> String {
    hoja(r).rsplit_once('.').map_or(String::new(), |x| x.1.to_lowercase())
}
/// Qué recurso de Source es, por su cabecera.
pub fn formato(c: &[u8]) -> Option<String> {
    let n = |i: usize| le32(c, i).unwrap_or(0);
    Some(match c {
        _ if c.starts_with(b"VBSP") && (17..=29).contains(&n(4)) || c.starts_with(b"rBSP") => format!("Mapa BSP {}", n(4)),
        _ if c.starts_with(b"VTF\0") && n(4) == 7 => format!("Textura VTF 7.{}", n(8)),
        _ if c.starts_with(b"IDST") && (44..=60).contains(&n(4)) => format!("Modelo MDL {}: {}", n(4), Lector::nuevo(c.get(12..76).unwrap_or(b"\0"), false).cadena0().unwrap_or_default()),
        _ if c.starts_with(b"IDSV") => "Vértices de modelo VVD".into(),
        _ if c.starts_with(b"VCCD") => "Subtítulos compilados".into(),
        _ if c.starts_with(b"GMAD") => "Complemento GMA".into(),
        _ if c.starts_with(&VPK) => "Archivo VPK".into(),
        _ => return None,
    })
}
/// `gameinfo.txt`: el nombre que el juego se da a sí mismo.
pub fn ficha(b: &[u8]) -> Option<String> {
    let t = String::from_utf8_lossy(&b[..b.len().min(1 << 16)]).into_owned();
    let baja = t.to_lowercase();
    (baja.contains("gameinfo") && baja.contains("searchpaths")).then(|| {
        // `game "Nombre"`, con o sin comillas en la clave.
        t.lines().find_map(|l| {
            let l = l.trim().trim_start_matches('"');
            l.get(..4).filter(|k| k.eq_ignore_ascii_case("game"))?;
            l[4..].trim_start_matches('"').trim().strip_prefix('"')?.split('"').next().map(Into::into)
        }).unwrap_or_default()
    })
}

struct Entrada {
    ruta: String,
    crc: u32,
    previo: Vec<u8>,
    archivo: u16,
    pos: u64,
    largo: u64,
}
fn arbol_vpk(a: &dyn Arbol, r: &str) -> Res<(Vec<Entrada>, u64)> {
    let c = a.trozo(r, 0, 28);
    let (v, n) = (le32(&c, 4)?, le32(&c, 8)? as u64);
    let cab = match v { 1 => 12, 2 => 28, v => return Err(format!("VPK de versión {v} sin soporte")) };
    let b = parte(a, r, cab, n)?;
    let mut l = Lector::nuevo(&b, false);
    let (mut o, mut letras) = (vec![], 0);
    loop {
        let e = l.cadena0()?;
        if e.is_empty() { break }
        loop {
            let d = l.cadena0()?;
            if d.is_empty() { break }
            loop {
                let f = l.cadena0()?;
                if f.is_empty() { break }
                let crc = l.u32()?;
                let previo = l.u16()? as usize;
                let archivo = l.u16()?;
                let (pos, largo) = (l.u32()? as u64, l.u32()? as u64);
                if l.u16()? != 0xffff {
                    return Err("índice de VPK dañado".into());
                }
                let previo = l.bytes(previo)?.to_vec();
                // Un espacio significa «nada»: sin carpeta o sin extensión.
                let ruta = format!("{}{f}{}", if d == " " { String::new() } else { format!("{d}/") }, if e == " " { String::new() } else { format!(".{e}") });
                letras += ruta.len();
                if letras > 512 << 20 {
                    return Err("índice de VPK imposible".into());
                }
                o.push(Entrada { ruta, crc, previo, archivo, pos, largo });
            }
        }
    }
    Ok((o, cab + n))
}
fn crc(b: &[u8]) -> u32 {
    let mut c = flate2::Crc::new();
    c.update(b);
    c.sum()
}
fn vpk(a: &dyn Arbol, r: &str, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
    let (v, datos) = arbol_vpk(a, r)?;
    let tronco = r.strip_suffix("_dir.vpk").or(r.strip_suffix(".vpk"));
    let donde = |k: u16| -> Option<(String, u64)> { if k == 0x7fff { Some((r.to_string(), datos)) } else { Some((format!("{}_{k:03}.vpk", tronco?), 0)) } };
    let mut partes: Vec<u16> = v.iter().map(|e| e.archivo).collect();
    partes.sort();
    partes.dedup();
    let faltan: Vec<u16> = partes.iter().copied().filter(|k| donde(*k).is_none_or(|x| a.largo(&x.0) == 0)).collect();
    if !faltan.is_empty() {
        inf.nota(format!("{r}: faltan {} de sus archivos de datos (_{:03}.vpk…); abre la carpeta que los tenga todos", faltan.len(), faltan[0]));
    }
    // Ningún byte se comparte entre muchos archivos: si suman más, el índice está dañado.
    let hay = partes.iter().filter_map(|k| donde(*k)).fold(0u64, |n, x| n.saturating_add(a.largo(&x.0)));
    if v.iter().fold(0u64, |n, e| n.saturating_add(e.largo)) > hay.saturating_mul(4) && faltan.is_empty() {
        return Err("los archivos del índice se solapan: está dañado".into());
    }
    let base = format!("{}/", ruta_segura(r));
    let mut t = String::from("ruta,bytes,crc32,parte\n");
    v.iter().for_each(|e| t += &format!("{},{},{:08x},{}\n", csv(&e.ruta), e.largo + e.previo.len() as u64, e.crc, if e.archivo == 0x7fff { "dir".into() } else { e.archivo.to_string() }));
    salida(Extraido { ruta: format!("{base}indice.csv"), datos: t.into_bytes() });
    let mut malos = 0;
    let buenas: Vec<&Entrada> = v.iter().filter(|e| e.largo == 0 || !faltan.contains(&e.archivo)).collect();
    for g in lotes(&buenas, |e| e.largo) {
        let h: Vec<_> = g.par_iter().map(|e| {
            let mut i = Informe::default();
            let x = protegido(|| {
                let mut d = e.previo.clone();
                if e.largo > 0 {
                    let (n, ini) = donde(e.archivo).ok_or("sin archivo de datos")?;
                    d.extend(parte(a, &n, ini + e.pos, e.largo)?);
                }
                Ok(d)
            }).map(|d| {
                let mal = crc(&d) != e.crc;
                (convierte(&format!("{base}{}", ruta_segura(&e.ruta)), d, &mut i), mal)
            });
            (x, i)
        }).collect();
        for (e, (x, i)) in g.iter().zip(h) {
            i.notas.into_iter().for_each(|n| inf.nota(n));
            match x {
                Ok((v, mal)) => { malos += mal as usize; v.into_iter().for_each(&mut *salida) }
                Err(x) => inf.nota(format!("{base}{}: {x}", e.ruta)),
            }
        }
    }
    if malos > 0 {
        inf.nota(format!("{r}: {malos} archivos no coinciden con su suma de comprobación"));
    }
    Ok(())
}
/// Complemento de Garry's Mod.
fn gma(b: &[u8]) -> Res<(Vec<String>, Vec<(String, u32, &[u8])>)> {
    let mut l = Lector::nuevo(b, false);
    l.bytes(4)?;
    let v = l.u8()?;
    l.bytes(16)?;
    if v > 1 {
        while !l.cadena0()?.is_empty() {}
    }
    let datos = (0..3).map(|_| l.cadena0()).collect::<Res<Vec<_>>>()?;
    l.i32()?;
    let mut fichas = vec![];
    while l.u32()? != 0 {
        fichas.push((l.cadena0()?, us(l.i64()?)?, l.u32()?));
    }
    let v = fichas.into_iter().map(|(n, k, c)| Ok((n, c, l.bytes(k)?))).collect::<Res<_>>()?;
    Ok((datos, v))
}

const LZMA: &[u8] = b"LZMA";
/// Trozo de un mapa, descomprimido si hace falta.
fn capa(b: &[u8], i: usize, l4d2: bool) -> Res<Vec<u8>> {
    let e = 8 + i * 16;
    let (pos, largo) = if l4d2 { (le32(b, e + 4)?, le32(b, e + 8)?) } else { (le32(b, e)?, le32(b, e + 4)?) };
    let d = tramo(b, pos as usize, largo as usize)?;
    if !d.starts_with(LZMA) {
        return Ok(d.to_vec());
    }
    let n = le32(d, 4)? as usize;
    if n > 512 << 20 {
        return Err("tamaño imposible".into());
    }
    // Propiedades y diccionario van juntos, y detrás el flujo.
    lzma(&d[12..], n)
}
fn mapa(ruta: &str, b: &[u8], inf: &mut Informe) -> Vec<Extraido> {
    // Left 4 Dead 2 cambió el orden de las fichas sin cambiar el número de versión.
    let l4d2 = le32(b, 4) == Ok(21) && le32(b, 8).is_ok_and(|x| x < 0x100) && le32(b, 12).is_ok_and(|x| x >= 1036);
    let mut v = vec![];
    match protegido(|| capa(b, 0, l4d2)) {
        Ok(mut t) => {
            while t.last() == Some(&0) { t.pop(); }
            if !t.is_empty() { v.push(Extraido { ruta: format!("{ruta}.entidades.txt"), datos: t }) }
        }
        Err(e) => inf.nota(format!("{ruta}: entidades sin leer: {e}")),
    }
    match protegido(|| capa(b, 40, l4d2)) {
        Ok(z) if z.len() > 22 => match lev_paquetes::abrir_con(&z, lev_paquetes::Limites { bytes: 2 << 30, entradas: 100_000 }) {
            Ok(x) => {
                x.avisos.into_iter().take(5).for_each(|a| inf.nota(format!("{ruta}: {a}")));
                for e in x.entradas {
                    v.extend(convierte(&format!("{ruta}.contenido/{}", ruta_segura(&e.ruta)), e.datos, inf));
                }
            }
            Err(e) => inf.nota(format!("{ruta}: contenido incluido sin abrir: {e}")),
        },
        Ok(_) => {}
        Err(e) => inf.nota(format!("{ruta}: contenido incluido sin leer: {e}")),
    }
    v
}
/// Cada fotograma o cara de una textura, a su tamaño mayor.
fn vtf(b: &[u8]) -> Res<Vec<(String, Vec<u8>)>> {
    use Pixel::*;
    let (menor, cab) = (le32(b, 8)?, le32(b, 12)? as usize);
    let n16 = |i: usize| tramo(b, i, 2).map(|x| u16::from_le_bytes([x[0], x[1]]) as usize);
    let (ancho, alto, marcas, cuadros, primero) = (n16(16)?, n16(18)?, le32(b, 20)?, n16(24)?.max(1), n16(26)?);
    let (f, niveles, fb) = (le32(b, 52)?, *b.get(56).ok_or("truncado")? as usize, le32(b, 57)?);
    let (ba, bh) = (*b.get(61).ok_or("truncado")? as usize, *b.get(62).ok_or("truncado")? as usize);
    let fondo = if menor >= 2 { n16(63)?.max(1) } else { 1 };
    // Los cubos anteriores a la 7.5 llevan una séptima cara, de reflejo esférico.
    let caras = if marcas & 0x4000 == 0 { 1 } else if menor < 5 && primero != 0xffff { 7 } else { 6 };
    let p = |f: u32| Some(match f {
        0 => RGBA8,
        1 => Plano(Canal::U8, &[3, 2, 1, 0]),
        2 => Plano(Canal::U8, &[0, 1, 2]),
        3 | 10 => Plano(Canal::U8, &[2, 1, 0]),
        4 => P16([(0, 5), (5, 6), (11, 5), (0, 0)]),
        5 => Plano(Canal::U8, &[4]),
        6 => Plano(Canal::U8, &[4, 3]),
        8 => Plano(Canal::U8, &[3]),
        9 => Plano(Canal::U8, &[0, 1, 2]),
        11 => Plano(Canal::U8, &[3, 0, 1, 2]),
        12 => BGRA8,
        13 | 20 => Bc1,
        14 => Bc2,
        15 => Bc3,
        16 => P32([(16, 8), (8, 8), (0, 8), (0, 0)]),
        17 => RGB565,
        18 => P16([(10, 5), (5, 5), (0, 5), (0, 0)]),
        19 => P16([(8, 4), (4, 4), (0, 4), (12, 4)]),
        21 => P16([(10, 5), (5, 5), (0, 5), (15, 1)]),
        22 => Plano(Canal::U8, &[0, 1]),
        23 | 26 => RGBA8,
        24 => Plano(Canal::F16, &[0, 1, 2, 3]),
        25 => Plano(Canal::U16, &[0, 1, 2, 3]),
        27 => Plano(Canal::F32, &[0]),
        28 => Plano(Canal::F32, &[0, 1, 2]),
        29 => Plano(Canal::F32, &[0, 1, 2, 3]),
        _ => return None,
    });
    let x = p(f).ok_or_else(|| format!("formato de VTF {f} sin conversión"))?;
    if !(1..=16384).contains(&ancho) || !(1..=16384).contains(&alto) || !(1..=15).contains(&niveles) {
        return Err("dimensiones imposibles".into());
    }
    let mut ini = cab + if fb == u32::MAX || ba == 0 || bh == 0 { 0 } else { p(fb).ok_or("miniatura desconocida")?.tamano(ba, bh)? };
    if menor >= 3 {
        // Desde la 7.3, una tabla dice dónde está cada parte.
        let n = le32(b, 68)?.min(32) as usize;
        ini = (0..n).find_map(|i| tramo(b, 80 + i * 8, 8).ok().filter(|r| r[..3] == [0x30, 0, 0])).and_then(|r| le32(r, 4).ok()).ok_or("sin imagen")? as usize;
    }
    // Del nivel más pequeño al más grande.
    for k in 1..niveles {
        let uno = x.tamano((ancho >> k).max(1), (alto >> k).max(1))?.saturating_mul((fondo >> k).max(1));
        ini = ini.saturating_add(uno.saturating_mul(cuadros).saturating_mul(caras));
    }
    let uno = x.tamano(ancho, alto)?;
    let mut v = vec![];
    for i in 0..cuadros {
        for c in 0..caras.min(6) {
            let d = tramo(b, ini.saturating_add((i * caras + c).saturating_mul(uno).saturating_mul(fondo)), uno)?;
            let n = format!("{}{}", if cuadros > 1 { format!("_{i}") } else { String::new() }, if caras > 1 { ["_rt", "_lf", "_bk", "_ft", "_up", "_dn"][c] } else { "" });
            v.push((n, png(ancho, alto, &decodificar(x, ancho, alto, d)?)?));
            if v.len() >= 256 {
                return Ok(v);
            }
        }
    }
    Ok(v)
}
/// El archivo y lo que se puede sacar de él.
fn convierte(ruta: &str, d: Vec<u8>, inf: &mut Informe) -> Vec<Extraido> {
    let mut v = extrae(ruta, &d, inf);
    // El Lua compilado se entrega ya decompilado.
    if !guiones::es_lua(&d) {
        v.push(Extraido { ruta: ruta.into(), datos: d });
    }
    v
}
fn extrae(ruta: &str, d: &[u8], inf: &mut Informe) -> Vec<Extraido> {
    if guiones::es_lua(d) {
        return guiones::lua(ruta, d, inf);
    }
    if d.starts_with(b"VBSP") {
        return mapa(ruta, d, inf);
    }
    if d.starts_with(b"VTF\0") {
        return match protegido(|| vtf(d)) {
            Ok(v) => v.into_iter().map(|(n, datos)| Extraido { ruta: format!("{ruta}{n}.png"), datos }).collect(),
            Err(e) => { inf.nota(format!("{ruta}: {e}")); vec![] }
        };
    }
    vec![]
}
fn cifrados(rutas: &[String], inf: &mut Informe) {
    let n = |e: &str| rutas.iter().filter(|r| ext(r) == e).count();
    let (nuc, ctx) = (n("nuc"), n("ctx"));
    if nuc > 0 {
        inf.nota(format!("{nuc} guiones .nuc de Squirrel cifrados con la clave del juego: no se abren"));
    }
    if ctx > 0 {
        inf.nota(format!("{ctx} archivos .ctx cifrados con la clave del juego: no se abren"));
    }
}

pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    if !crate::detectar(a).iter().any(|d| d.motor == crate::Motor::Source) {
        return;
    }
    cifrados(a.rutas(), inf);
    let mut resto: Vec<&String> = vec![];
    let mut compilados: BTreeMap<String, usize> = BTreeMap::new();
    let datos: HashSet<&str> = a.rutas().iter().filter(|r| ext(r) == "vpk" && a.trozo(r, 0, 4) == VPK).filter_map(|r| r.strip_suffix("_dir.vpk").or(r.strip_suffix(".vpk"))).collect();
    let mut sueltos: Vec<&String> = vec![];
    for r in a.rutas() {
        let c = a.trozo(r, 0, 16);
        let e = ext(r);
        if c.starts_with(&VPK) {
            if let Err(x) = vpk(a, r, inf, salida) {
                inf.nota(format!("{r}: {x}"));
            }
        } else if e == "vpk" {
            // Las partes con los datos no llevan firma: se leen desde su índice.
            let suya = r.len() > 8 && r.is_char_boundary(r.len() - 8) && datos.contains(&r[..r.len() - 8]);
            if !suya {
                inf.nota(format!("{r}: no tiene su índice (_dir.vpk) o está cifrado"));
            }
        } else if c.starts_with(b"GMAD") {
            let hecho = a.leer(r).ok_or_else(|| "no se pudo leer".to_string()).and_then(|b| protegido(|| {
                let (d, v) = gma(&b)?;
                let base = format!("{}/", ruta_segura(r));
                let mut o = vec![Extraido { ruta: format!("{base}complemento.txt"), datos: d.join("\n").into_bytes() }];
                let mut malos = 0;
                for (n, c, x) in v {
                    malos += (c != 0 && crc(x) != c) as usize;
                    o.extend(convierte(&format!("{base}{}", ruta_segura(&n)), x.to_vec(), inf));
                }
                if malos > 0 { inf.nota(format!("{r}: {malos} archivos no coinciden con su suma de comprobación")) }
                Ok(o)
            }));
            match hecho {
                Ok(v) => v.into_iter().for_each(&mut *salida),
                Err(x) => inf.nota(format!("{r}: {x}")),
            }
        } else if matches!(&*e, "nut" | "lua") || guiones::es_lua(&c) || c.starts_with(b"VBSP") || c.starts_with(b"VTF\0") {
            sueltos.push(r);
        } else if e.ends_with("_c") {
            *compilados.entry(e).or_default() += 1;
        } else if !matches!(&*e, "so" | "dll" | "exe" | "dylib" | "nuc" | "ctx") {
            resto.push(r);
        }
    }
    for g in lotes(&sueltos, |r| a.largo(r)) {
        let h: Vec<_> = g.par_iter().map(|r| {
            let mut i = Informe::default();
            let v = match a.leer(r) {
                Some(b) => {
                    let ruta = ruta_segura(r);
                    // Lo que ya está en la carpeta no se copia, salvo los guiones.
                    if matches!(&*ext(r), "nut" | "lua") && !guiones::es_lua(&b) { vec![Extraido { ruta, datos: b.to_vec() }] } else { extrae(&ruta, &b, &mut i) }
                }
                None => { i.nota(format!("{r}: no se pudo leer o es demasiado grande")); vec![] }
            };
            (v, i)
        }).collect();
        for (v, i) in h {
            v.into_iter().for_each(&mut *salida);
            i.notas.into_iter().for_each(|n| inf.nota(n));
        }
    }
    if !compilados.is_empty() {
        let t: Vec<String> = compilados.iter().map(|(e, n)| format!("{n} .{e}")).collect();
        inf.nota(format!("recursos compilados de Source 2 sin conversión: {}", t.join(", ")));
    }
    resto.extend(sueltos.into_iter().filter(|r| !matches!(&*ext(r), "nut" | "lua")));
    resto.sort();
    catalogo::catalogar(a, "", &resto, &|_, c| formato(c), inf, salida);
}
