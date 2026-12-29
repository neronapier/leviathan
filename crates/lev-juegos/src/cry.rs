//! CryEngine: archivos .pak, guiones de Lua, XML binario, mallas CGF y texturas partidas.
use crate::util::*;
use crate::{Arbol, Extraido, Informe, catalogo, guiones};
use lev_paquetes::{Limites, abrir_con};
use rayon::prelude::*;
use std::fmt::Write;

pub const XML: &[u8] = b"CryXmlB\0";
const ZIP: &[u8] = b"PK\x03\x04";

fn ext(r: &str) -> String {
    r.rsplit('/').next().unwrap_or(r).rsplit_once('.').map_or(String::new(), |x| x.1.to_lowercase())
}
pub fn formato(c: &[u8]) -> Option<&'static str> {
    Some(match c {
        _ if c.starts_with(XML) => "XML binario de CryEngine",
        _ if c.starts_with(b"CrCh") => "Geometría o animación de CryEngine (CrCh)",
        _ if c.starts_with(b"CryTek\0\0") => "Geometría o animación de CryEngine (CryTek)",
        _ => return None,
    })
}
/// Versión del motor que pide un proyecto (`.cryproject`).
pub fn proyecto(b: &[u8]) -> Option<String> {
    let v: serde_json::Value = serde_json::from_slice(b.strip_prefix(b"\xef\xbb\xbf").unwrap_or(b)).ok()?;
    let e = v["require"]["engine"].as_str()?;
    Some(e.strip_prefix("engine-").unwrap_or(e).chars().take(20).collect())
}
/// ¿El árbol tiene la biblioteca del motor? Un .pak suyo es un ZIP corriente y solo no basta.
pub fn con_motor(a: &dyn Arbol) -> bool {
    a.rutas().iter().any(|r| {
        let h = r.rsplit('/').next().unwrap_or(r).to_lowercase();
        matches!(&*h, "crysystem.dll" | "cryentitysystem.dll" | "crycommon.dll" | "libcrysystem.so" | "libcryentitysystem.so") && matches!(&a.trozo(r, 0, 4)[..], [b'M', b'Z', ..] | b"\x7fELF")
    })
}

/// Tope del texto que se escribe por archivo.
const MAX_TEXTO: usize = 256 << 20;
/// XML binario a texto.
pub fn xml(b: &[u8]) -> Res<String> {
    let n = |i: usize| le32(b, 8 + i * 4).map(|x| x as usize);
    // Tamaño, y posición y número de nodos, atributos, hijos y letras.
    let (pn, nn, pa, na, ph, nh, pt, nt) = (n(1)?, n(2)?, n(3)?, n(4)?, n(5)?, n(6)?, n(7)?, n(8)?);
    let tabla = |p: usize, n: usize, k: usize| tramo(b, p, n.checked_mul(k).ok_or("cuenta imposible")?);
    let (nodos, atributos, hijos, letras) = (tabla(pn, nn, 28)?, tabla(pa, na, 8)?, tabla(ph, nh, 4)?, tabla(pt, nt, 1)?);
    let texto = |i: u32| -> Res<String> {
        let r = letras.get(i as usize..).ok_or("texto inexistente")?;
        let k = memchr::memchr(0, r).ok_or("texto sin fin")?;
        Ok(String::from_utf8_lossy(&r[..k]).into_owned())
    };
    let escapa = |t: &str| t.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;");
    let nombre = |t: String| if !t.is_empty() && t.chars().all(|c| c.is_alphanumeric() || "_-.:".contains(c)) { Ok(t) } else { Err("nombre de etiqueta imposible".to_string()) };
    let mut o = String::from("<?xml version=\"1.0\" encoding=\"utf-8\"?>\n");
    let mut vistos = vec![false; nn];
    let (mut sangria, mut citados) = (0usize, 0usize);
    // Nodo y, si ya se abrió, la etiqueta que falta por cerrar.
    let mut pila: Vec<(usize, Option<String>)> = vec![(0, None)];
    while let Some((i, cierre)) = pila.pop() {
        if sangria > 512 || o.len() > MAX_TEXTO {
            return Err("XML demasiado hondo o grande".into());
        }
        if let Some(t) = cierre {
            sangria -= 1;
            _ = writeln!(o, "{}</{t}>", " ".repeat(sangria));
            continue;
        }
        let x = nodos.get(i * 28..i * 28 + 28).ok_or("nodo inexistente")?;
        if std::mem::replace(&mut vistos[i], true) {
            return Err("nodos en círculo".into());
        }
        let corto = |k: usize| u16::from_le_bytes([x[k], x[k + 1]]) as usize;
        let (etiqueta, dentro) = (nombre(texto(le32(x, 0)?)?)?, escapa(&texto(le32(x, 4)?)?));
        let (ka, kh, a0, h0) = (corto(8), corto(10), le32(x, 16)? as usize, le32(x, 20)? as usize);
        _ = write!(o, "{}<{etiqueta}", " ".repeat(sangria));
        for k in 0..ka {
            // Muchos atributos pueden citar un mismo texto enorme.
            if o.len() > MAX_TEXTO {
                return Err("XML demasiado grande".into());
            }
            let a = tramo(atributos, a0.saturating_add(k).saturating_mul(8), 8)?;
            _ = write!(o, " {}=\"{}\"", nombre(texto(le32(a, 0)?)?)?, escapa(&texto(le32(a, 4)?)?));
        }
        match (kh, dentro.is_empty()) {
            (0, true) => o += "/>\n",
            (0, false) => _ = writeln!(o, ">{dentro}</{etiqueta}>"),
            _ => {
                _ = writeln!(o, ">{dentro}");
                // Cada nodo tiene un solo padre.
                citados += kh;
                if citados > nn {
                    return Err("nodos con varios padres".into());
                }
                sangria += 1;
                pila.push((i, Some(etiqueta)));
                for k in (0..kh).rev() {
                    pila.push((le32(hijos, h0.saturating_add(k).saturating_mul(4))? as usize, None));
                }
            }
        }
    }
    Ok(o)
}

const MALLA: u16 = 0x1000;
const FLUJO: u16 = 0x1016;
/// Mallas de un CGF a OBJ, una por objeto. Solo el formato de trozos 0x746 (CryEngine 3 en adelante).
pub fn cgf(b: &[u8]) -> Res<String> {
    if !b.starts_with(b"CrCh") || le32(b, 4)? != 0x746 {
        return Err("malla de una versión de CryEngine sin conversión".into());
    }
    let (n, p) = (le32(b, 8)? as usize, le32(b, 12)? as usize);
    if n > 8192 {
        return Err("demasiados trozos".into());
    }
    let fichas = tramo(b, p, n.checked_mul(16).ok_or("cuenta imposible")?)?.as_chunks::<16>().0;
    let corto = |x: &[u8], i: usize| u16::from_le_bytes([x[i], x[i + 1]]);
    let trozo = |id: u32, t: u16| -> Res<(u16, &[u8])> {
        let f = fichas.iter().find(|f| le32(&f[..], 4) == Ok(id) && corto(&f[..], 0) == t).ok_or("trozo inexistente")?;
        Ok((corto(f, 2), tramo(b, le32(f, 12)? as usize, le32(f, 8)? as usize)?))
    };
    let mut o = String::new();
    let (mut base, mut mallas) = (0usize, 0);
    for f in fichas.iter().filter(|f| corto(&f[..], 0) == MALLA) {
        let id = le32(f, 4)?;
        let (v, m) = trozo(id, MALLA)?;
        if !(0x800..=0x802).contains(&v) {
            return Err(format!("malla de versión {v:#x} sin conversión"));
        }
        let (vertices, indices) = (le32(m, 8)? as usize, le32(m, 12)? as usize);
        // Los flujos de datos se citan por su número, de 0 (sin él) en adelante; uno o varios por clase.
        let por = if v == 0x802 { 8 } else { 1 };
        let flujo = |clase: usize| -> Res<Option<(usize, usize, &[u8])>> {
            let id = le32(m, 28 + clase * por * 4)?;
            if id == 0 { return Ok(None) }
            let (_, d) = trozo(id, FLUJO)?;
            let (n, k) = (le32(d, 8)? as usize, le32(d, 12)? as usize);
            Ok(Some((n, k, tramo(d, 24, n.checked_mul(k).ok_or("cuenta imposible")?)?)))
        };
        if vertices == 0 || indices == 0 { continue }
        let real = |d: &[u8], i: usize| le32(d, i).map(f32::from_bits);
        let mitad = |d: &[u8], i: usize| -> Res<f32> { tramo(d, i, 2).map(|x| medio(u16::from_le_bytes([x[0], x[1]]))) };
        let mut puntos = vec![];
        let mut uv = vec![];
        if let Some((n, k, d)) = flujo(0)? {
            for i in 0..n {
                puntos.push(match k {
                    12 => [real(d, i * k)?, real(d, i * k + 4)?, real(d, i * k + 8)?],
                    8 => [mitad(d, i * k)?, mitad(d, i * k + 2)?, mitad(d, i * k + 4)?],
                    k => return Err(format!("vértices de {k} bytes sin conversión")),
                });
            }
            if let Some((n, 8, d)) = flujo(2)? {
                for i in 0..n { uv.push([real(d, i * 8)?, real(d, i * 8 + 4)?]) }
            }
        } else if let Some((n, k, d)) = flujo(15)? {
            // Posición, color y textura juntos.
            for i in 0..n {
                match k {
                    16 => { puntos.push([mitad(d, i * k)?, mitad(d, i * k + 2)?, mitad(d, i * k + 4)?]); uv.push([mitad(d, i * k + 12)?, mitad(d, i * k + 14)?]) }
                    24 => { puntos.push([real(d, i * k)?, real(d, i * k + 4)?, real(d, i * k + 8)?]); uv.push([real(d, i * k + 16)?, real(d, i * k + 20)?]) }
                    k => return Err(format!("vértices de {k} bytes sin conversión")),
                }
            }
        }
        let Some((n, k, d)) = flujo(5)? else { continue };
        if puntos.len() != vertices || n != indices || n % 3 != 0 {
            return Err("la malla no cuadra".into());
        }
        mallas += 1;
        _ = writeln!(o, "o malla_{id}");
        for p in &puntos { _ = writeln!(o, "v {} {} {}", p[0], p[1], p[2]) }
        // Aquí la vertical de la textura crece hacia abajo.
        let con_uv = uv.len() == puntos.len();
        if con_uv { for t in &uv { _ = writeln!(o, "vt {} {}", t[0], 1.0 - t[1]) } }
        for t in 0..n / 3 {
            if o.len() > MAX_TEXTO { return Err("malla demasiado grande".into()) }
            o.push('f');
            for j in 0..3 {
                let i = match k { 2 => u16::from_le_bytes([d[(t * 3 + j) * 2], d[(t * 3 + j) * 2 + 1]]) as usize, 4 => le32(d, (t * 3 + j) * 4)? as usize, _ => return Err("índices sin conversión".into()) };
                if i >= vertices { return Err("vértice inexistente".into()) }
                let i = base + i + 1;
                _ = if con_uv { write!(o, " {i}/{i}") } else { write!(o, " {i}") };
            }
            o.push('\n');
        }
        base += vertices;
    }
    if mallas == 0 { Err("sin mallas: solo esqueleto, animación o geometría en otro archivo".into()) } else { Ok(o) }
}
fn medio(h: u16) -> f32 {
    let (s, e, m) = (if h >> 15 == 1 { -1.0 } else { 1.0 }, (h >> 10 & 31) as i32, (h & 1023) as f32);
    s * match e { 0 => m * 2f32.powi(-24), 31 => 0.0, e => (1.0 + m / 1024.0) * 2f32.powi(e - 15) }
}

/// Lo que se saca de un archivo, además de él mismo. `vecino` da las partes de una textura.
fn extrae(r: &str, d: &[u8], vecino: &dyn Fn(&str) -> Option<Vec<u8>>, inf: &mut Informe) -> Vec<Extraido> {
    let ruta = ruta_segura(r);
    let e = ext(r);
    if d.starts_with(XML) {
        return match protegido(|| xml(d)) {
            Ok(t) => vec![Extraido { ruta: format!("{ruta}.texto.xml"), datos: t.into_bytes() }],
            Err(x) => { inf.nota(format!("{r}: {x}")); vec![] }
        };
    }
    if formato(d).is_some() && matches!(&*e, "cgf" | "cga" | "skin" | "chr" | "cgfm" | "cgam" | "skinm") {
        // Con los vértices aparte, el archivo principal no los tiene.
        if vecino(&format!("{r}m")).is_some() { return vec![] }
        return match protegido(|| cgf(d)) {
            Ok(t) => vec![Extraido { ruta: format!("{ruta}.obj"), datos: t.into_bytes() }],
            Err(x) => { inf.nota(format!("mallas sin convertir: {x}")); vec![] }
        };
    }
    if d.starts_with(b"DDS ") {
        // Los niveles grandes van en `.dds.1`, `.dds.2`…, el último el mayor.
        let partes: Vec<Vec<u8>> = (1..16).map_while(|k| vecino(&format!("{r}.{k}"))).collect();
        let cab = if d.get(84..88) == Some(b"DX10") { 148 } else { 128 };
        let Some((c, resto)) = d.split_at_checked(cab) else { return vec![] };
        let mut c = c.to_vec();
        // Para el motor un cubo son seis imágenes; en un DDS corriente es una sola con seis caras.
        if cab == 148 && c[136] & 4 != 0 && c[140..144] == [6, 0, 0, 0] {
            c[140] = 1;
        }
        let junta: Vec<u8> = [c, partes.into_iter().rev().flatten().collect(), resto.to_vec()].concat();
        return catalogo::abiertos(&ruta, &junta, inf);
    }
    vec![]
}
/// Archivos cifrados por el motor dentro de un ZIP: usa métodos de compresión propios, del 11 al 14.
fn cifradas(b: &[u8]) -> usize {
    memchr::memmem::find_iter(b, b"PK\x01\x02").filter(|i| b.get(i + 10..i + 12).is_some_and(|m| matches!(m, [11..=14, 0]) && b.get(i + 46).is_some())).count()
}
fn pak(a: &dyn Arbol, r: &str, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let Some(b) = a.leer(r) else { return inf.nota(format!("{r}: no se pudo leer o es demasiado grande")) };
    if b.starts_with(b"PK\x05\x06") {
        return;
    }
    let x = match protegido(|| abrir_con(&b, Limites { bytes: 2 << 30, entradas: 300_000 })) {
        Ok(x) => x,
        Err(e) => {
            // Un índice cifrado empieza como un ZIP, pero su lista de archivos no se entiende.
            let n = cifradas(&b);
            return inf.nota(if n > 0 { format!("{r}: {n} archivos cifrados por el motor, que no se abren") } else { format!("{r}: no se abre; puede tener el índice cifrado: {e}") });
        }
    };
    let n = cifradas(&b);
    if n > 0 {
        inf.nota(format!("{r}: {n} archivos cifrados por el motor, que no se abren"));
    }
    x.avisos.into_iter().take(10).for_each(|e| inf.nota(format!("{r}: {e}")));
    drop(b);
    let base = ruta_segura(r);
    let dentro: std::collections::HashMap<String, usize> = x.entradas.iter().enumerate().map(|(i, e)| (format!("{base}/{}", e.ruta), i)).collect();
    let mut t = String::from("ruta,bytes\n");
    x.entradas.iter().for_each(|e| t += &format!("{},{}\n", csv(&e.ruta), e.datos.len()));
    salida(Extraido { ruta: format!("{base}/indice.csv"), datos: t.into_bytes() });
    for g in lotes(&x.entradas, |e| e.datos.len() as u64) {
        let h: Vec<_> = g.par_iter().map(|e| {
            let mut i = Informe::default();
            let r = format!("{base}/{}", ruta_segura(&e.ruta));
            if guiones::es_lua(&e.datos) {
                return (guiones::lua(&r, &e.datos, &mut i), i);
            }
            let mut v = extrae(&r, &e.datos, &|n| Some(x.entradas[*dentro.get(n)?].datos.clone()), &mut i);
            v.push(Extraido { ruta: r, datos: e.datos.clone() });
            (v, i)
        }).collect();
        for (v, i) in h {
            v.into_iter().for_each(&mut *salida);
            i.notas.into_iter().for_each(|n| inf.nota(n));
        }
    }
}

pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    if !crate::detectar(a).iter().any(|d| d.motor == crate::Motor::CryEngine) {
        return;
    }
    let mut resto = vec![];
    let mut sueltos = vec![];
    for r in a.rutas() {
        let c = a.trozo(r, 0, 8);
        match &*ext(r) {
            "pak" if c.starts_with(ZIP) || c.starts_with(b"PK\x05\x06") => pak(a, r, inf, salida),
            "pak" => inf.nota(format!("{r}: no es un ZIP: está cifrado o es de otro formato, y no se abre")),
            "dll" | "so" | "exe" | "pdb" => {}
            _ => { sueltos.push(r); resto.push(r) }
        }
    }
    for g in lotes(&sueltos, |r| a.largo(r)) {
        let h: Vec<_> = g.par_iter().map(|r| {
            let mut i = Informe::default();
            let c = a.trozo(r, 0, 8);
            let lua = ext(r) == "lua" || guiones::es_lua(&c);
            if !lua && formato(&c).is_none() && !c.starts_with(b"DDS ") {
                return (vec![], i);
            }
            let Some(b) = a.leer(r) else { return (vec![], i) };
            let v = if lua { guiones::lua(r, &b, &mut i) } else { extrae(r, &b, &|n| a.leer(n).map(|b| b.to_vec()), &mut i) };
            (v, i)
        }).collect();
        for (v, i) in h {
            v.into_iter().for_each(&mut *salida);
            i.notas.into_iter().for_each(|n| inf.nota(n));
        }
    }
    catalogo::catalogar(a, "", &resto, &|r, c| formato(c).map(Into::into).or_else(|| r.ends_with(".cryasset").then(|| "Ficha de recurso de CryEngine".into())).or_else(|| c.starts_with(b"DDS ").then(|| "DDS".into())), inf, salida);
}
