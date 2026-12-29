//! Fuentes TrueType y OpenType, sueltas o en WOFF, WOFF2 y colecciones.
use crate::util::*;
use crate::{Clase, Formato, Recurso};
use ttf_parser::{Face, name_id as n};

pub fn formato(b: &[u8]) -> Option<Formato> {
    let c = Clase::Fuente;
    // La marca de TrueType son cuatro bytes muy comunes: se comprueba también la tabla.
    let ttf = |b: &[u8]| be16(b, 4).is_ok_and(|n| (1..=512).contains(&n)) && b.get(12..16).is_some_and(|t| t.iter().all(|c| (32..127).contains(c)));
    Some(match b {
        _ if b.starts_with(b"wOFF") => ("WOFF", c, |b, r| web(b, r, false)),
        _ if b.starts_with(b"wOF2") => ("WOFF2", c, |b, r| web(b, r, true)),
        _ if b.starts_with(b"OTTO") && ttf(b) => ("OpenType", c, suelta),
        _ if (b.starts_with(&[0, 1, 0, 0]) || b.starts_with(b"true")) && ttf(b) => ("TrueType", c, suelta),
        _ if b.starts_with(b"ttcf") => ("Colección de fuentes", c, coleccion),
        _ if b.starts_with(b"%!PS-AdobeFont") || b.starts_with(b"\x80\x01") && b.get(6..20) == Some(b"%!PS-AdobeFont") => ("PostScript Type 1", c, tipo1),
        _ => return None,
    })
}
fn suelta(b: &[u8], r: &mut Recurso) -> Res<()> {
    describir(b, 0, "", r)
}
fn coleccion(b: &[u8], r: &mut Recurso) -> Res<()> {
    let n = ttf_parser::fonts_in_collection(b).ok_or("colección dañada")?;
    r.meta("fuentes", n);
    for k in 0..n.min(256) {
        if let Err(e) = describir(b, k, &format!("{} · ", k + 1), r) {
            r.nota(format!("fuente {}: {e}", k + 1));
        }
    }
    Ok(())
}
fn web(b: &[u8], r: &mut Recurso, dos: bool) -> Res<()> {
    if bu(b, 16)? > TOPE / 4 {
        return Err("tamaño declarado imposible".into());
    }
    let v = if dos { wuff::decompress_woff2(b) } else { wuff::decompress_woff1(b) }.map_err(|e| format!("no se pudo descomprimir: {e:?}"))?;
    let ext = if v.starts_with(b"OTTO") { "otf" } else if v.starts_with(b"ttcf") { "ttc" } else { "ttf" };
    if ext == "ttc" { coleccion(&v, r)? } else { describir(&v, 0, "", r)? }
    r.abierto(format!("fuente.{ext}"), v);
    Ok(())
}
fn describir(b: &[u8], k: u32, p: &str, r: &mut Recurso) -> Res<()> {
    let f = Face::parse(b, k).map_err(|e| e.to_string())?;
    for (id, t) in [
        (n::FAMILY, "familia"), (n::SUBFAMILY, "estilo"), (n::FULL_NAME, "nombre completo"), (n::POST_SCRIPT_NAME, "nombre PostScript"), (n::VERSION, "versión"),
        (n::COPYRIGHT_NOTICE, "derechos"), (n::DESIGNER, "diseño"), (n::MANUFACTURER, "fabricante"), (n::LICENSE, "licencia"), (n::LICENSE_URL, "dirección de la licencia"),
    ] {
        // Se prefiere el nombre en inglés; si no, el primero legible.
        let v: Vec<_> = f.names().into_iter().filter(|x| x.name_id == id).filter_map(|x| Some((x.language_id == 0x409, texto(&x)?))).collect();
        if let Some(x) = v.iter().find(|x| x.0).or(v.first()) {
            r.meta(format!("{p}{t}"), &x.1);
        }
    }
    r.meta(format!("{p}glifos"), f.number_of_glyphs());
    r.meta(format!("{p}unidades por em"), f.units_per_em());
    r.meta(format!("{p}peso"), f.weight().to_number());
    r.meta(format!("{p}cursiva"), if f.is_italic() { "sí" } else { "no" });
    r.meta(format!("{p}ancho fijo"), if f.is_monospaced() { "sí" } else { "no" });
    let cuerda = f.raw_face().table(ttf_parser::Tag::from_bytes(b"cmap")).is_none_or(rangos_posibles);
    if !cuerda {
        r.nota(format!("{p}tabla de caracteres dañada: no se recorre"));
    }
    let mut c = std::collections::BTreeSet::new();
    for s in f.tables().cmap.iter().filter(|_| cuerda).flat_map(|c| c.subtables).filter(|s| s.is_unicode()) {
        s.codepoints(|x| {
            if s.glyph_index(x).is_some_and(|g| g.0 != 0) {
                c.insert(x);
            }
        });
    }
    r.meta(format!("{p}caracteres"), c.len());
    for e in f.variation_axes() {
        r.meta(format!("{p}eje {}", e.tag), format!("{} a {}, {} por defecto", e.min_value, e.max_value, e.def_value));
    }
    if let Some(x) = f.permissions() {
        r.meta(format!("{p}incrustación"), format!("{x:?}"));
    }
    Ok(())
}
/// Los formatos 12 y 13 declaran rangos: dañados, pueden sumar miles de millones de caracteres.
fn rangos_posibles(t: &[u8]) -> bool {
    (0..be16(t, 2).unwrap_or(0) as usize).all(|k| {
        let Ok(i) = bu(t, 8 + k * 8) else { return true };
        if !matches!(be16(t, i), Ok(12 | 13)) {
            return true;
        }
        let mut suma = 0u64;
        for g in 0..bu(t, i.saturating_add(12)).unwrap_or(0) {
            let q = i.saturating_add(16).saturating_add(g.saturating_mul(12));
            let (Ok(a), Ok(z)) = (be32(t, q), be32(t, q.saturating_add(4))) else { break };
            suma += (z as u64 + 1).saturating_sub(a as u64);
            if suma > 0x11_0000 {
                return false;
            }
        }
        true
    })
}
fn texto(x: &ttf_parser::name::Name) -> Option<String> {
    x.to_string().or_else(|| (x.platform_id == ttf_parser::PlatformId::Macintosh && x.name.is_ascii()).then(|| String::from_utf8_lossy(x.name).into_owned()))
}
fn tipo1(b: &[u8], r: &mut Recurso) -> Res<()> {
    let t: String = b.iter().take(65536).map(|c| *c as char).collect();
    for (k, n) in [("/FontName /", "nombre PostScript"), ("/FamilyName (", "familia"), ("/FullName (", "nombre completo"), ("/version (", "versión"), ("/Notice (", "derechos"), ("/Weight (", "peso")] {
        if let Some(v) = t.split_once(k).and_then(|x| x.1.split([')', '\n', '\r']).next()) {
            r.meta(n, v.trim_end_matches("readonly def").trim_end_matches(" def").trim());
        }
    }
    Ok(())
}
