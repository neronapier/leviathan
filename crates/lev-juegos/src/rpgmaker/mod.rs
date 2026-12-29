//! RPG Maker XP, VX, VX Ace, MV y MZ: guiones de Ruby o JavaScript, eventos y base de datos.
//! Los archivos RGSSAD y los recursos RPGMV están cifrados por el motor: se cuentan y no se abren.
mod eventos;
pub mod marshal;

use crate::catalogo::{self, catalogar};
use crate::util::*;
use crate::{Arbol, Extraido, Informe};
use eventos::Nombres;
use marshal::{Dato, Marshal};
use rayon::prelude::*;
use serde_json::Value;

/// Un archivo de datos mayor que esto no es de RPG Maker.
const MAYOR: u64 = 128 << 20;

/// XP, VX o VX Ace, por la extensión de sus datos.
pub fn de_ruby(r: &str) -> Option<&'static str> {
    let r = r.to_lowercase();
    [(".rxdata", "XP"), (".rvdata", "VX"), (".rvdata2", "VX Ace")].into_iter().find(|x| r.ends_with(x.0)).map(|x| x.1)
}
pub fn cifrado(c: &[u8]) -> bool {
    c.starts_with(b"RPGMV\0") || c.starts_with(b"RGSSAD\0")
}
/// Carpeta de un juego de MV o MZ, a partir de la ruta de su núcleo.
fn raiz_js(r: &str) -> Option<&str> {
    ["js/rpg_core.js", "js/rmmz_core.js"].iter().find_map(|n| r.strip_suffix(n)).filter(|b| b.is_empty() || b.ends_with('/'))
}
fn carpeta(r: &str) -> &str {
    r.rfind('/').map_or("", |i| &r[..=i])
}
fn hoja(r: &str) -> &str {
    &r[carpeta(r).len()..]
}

pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut bases = std::collections::BTreeSet::new();
    let mut ruby: Vec<&String> = vec![];
    for r in a.rutas() {
        if de_ruby(r).is_some() && a.trozo(r, 0, 2) == [4, 8] {
            ruby.push(r);
            bases.insert(carpeta(r).trim_end_matches('/').rsplit_once('/').map_or(String::new(), |x| format!("{}/", x.0)));
        }
        let c = a.trozo(r, 0, 16);
        if c.starts_with(b"RGSSAD\0") {
            inf.nota(format!("{r}: archivo RGSSAD cifrado por el motor; no se abre. Los datos sueltos del juego, si los hay, sí se recuperan"));
        } else if c.get(1..12) == Some(b"LcfDataBase") {
            inf.nota(format!("{r}: los datos de RPG Maker 2000 y 2003 se reconocen, pero no se convierten"));
        }
    }
    de_xp_a_ace(a, &ruby, inf, salida);
    for b in a.rutas().iter().filter_map(|r| raiz_js(r)).collect::<std::collections::BTreeSet<_>>() {
        javascript(a, b, inf, salida);
        bases.insert(b.into());
    }
    // Una base puede estar dentro de otra: cada archivo se cataloga una vez, en la más cercana.
    for b in &bases {
        let mias = |r: &str| bases.iter().filter(|x| r.starts_with(&***x)).max_by_key(|x| x.len()) == Some(b);
        let v: Vec<&String> = a.rutas().iter().filter(|r| mias(r) && de_recursos(&r[b.len()..])).collect();
        let n = v.iter().filter(|r| cifrado(&a.trozo(r, 0, 16))).count();
        if n > 0 {
            inf.nota(format!("{b}: {n} imágenes o sonidos cifrados por el motor, que no se abren"));
        }
        catalogar(a, &if b.is_empty() { String::new() } else { format!("{}/", ruta_segura(b)) }, &v, &|_, c| cifrado(c).then(|| "cifrado por el motor".into()), inf, salida);
    }
}
fn de_recursos(r: &str) -> bool {
    ["graphics/", "audio/", "img/", "movies/", "fonts/", "effects/", "icon/"].iter().any(|p| r.get(..p.len()).is_some_and(|x| x.eq_ignore_ascii_case(p)))
}

/// Guiones: lista de [número, nombre, texto comprimido].
fn guiones(m: &Marshal) -> Option<Vec<(String, &[u8])>> {
    let Dato::Lista(v) = &m.nodos[m.raiz] else { return None };
    if v.is_empty() {
        return None;
    }
    v.iter().map(|x| match &m.nodos[*x] {
        Dato::Lista(p) => match (p.len(), p.get(1).map(|x| &m.nodos[*x]), p.get(2).map(|x| &m.nodos[*x])) {
            (3, Some(Dato::Texto(n)), Some(Dato::Texto(z))) if z.is_empty() || z.first().is_some_and(|c| c & 15 == 8) => Some((String::from_utf8_lossy(n).into_owned(), &z[..])),
            _ => None,
        },
        _ => None,
    }).collect()
}
type Hecho = (Vec<Extraido>, Informe);
fn uno(r: &str, m: &Marshal, n: &Nombres) -> Res<Hecho> {
    let mut inf = Informe::default();
    let base = ruta_segura(r);
    let mut v = vec![];
    if let Some(g) = guiones(m) {
        let mut queda = TOPE / 4;
        let mut raros = 0;
        for (k, (nombre, z)) in g.iter().enumerate() {
            let nombre = nombre_seguro(nombre);
            let ruta = format!("{base}/{k:03}{}{}.rb", if nombre == "_" { "" } else { "_" }, nombre.trim_matches('_'));
            if z.is_empty() {
                continue;
            }
            match zlib(z, queda) {
                Ok(t) => {
                    queda -= t.len();
                    // Los separadores del editor son guiones vacíos.
                    if t.iter().all(u8::is_ascii_whitespace) {
                        continue;
                    }
                    let t = String::from_utf8(t).unwrap_or_else(|e| {
                        raros += 1;
                        String::from_utf8_lossy(e.as_bytes()).into_owned()
                    });
                    v.push(Extraido { ruta, datos: t.replace("\r\n", "\n").into_bytes() });
                }
                Err(e) => inf.nota(format!("{ruta}: {e}")),
            }
        }
        if raros > 0 {
            inf.nota(format!("{r}: {raros} guiones con texto en una codificación regional; sus letras no ASCII se pierden"));
        }
        return Ok((v, inf));
    }
    let j = m.json()?;
    if let Some(datos) = eventos::texto(&j, n).filter(|t| !t.is_empty()) {
        v.push(Extraido { ruta: format!("{base}.eventos.txt"), datos: datos.into_bytes() });
    }
    v.push(Extraido { ruta: format!("{base}.json"), datos: catalogo::json(&j).into_bytes() });
    Ok((v, inf))
}
fn leer(a: &dyn Arbol, r: &str) -> Res<Marshal> {
    if a.largo(r) > MAYOR {
        return Err("demasiado grande para ser un archivo de datos".into());
    }
    Marshal::leer(&a.leer(r).ok_or("no se pudo leer")?)
}
fn comunes(v: &Value) -> Vec<String> {
    v.as_array().map_or(vec![], |v| v.iter().map(|x| x.get("name").and_then(Value::as_str).unwrap_or("").into()).collect())
}
fn de_xp_a_ace(a: &dyn Arbol, rutas: &[&String], inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut nombres = std::collections::HashMap::new();
    for r in rutas {
        let c = carpeta(r);
        nombres.entry(c).or_insert_with(|| {
            let ext = r.rsplit('.').next().unwrap_or_default();
            let dato = |n: &str| leer(a, &format!("{c}{n}.{ext}")).and_then(|m| m.json()).unwrap_or(Value::Null);
            Nombres { comunes: comunes(&dato("CommonEvents")), ..Nombres::del_sistema(&dato("System"), de_ruby(r) == Some("XP")) }
        });
    }
    for g in rutas.chunks(64) {
        let h: Vec<_> = g.par_iter().map(|r| leer(a, r).and_then(|m| uno(r, &m, &nombres[carpeta(r)]))).collect();
        for (r, x) in g.iter().zip(h) {
            entrega(r, x, inf, salida);
        }
    }
}
fn entrega(r: &str, x: Res<Hecho>, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    match x {
        Ok((v, i)) => {
            v.into_iter().for_each(salida);
            i.notas.into_iter().for_each(|n| inf.nota(n));
        }
        Err(e) => inf.nota(format!("{r}: {e}")),
    }
}

/// MV y MZ: complementos y guiones en JavaScript, y datos en JSON.
fn javascript(a: &dyn Arbol, base: &str, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let json = |r: &str| -> Res<Value> {
        if a.largo(r) > MAYOR {
            return Err("demasiado grande para ser un archivo de datos".into());
        }
        let b = a.leer(r).ok_or("no se pudo leer")?;
        serde_json::from_slice(b.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&b)).map_err(|e| format!("no es JSON legible, quizá esté protegido: {e}"))
    };
    let dato = |n: &str| json(&format!("{base}data/{n}.json")).unwrap_or(Value::Null);
    let n = Nombres { comunes: comunes(&dato("CommonEvents")), ..Nombres::del_sistema(&dato("System"), false) };
    let mut libs = 0;
    let v: Vec<&String> = a.rutas().iter().filter(|r| r.strip_prefix(base).is_some_and(|d| {
        libs += (d.starts_with("js/libs/") && d.ends_with(".js")) as usize;
        d.starts_with("js/") && !d.starts_with("js/libs/") && d.ends_with(".js") || d.strip_prefix("data/").is_some_and(|d| !d.contains('/') && d.ends_with(".json"))
    })).collect();
    if libs > 0 {
        inf.nota(format!("{base}js/libs: {libs} bibliotecas públicas de JavaScript, que no se repiten"));
    }
    for g in v.chunks(64) {
        let h: Vec<Res<Hecho>> = g.par_iter().map(|r| {
            let mut inf = Informe::default();
            if r.ends_with(".js") {
                return Ok((crate::guiones::javascript(r, &a.leer(r).ok_or("no se pudo leer")?, &mut inf), inf));
            }
            let mut j = json(r)?;
            let mut v = vec![];
            if hoja(r) == "System.json" && let Some(m) = j.as_object_mut() && m.contains_key("encryptionKey") {
                m.insert("encryptionKey".into(), Value::Null);
                inf.nota(format!("{r}: la clave de cifrado de los recursos se deja fuera de la copia"));
            }
            if let Some(t) = eventos::texto(&j, &n).filter(|t| !t.is_empty()) {
                v.push(Extraido { ruta: format!("{}.eventos.txt", ruta_segura(r)), datos: t.into_bytes() });
            }
            v.push(Extraido { ruta: ruta_segura(r), datos: catalogo::json(&j).into_bytes() });
            Ok((v, inf))
        }).collect();
        for (r, x) in g.iter().zip(h) {
            entrega(r, x, inf, salida);
        }
    }
}
