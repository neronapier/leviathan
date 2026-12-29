//! Mapas de fuentes: si llevan el contenido, los archivos originales están enteros.
use lev_comun::{Archivo, Salida};
use serde_json::Value;

pub fn es(b: &[u8]) -> bool {
    let i = b.iter().position(|c| !c.is_ascii_whitespace()).unwrap_or(0);
    b.get(i) == Some(&b'{') && [&b"\"mappings\""[..], b"\"version\"", b"\"sources\""].iter().all(|m| memchr::memmem::find(b, m).is_some())
        && serde_json::from_slice::<Value>(b).is_ok_and(|v| v["version"] == 3 && (v["sources"].is_array() || v["sections"].is_array()))
}

/// Mapa escrito dentro del propio guion como `data:`.
pub fn incrustado(t: &str) -> Option<Result<Vec<u8>, String>> {
    let i = memchr::memmem::rfind(t.as_bytes(), b"sourceMappingURL=data:")?;
    let r = t[i..].lines().next()?;
    let (cab, d) = r.split_once(',')?;
    if !cab.ends_with(";base64") {
        return Some(Err("codificación no admitida".into()));
    }
    Some(base64(d.trim_end_matches(|c: char| c.is_whitespace() || c == '*' || c == '/').as_bytes()).ok_or_else(|| "base64 dañado".into()))
}
fn base64(b: &[u8]) -> Option<Vec<u8>> {
    let (mut r, mut v, mut n) = (Vec::with_capacity(b.len() / 4 * 3), 0u32, 0);
    for &c in b {
        let k = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            b'=' => break,
            _ => return None,
        };
        v = v << 6 | k as u32;
        n += 6;
        if n >= 8 {
            n -= 8;
            r.push((v >> n) as u8);
        }
    }
    Some(r)
}

/// `webpack://app/./src/a.ts?1f2e` → `app/src/a.ts`. Nunca sale de la carpeta de destino.
pub fn ruta(s: &str) -> String {
    let s = s.split_once("://").map_or(s, |x| x.1);
    // Lo que sigue a `?` es una marca del empaquetador, salvo en `a.vue?vue&type=script`, donde distingue partes.
    let s = s.split(['?', '#']).next().unwrap_or(s);
    let v: Vec<String> = s.split(['/', '\\'])
        .filter(|c| !matches!(*c, "" | "." | ".."))
        .map(|c| c.chars().map(|x| if x.is_control() || "<>:\"|*".contains(x) { '_' } else { x }).collect())
        .collect();
    if v.is_empty() { "sin_nombre.js".into() } else { v.join("/") }
}

pub fn abrir(b: &[u8]) -> Result<Salida, String> {
    let v: Value = serde_json::from_slice(b).map_err(|e| format!("mapa dañado: {e}"))?;
    let mut s = Salida { lenguaje: crate::GUION, ..Default::default() };
    let mut faltan = vec![];
    // Un mapa por secciones contiene otros mapas.
    let partes: Vec<&Value> = match v["sections"].as_array() { Some(x) => x.iter().map(|x| &x["map"]).collect(), None => vec![&v] };
    for m in partes {
        let raiz = m["sourceRoot"].as_str().unwrap_or("");
        for (i, f) in m["sources"].as_array().into_iter().flatten().enumerate() {
            let f = f.as_str().unwrap_or("sin_nombre.js");
            let r = ruta(&if raiz.is_empty() { f.to_string() } else { format!("{raiz}/{f}") });
            match m["sourcesContent"][i].as_str() {
                Some(t) => {
                    let a = Archivo { ruta: r, texto: t.into() };
                    if !s.archivos.contains(&a) {
                        s.archivos.push(a);
                    }
                }
                None => faltan.push(r),
            }
        }
    }
    if s.archivos.iter().any(|a| [".ts", ".tsx", ".mts"].iter().any(|e| a.ruta.ends_with(e))) {
        s.lenguaje = "TypeScript";
    }
    if s.archivos.is_empty() {
        return Err(format!("el mapa no lleva el contenido de los archivos, solo sus nombres: {}", faltan.iter().take(20).cloned().collect::<Vec<_>>().join(", ")));
    }
    s.notas.push(format!("{} archivos originales, copiados del mapa de fuentes", s.archivos.len()));
    if !faltan.is_empty() {
        s.notas.push(format!("{} archivos citados sin contenido: {}", faltan.len(), faltan.iter().take(20).cloned().collect::<Vec<_>>().join(", ")));
    }
    s.grafo = crate::grafo(&s.archivos);
    Ok(s)
}
