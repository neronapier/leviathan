//! Descripción de campos de las clases de `campos.txt`, para los archivos que no traen la suya (casi todos los juegos).
use super::arbol::Nodo;
use std::collections::HashMap;
use std::sync::LazyLock;

/// Con la revisión: algunos campos cambiaron en una corrección.
pub type Revision = (u32, u32, u32);

pub fn revision(t: &str) -> Revision {
    let mut p = t.split(|c: char| !c.is_ascii_digit()).map(|x| x.parse().unwrap_or(0));
    (p.next().unwrap_or(0), p.next().unwrap_or(0), p.next().unwrap_or(0))
}
struct Campo {
    tipo: &'static str,
    nombre: &'static str,
    alinea: bool,
    desde: Revision,
    hasta: Revision,
}
#[derive(Default)]
struct Formas {
    estructuras: HashMap<&'static str, Vec<Campo>>,
    clases: Vec<(i32, &'static str)>,
}
static FORMAS: LazyLock<Formas> = LazyLock::new(|| {
    let mut f = Formas::default();
    let mut actual = "";
    for l in include_str!("campos.txt").lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let p: Vec<&'static str> = l.split(' ').collect();
        match p[..] {
            ["estructura", n] => actual = n,
            ["clase", k, n] => { actual = n; f.clases.extend(k.parse().ok().map(|k| (k, n))); }
            [tipo, nombre, ref r @ ..] => {
                let (a, b) = r.first().and_then(|r| r.split_once("..")).unwrap_or_default();
                f.estructuras.entry(actual).or_default().push(Campo {
                    tipo,
                    nombre: nombre.trim_end_matches('|'),
                    alinea: nombre.ends_with('|'),
                    desde: revision(a),
                    hasta: if b.is_empty() { (u32::MAX, 0, 0) } else { revision(b) },
                });
            }
            _ => {}
        }
    }
    f
});

/// Las clases conocidas, con sus campos en una versión de Unity 5 o posterior.
pub fn de(v: Revision) -> HashMap<i32, Vec<Nodo>> {
    if v < (5, 0, 0) { return HashMap::new() }
    FORMAS.clases.iter().filter(|x| x.0 != 128 || v >= (5, 5, 0)).map(|(k, n)| {
        let mut o = vec![];
        poner(&mut o, 0, n, "Base", false, v);
        (*k, o)
    }).collect()
}
fn poner(o: &mut Vec<Nodo>, nivel: u8, tipo: &str, nombre: &str, alinea: bool, v: Revision) {
    let mut nodo = |nivel, tipo: &str, nombre: &str, vector, alinea| o.push(Nodo { nivel, tipo: tipo.into(), nombre: nombre.replace('~', " "), vector, alinea });
    let dentro = |p: &str| tipo.strip_prefix(p).and_then(|t| t.strip_suffix('>'));
    if dentro("PPtr<").is_some() {
        nodo(nivel, tipo, nombre, false, alinea);
        nodo(nivel + 1, "int", "m_FileID", false, false);
        nodo(nivel + 1, "SInt64", "m_PathID", false, false);
    } else if let Some(t) = dentro("vector<") {
        nodo(nivel, "vector", nombre, false, false);
        nodo(nivel + 1, "Array", "Array", true, alinea);
        nodo(nivel + 2, "int", "size", false, false);
        poner(o, nivel + 2, t, "data", false, v);
    } else if let Some(t) = dentro("map<") {
        nodo(nivel, "map", nombre, false, false);
        nodo(nivel + 1, "Array", "Array", true, alinea);
        nodo(nivel + 2, "int", "size", false, false);
        poner(o, nivel + 2, &format!("pair<{t}>"), "data", false, v);
    } else if let Some(t) = dentro("pair<") {
        nodo(nivel, "pair", nombre, false, alinea);
        let mut hondo = 0;
        let coma = t.bytes().position(|c| {
            match c { b'<' => hondo += 1, b'>' => hondo -= 1, _ => {} }
            c == b',' && hondo == 0
        }).unwrap_or(t.len());
        poner(o, nivel + 1, &t[..coma], "first", false, v);
        poner(o, nivel + 1, &t[(coma + 1).min(t.len())..], "second", false, v);
    } else if let Some(campos) = FORMAS.estructuras.get(tipo) {
        nodo(nivel, tipo, nombre, false, alinea);
        for c in campos.iter().filter(|c| (c.desde..c.hasta).contains(&v)) {
            poner(o, nivel + 1, c.tipo, c.nombre, c.alinea, v);
        }
    } else {
        let t = match tipo {
            "str" => "string",
            "i64" => "SInt64",
            "u64" => "UInt64",
            "i32" => "int",
            "u32" => "unsigned int",
            "i16" => "SInt16",
            "u16" => "UInt16",
            "u8" => "UInt8",
            "f32" => "float",
            "f64" => "double",
            "bytes" => "TypelessData",
            t => t,
        };
        nodo(nivel, t, nombre, false, alinea || t == "string");
    }
}

#[cfg(test)]
mod pruebas {
    /// Todo tipo citado es básico o está descrito: una errata daría un objeto vacío.
    #[test]
    fn sin_erratas() {
        for v in [(5, 0, 0), (5, 6, 0), (2017, 4, 0), (2019, 4, 0), (2021, 3, 0), (6000, 6, 0)] {
            for (k, arbol) in super::de(v) {
                for n in arbol.iter().filter(|n| n.nivel > 0) {
                    let conocido = ["string", "SInt64", "UInt64", "int", "unsigned int", "SInt16", "UInt16", "UInt8", "bool", "float", "double", "TypelessData", "vector", "Array", "map", "pair"].contains(&&*n.tipo);
                    assert!(conocido || n.tipo.starts_with("PPtr<") || super::FORMAS.estructuras.contains_key(&*n.tipo), "{k}: {} {}", n.tipo, n.nombre);
                }
            }
        }
    }
}
