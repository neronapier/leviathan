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
/// `campos.txt` se escribió consultando una recopilación cuyo origen no declara licencia: no va en la edición libre.
#[cfg(not(feature = "libre"))]
const CAMPOS: &str = include_str!("campos.txt");
#[cfg(feature = "libre")]
const CAMPOS: &str = "";
/// Descripciones que Unity escribió en los paquetes de juegos de código abierto (las reúne `examples/arboles.rs`).
const PROPIOS: &str = include_str!("campos-propios.txt");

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
    for l in CAMPOS.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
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

struct Propia {
    clase: i32,
    version: Revision,
    arbol: Vec<Nodo>,
}
static PROPIAS: LazyLock<Vec<Propia>> = LazyLock::new(|| {
    let mut v: Vec<Propia> = vec![];
    for l in PROPIOS.lines() {
        match l.split(' ').collect::<Vec<_>>()[..] {
            ["clase", k, r, _] => v.push(Propia { clase: k.parse().unwrap_or(0), version: revision(r), arbol: vec![] }),
            [n, tipo, nombre] => if let Some(p) = v.last_mut() {
                let (nombre, vector) = nombre.strip_suffix('*').map_or((nombre, false), |n| (n, true));
                let (nombre, alinea) = nombre.strip_suffix('|').map_or((nombre, false), |n| (n, true));
                p.arbol.push(Nodo { nivel: n.parse().unwrap_or(0), tipo: tipo.replace('~', " "), nombre: nombre.replace('~', " "), vector, alinea });
            },
            _ => {}
        }
    }
    v
});
/// De cada clase, la descripción propia de la versión más cercana que `cuadra` con los objetos del archivo: de una versión a
/// otra casi siempre cambia el tamaño, y entonces no cuadra ninguna y la clase se queda sin leer.
pub fn propias(v: Revision, cuadra: &dyn Fn(i32, &[Nodo]) -> bool) -> HashMap<i32, Vec<Nodo>> {
    let lejos = |r: Revision| (r.0.abs_diff(v.0), r.1.abs_diff(v.1), r.2.abs_diff(v.2));
    let mut c: Vec<&Propia> = PROPIAS.iter().collect();
    c.sort_by_key(|p| (p.clase, lejos(p.version)));
    let mut o = HashMap::new();
    for p in c {
        if !o.contains_key(&p.clase) && cuadra(p.clase, &p.arbol) { o.insert(p.clase, p.arbol.clone()); }
    }
    o
}
/// Clases que la edición normal lee aunque el juego no describa sus campos.
pub const DE_LA_NORMAL: [&str; 9] = ["Sprite", "SpriteAtlas", "Mesh", "Material", "Font", "VideoClip", "Cubemap", "Texture2DArray", "Texture3D"];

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
