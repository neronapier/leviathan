//! Aspecto de las mallas: qué material lleva cada parte, según los objetos que las dibujan, y su `.mtl`.
use super::clases::{Campos, referencia_de};
use super::serie::Ref;
use super::Clave;
use crate::util::*;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

#[derive(Debug, Default, Clone)]
pub struct Material {
    pub nombre: String,
    /// Textura principal, con su repetición y su desplazamiento.
    pub textura: Ref,
    escala: [f32; 2],
    pos: [f32; 2],
    color: Option<[f32; 4]>,
}
/// Propiedades en las que los sombreadores guardan el color de la superficie, por orden de confianza.
const PRINCIPALES: [&str; 8] = ["_MainTex", "_BaseMap", "_BaseColorMap", "_MainTexture", "_BaseTexture", "_BaseTex", "_Albedo", "_Diffuse"];

/// Los pares de un mapa. Hasta Unity 5.5 la clave era un objeto con su nombre.
fn pares(v: &Value) -> impl Iterator<Item = (&str, &Value)> {
    v.as_array().into_iter().flatten().filter_map(|x| Some((x["first"].as_str().or(x["first"]["name"].as_str())?, &x["second"])))
}
fn numeros<const N: usize>(v: &Value, k: [&str; N]) -> Option<[f32; N]> {
    let r = k.map(|k| v[k].as_f64().map_or(f32::NAN, |x| x as f32));
    r.iter().all(|x| x.is_finite()).then_some(r)
}
pub fn leer(c: &Campos) -> Material {
    let p = &c.v["m_SavedProperties"];
    let con: Vec<(&str, &Value)> = pares(&p["m_TexEnvs"]).filter(|x| referencia_de(&x.1["m_Texture"]).id != 0).collect();
    let mejor = PRINCIPALES.iter().find_map(|k| con.iter().find(|x| x.0 == *k)).or_else(|| con.iter().find(|x| {
        let n = x.0.to_lowercase();
        ["albedo", "diffuse", "basecolor", "maintex", "colormap"].iter().any(|k| n.contains(k))
    }));
    let e = mejor.map_or(&Value::Null, |x| x.1);
    Material {
        nombre: c.txt("m_Name"),
        textura: referencia_de(&e["m_Texture"]),
        escala: numeros(&e["m_Scale"], ["x", "y"]).unwrap_or([1.0; 2]),
        pos: numeros(&e["m_Offset"], ["x", "y"]).unwrap_or([0.0; 2]),
        color: ["_Color", "_BaseColor"].iter().find_map(|k| pares(&p["m_Colors"]).find(|x| x.0 == *k)).and_then(|x| numeros(x.1, ["r", "g", "b", "a"])),
    }
}

/// Un objeto que dibuja una malla: primera parte y material de cada una desde ella.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Uso {
    pub primera: usize,
    pub materiales: Vec<Option<Clave>>,
}
/// Un `Renderer`. `a_clave` resuelve las referencias.
pub fn uso(v: &Value, a_clave: &dyn Fn(&Value) -> Option<Clave>) -> Uso {
    let lote = &v["m_StaticBatchInfo"];
    let n = lote["subMeshCount"].as_u64().unwrap_or(0) as usize;
    let mut m: Vec<Option<Clave>> = v["m_Materials"].as_array().into_iter().flatten().map(a_clave).collect();
    // Al juntar las mallas quietas de una escena, cada objeto dibuja solo unas partes de la malla común.
    if n > 0 { m.truncate(n) }
    Uso { primera: if n > 0 { lote["firstSubMesh"].as_u64().unwrap_or(0) as usize } else { 0 }, materiales: m }
}
/// Lo decidido para una malla.
#[derive(Debug, Default)]
pub struct Aspecto {
    /// Material de cada parte y el nombre que lleva en el `.mtl`.
    pub partes: Vec<Option<(Clave, String)>>,
    /// Otros materiales con los que también se dibuja alguna parte.
    pub otros: BTreeSet<Clave>,
}
/// Cada parte lleva el material con el que más objetos la dibujan.
pub fn aspecto(usos: &HashMap<Uso, usize>, materiales: &HashMap<Clave, Material>) -> Aspecto {
    /// Las partes se numeran con 16 bits.
    const MAX_PARTES: usize = 1 << 16;
    let mut v: Vec<(&Uso, &usize)> = usos.iter().collect();
    v.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    let (mut partes, mut otros): (Vec<Option<&Clave>>, _) = (vec![], BTreeSet::new());
    for (u, _) in v {
        for (k, m) in u.materiales.iter().enumerate().filter_map(|(k, m)| Some((u.primera + k, m.as_ref().filter(|m| materiales.contains_key(*m))?))) {
            if k >= MAX_PARTES { break }
            if partes.len() <= k { partes.resize(k + 1, None) }
            match partes[k] {
                None => partes[k] = Some(m),
                Some(x) if x != m => _ = otros.insert(m.clone()),
                _ => {}
            }
        }
    }
    // En un `.mtl` los nombres no pueden repetirse ni llevar espacios.
    let (mut puestos, mut nombres) = (BTreeSet::new(), BTreeMap::new());
    let partes = partes.into_iter().map(|p| p.map(|c| {
        let n = nombres.entry(c).or_insert_with(|| {
            let n = nombre_seguro(&materiales[c].nombre).replace(char::is_whitespace, "_");
            let n = if n.is_empty() || !puestos.insert(n.clone()) { format!("{n}_{}", c.1) } else { n };
            puestos.insert(n.clone());
            n
        });
        (c.clone(), n.clone())
    })).collect();
    Aspecto { partes, otros }
}
/// Ruta de un archivo vista desde la carpeta de otro.
fn relativa(desde: &str, a: &str) -> String {
    let (d, v): (Vec<&str>, Vec<&str>) = (desde.split('/').collect(), a.split('/').collect());
    let iguales = d[..d.len() - 1].iter().zip(&v[..v.len() - 1]).take_while(|(x, y)| x == y).count();
    "../".repeat(d.len() - 1 - iguales) + &v[iguales..].join("/")
}
/// El `.mtl`. `imagen` da la ruta del PNG de una textura, o dónde está si no se ha extraído.
pub fn mtl(ruta: &str, a: &Aspecto, materiales: &HashMap<Clave, Material>, imagen: &dyn Fn(&Clave, Ref) -> Result<String, String>) -> String {
    let mut s = String::from("# Materiales de Unity: solo el color y la textura principal\n");
    if !a.otros.is_empty() {
        let v: Vec<String> = a.otros.iter().take(20).map(|c| nombre_seguro(&materiales[c].nombre)).collect();
        let _ = writeln!(s, "# Cada parte lleva su material más frecuente. Otros objetos la dibujan también con: {}{}", v.join(", "), if a.otros.len() > 20 { "…" } else { "" });
    }
    let mut hechos = BTreeSet::new();
    for (c, n) in a.partes.iter().flatten() {
        if !hechos.insert(c) { continue }
        let m = &materiales[c];
        let [r, g, b, _] = m.color.unwrap_or([1.0; 4]).map(|x| x.clamp(0.0, 1.0));
        let _ = writeln!(s, "\nnewmtl {n}\nKd {r} {g} {b}");
        if m.textura.id == 0 { continue }
        match imagen(c, m.textura) {
            Ok(p) => {
                s.push_str("map_Kd ");
                let ([x, y], [u, v]) = (m.escala, m.pos);
                if [x, y] != [1.0; 2] { let _ = write!(s, "-s {x} {y} 1 "); }
                if [u, v] != [0.0; 2] { let _ = write!(s, "-o {u} {v} 0 "); }
                let _ = writeln!(s, "{}", relativa(ruta, &p));
            }
            Err(e) => _ = writeln!(s, "# su textura no se ha extraído: {e}"),
        }
    }
    s
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn rutas_relativas() {
        assert_eq!(relativa("a/Mesh/x.mtl", "a/Texture2D/y z.png"), "../Texture2D/y z.png");
        assert_eq!(relativa("D/a/Mesh/x.mtl", "D/b/Texture2D/y.png"), "../../b/Texture2D/y.png");
        assert_eq!(relativa("a/x.mtl", "a/y.png"), "y.png");
    }
    #[test]
    fn material_mas_frecuente() {
        let c = |k: i64| (String::from("a"), k);
        let m: HashMap<Clave, Material> = (1..=3).map(|k| (c(k), Material { nombre: "gris claro".into(), ..Default::default() })).collect();
        let u = |primera, v: &[i64]| Uso { primera, materiales: v.iter().map(|k| Some(c(*k))).collect() };
        let a = aspecto(&HashMap::from([(u(0, &[1, 2]), 2), (u(0, &[3, 2]), 5), (u(3, &[1]), 1), (u(0, &[9]), 50)]), &m);
        assert_eq!(a.partes.iter().map(|p| p.as_ref().map(|p| p.0.1)).collect::<Vec<_>>(), [Some(3), Some(2), None, Some(1)]);
        assert_eq!(a.otros.into_iter().map(|c| c.1).collect::<Vec<_>>(), [1]);
        let n: BTreeSet<_> = a.partes.iter().flatten().map(|p| &p.1).collect();
        assert!(n.len() == 3 && n.iter().all(|n| !n.contains(' ')), "{n:?}");
    }
}
