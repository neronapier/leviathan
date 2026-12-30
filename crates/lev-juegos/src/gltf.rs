//! Escribe glTF 2.0 binario (.glb): una malla con sus partes, su esqueleto y sus materiales. Las imágenes van en su propio archivo.
use crate::unreal::malla::{Hueso, Malla};
use crate::unreal::superficie::Superficie;
use serde_json::{Value, json};

#[derive(Debug, Clone, Default)]
pub struct Material {
    pub nombre: String,
    /// Dirección de la imagen desde el .glb.
    pub imagen: Option<String>,
    pub color: Option<[f32; 4]>,
    /// Sin ella se ve por las dos caras y opaca, que no esconde nada.
    pub superficie: Option<Superficie>,
}
type Matriz = [[f64; 4]; 3];

/// Unreal mide en centímetros, con z hacia arriba y a izquierdas; glTF, en metros, con y hacia arriba y a derechas.
fn punto(p: [f64; 3]) -> [f64; 3] {
    [p[0] / 100.0, p[2] / 100.0, p[1] / 100.0]
}
fn giro(q: [f64; 4]) -> [f64; 4] {
    [-q[0], -q[2], -q[1], q[3]]
}
/// Giro, tamaño y sitio en una matriz de tres filas.
fn matriz(q: [f64; 4], t: [f64; 3], s: [f64; 3]) -> Matriz {
    let [x, y, z, w] = q;
    let r = [
        [1.0 - 2.0 * (y * y + z * z), 2.0 * (x * y - z * w), 2.0 * (x * z + y * w)],
        [2.0 * (x * y + z * w), 1.0 - 2.0 * (x * x + z * z), 2.0 * (y * z - x * w)],
        [2.0 * (x * z - y * w), 2.0 * (y * z + x * w), 1.0 - 2.0 * (x * x + y * y)],
    ];
    std::array::from_fn(|i| [r[i][0] * s[0], r[i][1] * s[1], r[i][2] * s[2], t[i]])
}
fn por(a: &Matriz, b: &Matriz) -> Matriz {
    std::array::from_fn(|i| std::array::from_fn(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum::<f64>() + if j == 3 { a[i][3] } else { 0.0 }))
}
fn inversa(m: &Matriz) -> Option<Matriz> {
    let c = |a: usize, b: usize, i: usize, j: usize| m[a][i] * m[b][j] - m[a][j] * m[b][i];
    let adj = [[c(1, 2, 1, 2), -c(0, 2, 1, 2), c(0, 1, 1, 2)], [-c(1, 2, 0, 2), c(0, 2, 0, 2), -c(0, 1, 0, 2)], [c(1, 2, 0, 1), -c(0, 2, 0, 1), c(0, 1, 0, 1)]];
    let det = m[0][0] * adj[0][0] + m[0][1] * adj[1][0] + m[0][2] * adj[2][0];
    if det.abs() < 1e-18 { return None }
    let r: [[f64; 3]; 3] = std::array::from_fn(|i| std::array::from_fn(|j| adj[i][j] / det));
    Some(std::array::from_fn(|i| [r[i][0], r[i][1], r[i][2], -(0..3).map(|k| r[i][k] * m[k][3]).sum::<f64>()]))
}
/// Lo que se va escribiendo: los datos, sus tramos y cómo se leen.
#[derive(Default)]
struct Datos {
    bin: Vec<u8>,
    tramos: Vec<Value>,
    lecturas: Vec<Value>,
}
impl Datos {
    /// Una lista de elementos. `tipo` es el del glTF: 5121 octetos, 5123 y 5125 enteros, 5126 reales.
    fn mete(&mut self, bytes: impl IntoIterator<Item = u8>, n: usize, tipo: u32, forma: &str, extra: Value) -> usize {
        let ini = self.bin.len();
        self.bin.extend(bytes);
        self.tramos.push(json!({ "buffer": 0, "byteOffset": ini, "byteLength": self.bin.len() - ini }));
        self.bin.resize(self.bin.len().next_multiple_of(4), 0);
        let mut a = json!({ "bufferView": self.tramos.len() - 1, "componentType": tipo, "count": n, "type": forma });
        if let (Value::Object(a), Value::Object(x)) = (&mut a, extra) { a.extend(x) }
        self.lecturas.push(a);
        self.lecturas.len() - 1
    }
}
/// ¿Mira el triángulo al lado contrario que sus tres normales? En los datos, la cara es la de los índices tal como van.
fn contrario(m: &Malla, t: &[u32]) -> bool {
    let p = |i: usize| m.puntos.get(t[i] as usize);
    let (Some(a), Some(b), Some(c)) = (p(0), p(1), p(2)) else { return false };
    let (u, v): ([f32; 3], [f32; 3]) = (std::array::from_fn(|k| b[k] - a[k]), std::array::from_fn(|k| c[k] - a[k]));
    // Al cambiar de mano, el producto cambia de signo.
    let g = [v[1] * u[2] - v[2] * u[1], v[2] * u[0] - v[0] * u[2], v[0] * u[1] - v[1] * u[0]];
    t.iter().all(|i| m.normales.get(*i as usize).is_some_and(|n| (0..3).map(|k| n[k] * g[k]).sum::<f32>() < 0.0))
}
/// Una dirección admite pocos caracteres; los demás van por su número.
pub fn direccion(t: &str) -> String {
    t.bytes().map(|c| if c.is_ascii_alphanumeric() || b"-_.~/".contains(&c) { (c as char).to_string() } else { format!("%{c:02X}") }).collect()
}
/// `nota` queda dentro del archivo, para quien lo abra sin el informe.
pub fn glb(nombre: &str, m: &Malla, huesos: &[Hueso], materiales: &[Material], nota: &str) -> Option<Vec<u8>> {
    let mut d = Datos::default();
    let n = m.puntos.len();
    let v3 = |v: &[f64; 3]| v.map(|x| x as f32);
    let puntos: Vec<[f32; 3]> = m.puntos.iter().map(|p| v3(&punto(p.map(f64::from)))).collect();
    let borde = |f: fn(f32, f32) -> f32, i: f32| puntos.iter().fold([i; 3], |a, p| std::array::from_fn(|k| f(a[k], p[k])));
    let limites = json!({ "min": borde(f32::min, f32::INFINITY), "max": borde(f32::max, f32::NEG_INFINITY) });
    let mut atributos = serde_json::Map::new();
    let le = |v: f32| v.to_le_bytes();
    atributos.insert("POSITION".into(), d.mete(puntos.iter().flatten().flat_map(|x| le(*x)), n, 5126, "VEC3", limites).into());
    atributos.insert("NORMAL".into(), d.mete(m.normales.iter().flat_map(|v| [v[0], v[2], v[1]]).flat_map(le), n, 5126, "VEC3", Value::Null).into());
    for (k, uv) in m.uv.iter().enumerate() {
        atributos.insert(format!("TEXCOORD_{k}"), d.mete(uv.iter().flatten().flat_map(|x| le(*x)), n, 5126, "VEC2", Value::Null).into());
    }
    // Los juegos usan estos colores para cualquier cosa: con un nombre propio no tiñen la malla.
    if !m.colores.is_empty() { atributos.insert("_COLOR".into(), d.mete(m.colores.iter().flatten().copied(), n, 5121, "VEC4", json!({ "normalized": true })).into()); }
    if !huesos.is_empty() {
        for (k, v) in m.pesos.iter().enumerate() {
            if v.iter().flat_map(|x| x.0).any(|h| h as usize >= huesos.len()) { return None }
            // Los grupos a partir del primero casi nunca pesan nada.
            if k > 0 && v.iter().all(|x| x.1 == [0; 4]) { continue }
            atributos.insert(format!("JOINTS_{k}"), d.mete(v.iter().flat_map(|x| x.0).flat_map(u16::to_le_bytes), n, 5123, "VEC4", Value::Null).into());
            atributos.insert(format!("WEIGHTS_{k}"), d.mete(v.iter().flat_map(|x| x.1).flat_map(u16::to_le_bytes), n, 5123, "VEC4", json!({ "normalized": true })).into());
        }
    }
    let corto = n < 65535;
    let partes: Vec<Value> = m.partes.iter().filter_map(|p| {
        let mut v = m.indices.get(p.indices.0..p.indices.0 + p.indices.1)?.to_vec();
        // Por la otra cara, glTF invierte la normal. Un triángulo contrario a sus tres normales saldría negro desde los dos lados;
        // si su material se ve por ambas caras, darle la vuelta no cambia nada más.
        let mut girados = 0;
        if materiales.get(p.material).and_then(|m| m.superficie?.dos_caras) == Some(true) {
            for t in v.chunks_exact_mut(3).filter(|t| contrario(m, t)) { t.swap(1, 2); girados += 1 }
        }
        let i = if corto { d.mete(v.iter().flat_map(|x| (*x as u16).to_le_bytes()), v.len(), 5123, "SCALAR", Value::Null) } else { d.mete(v.iter().flat_map(|x| x.to_le_bytes()), v.len(), 5125, "SCALAR", Value::Null) };
        let mut o = json!({ "attributes": atributos, "indices": i });
        if p.material < materiales.len() { o["material"] = p.material.into() }
        if girados > 0 { o["extras"] = json!({ "triangulos_girados_hacia_su_normal": girados }) }
        Some(o)
    }).collect();
    let mut o = json!({
        "asset": { "version": "2.0", "generator": "Leviathan" },
        "scene": 0,
        "scenes": [{ "nodes": [0] }],
        "nodes": [{ "name": nombre, "mesh": 0 }],
        "meshes": [{ "name": nombre, "primitives": partes }],
    });
    if !nota.is_empty() { o["asset"]["extras"] = json!({ "nota": nota }) }
    if !huesos.is_empty() {
        let mut globales: Vec<Matriz> = vec![];
        for h in huesos {
            let aqui = matriz(giro(h.giro), punto(h.sitio), [h.escala[0], h.escala[2], h.escala[1]]);
            globales.push(h.padre.map_or(aqui, |p| por(&globales[p], &aqui)));
        }
        // Un hueso aplastado no tiene inversa: se deja sin efecto.
        let inv: Vec<Matriz> = globales.iter().map(|m| inversa(m).unwrap_or([[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0]])).collect();
        let columnas = inv.iter().flat_map(|m| (0..4).flat_map(move |j| (0..4).map(move |i| if i == 3 { (j == 3) as u8 as f32 } else { m[i][j] as f32 })));
        let ligadas = d.mete(columnas.flat_map(le), huesos.len(), 5126, "MAT4", Value::Null);
        let nodos = o["nodes"].as_array_mut()?;
        for (k, h) in huesos.iter().enumerate() {
            let s = [h.escala[0], h.escala[2], h.escala[1]];
            let mut x = json!({ "name": h.nombre, "translation": v3(&punto(h.sitio)), "rotation": giro(h.giro).map(|x| x as f32) });
            if s != [1.0; 3] { x["scale"] = json!(v3(&s)) }
            let hijos: Vec<usize> = (k + 1..huesos.len()).filter(|i| huesos[*i].padre == Some(k)).map(|i| i + 1).collect();
            if !hijos.is_empty() { x["children"] = json!(hijos) }
            nodos.push(x);
        }
        nodos[0]["skin"] = 0.into();
        o["scenes"][0]["nodes"] = json!([0, 1]);
        o["skins"] = json!([{ "inverseBindMatrices": ligadas, "skeleton": 1, "joints": (1..=huesos.len()).collect::<Vec<_>>() }]);
    }
    if !materiales.is_empty() {
        let mut imagenes: Vec<&String> = vec![];
        let v: Vec<Value> = materiales.iter().map(|m| {
            let mut p = json!({ "metallicFactor": 0.0, "roughnessFactor": 0.8 });
            if let Some(c) = m.color { p["baseColorFactor"] = json!([c[0].clamp(0.0, 1.0), c[1].clamp(0.0, 1.0), c[2].clamp(0.0, 1.0), 1.0]) }
            if let Some(i) = &m.imagen {
                let k = imagenes.iter().position(|x| *x == i).unwrap_or_else(|| { imagenes.push(i); imagenes.len() - 1 });
                p["baseColorTexture"] = json!({ "index": k });
            }
            let s = m.superficie.unwrap_or_default();
            let mut o = json!({ "name": m.nombre, "pbrMetallicRoughness": p, "doubleSided": s.dos_caras.unwrap_or(true) });
            match s.mezcla.unwrap_or(0) {
                0 => {}
                1 => (o["alphaMode"], o["alphaCutoff"]) = ("MASK".into(), json!(s.corte.unwrap_or(0.5).max(0.0))),
                k => {
                    o["alphaMode"] = "BLEND".into();
                    // glTF solo tiene una forma de mezclar: se dice cuál era.
                    if k > 2 { o["extras"] = json!({ "mezcla": (["aditiva", "multiplicada", "alfa ya compuesto", "alfa que recorta el fondo"][k as usize - 3]) }) }
                }
            }
            o
        }).collect();
        o["materials"] = v.into();
        if !imagenes.is_empty() {
            o["textures"] = (0..imagenes.len()).map(|k| json!({ "source": k })).collect();
            o["images"] = imagenes.iter().map(|i| json!({ "uri": i })).collect();
        }
    }
    o["accessors"] = d.lecturas.into();
    o["bufferViews"] = d.tramos.into();
    o["buffers"] = json!([{ "byteLength": d.bin.len() }]);
    let mut t = serde_json::to_vec(&o).ok()?;
    t.resize(t.len().next_multiple_of(4), b' ');
    let total = u32::try_from(12 + 8 + t.len() + 8 + d.bin.len()).ok()?;
    let mut s = Vec::with_capacity(total as usize);
    for x in [0x4654_6c67, 2, total, t.len() as u32, 0x4e4f_534a] { s.extend(u32::to_le_bytes(x)) }
    s.extend(t);
    for x in [d.bin.len() as u32, 0x004e_4942] { s.extend(x.to_le_bytes()) }
    s.extend(d.bin);
    Some(s)
}
