//! Mallas: glTF, GLB, FBX (binario y de texto), OBJ, STL y PLY. Se convierten a OBJ.
use crate::util::*;
use crate::{Clase, Formato, Recurso};
use serde_json::Value;
use std::fmt::Write;

pub fn formato(b: &[u8]) -> Option<Formato> {
    let c = Clase::Malla;
    let ini = &b[..b.len().min(2048)];
    let tiene = |t: &[u8]| ini.windows(t.len()).any(|w| w == t);
    Some(match b {
        _ if b.starts_with(b"glTF") && matches!(le32(b, 4), Ok(1 | 2)) => ("GLB", c, glb),
        _ if b.starts_with(b"Kaydara FBX Binary  \0") => ("FBX", c, fbx_binario),
        _ if b.starts_with(b"; FBX ") => ("FBX", c, fbx_texto),
        _ if b.starts_with(b"ply\n") || b.starts_with(b"ply\r\n") => ("PLY", c, ply),
        _ if b.len() >= 84 && lu(b, 80).is_ok_and(|n| n > 0 && n.checked_mul(50).and_then(|x| x.checked_add(84)) == Some(b.len())) => ("STL", c, stl),
        _ if b.starts_with(b"solid") && tiene(b"facet") => ("STL", c, stl_texto),
        _ if ini.trim_ascii_start().starts_with(b"{") && es_gltf(b) => ("glTF", c, |b, r| gltf(b, &[], &|_| None, r)),
        _ if es_obj(ini) => ("OBJ", c, obj),
        _ => return None,
    })
}
fn es_gltf(b: &[u8]) -> bool {
    let cerca = |t: &[u8]| b.windows(t.len()).any(|w| w == t);
    b.len() < 1 << 28 && cerca(b"\"asset\"") && cerca(b"\"version\"") && serde_json::from_slice::<Value>(b).is_ok_and(|v| v["asset"]["version"].is_string() && (v["meshes"].is_array() || v["nodes"].is_array() || v["buffers"].is_array()))
}
/// Todas las líneas completas del principio deben ser de OBJ, y alguna, un vértice.
fn es_obj(ini: &[u8]) -> bool {
    let Ok(t) = std::str::from_utf8(&ini[..ini.iter().rposition(|c| *c == b'\n').unwrap_or(0)]) else { return false };
    let mut v = false;
    t.lines().all(|l| {
        let mut p = l.split_whitespace();
        match p.next() {
            Some("v") => {
                v = true;
                p.clone().count() >= 3 && p.all(|x| x.parse::<f64>().is_ok())
            }
            Some("vt" | "vn" | "vp" | "f" | "l" | "p" | "g" | "o" | "s" | "usemtl" | "mtllib") | None => true,
            Some(x) => x.starts_with('#'),
        }
    }) && v
}

type M4 = [f64; 16];
const UNO: M4 = [1., 0., 0., 0., 0., 1., 0., 0., 0., 0., 1., 0., 0., 0., 0., 1.];
/// Producto de matrices por columnas.
fn por(a: &M4, b: &M4) -> M4 {
    std::array::from_fn(|i| (0..4).map(|k| a[i % 4 + k * 4] * b[i / 4 * 4 + k]).sum())
}
fn punto(m: &M4, p: [f64; 3]) -> [f64; 3] {
    std::array::from_fn(|i| m[i] * p[0] + m[i + 4] * p[1] + m[i + 8] * p[2] + m[i + 12])
}

/// Acumula geometría en OBJ.
#[derive(Default)]
struct Obj {
    s: String,
    v: usize,
    vt: usize,
    caras: usize,
    min: [f64; 3],
    max: [f64; 3],
}
impl Obj {
    fn vertice(&mut self, p: [f64; 3]) {
        if self.v == 0 {
            (self.min, self.max) = (p, p);
        }
        for i in 0..3 {
            self.min[i] = self.min[i].min(p[i]);
            self.max[i] = self.max[i].max(p[i]);
        }
        self.v += 1;
        _ = writeln!(self.s, "v {} {} {}", p[0], p[1], p[2]);
    }
    fn cara(&mut self, base: usize, uv: Option<usize>, i: &[usize]) {
        self.s.push('f');
        for x in i {
            match uv {
                Some(u) => _ = write!(self.s, " {}/{}", base + x + 1, u + x + 1),
                None => _ = write!(self.s, " {}", base + x + 1),
            }
        }
        self.s.push('\n');
        self.caras += 1;
    }
    fn terminar(self, r: &mut Recurso) {
        r.meta("vértices", self.v);
        r.meta("caras", self.caras);
        if self.v > 0 {
            let f = |p: [f64; 3]| format!("{:.4} {:.4} {:.4}", p[0], p[1], p[2]);
            r.meta("límites", format!("{} / {}", f(self.min), f(self.max)));
            r.abierto("malla.obj", self.s);
        }
    }
    fn lleno(&self) -> bool {
        self.s.len() > TOPE / 4
    }
}

fn base64(t: &str) -> Res<Vec<u8>> {
    let (mut v, mut a, mut n) = (Vec::with_capacity(t.len() / 4 * 3), 0u32, 0);
    for c in t.bytes() {
        let x = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            b'=' | b'\n' | b'\r' => continue,
            _ => return Err("base64 dañado".into()),
        };
        a = a << 6 | x as u32;
        n += 6;
        if n >= 8 {
            n -= 8;
            v.push((a >> n) as u8);
        }
    }
    Ok(v)
}

fn glb(b: &[u8], r: &mut Recurso) -> Res<()> {
    if le32(b, 4)? == 1 {
        return Err("glTF 1 no admitido".into());
    }
    let j = tramo(b, 20, lu(b, 12)?)?;
    if tramo(b, 16, 4)? != b"JSON" {
        return Err("falta la descripción".into());
    }
    let i = 20 + j.len();
    let bin = match lu(b, i) {
        Ok(n) if tramo(b, i + 4, 4)? == b"BIN\0" => tramo(b, i + 8, n)?,
        _ => &[],
    };
    gltf(j, bin, &|_| None, r)
}

struct Gltf<'a> {
    j: &'a Value,
    buf: Vec<Option<std::borrow::Cow<'a, [u8]>>>,
}
fn ind(v: &Value) -> Option<usize> {
    v.as_u64().and_then(|x| usize::try_from(x).ok())
}
impl Gltf<'_> {
    fn vista(&self, k: usize) -> Res<(&[u8], usize)> {
        let v = &self.j["bufferViews"][k];
        let b = self.buf.get(ind(&v["buffer"]).ok_or("vista sin búfer")?).and_then(Option::as_ref).ok_or("el búfer está en otro archivo")?;
        Ok((tramo(b, ind(&v["byteOffset"]).unwrap_or(0), ind(&v["byteLength"]).ok_or("vista sin tamaño")?)?, ind(&v["byteStride"]).unwrap_or(0)))
    }
    /// Valores de un «accessor», normalizados si lo pide.
    fn leer(&self, k: usize) -> Res<(Vec<f64>, usize)> {
        let a = &self.j["accessors"][k];
        let n = ind(&a["count"]).ok_or("falta el número de elementos")?;
        let comp = match a["type"].as_str() {
            Some("SCALAR") => 1,
            Some("VEC2") => 2,
            Some("VEC3") => 3,
            Some("VEC4") => 4,
            _ => return Err("tipo de datos no admitido".into()),
        };
        let tipo = ind(&a["componentType"]).unwrap_or(0);
        let norm = a["normalized"].as_bool() == Some(true);
        let mut v = match ind(&a["bufferView"]) {
            Some(x) => self.numeros(x, ind(&a["byteOffset"]).unwrap_or(0), tipo, n, comp, norm)?,
            // Sin vista, todo son ceros salvo lo que diga la parte dispersa.
            None if n <= 1 << 24 => vec![0.0; n * comp],
            None => return Err("demasiados elementos".into()),
        };
        let d = &a["sparse"];
        if let Some(m) = ind(&d["count"]) {
            let (i, x) = (&d["indices"], &d["values"]);
            let i = self.numeros(ind(&i["bufferView"]).ok_or("datos dispersos dañados")?, ind(&i["byteOffset"]).unwrap_or(0), ind(&i["componentType"]).unwrap_or(0), m, 1, false)?;
            let x = self.numeros(ind(&x["bufferView"]).ok_or("datos dispersos dañados")?, ind(&x["byteOffset"]).unwrap_or(0), tipo, m, comp, norm)?;
            for (k, p) in i.iter().enumerate() {
                let p = *p as usize * comp;
                v.get_mut(p..p + comp).ok_or("índice disperso fuera de rango")?.copy_from_slice(&x[k * comp..][..comp]);
            }
        }
        Ok((v, comp))
    }
    fn numeros(&self, vista: usize, pos: usize, tipo: usize, n: usize, comp: usize, norm: bool) -> Res<Vec<f64>> {
        let (d, paso) = self.vista(vista)?;
        let t = match tipo {
            5120 | 5121 => 1,
            5122 | 5123 => 2,
            5125 | 5126 => 4,
            _ => return Err("tipo de número no admitido".into()),
        };
        let paso = if paso == 0 { t * comp } else { paso };
        if n > 0 {
            tramo(d, pos.saturating_add((n - 1).saturating_mul(paso)), t * comp)?;
        }
        let mut v = Vec::with_capacity(n * comp);
        for k in 0..n {
            for c in 0..comp {
                let i = pos + k * paso + c * t;
                let (x, m) = match tipo {
                    5120 => (d[i] as i8 as f64, 127.0),
                    5121 => (d[i] as f64, 255.0),
                    5122 => (le16(d, i)? as i16 as f64, 32767.0),
                    5123 => (le16(d, i)? as f64, 65535.0),
                    5125 => (le32(d, i)? as f64, 1.0),
                    _ => (lef32(d, i)? as f64, 1.0),
                };
                v.push(if norm { (x / m).max(-1.0) } else { x });
            }
        }
        Ok(v)
    }
}
fn matriz(n: &Value) -> M4 {
    let v = |k: &str| -> Vec<f64> { n[k].as_array().map(|a| a.iter().map(|x| x.as_f64().unwrap_or(0.0)).collect()).unwrap_or_default() };
    if let Ok(m) = M4::try_from(v("matrix")) {
        return m;
    }
    let t = <[f64; 3]>::try_from(v("translation")).unwrap_or([0.; 3]);
    let [x, y, z, w] = <[f64; 4]>::try_from(v("rotation")).unwrap_or([0., 0., 0., 1.]);
    let [a, b, c] = <[f64; 3]>::try_from(v("scale")).unwrap_or([1.; 3]);
    [
        (1. - 2. * (y * y + z * z)) * a, 2. * (x * y + z * w) * a, 2. * (x * z - y * w) * a, 0.,
        2. * (x * y - z * w) * b, (1. - 2. * (x * x + z * z)) * b, 2. * (y * z + x * w) * b, 0.,
        2. * (x * z + y * w) * c, 2. * (y * z - x * w) * c, (1. - 2. * (x * x + y * y)) * c, 0.,
        t[0], t[1], t[2], 1.,
    ]
}
pub fn gltf(b: &[u8], bin: &[u8], vecino: &dyn Fn(&str) -> Option<Vec<u8>>, r: &mut Recurso) -> Res<()> {
    let j: Value = serde_json::from_slice(b).map_err(|e| format!("descripción dañada: {e}"))?;
    for (k, n) in [("version", "versión"), ("generator", "generador"), ("copyright", "derechos")] {
        if let Some(t) = j["asset"][k].as_str() {
            r.meta(n, t);
        }
    }
    for (k, n) in [("scenes", "escenas"), ("nodes", "nodos"), ("meshes", "mallas"), ("materials", "materiales"), ("textures", "texturas"), ("images", "imágenes"), ("skins", "esqueletos"), ("animations", "animaciones"), ("cameras", "cámaras")] {
        if let Some(a) = j[k].as_array().filter(|a| !a.is_empty()) {
            r.meta(n, a.len());
        }
    }
    let ext: Vec<&str> = j["extensionsUsed"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    if !ext.is_empty() {
        r.meta("extensiones", ext.join(", "));
    }
    let mut buf = vec![];
    for (k, x) in j["buffers"].as_array().into_iter().flatten().enumerate() {
        buf.push(match x["uri"].as_str() {
            None if k == 0 && !bin.is_empty() => Some(bin.into()),
            None => None,
            Some(u) => match u.strip_prefix("data:").and_then(|u| u.split_once(";base64,")) {
                Some((_, d)) => Some(base64(d)?.into()),
                None => {
                    let d = vecino(u);
                    if d.is_none() {
                        r.nota(format!("los datos están en el archivo {u:?}"));
                    }
                    d.map(Into::into)
                }
            },
        });
    }
    let g = Gltf { j: &j, buf };
    for (k, x) in j["images"].as_array().into_iter().flatten().enumerate().take(1000) {
        let d = match (ind(&x["bufferView"]), x["uri"].as_str().and_then(|u| u.strip_prefix("data:")).and_then(|u| u.split_once(";base64,"))) {
            (Some(v), _) => g.vista(v).map(|x| x.0.to_vec()),
            (_, Some((_, d))) => base64(d),
            _ => continue,
        };
        match d {
            Ok(d) => {
                let e = if d.starts_with(b"\x89PNG") { "png" } else if d.starts_with(b"\xff\xd8") { "jpg" } else { "bin" };
                r.abierto(format!("imagenes/{k}_{}.{e}", nombre_seguro(x["name"].as_str().unwrap_or("imagen"))), d);
            }
            Err(e) => r.nota(format!("imagen {k}: {e}")),
        }
    }
    let nodos = j["nodes"].as_array().map(Vec::as_slice).unwrap_or_default();
    // Las raíces de la escena por defecto; si no hay, los nodos que nadie contiene.
    let mut pila: Vec<(usize, M4)> = match j["scenes"][ind(&j["scene"]).unwrap_or(0)]["nodes"].as_array() {
        Some(a) => a.iter().rev().filter_map(ind).map(|k| (k, UNO)).collect(),
        None => {
            let hijos: std::collections::HashSet<usize> = nodos.iter().flat_map(|n| n["children"].as_array().into_iter().flatten()).filter_map(ind).collect();
            (0..nodos.len()).rev().filter(|k| !hijos.contains(k)).map(|k| (k, UNO)).collect()
        }
    };
    let mut o = Obj::default();
    let mut vistos = std::collections::HashSet::new();
    while let Some((k, m)) = pila.pop() {
        let Some(n) = nodos.get(k).filter(|_| vistos.insert(k)) else {
            r.nota("jerarquía de nodos dañada");
            continue;
        };
        let m = por(&m, &matriz(n));
        pila.extend(n["children"].as_array().into_iter().flatten().rev().filter_map(ind).map(|h| (h, m)));
        let Some(malla) = ind(&n["mesh"]) else { continue };
        if n.get("skin").is_some() {
            r.nota("malla con esqueleto: se da en sus coordenadas propias, sin deformar");
        }
        // Con esqueleto, la transformación del nodo no cuenta.
        let m = if n.get("skin").is_some() { UNO } else { m };
        _ = writeln!(o.s, "o {}", n["name"].as_str().or(j["meshes"][malla]["name"].as_str()).unwrap_or("malla").replace(char::is_whitespace, "_"));
        for p in j["meshes"][malla]["primitives"].as_array().into_iter().flatten() {
            if let Err(e) = primitiva(&g, p, &m, &mut o) {
                r.nota(format!("malla {malla}: {e}"));
            }
            if o.lleno() {
                return Err("geometría demasiado grande".into());
            }
        }
    }
    o.terminar(r);
    Ok(())
}
fn primitiva(g: &Gltf, p: &Value, m: &M4, o: &mut Obj) -> Res<()> {
    if p["extensions"].get("KHR_draco_mesh_compression").is_some() {
        return Err("geometría comprimida con Draco, sin conversión".into());
    }
    let (pos, c) = g.leer(ind(&p["attributes"]["POSITION"]).ok_or("primitiva sin posiciones")?)?;
    if c != 3 {
        return Err("posiciones con una forma no admitida".into());
    }
    let n = pos.len() / 3;
    let idx: Vec<usize> = match ind(&p["indices"]) {
        Some(k) => g.leer(k)?.0.into_iter().map(|x| x as usize).collect(),
        None => (0..n).collect(),
    };
    if idx.iter().any(|i| *i >= n) {
        return Err("índice de vértice fuera de rango".into());
    }
    let modo = ind(&p["mode"]).unwrap_or(4);
    if modo < 4 {
        return Err("puntos o líneas, sin conversión".into());
    }
    if let Some(mat) = ind(&p["material"]) {
        _ = writeln!(o.s, "usemtl {}", g.j["materials"][mat]["name"].as_str().map_or(format!("material_{mat}"), |t| t.replace(char::is_whitespace, "_")));
    }
    let base = o.v;
    pos.as_chunks::<3>().0.iter().for_each(|x| o.vertice(punto(m, [x[0], x[1], x[2]])));
    let mut uv = None;
    if let Some(k) = ind(&p["attributes"]["TEXCOORD_0"]) {
        let (t, c) = g.leer(k)?;
        if c == 2 && t.len() / 2 == n {
            uv = Some(o.vt);
            // En OBJ, la coordenada vertical crece hacia arriba.
            t.as_chunks::<2>().0.iter().for_each(|x| _ = writeln!(o.s, "vt {} {}", x[0], 1.0 - x[1]));
            o.vt += n;
        }
    }
    match modo {
        4 => idx.as_chunks::<3>().0.iter().for_each(|t| o.cara(base, uv, t)),
        5 => idx.windows(3).enumerate().for_each(|(k, t)| if k % 2 == 0 { o.cara(base, uv, t) } else { o.cara(base, uv, &[t[1], t[0], t[2]]) }),
        _ => idx.get(1..).unwrap_or_default().windows(2).for_each(|t| o.cara(base, uv, &[idx[0], t[0], t[1]])),
    }
    Ok(())
}

// ------------------------------------------------------------------ FBX

#[derive(Debug)]
enum Prop {
    Num(f64),
    Texto(String),
    Lista(Vec<f64>),
    Otro,
}
#[derive(Debug, Default)]
struct Nodo {
    nombre: String,
    props: Vec<Prop>,
    hijos: Vec<Nodo>,
}
impl Nodo {
    fn hijo(&self, n: &str) -> Option<&Nodo> {
        self.hijos.iter().find(|h| h.nombre == n)
    }
    fn lista(&self) -> Option<&[f64]> {
        match self.props.first() {
            Some(Prop::Lista(v)) => Some(v),
            _ => None,
        }
    }
    fn num(&self) -> Option<f64> {
        match self.props.first() {
            Some(Prop::Num(v)) => Some(*v),
            _ => None,
        }
    }
    fn texto(&self, k: usize) -> Option<&str> {
        match self.props.get(k) {
            Some(Prop::Texto(t)) => Some(t),
            _ => None,
        }
    }
}
const PROFUNDIDAD: usize = 64;

/// Nodo que empieza en `i`; `None` si es el que cierra una lista. `gasto` acota lo descomprimido.
fn nodo_fbx(b: &[u8], i: usize, v64: bool, prof: usize, gasto: &mut usize) -> Res<Option<(Nodo, usize)>> {
    let (fin, n, largo, c) = if v64 { (us(le64(b, i)?)?, us(le64(b, i + 8)?)?, us(le64(b, i + 16)?)?, 24) } else { (lu(b, i)?, lu(b, i + 4)?, lu(b, i + 8)?, 12) };
    let ln = u8e(b, i + c)? as usize;
    if fin == 0 {
        return Ok(None);
    }
    if fin <= i || fin > b.len() || prof > PROFUNDIDAD {
        return Err("nodo dañado".into());
    }
    let mut x = Nodo { nombre: String::from_utf8_lossy(tramo(b, i + c + 1, ln)?).into_owned(), ..Default::default() };
    let ini = i + c + 1 + ln;
    let mut p = ini;
    for _ in 0..n {
        let t = u8e(b, p)?;
        p += 1;
        let (prop, l) = match t {
            b'C' | b'B' => (Prop::Num(u8e(b, p)? as f64), 1),
            b'Y' => (Prop::Num(le16(b, p)? as i16 as f64), 2),
            b'I' => (Prop::Num(le32(b, p)? as i32 as f64), 4),
            b'F' => (Prop::Num(lef32(b, p)? as f64), 4),
            b'D' => (Prop::Num(lef64(b, p)?), 8),
            b'L' => (Prop::Num(le64(b, p)? as i64 as f64), 8),
            b'S' => (Prop::Texto(String::from_utf8_lossy(tramo(b, p + 4, lu(b, p)?)?).into_owned()), 4 + lu(b, p)?),
            b'R' => (Prop::Otro, 4usize.saturating_add(lu(b, p)?)),
            b'f' | b'd' | b'i' | b'l' | b'b' | b'c' => {
                let (n, comp, l) = (lu(b, p)?, le32(b, p + 4)?, lu(b, p + 8)?);
                let d = tramo(b, p + 12, l)?;
                let w = match t { b'f' | b'i' => 4, b'd' | b'l' => 8, _ => 1 };
                let total = n.checked_mul(w).filter(|x| *x <= *gasto).ok_or("lista demasiado grande")?;
                *gasto -= total;
                let q = if comp == 1 { zlib(d, total)? } else { tramo(d, 0, total)?.to_vec() };
                if q.len() != total {
                    return Err("lista truncada".into());
                }
                let v = q.chunks_exact(w).map(|c| Ok(match t { b'f' => lef32(c, 0)? as f64, b'd' => lef64(c, 0)?, b'i' => le32(c, 0)? as i32 as f64, b'l' => le64(c, 0)? as i64 as f64, _ => c[0] as f64 })).collect::<Res<_>>()?;
                (Prop::Lista(v), 12 + l)
            }
            _ => return Err(format!("propiedad de tipo {t} desconocida")),
        };
        p = p.saturating_add(l);
        x.props.push(prop);
    }
    p = ini.saturating_add(largo);
    while p < fin {
        let Some((h, z)) = nodo_fbx(b, p, v64, prof + 1, gasto)? else { break };
        x.hijos.push(h);
        p = z;
    }
    Ok(Some((x, fin)))
}
fn fbx_binario(b: &[u8], r: &mut Recurso) -> Res<()> {
    let v = le32(b, 23)?;
    r.meta("versión", format!("{}.{}", v / 1000, v % 1000 / 100));
    let (mut i, mut raiz, mut gasto) = (27, Nodo::default(), TOPE / 2);
    loop {
        match nodo_fbx(b, i, v >= 7500, 0, &mut gasto) {
            Ok(Some((n, z))) => {
                raiz.hijos.push(n);
                i = z;
            }
            Ok(None) => break,
            Err(e) => {
                r.nota(format!("lectura incompleta: {e}"));
                break;
            }
        }
    }
    fbx(&raiz, r)
}
fn fbx_texto(b: &[u8], r: &mut Recurso) -> Res<()> {
    let t = String::from_utf8_lossy(b);
    // Pila de nodos abiertos; las listas largas ocupan varias líneas.
    let mut pila = vec![Nodo::default()];
    let mut lista: Option<Vec<f64>> = None;
    for l in t.lines() {
        let l = l.trim();
        if l.starts_with(';') || l.is_empty() {
            continue;
        }
        if let Some(v) = &mut lista {
            let fin = l == "}";
            if !fin {
                v.extend(l.trim_start_matches("a:").split(',').filter_map(|x| x.trim().parse::<f64>().ok()));
                continue;
            }
            let v = lista.take().unwrap_or_default();
            if let Some(n) = pila.last_mut() {
                n.props = vec![Prop::Lista(v)];
            }
        }
        if l == "}" {
            if pila.len() > 1 && let Some(n) = pila.pop() && let Some(p) = pila.last_mut() {
                p.hijos.push(n);
            }
            continue;
        }
        let Some((n, resto)) = l.split_once(':') else { continue };
        let abre = resto.ends_with('{');
        let resto = resto.trim_end_matches('{').trim();
        let mut x = Nodo { nombre: n.trim().into(), ..Default::default() };
        if abre && resto.starts_with('*') {
            lista = Some(vec![]);
            pila.push(x);
            continue;
        }
        let mut s = resto;
        while !s.is_empty() {
            if let Some(q) = s.strip_prefix('"') {
                let (a, z) = q.split_once('"').unwrap_or((q, ""));
                x.props.push(Prop::Texto(a.replace("&quot;", "\"")));
                s = z.trim_start().trim_start_matches(',').trim_start();
            } else {
                let (a, z) = s.split_once(',').unwrap_or((s, ""));
                x.props.push(a.trim().parse().map_or(Prop::Otro, Prop::Num));
                s = z.trim_start();
            }
        }
        if abre {
            if pila.len() > PROFUNDIDAD {
                return Err("demasiados niveles".into());
            }
            pila.push(x);
        } else if let Some(p) = pila.last_mut() {
            p.hijos.push(x);
        }
    }
    while pila.len() > 1 {
        r.nota("archivo truncado");
        if let Some(n) = pila.pop() && let Some(p) = pila.last_mut() {
            p.hijos.push(n);
        }
    }
    let raiz = pila.pop().unwrap_or_default();
    if let Some(v) = raiz.hijo("FBXHeaderExtension").and_then(|h| h.hijo("FBXVersion")).and_then(Nodo::num) {
        r.meta("versión", format!("{}.{}", v as u32 / 1000, v as u32 % 1000 / 100));
    }
    fbx(&raiz, r)
}
fn fbx(raiz: &Nodo, r: &mut Recurso) -> Res<()> {
    if let Some(c) = raiz.hijo("Creator").and_then(|c| c.texto(0)) {
        r.meta("generador", c);
    }
    // El nombre lleva detrás la clase: «Cubo\0\x01Model» en binario, «Model::Cubo» en texto.
    let nombre = |n: &Nodo| n.texto(1).or(n.texto(0)).map(|t| t.split("\0\x01").next().unwrap_or(t).rsplit("::").next().unwrap_or(t).to_string()).unwrap_or_default();
    let obj = raiz.hijo("Objects").ok_or("no contiene objetos")?;
    let mut cuenta = std::collections::BTreeMap::new();
    let mut o = Obj::default();
    for n in &obj.hijos {
        *cuenta.entry(n.nombre.as_str()).or_insert(0usize) += 1;
        match n.nombre.as_str() {
            "Model" => r.meta("modelo", nombre(n)),
            "Material" => r.meta("material", nombre(n)),
            "AnimationStack" => r.meta("animación", nombre(n)),
            "Texture" => {
                if let Some(t) = n.hijo("RelativeFilename").and_then(|x| x.texto(0)) {
                    r.meta("textura", t);
                }
            }
            _ => {}
        }
        // Hasta la versión 6, la geometría va dentro del modelo.
        let (Some(v), Some(i)) = (n.hijo("Vertices").and_then(Nodo::lista), n.hijo("PolygonVertexIndex").and_then(Nodo::lista)) else { continue };
        _ = writeln!(o.s, "o {}", nombre(n).replace(char::is_whitespace, "_"));
        let base = o.v;
        v.as_chunks::<3>().0.iter().for_each(|p| o.vertice([p[0], p[1], p[2]]));
        let mut cara = vec![];
        for x in i {
            // El último vértice de cada polígono va negado.
            let k = *x as i64;
            cara.push(if k < 0 { !k } else { k } as usize);
            if k < 0 {
                if cara.iter().all(|c| *c < v.len() / 3) { o.cara(base, None, &cara) } else { r.nota("polígono con vértices inexistentes") }
                cara.clear();
            }
        }
        if o.lleno() {
            return Err("geometría demasiado grande".into());
        }
    }
    for (k, n) in cuenta {
        r.meta(format!("objetos {k}"), n);
    }
    if o.v > 0 {
        r.nota("cada malla va en sus coordenadas propias, sin aplicar la jerarquía de la escena");
    }
    o.terminar(r);
    Ok(())
}

// ------------------------------------------------------------------ OBJ, STL y PLY

fn obj(b: &[u8], r: &mut Recurso) -> Res<()> {
    let t = String::from_utf8_lossy(b);
    let mut n = [0usize; 4];
    let mut o = Obj::default();
    for l in t.lines() {
        let mut p = l.split_whitespace();
        match p.next() {
            Some("v") => {
                let v: Vec<f64> = p.filter_map(|x| x.parse().ok()).collect();
                if v.len() >= 3 {
                    o.vertice([v[0], v[1], v[2]]);
                    o.s.clear();
                }
            }
            Some("vt") => n[0] += 1,
            Some("vn") => n[1] += 1,
            Some("f") => o.caras += 1,
            Some("o") => n[2] += 1,
            Some("g") => n[3] += 1,
            Some("mtllib") => r.meta("biblioteca de materiales", l[6..].trim()),
            _ => {}
        }
    }
    for (k, x) in ["coordenadas de textura", "normales", "objetos", "grupos"].iter().zip(n) {
        r.meta(*k, x);
    }
    o.terminar(r);
    // Ya es un formato abierto.
    r.abiertos.clear();
    Ok(())
}
fn stl(b: &[u8], r: &mut Recurso) -> Res<()> {
    r.meta("comentario", cadena(&b[..80]).trim());
    let mut o = Obj::default();
    for t in b[84..].as_chunks::<50>().0 {
        let base = o.v;
        for k in 0..3 {
            let q = 12 + k * 12;
            o.vertice([lef32(t, q)? as f64, lef32(t, q + 4)? as f64, lef32(t, q + 8)? as f64]);
        }
        o.cara(base, None, &[0, 1, 2]);
    }
    o.terminar(r);
    Ok(())
}
fn stl_texto(b: &[u8], r: &mut Recurso) -> Res<()> {
    let t = String::from_utf8_lossy(b);
    let mut o = Obj::default();
    for l in t.lines().filter_map(|l| l.trim().strip_prefix("vertex")) {
        let v: Vec<f64> = l.split_whitespace().filter_map(|x| x.parse().ok()).collect();
        let v = <[f64; 3]>::try_from(v).map_err(|_| "vértice dañado")?;
        o.vertice(v);
        if o.v % 3 == 0 {
            o.cara(o.v - 3, None, &[0, 1, 2]);
        }
    }
    o.terminar(r);
    Ok(())
}
fn ply(b: &[u8], r: &mut Recurso) -> Res<()> {
    let fin = b.windows(11).position(|w| w == b"end_header\n").map(|i| i + 11).or_else(|| b.windows(12).position(|w| w == b"end_header\r\n").map(|i| i + 12)).ok_or("cabecera sin final")?;
    let cab = String::from_utf8_lossy(&b[..fin]);
    // Elementos: nombre, número y propiedades (tipo de la cuenta, tipo, nombre).
    let mut e: Vec<(String, usize, Vec<(String, String, String)>)> = vec![];
    let mut modo = "";
    for l in cab.lines() {
        let p: Vec<&str> = l.split_whitespace().collect();
        match p[..] {
            ["format", f, _] => modo = f,
            ["comment", ..] => r.meta("comentario", l[7..].trim()),
            ["element", n, c] => e.push((n.into(), c.parse().map_err(|_| "cabecera dañada")?, vec![])),
            ["property", "list", c, t, n] => e.last_mut().ok_or("cabecera dañada")?.2.push((c.into(), t.into(), n.into())),
            ["property", t, n] => e.last_mut().ok_or("cabecera dañada")?.2.push((String::new(), t.into(), n.into())),
            _ => {}
        }
    }
    r.meta("codificación", modo);
    let grande = match modo {
        "ascii" => None,
        "binary_little_endian" => Some(false),
        "binary_big_endian" => Some(true),
        _ => return Err("codificación desconocida".into()),
    };
    let texto = String::from_utf8_lossy(if grande.is_none() { &b[fin..] } else { &[] });
    let mut pal = texto.split_whitespace();
    let mut i = fin;
    let mut num = |t: &str| -> Res<f64> {
        let Some(g) = grande else { return pal.next().and_then(|x| x.parse().ok()).ok_or_else(|| "datos truncados".into()) };
        let (l, v) = match t {
            "char" | "int8" => (1, u8e(b, i)? as i8 as f64),
            "uchar" | "uint8" => (1, u8e(b, i)? as f64),
            "short" | "int16" => (2, if g { be16(b, i)? } else { le16(b, i)? } as i16 as f64),
            "ushort" | "uint16" => (2, if g { be16(b, i)? } else { le16(b, i)? } as f64),
            "int" | "int32" => (4, if g { be32(b, i)? } else { le32(b, i)? } as i32 as f64),
            "uint" | "uint32" => (4, if g { be32(b, i)? } else { le32(b, i)? } as f64),
            "float" | "float32" => (4, if g { bef32(b, i)? } else { lef32(b, i)? } as f64),
            "double" | "float64" => (8, if g { bef64(b, i)? } else { lef64(b, i)? }),
            _ => return Err("tipo desconocido".into()),
        };
        i += l;
        Ok(v)
    };
    let mut o = Obj::default();
    for (n, c, props) in &e {
        if props.is_empty() {
            continue;
        }
        for _ in 0..*c {
            let mut p = [0.0; 3];
            for (cuenta, t, nombre) in props {
                if cuenta.is_empty() {
                    let v = num(t)?;
                    if let Some(k) = ["x", "y", "z"].iter().position(|x| x == nombre) {
                        p[k] = v;
                    }
                } else {
                    let m = num(cuenta)? as usize;
                    let mut cara = vec![];
                    for _ in 0..m {
                        cara.push(num(t)? as usize);
                    }
                    if n == "face" && nombre.starts_with("vertex_ind") {
                        o.cara(0, None, &cara);
                    }
                }
            }
            if n == "vertex" {
                o.vertice(p);
            }
            if o.lleno() {
                return Err("geometría demasiado grande".into());
            }
        }
    }
    o.terminar(r);
    Ok(())
}
