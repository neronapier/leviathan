//! Aspecto de los materiales: de quién heredan, sus texturas y sus colores. En los paquetes preparados para jugar los parámetros
//! van sin el nombre de sus campos, pero todos tienen la misma forma: nombre, dos marcas fijas y valor.
use super::paquete::Paquete;
use super::propiedades::{cita, exportacion};
use super::superficie::{self, Superficie};
use serde_json::Value;
use crate::util::*;

#[derive(Debug, Default, Clone)]
pub struct Material {
    /// Paquete del material del que hereda lo que no cambia.
    pub padre: Option<String>,
    /// Nombre del parámetro, si se sabe, y paquete de la textura.
    pub texturas: Vec<(String, String)>,
    pub colores: Vec<(String, [f32; 4])>,
    /// Transparencia y caras que cambia. `None` si no se sabe.
    pub superficie: Option<Superficie>,
}
/// «Todos los niveles» y «sin número de capa»: van entre el nombre de un parámetro y su valor.
const MARCAS: [u8; 5] = [2, 0xff, 0xff, 0xff, 0xff];

pub fn es(clase: &str) -> bool {
    matches!(clase, "Material" | "MaterialInstanceConstant")
}
/// `conocida`: es de una versión cuyas propiedades numeradas se conocen.
pub fn leer(p: &Paquete, conocida: bool) -> Option<Material> {
    let e = p.exporta.iter().find(|e| es(p.nombre_de(e.clase)))?;
    let b = p.datos(e);
    let paquete = |r: i32| {
        let i = p.importa.get(r.checked_neg()? as usize - 1)?;
        // El dueño de lo principal de un paquete es el propio paquete.
        Some((i.dueno.split(['.', ':']).next()?.to_string(), i.clase.as_str())).filter(|x| x.0.starts_with('/'))
    };
    let mut m = Material::default();
    if p.nombre_de(e.clase) == "MaterialInstanceConstant" {
        m.padre = (1..=p.importa.len() as i32).filter_map(|i| paquete(-i)).find(|x| es(x.1)).map(|x| x.0);
    }
    if p.sin_esquema && conocida { m.superficie = superficie::numerada(p, e) }
    if !p.sin_esquema && let Ok(v) = exportacion(p, e) {
        // Con nombres no hay nada que adivinar.
        let lista = |k: &str| v[k].as_array().cloned().unwrap_or_default().into_iter().map(|x| (x["ParameterInfo"]["Name"].as_str().or(x["ParameterName"].as_str()).unwrap_or("").to_string(), x["ParameterValue"].clone()));
        m.texturas = lista("TextureParameterValues").filter_map(|(n, v)| Some((n, cita(&v)?.1))).collect();
        let numero = |v: &Value, k: &str| v[k].as_f64().map(|x| x as f32);
        m.colores = lista("VectorParameterValues").filter_map(|(n, v)| Some((n, [numero(&v, "R")?, numero(&v, "G")?, numero(&v, "B")?, numero(&v, "A")?]))).filter(|x| x.0.to_lowercase().contains("color")).collect();
        m.superficie = superficie::nombrada(&v, p.nombre_de(e.clase) == "Material");
        m.padre = cita(&v["Parent"]).map(|x| x.1).or(m.padre);
    }
    let adivina = m.texturas.is_empty() && m.colores.is_empty();
    for i in memchr::memmem::find_iter(b, &MARCAS).filter(|_| adivina) {
        let Some(j) = i.checked_sub(8) else { continue };
        let mut l = Lector::nuevo(b, false);
        l.i = j;
        let Ok(n) = p.nombre_en(&mut l) else { continue };
        l.i += MARCAS.len();
        let k = l.i;
        if let Ok(r) = l.i32() && r < 0 && p.vale(r) && let Some((t, c)) = paquete(r) {
            if c.ends_with("Texture2D") { m.texturas.push((n, t)) }
            continue;
        }
        l.i = k;
        let c: Vec<f32> = (0..4).map_while(|_| l.f32().ok()).collect();
        // Los números sueltos llevan detrás un identificador, que no parece un color.
        if n.to_lowercase().contains("color") && let [r, g, b, a] = c[..] && [r, g, b].iter().all(|x| (1e-6..1e3).contains(x) || *x == 0.0) && (0.0..=1.0).contains(&a) {
            m.colores.push((n, [r, g, b, a]));
        }
    }
    if m.texturas.is_empty() && m.padre.is_none() {
        // De un material entero solo se sabe qué texturas usa.
        m.texturas = (1..=p.importa.len() as i32).filter_map(|i| paquete(-i)).filter(|x| x.1.ends_with("Texture2D")).map(|x| (String::new(), x.0)).collect();
    }
    Some(m)
}
/// Lo que delata a las texturas que no son el color de la superficie, en su nombre o en el de su parámetro.
const OTRAS: [&str; 26] = ["normal", "rough", "rugos", "metal", "mask", "mascara", "máscara", "occlusion", "oclusi", "ambient", "noise", "ruido", "emis", "height", "altura", "displace", "specular", "flow", "distor", "lut", "ramp", "_orm", "_mra", "_arm", "_nrm", "opacity"];
/// La textura que da el color: por el nombre de su parámetro y, si no dice nada, la primera que no sea de otra cosa.
pub fn principal(m: &Material) -> Option<&str> {
    let nota = |x: &(String, String)| {
        let (n, t) = (x.0.to_lowercase(), x.1.rsplit('/').next().unwrap_or("").to_lowercase());
        let otra = OTRAS.iter().any(|k| n.contains(k) || t.contains(k)) || ["_n", "_r", "_m", "_h", "_ao"].iter().any(|k| t.ends_with(k));
        let color = ["basecolor", "base color", "albedo", "diffuse", "difus", "colormap"].iter().any(|k| n.contains(k) || t.contains(k));
        let tal_vez = ["color", "base", "tex", "main"].iter().any(|k| n.contains(k));
        (!otra, color, tal_vez)
    };
    // De las que empatan, la primera.
    m.texturas.iter().rev().max_by_key(|x| nota(x)).filter(|x| nota(x).0).map(|x| &*x.1)
}
/// El color de la superficie, para cuando no hay textura.
pub fn color(m: &Material) -> Option<[f32; 4]> {
    let base = |x: &&(String, [f32; 4])| { let n = x.0.to_lowercase(); n == "color" || n.contains("base") || n.contains("diffuse") };
    m.colores.iter().find(base).or(m.colores.first()).map(|x| x.1)
}
