//! Unreal: sonidos, mallas, materiales, mapas de normales y contenedores sueltos, con archivos hechos a mano.
use lev_juegos::unreal::suelto::reconocer;
use lev_juegos::{Extraido, Informe, Suelto, extraer};
use serde_json::Value;
mod comun;
#[path = "comun/ue.rs"]
mod ue;
use comun::{abre, dato, dice, machaca, machaca_con, texto};
use ue::{Exporta, paquete};

fn uno(clase: &str, datos: Vec<u8>) -> Vec<u8> {
    paquete(&["None", "/Game/Cosa", "Cosa", clase, "Class"], &[(4, 0, 3)], &[Exporta { nombre: 2, clase: -1, padre: 0, fuera: 0, datos }])
}
/// Bytes en orden, sin nada en medio.
#[derive(Default, Clone)]
struct B(Vec<u8>);
impl B {
    fn n(mut self, v: &[u32]) -> Self { v.iter().for_each(|x| self.0.extend(x.to_le_bytes())); self }
    fn h(mut self, v: &[u16]) -> Self { v.iter().for_each(|x| self.0.extend(x.to_le_bytes())); self }
    fn c(mut self, v: &[u8]) -> Self { self.0.extend(v); self }
    fn f(mut self, v: &[f32]) -> Self { v.iter().for_each(|x| self.0.extend(x.to_le_bytes())); self }
    fn d(mut self, v: &[f64]) -> Self { v.iter().for_each(|x| self.0.extend(x.to_le_bytes())); self }
}

// ------------------------------------------------------------------ sonido

#[derive(Default)]
struct Bits(Vec<bool>);
impl Bits {
    fn n(&mut self, v: u32, n: usize) { (0..n).for_each(|i| self.0.push(v >> i & 1 != 0)) }
    fn real(&mut self, v: f64) {
        let e = v.abs().max(1.0).log2().floor() as u32 + 1;
        self.n(e, 5);
        self.n((v.abs() * 2f64.powi(23 - e as i32)) as u32, 23);
        self.n((v < 0.0) as u32, 1);
    }
    fn bytes(self) -> Vec<u8> { self.0.chunks(8).map(|c| c.iter().enumerate().fold(0, |a, (i, b)| a | (*b as u8) << i)).collect() }
}
/// Un bloque de 1024 muestras y dos canales: uno continuo y otro con una sola onda.
fn bloque() -> Vec<u8> {
    let mut b = Bits::default();
    b.n(0, 2);
    for (continuo, onda) in [(16000.0, 0), (0.0, -5i32)] {
        b.real(continuo);
        b.real(0.0);
        (0..23).for_each(|_| b.n(30, 7));
        // Ocho valores desde el segundo y, después, nada hasta el final en dos carreras de 64.
        b.n(0, 1);
        b.n(4, 4);
        (0..8).for_each(|k| b.n(if k == 3 { onda.unsigned_abs() } else { 0 }, 4));
        if onda != 0 { b.n((onda < 0) as u32, 1) }
        (0..2).for_each(|_| b.n(1 | 15 << 1, 9));
    }
    b.bytes()
}
fn sonido() -> (Vec<u8>, Vec<u8>) {
    let d = bloque();
    let propio = B::default().c(b"algo delante ABEU").c(&[1, 2, 0, 0]).n(&[22050, 1500]).h(&[0, 0]).n(&[0]).h(&[1, 2]).0;
    let n = d.len() as u16;
    let fuera = B::default().c(b"SEEK").c(&[0; 7]).n(&[1]).h(&[n]).c(&[0x99; 2]).h(&[n]).c(&d).c(&[0x99; 2]).h(&[0xffff, n, 540]).c(&d).0;
    (uno("SoundWave", propio), fuera)
}
/// La edición libre deja el original y lo dice, una sola vez.
#[cfg(feature = "libre")]
#[test]
fn bink_libre() {
    let (p, u) = sonido();
    let (s, i) = abre(vec![("a.uasset".into(), p.clone()), ("a.ubulk".into(), u.clone()), ("b.uasset".into(), p.clone()), ("b.ubulk".into(), u)]);
    assert!(!s.iter().any(|e| e.ruta.ends_with(".wav")));
    assert_eq!(i.notas.iter().filter(|n| n.contains("Bink Audio, que la edición libre de Leviathan no convierte") && n.contains("queda el original")).count(), 1, "{:?}", i.notas);
}
#[cfg(not(feature = "libre"))]
#[test]
fn bink() {
    let (p, u) = sonido();
    let (s, i) = abre(vec![("a.uasset".into(), p.clone()), ("a.ubulk".into(), u.clone())]);
    assert!(!dice(&i, "sonidos"), "{:?}", i.notas);
    let w = dato(&s, "a.uasset.wav");
    let n = |i: usize| u32::from_le_bytes(w[i..i + 4].try_into().unwrap());
    assert_eq!((&w[..4], n(4) as usize, w[22], n(24), n(40)), (&b"RIFF"[..], w.len() - 8, 2, 22050, 6000));
    let m: Vec<i16> = w[44..].as_chunks::<2>().0.iter().map(|x| i16::from_le_bytes(*x)).collect();
    assert!(m.iter().step_by(2).all(|x| *x == 1000));
    // Valor -5 en el coeficiente 5, con el paso 30 y la escala 2/√1024.
    let alto = -5.0 * 10f64.powf(30.0 * 0.0664) / 16.0;
    for k in 0..960 {
        let e = alto * (std::f64::consts::PI / 1024.0 * (k as f64 + 0.5) * 5.0).cos();
        assert!((m[2 * k + 1] as f64 - e).abs() <= 0.51, "{k}: {} {e}", m[2 * k + 1]);
    }
    // Sin su otro archivo, o con otro códec, se dice.
    assert!(dice(&abre(vec![("a.uasset".into(), p.clone())]).1, "sonidos sin convertir: sus datos no están en el juego"));
    assert!(dice(&abre(vec![("a.uasset".into(), p.clone()), ("a.ubulk".into(), u[..u.len() - 9].to_vec())]).1, "sonidos sin convertir"));
    assert!(dice(&abre(vec![("a.uasset".into(), uno("SoundWave", vec![7; 90]))]).1, "su códec"));
    machaca_con("a.ubulk", &u, &[("a.uasset".into(), p.clone())], 1500);
    machaca_con("a.uasset", &p, &[("a.ubulk".into(), u)], 500);
}

// ------------------------------------------------------------------ mallas

/// Posiciones, tangentes y coordenadas. La normal de todos es hacia arriba.
fn vertices(b: B, p: &[[f32; 3]]) -> B {
    let n = p.len() as u32;
    let b = p.iter().fold(b.n(&[12, n, 12, n]), |b, p| b.f(p)).c(&[5, 0]).n(&[1, n, 0, 0, 8, n]);
    let b = p.iter().fold(b, |b, _| b.c(&[127, 0, 0, 127, 0, 0, 127, 127])).n(&[4, n]);
    // Medias: 0, 0,5 y 1.
    (0..n).fold(b, |b, k| b.h(&[[0, 0x3800, 0x3c00][k as usize % 3], 0x3c00]))
}
const PUNTOS: [[f32; 3]; 7] = [[0.0, 0.0, 0.0], [100.0, 0.0, 0.0], [100.0, 200.0, 0.0], [0.0, 200.0, 0.0], [0.0, 0.0, 300.0], [50.0, 0.0, 300.0], [0.0, 50.0, 300.0]];
const INDICES: [u16; 9] = [0, 2, 1, 0, 3, 2, 4, 6, 5];
const N: [&str; 14] = ["None", "/Game/Casa/Muro", "Muro", "StaticMesh", "Class", "MaterialInstanceConstant", "Package", "/Game/Casa/Rojo", "Rojo", "/Game/Casa/Azul Mar", "Azul Mar", "SkeletalMesh", "Raiz", "Brazo"];
fn con_materiales(clase: u32, datos: Vec<u8>) -> Vec<u8> {
    paquete(&N, &[(4, 0, clase), (6, 0, 7), (5, -2, 8), (6, 0, 9), (5, -4, 10)], &[Exporta { nombre: 2, clase: -1, padre: 0, fuera: 0, datos }])
}
fn estatica(nanite: bool) -> Vec<u8> {
    let r = |i: i32| i as u32;
    // El material y dos veces el nombre de su ranura.
    let b = B::default().c(&[3, 7]).n(&[r(-3), 8, 0, 8, 0]).f(&[1.0]).n(&[r(-5), 10, 0, 10, 0]).c(&[9; 5]);
    let b = b.n(&[2, 0, 0, 2, 0, 3, 1, 1, 0, 1, 1, 1, 6, 1, 4, 6, 1, 1, 0, 1, 1]).d(&[0.0; 7]).c(&[0; 6]).c(&[5, 8]);
    let b = vertices(b, &PUNTOS).c(&[5, 0]).n(&[4, 7, 4, 7]);
    let b = (0..7).fold(b, |b, k| b.c(&[1, 2, 3, k])).n(&[0, 1, 18]).h(&INDICES).n(&[0]);
    // Un nivel más sencillo detrás.
    let b = vertices(b.n(&[1, 0, 0, 1, 0, 2, 1, 1, 0, 1, 1]).c(&[5, 8]), &PUNTOS[..3]).c(&[5, 0]).n(&[0, 0]).n(&[0, 1, 6]).h(&[0, 2, 1]).n(&[0]);
    con_materiales(3, if nanite { b.n(&[5000]).c(b"NF\x03\0").c(&[1; 4996]).0 } else { b.0 })
}
fn parte(b: B, material: u16, indices: [u32; 2], base: u32, huesos: &[u16], vertices: u32) -> B {
    b.c(&[5, 1]).h(&[material]).n(&indices).n(&[0]).c(&[3]).n(&[1, 1, base, 0, huesos.len() as u32]).h(huesos).n(&[vertices, 1]).h(&[0xffff]).c(&[0; 16]).n(&[u32::MAX, 0])
}
fn con_esqueleto() -> Vec<u8> {
    // Los ceros con que acaba cada ficha de material no son una ranura vacía.
    let b = B::default().c(&[1, 2, 3]).n(&[2, -5i32 as u32, 10, 0, 1, 1]).f(&[1.0, 1.0]).n(&[0; 4]).n(&[-3i32 as u32, 8, 0, 1, 1]).f(&[1.0, 1.0]).n(&[0; 4]).c(&[0; 9]);
    let b = b.n(&[2, 12, 0, u32::MAX, 13, 0, 0, 2]);
    // El brazo, girado un cuarto de vuelta sobre la vertical y a tres metros de altura.
    let g = std::f64::consts::FRAC_1_SQRT_2;
    let b = b.d(&[0.0, 0.0, 0.0, 1.0, 10.0, 0.0, 0.0, 1.0, 1.0, 1.0]).d(&[0.0, 0.0, g, g, 0.0, 0.0, 300.0, 1.0, 1.0, 1.0]).n(&[2, 12, 0, 0, 13, 0, 1]);
    let b = parte(parte(b.n(&[2]).h(&[0, 1]).n(&[2]), 0, [0, 2], 0, &[0], 4), 1, [6, 1], 4, &[1, 0], 3).n(&[2]).h(&[0, 1]).n(&[999]).c(&[5, 0]);
    let b = vertices(b.c(&[2]).n(&[2, 9]).h(&INDICES), &PUNTOS).c(&[5, 0]).n(&[0, 4, 28, 7, 0, 0, 1, 56]);
    let b = (0..7).fold(b, |b, k| if k == 6 { b.c(&[0, 1, 0, 0, 191, 64, 0, 0]) } else { b.c(&[0, 0, 0, 0, 255, 0, 0, 0]) });
    let b = b.c(&[5, 0]).n(&[0, 4, 0]).c(&[5, 0]).n(&[4, 7, 4, 7]);
    con_materiales(11, (0..7).fold(b, |b, k| b.c(&[1, 2, 3, k])).0)
}
/// Material que cambia una textura y un color de otro.
fn material(padre: Option<&str>, textura: Option<(&str, &str)>) -> Vec<u8> {
    let (padre, (parametro, textura)) = (padre.unwrap_or("/Game/M"), textura.unwrap_or(("ColorBase", "/Game/T")));
    let n = ["None", "/Game/Casa/X", "X", "MaterialInstanceConstant", "Class", "Package", padre, "P", "Material", textura, "T", "Texture2D", parametro, "Color Base"];
    let marca = |b: B, n: u32| b.n(&[n, 0]).c(&[2, 255, 255, 255, 255]);
    let b = marca(marca(B::default().c(&[0, 9, 1]), 12).n(&[-5i32 as u32]).c(&[7; 9]), 13).f(&[0.25, 0.5, 1.0, 1.0]);
    paquete(&n, &[(4, 0, 3), (5, 0, 6), (8, -2, 7), (5, 0, 9), (11, -4, 10)], &[Exporta { nombre: 2, clase: -1, padre: 0, fuera: 0, datos: b.0 }])
}
struct Glb {
    j: Value,
    b: Vec<u8>,
}
impl Glb {
    fn nuevo(d: &[u8]) -> Self {
        let n = |i: usize| u32::from_le_bytes(d[i..i + 4].try_into().unwrap()) as usize;
        assert_eq!((&d[..4], n(4), n(8), &d[16..20]), (&b"glTF"[..], 2, d.len(), &b"JSON"[..]));
        let k = 20 + n(12);
        assert_eq!((n(12) % 4, n(k), &d[k + 4..k + 8]), (0, d.len() - k - 8, &b"BIN\0"[..]));
        Glb { j: serde_json::from_slice(&d[20..k]).unwrap(), b: d[k + 8..].to_vec() }
    }
    fn lee(&self, i: &Value) -> Vec<Vec<f32>> {
        let a = &self.j["accessors"][i.as_u64().unwrap() as usize];
        let v = &self.j["bufferViews"][a["bufferView"].as_u64().unwrap() as usize];
        let (pos, largo) = (v["byteOffset"].as_u64().unwrap() as usize, v["byteLength"].as_u64().unwrap() as usize);
        let k = match a["type"].as_str().unwrap() { "SCALAR" => 1, "VEC2" => 2, "VEC3" => 3, "VEC4" => 4, _ => 16 };
        let ancho = match a["componentType"].as_u64().unwrap() { 5121 => 1, 5123 => 2, _ => 4 };
        assert_eq!((pos % 4, largo), (0, a["count"].as_u64().unwrap() as usize * k * ancho));
        let x = |c: &[u8]| match ancho { 1 => c[0] as f32, 2 => u16::from_le_bytes([c[0], c[1]]) as f32, _ => f32::from_le_bytes(c.try_into().unwrap()) };
        self.b[pos..pos + largo].chunks(ancho * k).map(|c| c.chunks(ancho).map(x).collect()).collect()
    }
    fn parte(&self, i: usize) -> &Value { &self.j["meshes"][0]["primitives"][i] }
}
fn casa(muro: Vec<u8>) -> Vec<(String, Vec<u8>)> {
    vec![
        ("J/Content/Casa/Muro.uasset".into(), muro),
        ("J/Content/Casa/Rojo.uasset".into(), material(Some("/Game/Casa/Base"), None)),
        ("J/Content/Casa/Azul Mar.uasset".into(), material(None, Some(("ColorBase", "/Game/Pinturas/Mar ñ")))),
        ("J/Content/Casa/Base.uasset".into(), material(None, Some(("Normal", "/Game/Pinturas/Mar_N")))),
        ("J/Content/Pinturas/Mar ñ.uasset".into(), uno("Texture2D", vec![0; 9])),
    ]
}
#[test]
fn malla_estatica() {
    let (s, i) = abre(casa(estatica(false)));
    assert!(!dice(&i, "mallas") && !dice(&i, "Nanite"), "{:?}", i.notas);
    let g = Glb::nuevo(dato(&s, "J/Content/Casa/Muro.uasset.glb"));
    assert_eq!(g.j["meshes"][0]["primitives"].as_array().unwrap().len(), 2);
    // De centímetros con z hacia arriba a metros con y hacia arriba.
    let p = g.lee(&g.parte(0)["attributes"]["POSITION"]);
    assert_eq!((p.len(), &p[2], &p[5]), (7, &vec![1.0, 0.0, 2.0], &vec![0.5, 3.0, 0.0]));
    let normal = g.lee(&g.parte(0)["attributes"]["NORMAL"]);
    assert!(normal.iter().all(|n| *n == [0.0, 1.0, 0.0]));
    assert_eq!(g.lee(&g.parte(0)["attributes"]["TEXCOORD_0"])[1..3], [vec![0.5, 1.0], vec![1.0, 1.0]]);
    assert_eq!(g.lee(&g.parte(0)["attributes"]["_COLOR"])[4], [3.0, 2.0, 1.0, 4.0]);
    // Los triángulos miran hacia donde su normal.
    for k in 0..2 {
        let v: Vec<usize> = g.lee(&g.parte(k)["indices"]).iter().map(|x| x[0] as usize).collect();
        assert_eq!(v, INDICES[[0..6, 6..9][k].clone()].iter().map(|x| *x as usize).collect::<Vec<_>>());
        for t in v.chunks(3) {
            let (a, b) = ([0, 2].map(|k| p[t[1]][k] - p[t[0]][k]), [0, 2].map(|k| p[t[2]][k] - p[t[0]][k]));
            assert!(a[1] * b[0] - a[0] * b[1] > 0.0);
        }
    }
    // Cada parte, con su material; la textura se cita por su ruta.
    let m = &g.j["materials"];
    assert_eq!([0, 1].map(|k| m[g.parte(k)["material"].as_u64().unwrap() as usize]["name"].as_str().unwrap()), ["Rojo", "Azul Mar"]);
    assert_eq!(g.j["images"], serde_json::json!([{ "uri": "../Pinturas/Mar%20%C3%B1.uasset.png" }]));
    assert!(m[1]["pbrMetallicRoughness"]["baseColorTexture"]["index"] == 0 && m[0]["pbrMetallicRoughness"]["baseColorTexture"].is_null());
    assert_eq!(m[0]["pbrMetallicRoughness"]["baseColorFactor"], serde_json::json!([0.25, 0.5, 1.0, 1.0]));
    let j: Value = serde_json::from_str(&texto(&s, "J/Content/Casa/Azul Mar.uasset.material.json")).unwrap();
    assert_eq!((&j["hereda_de"], &j["principal"], &j["texturas"][0]["parametro"]), (&"/Game/M".into(), &"/Game/Pinturas/Mar ñ".into(), &"ColorBase".into()));
    // Una que no es del color no se hace pasar por él.
    let j: Value = serde_json::from_str(&texto(&s, "J/Content/Casa/Base.uasset.material.json")).unwrap();
    assert!(j["principal"].is_null() && j["texturas"][0]["textura"] == "/Game/Pinturas/Mar_N");
}
/// Material con las propiedades numeradas, como los de un juego terminado. `padre` es el paquete del que hereda.
fn numerado(padre: Option<&str>, datos: B) -> Vec<u8> {
    let clase = if padre.is_some() { "MaterialInstanceConstant" } else { "Material" };
    let n = ["None", "/Game/Casa/X", "X", clase, "Class", "Package", padre.unwrap_or("/Game/Nada"), "P", "Material"];
    let mut p = paquete(&n, &[(4, 0, 3), (5, 0, 6), (8, -2, 7)][..if padre.is_some() { 3 } else { 1 }], &[Exporta { nombre: 2, clase: -1, padre: 0, fuera: 0, datos: datos.0 }]);
    p[38] |= 0x20;
    p
}
fn transparentes(motor: &str) -> Vec<(String, Vec<u8>)> {
    // El último triángulo mira al lado contrario que sus normales.
    let mut muro = estatica(false);
    let i = muro.windows(6).position(|v| v == [4, 0, 6, 0, 5, 0]).unwrap();
    (muro[i + 2], muro[i + 4]) = (5, 6);
    // Recortado con umbral 0,5 y una sola cara: 12, 18 (cero), 20 (una estructura) y 21.
    let base = B::default().h(&[0x020c, 0x0285, 0x0401, 0x0300 | 10]).c(&[1, 1]).h(&[0x0300, 1]).f(&[0.5]).c(&[0; 9]);
    // Hereda de él y solo cambia las caras, tras un número y una textura cambiados: 10, 23, 26, 34 y 45.
    let rojo = B::default().h(&[0x020a, 0x020c, 0x0202, 0x0207, 0x030a]).n(&[-3i32 as u32, 2]);
    let rojo = rojo.h(&[0x0700, 0x0700]).n(&[7, 0]).c(&[2, 255, 255, 255, 255]).f(&[0.5]).c(&[8; 16]);
    let rojo = rojo.h(&[0x0780]).c(&[6]).h(&[0x0700]).n(&[7, 0]).c(&[2, 255, 255, 255, 255]);
    let rojo = rojo.n(&[1]).h(&[0x0700, 0x0700]).n(&[7, 0]).c(&[2, 255, 255, 255, 255]).n(&[-3i32 as u32]).c(&[8; 16]);
    let rojo = rojo.h(&[0x0205, 0x020a, 0x028a, 0x0303]).c(&[1, 1, 1]).n(&[0x4001]).c(&[0; 9]);
    // Translúcido y con dos caras: 12, 18 (cero), 20 y 26.
    let azul = B::default().h(&[0x020c, 0x0285, 0x0201, 0x0305]).c(&[1, 2]).h(&[0x0300, 1]).c(&[1]).c(&[0; 9]);
    vec![
        ("J/J.uproject".into(), format!(r#"{{ "EngineAssociation": "{motor}" }}"#).into_bytes()),
        ("J/Content/Casa/Muro.uasset".into(), muro),
        ("J/Content/Casa/Rojo.uasset".into(), numerado(Some("/Game/Casa/Base"), rojo)),
        ("J/Content/Casa/Azul Mar.uasset".into(), numerado(None, azul)),
        ("J/Content/Casa/Base.uasset".into(), numerado(None, base)),
    ]
}
#[test]
fn transparencia_y_caras() {
    let de = |motor| { let (s, i) = abre(transparentes(motor)); (Glb::nuevo(dato(&s, "J/Content/Casa/Muro.uasset.glb")), i) };
    let ultimo = |g: &Glb| g.lee(&g.parte(1)["indices"]).concat();
    let (g, i) = de("5.9");
    assert!(!dice(&i, "transparencia"), "{:?}", i.notas);
    let m = |k: usize| &g.j["materials"][g.parte(k)["material"].as_u64().unwrap() as usize];
    assert_eq!((&m(0)["alphaMode"], &m(0)["alphaCutoff"], &m(0)["doubleSided"]), (&"MASK".into(), &0.5.into(), &true.into()));
    assert_eq!((&m(1)["alphaMode"], &m(1)["alphaCutoff"], &m(1)["doubleSided"]), (&"BLEND".into(), &Value::Null, &true.into()));
    assert_eq!((ultimo(&g), &g.parte(1)["extras"]["triangulos_girados_hacia_su_normal"], &g.parte(0)["extras"]), (vec![4.0, 6.0, 5.0], &1.into(), &Value::Null));
    // Con otra versión, o si algo no cuadra, no se adivina.
    let (g, i) = de("5.8");
    assert!(dice(&i, "cuya transparencia y caras no se saben"), "{:?}", i.notas);
    assert!(g.j["materials"].as_array().unwrap().iter().all(|m| m["alphaMode"].is_null() && m["doubleSided"] == true));
    assert_eq!(ultimo(&g), [4.0, 5.0, 6.0]);
    // Quien hereda sin cambiar nada es como su padre: con una sola cara no se gira ningún triángulo.
    let mut v = transparentes("5.9");
    v[3].1 = numerado(Some("/Game/Casa/Base"), B::default().h(&[0x030a]).n(&[-3i32 as u32]).c(&[0; 9]));
    let g = Glb::nuevo(dato(&abre(v.clone()).0, "J/Content/Casa/Muro.uasset.glb"));
    let m = &g.j["materials"][g.parte(1)["material"].as_u64().unwrap() as usize];
    assert_eq!((&m["alphaMode"], &m["alphaCutoff"], &m["doubleSided"], ultimo(&g)), (&"MASK".into(), &0.5.into(), &false.into(), vec![4.0, 5.0, 6.0]));
    // Una textura con el alfa vacío no puede ser la que da la transparencia: el material sale opaco y se dice.
    let imagen = |alfa: u8| {
        let mut v = transparentes("5.9");
        // 10, 26 y 34, que no cambia nada: ni la mezcla ni las caras.
        let azul = B::default().h(&[0x020a, 0x020f, 0x0307]).n(&[-3i32 as u32, 1]).h(&[0x0700, 0x0700]).n(&[12, 0]).c(&[2, 255, 255, 255, 255]).n(&[-5i32 as u32]).c(&[8; 16]);
        let azul = azul.h(&[0x0303]).c(&[1]).c(&[0; 9]).0;
        let n = ["None", "/Game/Casa/X", "X", "MaterialInstanceConstant", "Class", "Package", "/Game/Casa/Base", "P", "Material", "/Game/T", "T", "Texture2D", "ColorBase"];
        let mut p = paquete(&n, &[(4, 0, 3), (5, 0, 6), (8, -2, 7), (5, 0, 9), (11, -4, 10)], &[Exporta { nombre: 2, clase: -1, padre: 0, fuera: 0, datos: azul }]);
        p[38] |= 0x20;
        v[3].1 = p;
        let d = [9, 9, 9, alfa].repeat(16);
        let t = B::default().n(&[4, 4, 1, 12]).c(b"PF_B8G8R8A8\0").n(&[0, 1, 1, 0x40, 64, 64]).c(&[0; 8]).c(&d).n(&[4, 4, 1]).c(&[0; 8]).0;
        v.push(("J/Content/T.uasset".into(), uno("Texture2D", t)));
        let (s, i) = abre(v);
        let g = Glb::nuevo(dato(&s, "J/Content/Casa/Muro.uasset.glb"));
        let m = g.j["materials"][g.parte(1)["material"].as_u64().unwrap() as usize].clone();
        assert!(!m["pbrMetallicRoughness"]["baseColorTexture"].is_null());
        (m["alphaMode"].clone(), m["doubleSided"].clone(), dice(&i, "el alfa de su textura está vacío"))
    };
    assert_eq!((imagen(200), imagen(0)), (("MASK".into(), false.into(), false), (Value::Null, false.into(), true)));
    for k in 2..5 { let (n, d) = v[k].clone(); machaca_con(&n, &d, &v, 300); }
}
#[test]
fn malla_de_reserva() {
    let (s, i) = abre(casa(estatica(true)));
    assert!(dice(&i, "mallas con Nanite, de las que sale la malla de reserva"), "{:?}", i.notas);
    assert!(Glb::nuevo(dato(&s, "J/Content/Casa/Muro.uasset.glb")).j["asset"]["extras"]["nota"].as_str().unwrap().contains("Nanite"));
}
#[test]
fn malla_con_esqueleto() {
    let (s, i) = abre(casa(con_esqueleto()));
    assert!(!dice(&i, "mallas"), "{:?}", i.notas);
    let g = Glb::nuevo(dato(&s, "J/Content/Casa/Muro.uasset.glb"));
    let n = &g.j["nodes"];
    assert_eq!((&n[1]["name"], &n[1]["children"], &n[2]["name"], &g.j["skins"][0]["joints"]), (&"Raiz".into(), &serde_json::json!([2]), &"Brazo".into(), &serde_json::json!([1, 2])));
    assert_eq!(n[2]["translation"], serde_json::json!([0.0, 3.0, 0.0]));
    let a = &g.parte(0)["attributes"];
    // La segunda parte numera los huesos a su manera.
    let (h, w) = (g.lee(&a["JOINTS_0"]), g.lee(&a["WEIGHTS_0"]));
    assert_eq!((&h[0][..2], &h[4][..2], &h[6][..2], &w[6][..]), (&[0.0, 0.0][..], &[1.0, 0.0][..], &[1.0, 0.0][..], &[191.0 * 257.0, 64.0 * 257.0, 0.0, 0.0][..]));
    assert_eq!(g.lee(&a["_COLOR"])[5], [3.0, 2.0, 1.0, 5.0]);
    assert_eq!([0, 1].map(|k| g.j["materials"][g.parte(k)["material"].as_u64().unwrap() as usize]["name"].as_str().unwrap()), ["Azul Mar", "Rojo"]);
    // En reposo, el hueso deshace justo lo que hace su inversa: el brazo está en (0,1; 3; 0) y girado.
    let m = &g.lee(&g.j["skins"][0]["inverseBindMatrices"])[1];
    let q: Vec<f32> = n[2]["rotation"].as_array().unwrap().iter().map(|x| x.as_f64().unwrap() as f32).collect();
    let p = [0.1, 3.0, 0.0];
    let v: Vec<f32> = (0..3).map(|i| (0..3).map(|j| m[4 * j + i] * p[j]).sum::<f32>() + m[12 + i]).collect();
    assert!(v.iter().all(|x| x.abs() < 1e-5), "{v:?}");
    // El eje x del hueso, visto desde fuera: girar con el cuaternión y deshacer con la inversa lo deja igual.
    let giro = [1.0 - 2.0 * (q[1] * q[1] + q[2] * q[2]), 2.0 * (q[0] * q[1] + q[2] * q[3]), 2.0 * (q[0] * q[2] - q[1] * q[3])];
    let v: Vec<f32> = (0..3).map(|i| (0..3).map(|j| m[4 * j + i] * giro[j]).sum::<f32>()).collect();
    assert!((v[0] - 1.0).abs() < 1e-5 && v[1].abs() < 1e-5 && v[2].abs() < 1e-5, "{v:?}");
}
#[test]
fn mallas_que_no_se_entienden() {
    for (d, que) in [(vec![3; 400], "no se reconocen sus vértices"), (B::default().n(&[12, 0, 12, 0]).0, "sin ningún vértice")] {
        assert!(dice(&abre(vec![("a.uasset".into(), uno("SkeletalMesh", d))]).1, que), "{que}");
    }
    let v = casa(vec![]);
    machaca_con("J/Content/Casa/Muro.uasset", &estatica(false), &v[1..], 2000);
    machaca_con("J/Content/Casa/Muro.uasset", &con_esqueleto(), &v[1..], 2000);
    machaca(&[("a.uasset", material(None, None))], 800);
}
/// Dos materiales que heredan uno de otro no acaban en un bucle.
#[test]
fn herencia_circular() {
    let v = vec![("J/Content/A.uasset".into(), material(Some("/Game/B"), Some(("Normal", "/Game/x")))), ("J/Content/B.uasset".into(), material(Some("/Game/A"), Some(("Normal", "/Game/x"))))];
    assert!(texto(&abre(v).0, "J/Content/A.uasset.material.json").contains("\"principal\": null"));
}

// ------------------------------------------------------------------ texturas

/// Un mapa de normales de 4×4 inclinado hacia el rojo.
#[test]
fn mapa_de_normales() {
    let bloque = [255, 255, 0, 0, 0, 0, 0, 0, 128, 128, 0, 0, 0, 0, 0, 0];
    let nivel = |f: &str, d: &[u8]| B::default().n(&[4, 4, 1, f.len() as u32 + 1]).c(f.as_bytes()).c(&[0]).n(&[0, 1, 1, 0x40, d.len() as u32, d.len() as u32]).c(&[0; 8]).c(d).n(&[4, 4, 1]).c(&[0; 8]).0;
    let color = |f: &str, d: &[u8]| {
        let (s, i) = abre(vec![("a.uasset".into(), uno("Texture2D", nivel(f, d)))]);
        assert!(!dice(&i, "texturas"), "{:?}", i.notas);
        image::load_from_memory(dato(&s, "a.uasset.png")).unwrap().to_rgba8().get_pixel(1, 1).0
    };
    assert_eq!(color("PF_BC5", &bloque), [255, 128, 128, 255]);
    let recta = [128, 128, 0, 0, 0, 0, 0, 0, 128, 128, 0, 0, 0, 0, 0, 0];
    assert_eq!(color("PF_BC5", &recta), [128, 128, 255, 255]);
    // Los demás formatos no se tocan.
    assert_eq!(color("PF_B8G8R8A8", &[9, 128, 128, 255].repeat(16)), [128, 128, 9, 255]);
}

// ------------------------------------------------------------------ contenedores sueltos

const PAK: &[u8] = include_bytes!("datos/pack_v11_compress.pak");
fn carpeta(n: &str) -> std::path::PathBuf {
    let d = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("unreal-{n}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}
fn de(ruta: &std::path::Path) -> (Vec<Extraido>, Informe) {
    let mut s = vec![];
    let i = extraer(&Suelto::en_disco(ruta), &mut |x| s.push(x));
    (s, i)
}
#[test]
fn sueltos_por_su_contenido() {
    let d = carpeta("sueltos");
    let r = |n: &str| d.join(n);
    let (t, c) = ue::iostore(&[(2, "Mapas/datos.ubulk", b"tal cual", None)], 0);
    std::fs::write(r("juego.utoc"), &t).unwrap();
    std::fs::write(r("juego.ucas"), &c).unwrap();
    std::fs::write(r("juego.pak"), PAK).unwrap();
    // El nombre no engaña ni hace falta.
    std::fs::write(r("raro.bin"), PAK).unwrap();
    std::fs::write(r("nada.pak"), [0; 600]).unwrap();
    let x = reconocer(&r("juego.pak")).unwrap();
    assert!(x.formato.contains("(.pak)") && x.pistas.iter().any(|p| p.contains("juego.utoc")), "{x:?}");
    assert!(reconocer(&r("raro.bin")).unwrap().formato.contains("(.pak)"));
    assert_eq!((reconocer(&r("nada.pak")), reconocer(&r("no está.utoc"))), (None, None));
    // Los datos no llevan firma: los identifica su índice, y se abren por él.
    let x = reconocer(&r("juego.ucas")).unwrap();
    assert!(x.formato.contains("(.ucas)") && x.entrada == Ok(r("juego.utoc")), "{x:?}");
    assert_eq!(reconocer(&r("juego.utoc")).unwrap().entrada, Ok(r("juego.utoc")));
    assert_eq!(texto(&de(&r("juego.utoc")).0, "juego.utoc/Mapas/datos.ubulk"), "tal cual");
    let (s, i) = de(&r("juego.pak"));
    assert!(s.len() > 1 && dice(&i, "los paquetes del juego están aparte, en juego.utoc"), "{:?}", i.notas);
    // Lo que falta o no cuadra se dice.
    let falla = |n: &str| reconocer(&r(n)).unwrap().entrada.unwrap_err();
    std::fs::write(r("juego.ucas"), &c[..3]).unwrap();
    assert!(falla("juego.ucas").contains("está cortado o es de otro juego"));
    std::fs::write(r("solo.ucas"), &c).unwrap();
    assert!(falla("solo.ucas").contains("falta a su lado solo.utoc"));
    std::fs::write(r("otro.utoc"), &t).unwrap();
    assert!(falla("otro.utoc").contains("falta a su lado otro.ucas"));
    std::fs::write(r("solo.utoc"), b"nada").unwrap();
    assert!(falla("solo.ucas").contains("no se entiende"));
}
/// Abierto solo, un contenedor toma los nombres de `global.utoc`, pero no entrega lo de los demás.
#[test]
fn suelto_con_vecinos() {
    let d = carpeta("vecinos");
    let g = ue::guiones(&[("/Script/Engine", 0x51acced3dc7c0922, u64::MAX)]);
    for (n, v) in [("global", (5, "", &g[..])), ("a", (2, "a.bin", &b"uno"[..])), ("b", (2, "b.bin", &b"dos"[..]))] {
        let (t, c) = ue::iostore(&[(v.0, v.1, v.2, None)], 0);
        std::fs::write(d.join(format!("{n}.utoc")), t).unwrap();
        std::fs::write(d.join(format!("{n}.ucas")), c).unwrap();
    }
    let (s, i) = de(&d.join("a.utoc"));
    assert_eq!(s.iter().map(|x| &*x.ruta).collect::<Vec<_>>(), ["a.utoc/indice.csv", "a.utoc/a.bin"]);
    assert!(!dice(&i, "global.utoc"), "{:?}", i.notas);
}
