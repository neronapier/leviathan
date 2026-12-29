//! Sprites, mallas y archivos sueltos de Unity, con archivos hechos aquí: no llevan descripción de campos, como los de los juegos.
use lev_juegos::{Extraido, Informe, Motor, Suelto, extraer};
use std::path::PathBuf;
mod comun;
use comun::{abre, dato, dice, machaca, machaca_con, texto};

const VERSION: &str = "2021.3.30f1";
/// Escribe los campos de un objeto en orden.
#[derive(Default)]
struct O(Vec<u8>);
impl O {
    fn i(mut self, v: &[i64]) -> Self { v.iter().for_each(|x| self.0.extend((*x as i32).to_le_bytes())); self }
    fn f(mut self, v: &[f32]) -> Self { v.iter().for_each(|x| self.0.extend(x.to_le_bytes())); self }
    fn l(mut self, x: i64) -> Self { self.0.extend(x.to_le_bytes()); self }
    fn c(mut self, b: &[u8]) -> Self { self.0.extend(b); self }
    /// Alinea a 4.
    fn a(mut self) -> Self { self.0.resize(self.0.len().next_multiple_of(4), 0); self }
    /// Bytes con su número delante.
    fn b(self, b: &[u8]) -> Self { self.i(&[b.len() as i64]).c(b).a() }
    fn r(self, archivo: i64, id: i64) -> Self { self.i(&[archivo]).l(id) }
}
/// Archivo de objetos de formato 22.
fn serie(objetos: &[(i64, i32, Vec<u8>)], externos: &[&str]) -> Vec<u8> {
    let mut clases: Vec<i32> = objetos.iter().map(|o| o.1).collect();
    clases.sort();
    clases.dedup();
    let mut m = O::default().c(VERSION.as_bytes()).c(&[0]).i(&[19]).c(&[0]).i(&[clases.len() as i64]);
    for c in &clases { m = m.i(&[*c as i64]).c(&[0, 0xff, 0xff]).c(&[0; 16]) }
    m = m.i(&[objetos.len() as i64]);
    let mut d: Vec<u8> = vec![];
    for (id, c, b) in objetos {
        d.resize(d.len().next_multiple_of(8), 0);
        // La cabecera mide 48 bytes: alinear aquí es alinear en el archivo.
        m = m.a().l(*id).l(d.len() as i64).i(&[b.len() as i64, clases.iter().position(|x| x == c).unwrap() as i64]);
        d.extend(b);
    }
    m = m.i(&[0, externos.len() as i64]);
    for e in externos { m = m.c(&[0; 21]).c(e.as_bytes()).c(&[0]) }
    let m = m.i(&[0]).c(&[0]).0;
    let datos = (48 + m.len()).next_multiple_of(16);
    let mut v = [&[0; 8][..], &22u32.to_be_bytes(), &[0; 8], &(m.len() as u32).to_be_bytes(), &((datos + d.len()) as u64).to_be_bytes(), &(datos as u64).to_be_bytes(), &[0; 8], &m].concat();
    v.resize(datos, 0);
    v.extend(d);
    v
}
/// Textura RGBA. `pixeles` empieza por la fila de abajo, como en Unity; con `fuera`, están en otro archivo.
fn textura(nombre: &str, w: i64, h: i64, pixeles: &[u8], fuera: Option<(&str, i64)>) -> Vec<u8> {
    textura_de(nombre, w, h, pixeles, fuera, 0)
}
fn textura_de(nombre: &str, w: i64, h: i64, pixeles: &[u8], fuera: Option<(&str, i64)>, uso: i64) -> Vec<u8> {
    let o = O::default().b(nombre.as_bytes()).i(&[0]).c(&[0, 0]).a().i(&[w, h, w * h * 4, 0, 4, 1]).c(&[1, 0, 0, 0]).a().i(&[0, 1, 2, 0, 1, 0, 0, 0, 0, uso, 0]).b(&[]);
    match fuera {
        None => o.b(pixeles).l(0).i(&[0]).b(b"").0,
        Some((r, p)) => o.b(&[]).l(p).i(&[w * h * 4]).b(r.as_bytes()).0,
    }
}
struct Dibujo<'a> {
    nombre: &'a str,
    clave: i64,
    tamano: [f32; 2],
    textura: (i64, i64),
    atlas: (i64, i64),
    rect: [f32; 4],
    desplazado: [f32; 2],
    ajustes: i64,
    /// En píxeles del sprite, con el origen abajo a la izquierda.
    malla: &'a [[f32; 2]],
}
fn sprite(d: &Dibujo) -> Vec<u8> {
    let [w, h] = d.tamano;
    let n = d.malla.len() as i64;
    let indices: Vec<u8> = (1..(n - 1).max(1)).flat_map(|k| [0, k as u16, k as u16 + 1]).filter(|_| n > 2).flat_map(u16::to_le_bytes).collect();
    // 100 píxeles por unidad y el pivote en el centro.
    let puntos: Vec<u8> = d.malla.iter().flat_map(|p| [(p[0] - w / 2.0) / 100.0, (p[1] - h / 2.0) / 100.0, 0.0]).flat_map(f32::to_le_bytes).collect();
    O::default().b(d.nombre.as_bytes()).f(&[0.0, 0.0, w, h, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 100.0, 0.5, 0.5]).i(&[1]).c(&[0]).a()
        .i(&[1, 2, 3, 4]).l(d.clave).i(&[0]).r(d.atlas.0, d.atlas.1)
        .r(d.textura.0, d.textura.1).r(0, 0).i(&[0])
        .i(&[1, 0, indices.len() as i64 / 2, 0, 0, 0, n]).f(&[0.0; 6]).b(&indices)
        .i(&[n, 1]).c(&[0, 0, 0, 3]).b(&puntos).i(&[0])
        .f(&d.rect).f(&d.desplazado).f(&[0.0; 2]).i(&[d.ajustes]).f(&[0.0; 4]).f(&[1.0])
        .a().i(&[0, 0]).0
}
fn atlas(v: &[(i64, i64, [f32; 4], [f32; 2], i64)]) -> Vec<u8> {
    let mut o = O::default().b(b"iconos").i(&[0, 0, v.len() as i64]);
    for (clave, textura, rect, d, ajustes) in v {
        o = o.i(&[1, 2, 3, 4]).l(*clave).r(0, *textura).r(0, 0).f(rect).f(d).f(&[0.0; 6]).f(&[1.0]).i(&[*ajustes, 0]);
    }
    o.b(b"").c(&[0]).a().0
}
/// Los mapas de normales guardan x repartida entre el rojo y la transparencia: se rehace el vector entero.
#[cfg(not(feature = "libre"))]
#[test]
fn mapa_de_normales() {
    // Plano, inclinado del todo a la derecha en la forma de DXT5 (x en la transparencia) y en la de BC5 (x en el rojo).
    let pixeles = [[255u8, 128, 7, 128], [255, 128, 7, 255], [255, 128, 7, 255], [128, 128, 7, 255]].concat();
    let color = |uso| {
        let (v, _) = abre(vec![("a.assets".into(), serie(&[(1, 28, textura_de("n", 2, 2, &pixeles, None, uso))], &[]))]);
        let i = image::load_from_memory(dato(&v, "a.assets/Texture2D/n.png")).unwrap().to_rgba8();
        [(0, 1), (1, 1), (1, 0)].map(|(x, y)| i.get_pixel(x, y).0)
    };
    assert_eq!(color(3), [[128, 128, 255, 255], [255, 128, 128, 255], [128, 128, 255, 255]]);
    assert_eq!(color(0), [[255, 128, 7, 128], [255, 128, 7, 255], [128, 128, 7, 255]]);
}
/// Las capas de un cubo, una lista y un volumen con dos niveles salen cada una en su imagen, y en su orden.
#[cfg(not(feature = "libre"))]
#[test]
fn texturas_de_varias_capas() {
    let cara = |k: usize| [k as u8, 0, 0, 255].repeat(4);
    let todas = |n: usize| (0..n).flat_map(cara).collect::<Vec<_>>();
    let ajustes = |o: O| o.i(&[1, 1, 0, 0, 0, 0]);
    let cubo = ajustes(O::default().b(b"cielo").i(&[0]).c(&[0, 0]).a().i(&[2, 2, 16, 0, 4, 1]).c(&[1, 0, 0, 0]).a().i(&[0, 6, 4])).i(&[0, 0]).b(&[]).b(&todas(6)).l(0).i(&[0]).b(b"").i(&[0]).0;
    let varias = |n: &str, d: Vec<u8>, niveles: i64| ajustes(O::default().b(n.as_bytes()).i(&[0]).c(&[0, 0]).a().i(&[1, 8, 2, 2, 3, niveles, d.len() as i64])).i(&[0]).c(&[1]).a().b(&d).l(0).i(&[0]).b(b"").0;
    let (v, i) = abre(vec![("a.assets".into(), serie(&[(1, 89, cubo), (2, 187, varias("suelos", todas(3), 1)), (3, 117, varias("nube", [todas(3), vec![9; 4]].concat(), 2))], &[]))]);
    assert_eq!(i, Informe::default());
    let rojo = |r: &str| { let (w, h, d) = png(dato(&v, &format!("a.assets/{r}.png"))); assert_eq!((w, h), (2, 2)); d[3][0] };
    assert_eq!(["derecha", "izquierda", "arriba", "abajo", "delante", "detras"].map(|c| rojo(&format!("Cubemap/cielo.{c}"))), [0, 1, 2, 3, 4, 5]);
    assert_eq!([0, 1, 2].map(|k| rojo(&format!("Texture2DArray/suelos.00{k}"))), [0, 1, 2]);
    assert_eq!([0, 1, 2].map(|k| rojo(&format!("Texture3D/nube.00{k}"))), [0, 1, 2]);
}
/// Ancho, alto y píxeles, con la primera fila arriba.
fn png(b: &[u8]) -> (usize, usize, Vec<[u8; 4]>) {
    use std::io::Read;
    let be = |i: usize| u32::from_be_bytes(b[i..i + 4].try_into().unwrap()) as usize;
    let (w, h, comp) = (be(16), be(20), match b[25] { 6 => 4, t => panic!("color {t}") });
    let (mut i, mut z) = (8, vec![]);
    while i < b.len() {
        if &b[i + 4..i + 8] == b"IDAT" { z.extend(&b[i + 8..i + 8 + be(i)]) }
        i += 12 + be(i);
    }
    let mut d = vec![];
    flate2::read::ZlibDecoder::new(&z[..]).read_to_end(&mut d).unwrap();
    let n = w * comp;
    let mut o: Vec<u8> = vec![];
    for y in 0..h {
        let f = &d[y * (n + 1)..][..n + 1];
        for x in 0..n {
            let en = |x: Option<usize>, y: Option<usize>| x.zip(y).map_or(0, |(x, y)| o[y * n + x] as i32);
            let (a, u, c) = (en(x.checked_sub(4), Some(y)), en(Some(x), y.checked_sub(1)), en(x.checked_sub(4), y.checked_sub(1)));
            let p = a + u - c;
            let pre = match f[0] {
                0 => 0, 1 => a, 2 => u, 3 => (a + u) / 2,
                _ => if (p - a).abs() <= (p - u).abs() && (p - a).abs() <= (p - c).abs() { a } else if (p - u).abs() <= (p - c).abs() { u } else { c },
            };
            o.push(f[x + 1].wrapping_add(pre as u8));
        }
    }
    (w, h, o.as_chunks::<4>().0.to_vec())
}
/// Cada píxel lleva su sitio: columna y fila contadas desde abajo a la izquierda.
fn hoja(w: usize, h: usize) -> Vec<u8> {
    (0..w * h).flat_map(|i| [(i % w) as u8, (i / w) as u8, 9, 255]).collect()
}
/// Una hoja de 32×32 con un atlas y cuatro sprites suyos: derecho con bordes recortados, girado, volteado y ajustado.
fn con_atlas() -> Vec<u8> {
    let base = Dibujo { nombre: "", clave: 0, tamano: [4.0, 2.0], textura: (0, 0), atlas: (0, 2), rect: [0.0; 4], desplazado: [0.0; 2], ajustes: 0, malla: &[] };
    let s = [
        Dibujo { nombre: "derecho", clave: 1, tamano: [10.0, 8.0], ..base },
        Dibujo { nombre: "girado", clave: 2, ..base },
        Dibujo { nombre: "volteado", clave: 3, ..base },
        // Un triángulo: la otra mitad de su recuadro es de un vecino.
        Dibujo { nombre: "ajustado", clave: 4, tamano: [16.0, 16.0], malla: &[[0.0, 0.0], [16.0, 0.0], [0.0, 16.0]], ..base },
    ];
    let mut v = vec![
        (1, 28, textura("hoja", 32, 32, &hoja(32, 32), None)),
        (2, 687078895, atlas(&[(1, 1, [3.0, 5.0, 4.0, 2.0], [2.0, 1.0], 0b11), (2, 1, [10.0, 0.0, 2.0, 4.0], [0.0; 2], 0b11 | 4 << 2), (3, 1, [20.0, 0.0, 4.0, 2.0], [0.0; 2], 0b11 | 1 << 2), (4, 1, [16.0, 16.0, 16.0, 16.0], [0.0; 2], 1)])),
    ];
    v.extend(s.iter().zip(3..).map(|(d, k)| (k, 213, sprite(d))));
    serie(&v, &[])
}

/// La edición libre no trae los campos de los atlas de esta versión: no los inventa, y lo dice. Los sprites sin huesos son
/// iguales que en 2019.4.
#[cfg(feature = "libre")]
#[test]
fn atlas_sin_describir() {
    let (v, i) = abre(vec![("a.assets".into(), con_atlas())]);
    assert!(dice(&i, "no puede leer 1 SpriteAtlas de esta versión de Unity; la normal sí") && dice(&i, "4 × Sprite: no está el atlas"), "{i:?}");
    assert!(!v.iter().any(|x| x.ruta.contains("/Sprite") && x.ruta.ends_with(".png")));
    assert!(texto(&v, "a.assets/Sprite/girado.json").contains("m_RD"));
    assert_eq!(png(dato(&v, "a.assets/Texture2D/hoja.png")).0, 32);
}
#[cfg(not(feature = "libre"))]
#[test]
fn sprites_de_un_atlas() {
    let (v, i) = abre(vec![("J_Data/a.assets".into(), con_atlas())]);
    // El girado no trae malla y su pivote está en el centro: no hay modo de saber hacia dónde se giró.
    assert!(i.notas.len() == 1 && dice(&i, "1 × Sprite: en su atlas está girado un cuarto de vuelta"), "{i:?}");
    let p = |n: &str| png(dato(&v, &format!("J_Data/a.assets/Sprite/{n}.png")));
    // La hoja entera se sigue guardando.
    assert_eq!(png(dato(&v, "J_Data/a.assets/Texture2D/hoja.png")).0, 32);
    let (w, h, d) = p("derecho");
    assert_eq!((w, h), (10, 8));
    // Fila 6 desde arriba es la 1 desde abajo: la primera del trozo, desplazado dos a la derecha.
    assert_eq!((d[6 * 10 + 2], d[5 * 10 + 5], d[0]), ([3, 5, 9, 255], [6, 6, 9, 255], [0; 4]));
    assert_eq!(d.iter().filter(|p| p[3] > 0).count(), 8);
    // En la hoja ocupa 2×4; derecho, 4×2.
    let (w, h, d) = p("girado");
    assert_eq!((w, h), (4, 2));
    let sitios: std::collections::BTreeSet<_> = d.iter().map(|p| (p[0], p[1])).collect();
    assert_eq!(sitios.len(), 8);
    // Cada fila del sprite es una columna de la hoja.
    assert!(d[..4].iter().all(|p| p[0] == d[0][0]) && d[0][0] != d[4][0], "{d:?}");
    let (_, _, d) = p("volteado");
    assert_eq!(d[..4].iter().map(|p| p[0]).collect::<Vec<_>>(), [23, 22, 21, 20]);
    let (w, _, d) = p("ajustado");
    assert_eq!((w, d[15 * 16][3], d[15 * 16 + 14][3], d[15][3], d[5 * 16 + 14][3]), (16, 255, 255, 0, 0));
    assert!(texto(&v, "J_Data/a.assets/objetos.csv").contains(",Sprite/girado.png"));
}

/// Malla de dos partes con índices de 16 bits: un cuadrado de dos triángulos y un cuadrilátero.
fn malla(comprimida: bool) -> Vec<u8> {
    let p = [[0.0f32, 0.0, 0.0], [1.0, 0.0, 0.0], [1.0, 1.0, 0.0], [0.0, 1.0, 0.0]];
    let vert: Vec<u8> = p.iter().flat_map(|p| [p[0], p[1], p[2], 0.0, 0.0, -1.0, p[0], p[1]]).flat_map(f32::to_le_bytes).collect();
    let ind: Vec<u8> = [0u16, 1, 2, 0, 2, 3, 0, 1, 2, 3].iter().flat_map(|x| x.to_le_bytes()).collect();
    let sub = |o: O, ini: i64, n: i64, top: i64| o.i(&[ini, n, top, 0, 0, 4]).f(&[0.0; 6]);
    let partes = if comprimida { 1 } else { 2 };
    let mut o = sub(O::default().b(b"cubo x").i(&[partes]), 0, 6, 0);
    if !comprimida { o = sub(o, 12, 4, 2) }
    // Formas de mezcla, huesos y sus cajas.
    o = o.i(&[0; 4]).i(&[0, 0, 0, 0, 0]).c(&[comprimida as u8, 1, 1, 1]).a().i(&[0]);
    o = if comprimida { o.b(&[]).i(&[0, 0]).b(&[]) } else {
        let canales: Vec<u8> = [[0, 0, 0, 3], [0, 12, 0, 3], [0; 4], [0; 4], [0, 24, 0, 2]].concat();
        o.b(&ind).i(&[4, 5]).c(&canales).b(&vert)
    };
    // Bits de `v`, `ancho` por número, de menor a mayor peso.
    let junta = |v: &[u32], ancho: usize| v.iter().enumerate().fold(vec![0u8; (v.len() * ancho).div_ceil(8)], |mut b, (k, x)| {
        (0..ancho).filter(|j| x >> j & 1 != 0).for_each(|j| b[(k * ancho + j) / 8] |= 1 << ((k * ancho + j) % 8));
        b
    });
    let dec = |o: O, v: &[u32], base: f32, rango: f32| if comprimida { o.i(&[v.len() as i64]).f(&[rango, base]).b(&junta(v, 10)).c(&[10]).a() } else { o.i(&[0, 0, 0, 0]).c(&[0]).a() };
    let ent = |o: O, v: &[u32], n: usize| if comprimida { o.i(&[v.len() as i64]).b(&junta(v, n)).c(&[n as u8]).a() } else { o.i(&[0, 0]).c(&[0]).a() };
    let q = |x: f32| (x * 1023.0) as u32;
    o = dec(o, &p.iter().flatten().map(|x| q(*x)).collect::<Vec<_>>(), 0.0, 1.0);
    o = dec(o, &p.iter().flat_map(|p| [q(p[0]), q(p[1])]).collect::<Vec<_>>(), 0.0, 1.0);
    // Normales: solo x e y, y el signo de z aparte.
    o = dec(o, &[0; 8], 0.0, 1.0);
    o = dec(o, &[], 0.0, 0.0);
    o = ent(o, &[], 0);
    o = ent(o, &[0; 4], 1);
    o = ent(o, &[], 0);
    o = dec(o, &[], 0.0, 0.0);
    o = ent(o, &[], 0);
    o = ent(o, &[0, 1, 2, 0, 2, 3], 2);
    o = o.i(&[0]).f(&[0.0; 6]).i(&[0]).b(&[]).b(&[]).f(&[1.0, 1.0]);
    o.l(0).i(&[0]).b(b"").0
}
#[test]
fn mallas() {
    let (v, i) = abre(vec![("a.assets".into(), serie(&[(1, 43, malla(false))], &[])), ("b.assets".into(), serie(&[(1, 43, malla(true))], &[]))]);
    assert_eq!(i, Informe::default());
    let cuerpo = |r: &str| texto(&v, r).lines().skip(1).map(String::from).collect::<Vec<_>>();
    let a = cuerpo("a.assets/Mesh/cubo x.obj");
    let vertices = "o cubo_x\nv -0 0 0\nv -1 0 0\nv -1 1 0\nv -0 1 0\nvt 0 0\nvt 1 0\nvt 1 1\nvt 0 1\nvn -0 0 -1\nvn -0 0 -1\nvn -0 0 -1\nvn -0 0 -1\ng cubo_x_0\nf 3/3/3 2/2/2 1/1/1\nf 4/4/4 3/3/3 1/1/1";
    assert_eq!(a.join("\n"), format!("{vertices}\ng cubo_x_1\nf 4/4/4 3/3/3 2/2/2 1/1/1"));
    // La comprimida da lo mismo.
    assert_eq!(cuerpo("b.assets/Mesh/cubo x.obj").join("\n"), vertices);
}

fn material(nombre: &str, textura: (i64, i64), escala: [f32; 2], color: [f32; 4]) -> Vec<u8> {
    O::default().b(nombre.as_bytes()).r(0, 0).i(&[0, 0, 0]).c(&[0, 0]).a().i(&[-1, 0, 0])
        .i(&[2]).b(b"_BumpMap").r(0, 77).f(&[1.0, 1.0, 0.0, 0.0]).b(b"_MainTex").r(textura.0, textura.1).f(&escala).f(&[0.0, 0.5])
        .i(&[0, 0, 1]).b(b"_Color").f(&color).i(&[0]).0
}
fn dibuja(objeto: i64, materiales: &[(i64, i64)], lote: [u8; 4]) -> Vec<u8> {
    let o = O::default().r(0, objeto).c(&[1; 10]).a().i(&[1, 0, 0]).f(&[0.0; 8]).i(&[materiales.len() as i64]);
    materiales.iter().fold(o, |o, m| o.r(m.0, m.1)).c(&lote).r(0, 0).r(0, 0).r(0, 0).i(&[0, 0]).r(0, 0).r(0, 0).0
}
/// La escena dice qué material lleva cada parte de una malla de otro archivo, y la textura está en un tercero que va después.
fn con_materiales() -> Vec<(String, Vec<u8>)> {
    let filtro = |o: i64, m: (i64, i64)| O::default().r(0, o).r(m.0, m.1).0;
    let v = vec![
        (1, 33, filtro(101, (1, 1))), (2, 23, dibuja(101, &[(1, 10), (1, 11)], [0; 4])),
        (3, 33, filtro(102, (1, 1))), (4, 23, dibuja(102, &[(1, 10), (1, 11)], [0; 4])),
        (5, 33, filtro(103, (1, 1))), (6, 23, dibuja(103, &[(1, 12)], [0; 4])),
        // En una malla juntada con otras, este objeto solo dibuja la segunda parte.
        (7, 33, filtro(104, (1, 2))), (8, 23, dibuja(104, &[(1, 12)], [1, 0, 1, 0])),
    ];
    let m = vec![
        (1, 43, malla(false)), (2, 43, malla(false)),
        (10, 21, material("piedra gris", (1, 5), [2.0, 3.0], [1.0, 0.5, 0.25, 1.0])), (11, 21, material("agua", (2, 5), [1.0, 1.0], [1.0; 4])), (12, 21, material("oro", (0, 0), [1.0, 1.0], [2.0, 1.0, 0.0, 1.0])),
    ];
    vec![("level0".into(), serie(&v, &["m.assets"])), ("m.assets".into(), serie(&m, &["t.assets", "perdido.assets"])), ("t.assets".into(), serie(&[(5, 28, textura("roca 1", 2, 2, &hoja(2, 2), None))], &[]))]
}
#[test]
fn materiales_de_las_mallas() {
    let (v, i) = abre(con_materiales());
    assert!(i.notas.len() == 2 && dice(&i, "level0/: 8 objetos de 2 clases") && dice(&i, "m.assets/: 1 × Mesh: se dibujan con varios materiales"), "{i:?}");
    let a = texto(&v, "m.assets/Mesh/cubo x.obj");
    assert!(a.starts_with("mtllib cubo_x_1.mtl\n") && a.contains("g cubo_x_0\nusemtl piedra_gris\n") && a.contains("g cubo_x_1\nusemtl agua\n"), "{a}");
    let m = texto(&v, "m.assets/Mesh/cubo_x_1.mtl");
    assert!(m.contains("también con: oro\n"), "{m}");
    assert!(m.contains("newmtl piedra_gris\nKd 1 0.5 0.25\nmap_Kd -s 2 3 1 -o 0 0.5 0 ../../t.assets/Texture2D/roca 1.png\n"), "{m}");
    assert!(m.contains("newmtl agua\nKd 1 1 1\n# su textura no se ha extraído: está en perdido.assets\n"), "{m}");
    let b = v.iter().find(|x| x.ruta.starts_with("m.assets/Mesh/") && x.ruta.ends_with("_2.mtl")).unwrap();
    assert_eq!(String::from_utf8_lossy(&b.datos), "# Materiales de Unity: solo el color y la textura principal\n\nnewmtl oro\nKd 1 1 0\n");
    let b = v.iter().filter(|x| x.ruta.ends_with(".obj")).map(|x| String::from_utf8_lossy(&x.datos)).find(|t| t.contains("usemtl oro")).unwrap();
    assert!(b.contains("g cubo_x_1\nusemtl oro\n") && b.matches("usemtl").count() == 1, "{b}");
}
/// De un archivo de recursos suelto, qué materiales llevan sus mallas lo dice la escena de al lado.
#[test]
fn materiales_de_un_suelto() {
    let v = con_materiales();
    let d: Vec<(&str, &[u8])> = v.iter().map(|x| (&*x.0, &x.1[..])).collect();
    let (v, _) = suelto(carpeta("materiales", &d).join("m.assets"));
    let m = texto(&v, "m.assets/Mesh/cubo_x_1.mtl");
    assert!(m.contains("# su textura no se ha extraído: está en t.assets"), "{m}");
    assert!(v.iter().all(|x| x.ruta.starts_with("m.assets/")));
}

fn carpeta(n: &str, v: &[(&str, &[u8])]) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("{n}-{}", std::process::id()));
    for (r, b) in v {
        std::fs::create_dir_all(d.join(r).parent().unwrap()).unwrap();
        std::fs::write(d.join(r), b).unwrap();
    }
    d
}
fn suelto(r: PathBuf) -> (Vec<Extraido>, Informe) {
    let b = std::fs::read(&r).unwrap();
    assert!(lev_juegos::unity::es(&b));
    let mut s = vec![];
    let i = extraer(&Suelto::nuevo(&r, b), &mut |x| s.push(x));
    (s, i)
}
/// Un archivo suelto usa los de al lado, pero solo entrega lo suyo, y dice qué le falta.
#[cfg(not(feature = "libre"))]
#[test]
fn archivos_sueltos() {
    let d = Dibujo { nombre: "icono", clave: 1, tamano: [4.0, 4.0], textura: (1, 1), atlas: (0, 0), rect: [1.0, 1.0, 4.0, 4.0], desplazado: [0.0; 2], ajustes: 0, malla: &[] };
    let a = serie(&[(1, 213, sprite(&d))], &["sharedassets0.assets", "library/unity default resources"]);
    let b = serie(&[(1, 28, textura("hoja", 8, 8, &[], Some(("sharedassets0.assets.resS", 16))))], &[]);
    let r = [vec![0; 16], hoja(8, 8)].concat();
    let c = carpeta("sueltos", &[("bien/level0", &a), ("bien/SharedAssets0.assets", &b), ("bien/sharedassets0.assets.resS", &r), ("mal/level0", &a), ("sin/sharedassets0.assets", &b)]);
    let (v, i) = suelto(c.join("bien/level0"));
    assert_eq!(i, Informe::default());
    assert!(v.iter().all(|x| x.ruta.starts_with("level0/")));
    let (w, h, p) = png(dato(&v, "level0/Sprite/icono.png"));
    assert_eq!((w, h, p[0], p[15]), (4, 4, [1, 4, 9, 255], [4, 1, 9, 255]));
    let (v, i) = suelto(c.join("mal/level0"));
    assert!(dice(&i, "faltan archivos") && dice(&i, "sharedassets0.assets") && !dice(&i, "unity default"), "{i:?}");
    // Los campos del sprite se dan aunque no haya imagen.
    assert!(texto(&v, "level0/Sprite/icono.json").contains("m_Rect"));
    let (_, i) = suelto(c.join("sin/sharedassets0.assets"));
    assert!(dice(&i, "no está sharedassets0.assets.resS"), "{i:?}");
}
/// El ejecutable se reconoce por lo que tiene al lado, no por su nombre.
#[test]
fn ejecutable_de_un_juego() {
    let s = serie(&[], &[]);
    let pck = [&b"GDPC"[..], &2u32.to_le_bytes(), &[0; 200]].concat();
    let c = carpeta("junto", &[
        ("u/Juego.x86_64", b"x"), ("u/Juego_Data/globalgamemanagers", &s), ("u/Otro.exe", b"x"),
        ("falso/Juego.exe", b"x"), ("falso/Juego_Data/globalgamemanagers", b"nada de Unity"),
        ("g/Rol.exe", b"x"), ("g/Rol.pck", &pck),
        ("r/game/script.rpyc", b"RENPY RPC2"), ("r/renpy/a", b""), ("r/lib/py3-linux-x86_64/rol", b"x"),
        ("m/www/js/rpg_core.js", b"Utils.RPGMAKER_VERSION = \"1.6.2\";"), ("m/Game.exe", b"x"),
        ("s/juego/gameinfo.txt", b"\"GameInfo\" { game \"Prueba\" FileSystem { SearchPaths { } } }"), ("s/bin/win64/a.exe", b"x"),
        ("M.app/Contents/MacOS/M", b"x"), ("M.app/Contents/Resources/Data/globalgamemanagers", &s),
    ]).canonicalize().unwrap();
    for (e, esperado) in [
        ("u/Juego.x86_64", Some((Motor::Unity, "u"))), ("u/Otro.exe", None), ("falso/Juego.exe", None), ("g/Rol.exe", Some((Motor::Godot, "g"))),
        ("r/lib/py3-linux-x86_64/rol", Some((Motor::RenPy, "r"))), ("m/Game.exe", Some((Motor::RpgMaker, "m"))), ("s/bin/win64/a.exe", Some((Motor::Source, "s"))),
        ("M.app/Contents/MacOS/M", Some((Motor::Unity, "M.app"))),
    ] {
        assert_eq!(lev_juegos::junto(&c.join(e)), esperado.map(|(m, d)| (m, c.join(d))), "{e}");
    }
}
#[test]
fn danados() {
    let d = Dibujo { nombre: "s", clave: 1, tamano: [16.0, 16.0], textura: (1, 1), atlas: (0, 0), rect: [0.0, 0.0, 8.0, 8.0], desplazado: [1.0; 2], ajustes: 1, malla: &[[0.0, 0.0], [16.0, 0.0], [0.0, 16.0]] };
    machaca(&[("a.assets", con_atlas()), ("m.assets", serie(&[(1, 43, malla(false)), (2, 43, malla(true))], &[]))], 3000);
    let mut m = con_materiales();
    let (escena, resto) = (m.remove(0), m);
    machaca_con("level0", &escena.1, &resto, 1000);
    machaca_con("m.assets", &resto[0].1, &[escena, resto[1].clone()], 1500);
    machaca_con("level0", &serie(&[(1, 213, sprite(&d))], &["t.assets"]), &[("t.assets".into(), serie(&[(1, 28, textura("t", 8, 8, &hoja(8, 8), None))], &[]))], 1500);
}
