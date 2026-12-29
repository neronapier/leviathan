//! Mallas de los paquetes preparados para jugar. Sus propiedades van sin nombre, así que los datos de dibujo se localizan por su
//! forma: cada búfer repite su cuenta de vértices y encaja con el siguiente, y las partes suman todos los triángulos. Lo que
//! no cuadra entero no se acepta. La disposición se dedujo de los archivos y de la documentación pública de Unreal.
use super::paquete::{Exporta, Paquete};
use super::propiedades;
use crate::util::*;

#[derive(Debug, Default, Clone)]
pub struct Parte {
    pub material: usize,
    /// Primer índice y cuántos.
    pub indices: (usize, usize),
    /// Vértices que le corresponden y a qué hueso equivale cada número suyo. Solo con esqueleto.
    vertices: (usize, usize),
    huesos: Vec<u16>,
}
/// Datos de un nivel de detalle, en las unidades y los ejes de Unreal.
#[derive(Debug, Default)]
pub struct Malla {
    pub puntos: Vec<[f32; 3]>,
    pub normales: Vec<[f32; 3]>,
    pub uv: Vec<Vec<[f32; 2]>>,
    /// Vacíos si todos son blancos.
    pub colores: Vec<[u8; 4]>,
    pub indices: Vec<u32>,
    pub partes: Vec<Parte>,
    /// Por vértice y de cuatro en cuatro: huesos y pesos de 16 bits.
    pub pesos: Vec<Vec<([u16; 4], [u16; 4])>>,
}
#[derive(Debug, Clone)]
pub struct Hueso {
    pub nombre: String,
    pub padre: Option<usize>,
    pub giro: [f64; 4],
    pub sitio: [f64; 3],
    pub escala: [f64; 3],
}
const MAX_VERTICES: usize = 1 << 26;

/// Lista precedida del tamaño de sus elementos y de cuántos hay.
fn lista<'a>(l: &mut Lector<'a>, tamanos: &[usize], cuantos: usize) -> Res<(usize, &'a [u8])> {
    let (t, n) = (l.u32()? as usize, l.u32()? as usize);
    if !tamanos.contains(&t) || n != cuantos { return Err("búfer de otra forma".into()) }
    Ok((t, l.bytes(t.checked_mul(n).ok_or("cuenta imposible")?)?))
}
fn reales<const N: usize>(b: &[u8]) -> Vec<[f32; N]> {
    b.chunks_exact(4 * N).map(|c| std::array::from_fn(|k| f32::from_le_bytes([c[4 * k], c[4 * k + 1], c[4 * k + 2], c[4 * k + 3]]))).collect()
}
fn medio(x: u16) -> f32 {
    let (s, e, m) = (if x >> 15 != 0 { -1.0 } else { 1.0 }, x >> 10 & 31, (x & 1023) as f32);
    s * match e { 0 => m * 2f32.powi(-24), 31 => 0.0, _ => (1.0 + m / 1024.0) * 2f32.powi(e as i32 - 15) }
}
/// Posiciones, normales y coordenadas de textura desde `i`; devuelve también dónde acaban.
fn vertices(b: &[u8], i: usize) -> Res<(Malla, usize)> {
    let mut l = Lector::nuevo(b, false);
    l.i = i;
    let (paso, n) = (l.u32()?, l.u32()? as usize);
    if paso != 12 || n == 0 || n > MAX_VERTICES { return Err("no son posiciones".into()) }
    let puntos = reales::<3>(lista(&mut l, &[12], n)?.1);
    if puntos.iter().flatten().any(|x| !x.is_finite()) { return Err("posiciones imposibles".into()) }
    let marcas = l.u8()?;
    l.u8()?;
    let (juegos, otra) = (l.u32()? as usize, l.u32()? as usize);
    let (enteras, finas) = (l.u32()?, l.u32()?);
    if juegos > 8 || otra != n || enteras > 1 || finas > 1 || marcas & 2 != 0 { return Err("no son vértices".into()) }
    let (t, d) = lista(&mut l, &[8, 16], n)?;
    if (t == 16) != (finas == 1) { return Err("tangentes de otra forma".into()) }
    // Tangente y normal; aquí interesa la segunda.
    let normales = d.chunks_exact(t).map(|c| {
        let v: [f32; 3] = std::array::from_fn(|k| if t == 8 { c[4 + k] as i8 as f32 } else { i16::from_le_bytes([c[8 + 2 * k], c[9 + 2 * k]]) as f32 });
        let largo = v.iter().map(|x| x * x).sum::<f32>().sqrt();
        if largo > 0.0 { v.map(|x| x / largo) } else { [0.0, 0.0, 1.0] }
    }).collect();
    let mut uv = vec![vec![]; juegos];
    if juegos > 0 {
        let (t, d) = lista(&mut l, &[4, 8], n * juegos)?;
        if (t == 8) != (enteras == 1) { return Err("coordenadas de otra forma".into()) }
        let v: Vec<[f32; 2]> = if t == 8 { reales(d) } else { d.as_chunks::<4>().0.iter().map(|c| [medio(u16::from_le_bytes([c[0], c[1]])), medio(u16::from_le_bytes([c[2], c[3]]))]).collect() };
        for (k, u) in uv.iter_mut().enumerate() { *u = v.iter().skip(k).step_by(juegos).map(|x| x.map(|x| if x.is_finite() { x } else { 0.0 })).collect() }
    }
    Ok((Malla { puntos, normales, uv, ..Default::default() }, l.i))
}
fn colores(l: &mut Lector, n: usize) -> Res<Vec<[u8; 4]>> {
    l.bytes(2)?;
    let (paso, k) = (l.u32()?, l.u32()? as usize);
    if k == 0 { return Ok(vec![]) }
    if paso != 4 || k != n { return Err("no son colores".into()) }
    let d = lista(l, &[4], n)?.1;
    Ok(if d.iter().all(|x| *x == 255) { vec![] } else { d.as_chunks::<4>().0.iter().map(|c| [c[2], c[1], c[0], c[3]]).collect() })
}
fn indices(d: &[u8], ancho: usize, n: usize) -> Res<Vec<u32>> {
    let v: Vec<u32> = if ancho == 4 { d.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c)).collect() } else { d.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes(*c) as u32).collect() };
    if v.is_empty() || v.len() % 3 != 0 || v.iter().any(|x| *x as usize >= n) { Err("índices imposibles".into()) } else { Ok(v) }
}
/// Dónde puede empezar un búfer de posiciones: paso de 12, cuántas, tamaño de 12 y otra vez cuántas.
fn candidatos(b: &[u8]) -> impl Iterator<Item = usize> {
    memchr::memmem::find_iter(b, &[12, 0, 0, 0]).filter(|i| b.get(i + 8..i + 12) == Some(&[12, 0, 0, 0]) && b.get(i + 4..i + 8) == b.get(i + 12..i + 16))
}
/// Las partes de una malla estática, que están antes que sus vértices.
fn partes_fijas(b: &[u8], total: usize, n: usize) -> Option<Vec<Parte>> {
    // Tras los cinco números van de dos a cinco interruptores, según la versión.
    for ancho in [40, 36, 32, 28] {
        for i in (0..b.len().saturating_sub(4 + ancho)).rev() {
            let k = le32(b, i).ok()? as usize;
            if !(1..=1024).contains(&k) { continue }
            let Ok(d) = tramo(b, i + 4, k * ancho) else { continue };
            let mut v = vec![];
            let mut van = 0;
            for c in d.chunks_exact(ancho) {
                let x: Vec<usize> = c.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c) as usize).collect();
                if x[0] > 4096 || x[1] != van || x[2] == 0 || x[2] > total || x[3] > x[4] || x[4] >= n || x[5..].iter().any(|x| *x > 1) { break }
                v.push(Parte { material: x[0], indices: (van, 3 * x[2]), ..Default::default() });
                van += 3 * x[2];
            }
            if v.len() == k && van == total { return Some(v) }
        }
    }
    None
}
fn fija(b: &[u8], i: usize) -> Res<Malla> {
    let (mut m, fin) = vertices(b, i)?;
    let n = m.puntos.len();
    let mut l = Lector::nuevo(b, false);
    l.i = fin;
    m.colores = colores(&mut l, n)?;
    let ancho = match l.u32()? { 0 => 2, 1 => 4, _ => return Err("índices de otra forma".into()) };
    let uno = l.u32()?;
    let d = l.bloque()?;
    if uno != 1 { return Err("índices de otra forma".into()) }
    m.indices = indices(d, ancho, n)?;
    Ok(m)
}
/// El nivel con más detalle de una malla estática. `fuera` son los datos que el paquete guarda aparte.
pub fn estatica(b: &[u8], fuera: Option<&[u8]>) -> Res<Malla> {
    // Entre iguales, el primero.
    let mejor = |b: &[u8]| candidatos(b).filter_map(|i| fija(b, i).ok().map(|m| (m, i))).reduce(|a, b| if b.0.puntos.len() > a.0.puntos.len() { b } else { a });
    let dentro = mejor(b);
    let (mut m, hasta) = match (dentro, fuera.and_then(mejor)) {
        (Some(d), Some(f)) if f.0.puntos.len() > d.0.puntos.len() => (f.0, b.len()),
        (None, Some(f)) => (f.0, b.len()),
        (Some(d), _) => d,
        (None, None) => return Err("no se reconocen sus vértices".into()),
    };
    // Entre las partes y los vértices no hay más que unos pocos campos; más lejos sería otra cosa.
    let desde = if hasta == b.len() { 0 } else { hasta.saturating_sub(64 << 10) };
    m.partes = partes_fijas(&b[desde..hasta], m.indices.len(), m.puntos.len()).unwrap_or_else(|| vec![Parte { indices: (0, m.indices.len()), ..Default::default() }]);
    Ok(m)
}
/// Una parte de una malla con esqueleto. Las versiones se distinguen en si hay canal de máscara y si dice que la ven los rayos.
fn parte_viva(l: &mut Lector, (mascara, rayos): (bool, bool)) -> Res<Parte> {
    let logico = |l: &mut Lector| if l.u32()? > 1 { Err("no es una parte".to_string()) } else { Ok(()) };
    l.u8()?;
    let quitado = l.u8()?;
    let material = l.u16()? as usize;
    let (primero, triangulos) = (l.u32()? as usize, l.u32()? as usize);
    logico(l)?;
    if mascara { l.u8()?; }
    logico(l)?;
    if rayos { logico(l)?; }
    let base = l.u32()? as usize;
    // Datos de la tela, casi siempre ninguno: 64 bytes por vértice en cada nivel.
    for _ in 0..l.cuenta(4)? { let n = l.cuenta(64)?; l.bytes(64 * n)?; }
    let n = l.cuenta(2)?;
    if n == 0 { return Err("no es una parte".into()) }
    let huesos = l.bytes(2 * n)?.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes(*c)).collect();
    let (vertices, influyen) = (l.u32()? as usize, l.u32()?);
    if influyen > 16 { return Err("no es una parte".into()) }
    l.i16()?;
    l.bytes(20)?;
    // Vértices repetidos, si no se quitaron: cuáles y, por cada uno, dónde empiezan los suyos.
    if quitado & 1 == 0 {
        for t in [4, 8] { let n = l.cuenta(t)?; l.bytes(t * n)?; }
    }
    logico(l)?;
    Ok(Parte { material, indices: (primero, triangulos.checked_mul(3).ok_or("cuenta imposible")?), vertices: (base, vertices), huesos })
}
fn partes_vivas(b: &[u8], total: usize, n: usize) -> Option<Vec<Parte>> {
    for forma in [(true, true), (true, false), (false, true), (false, false)] {
        'uno: for i in (0..b.len().saturating_sub(64)).rev() {
            let k = le32(b, i).ok()? as usize;
            // La primera empieza en el índice cero y en el vértice cero.
            if !(1..=1024).contains(&k) || b.get(i + 8..i + 12) != Some(&[0; 4]) { continue }
            let mut l = Lector::nuevo(b, false);
            l.i = i + 4;
            let (mut v, mut t, mut p): (Vec<Parte>, _, _) = (vec![], 0, 0);
            for _ in 0..k {
                let Ok(x) = parte_viva(&mut l, forma) else { continue 'uno };
                if x.indices.0 != t || x.vertices.0 != p || t > total || p > n { continue 'uno }
                (t, p) = (t + x.indices.1, p + x.vertices.1);
                v.push(x);
            }
            if t == total && p == n { return Some(v) }
        }
    }
    None
}
/// Huesos y pesos de cada vértice, todavía con la numeración de su parte.
fn pesos(l: &mut Lector, n: usize) -> Res<Vec<Vec<([u16; 4], [u16; 4])>>> {
    l.bytes(2)?;
    let (varia, max, total, otra) = (l.u32()?, l.u32()? as usize, l.u32()? as usize, l.u32()? as usize);
    let (hueso16, peso16) = (l.u32()?, l.u32()?);
    if varia > 1 || !(1..=16).contains(&max) || otra != n || hueso16 > 1 || peso16 > 1 { return Err("pesos de otra forma".into()) }
    let (h, w) = (1 + hueso16 as usize, 1 + peso16 as usize);
    if l.u32()? != 1 { return Err("pesos de otra forma".into()) }
    let d = l.bloque()?;
    l.bytes(2)?;
    let tabla = if varia == 1 {
        if l.u32()? as usize != n { return Err("pesos de otra forma".into()) }
        Some(lista(l, &[4], n)?.1)
    } else if total != max * n || d.len() != total * (h + w) {
        return Err("pesos de otra forma".into());
    } else {
        None
    };
    let mut o = vec![vec![([0; 4], [0; 4]); n]; max.div_ceil(4)];
    for v in 0..n {
        // Con número variable, cada vértice dice dónde empiezan los suyos y cuántos son.
        let (i, k) = match tabla { Some(t) => { let x = le32(t, 4 * v)?; ((x >> 8) as usize, (x & 255) as usize) } None => (v * max * (h + w), max) };
        if k > max { return Err("demasiados pesos".into()) }
        let c = tramo(d, i, k * (h + w))?;
        let lee = |i: usize, ancho: usize| if ancho == 2 { u16::from_le_bytes([c[i], c[i + 1]]) } else { c[i] as u16 };
        for j in 0..k {
            let p = lee(k * h + j * w, w);
            if p > 0 { (o[j / 4][v].0[j % 4], o[j / 4][v].1[j % 4]) = (lee(j * h, h), if w == 2 { p } else { p * 257 }) }
        }
    }
    Ok(o)
}
fn viva(b: &[u8], i: usize) -> Res<Malla> {
    let (mut m, fin) = vertices(b, i)?;
    let n = m.puntos.len();
    // Los índices acaban justo donde empiezan las posiciones: su ancho dos veces, cuántos son y los propios datos.
    let (ini, ancho) = (0..i.saturating_sub(9)).rev().find_map(|j| {
        let a = b[j] as usize;
        (matches!(a, 2 | 4) && b[j + 1..j + 5] == [a as u8, 0, 0, 0] && j + 9 + le32(b, j + 5).ok()? as usize * a == i).then_some((j, a))
    }).ok_or("no se reconocen sus índices")?;
    m.indices = indices(&b[ini + 9..i], ancho, n)?;
    m.partes = partes_vivas(&b[ini.saturating_sub(4 << 20)..ini], m.indices.len(), n).ok_or("no se reconocen sus partes")?;
    let mut l = Lector::nuevo(b, false);
    l.i = fin;
    m.pesos = pesos(&mut l, n)?;
    for p in &m.partes {
        for v in m.pesos.iter_mut().flat_map(|v| &mut v[p.vertices.0..p.vertices.0 + p.vertices.1]) {
            for (h, w) in v.0.iter_mut().zip(&v.1) {
                *h = if *w == 0 { 0 } else { *p.huesos.get(*h as usize).ok_or("hueso inexistente")? };
            }
        }
    }
    // Entre los pesos y los colores hay una tabla vacía. Si no están, no pasa nada.
    let sigue = l.i;
    m.colores = (0..=12).find_map(|k| {
        let mut l = Lector::nuevo(b, false);
        l.i = sigue + k;
        colores(&mut l, n).ok().filter(|c| !c.is_empty())
    }).unwrap_or_default();
    Ok(m)
}
/// El nivel con más detalle de una malla con esqueleto.
pub fn con_esqueleto(b: &[u8], fuera: Option<&[u8]>) -> Res<Malla> {
    // Un búfer de posiciones de cero vértices.
    let vacia = memchr::memmem::find(b, &[12, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]).is_some();
    let mut fallo = String::from(if vacia { "están vacías, sin ningún vértice" } else { "no se reconocen sus vértices" });
    let mut mejor: Option<Malla> = None;
    for i in candidatos(b) {
        // Cada comprobación es cara: solo si mejora lo que hay.
        if le32(b, i + 4).is_ok_and(|n| n as usize <= mejor.as_ref().map_or(0, |m| m.puntos.len())) { continue }
        match viva(b, i) {
            Ok(m) => mejor = Some(m),
            Err(e) if vertices(b, i).is_ok() => fallo = e,
            Err(_) => {}
        }
    }
    let hay = mejor.as_ref().map_or(0, |m| m.puntos.len());
    if fuera.is_some_and(|b| candidatos(b).any(|i| vertices(b, i).is_ok_and(|m| m.0.puntos.len() > hay))) && mejor.is_none() {
        fallo = "su nivel con más detalle va aparte, y esa forma no está admitida".into();
    }
    mejor.ok_or(fallo)
}
/// Esqueleto de referencia: nombres con su padre, posturas y, otra vez, los nombres.
pub fn esqueleto(p: &Paquete, b: &[u8]) -> Option<Vec<Hueso>> {
    (0..b.len().saturating_sub(16)).find_map(|i| {
        // El primero no tiene padre.
        if b[i + 12..i + 16] != [0xff; 4] { return None }
        let n = le32(b, i).ok()? as usize;
        if !(1..=4096).contains(&n) { return None }
        let mut l = Lector::nuevo(b, false);
        l.i = i + 4;
        let mut v = vec![];
        for k in 0..n {
            let nombre = p.nombre_en(&mut l).ok()?;
            let padre = l.i32().ok()?;
            if (k == 0) != (padre == -1) || padre >= k as i32 { return None }
            v.push(Hueso { nombre, padre: usize::try_from(padre).ok(), giro: [0.0, 0.0, 0.0, 1.0], sitio: [0.0; 3], escala: [1.0; 3] });
        }
        if l.u32().ok()? as usize != n { return None }
        let aqui = l.i;
        // Números de 64 bits desde Unreal 5.
        [true, false].into_iter().find_map(|doble| {
            l.i = aqui;
            let mut v = v.clone();
            for h in &mut v {
                let mut x = [0.0; 10];
                for x in &mut x { *x = if doble { l.f64().ok()? } else { l.f32().ok()? as f64 } }
                let q = x[..4].iter().map(|x| x * x).sum::<f64>();
                if !(0.9..1.1).contains(&q) || x.iter().any(|x| !x.is_finite()) { return None }
                (h.giro, h.sitio, h.escala) = ([x[0], x[1], x[2], x[3]].map(|x| x / q.sqrt()), [x[4], x[5], x[6]], [x[7], x[8], x[9]]);
            }
            (l.u32().ok()? as usize == n).then_some(v)
        })
    })
}
/// Nanite guarda la malla entera en páginas propias, en una lista de bytes que empieza por «NF»; lo demás es una reserva sencilla.
/// Va detrás de todos los niveles. Se descarta lo que pueda ser un índice de una malla de `n` vértices.
pub fn nanite(b: &[u8], n: usize) -> bool {
    let hay = |desde: usize| memchr::memmem::find_iter(&b[desde..], b"NF").map(|i| i + desde).any(|i| {
        i >= desde + 4 && le32(b, i).is_ok_and(|x| x >> 16 != 0 && x as usize >= n) && le32(b, i - 4).is_ok_and(|k| (4096..=b.len() - i).contains(&(k as usize)))
    });
    hay(0) && hay(candidatos(b).filter_map(|i| vertices(b, i).ok()).map(|x| x.1).max().unwrap_or(0))
}
fn es_material(p: &Paquete, r: i32) -> bool {
    r != 0 && p.vale(r) && p.clase_de(r).contains("Material")
}
/// Nombre y paquete de los materiales, por el número que les dan las partes.
pub fn materiales(p: &Paquete, e: &Exporta) -> Vec<(String, String)> {
    let v = numeros(p, e);
    if v.is_empty() && !p.sin_esquema && let Ok(m) = propiedades::exportacion(p, e) && let Some(v) = m["StaticMaterials"].as_array() {
        return v.iter().map(|m| propiedades::cita(&m["MaterialInterface"]).unwrap_or_default()).collect();
    }
    // Una ranura vacía la llena el juego al empezar: queda al menos su nombre.
    v.into_iter().map(|(r, i)| (if r == 0 { p.nombre_en(&mut Lector { b: p.datos(e), i, grande: false }).unwrap_or_default() } else { p.nombre_de(r).to_string() }, p.ruta_de(r).split(['.', ':']).next().unwrap_or("").to_string())).collect()
}
/// Referencia a cada material y dónde está el nombre de su ranura.
fn numeros(p: &Paquete, e: &Exporta) -> Vec<(i32, usize)> {
    let b = p.datos(e);
    let nombre = |i: usize| -> Option<(u32, u32)> { Some((le32(b, i).ok().filter(|n| (*n as usize) < p.nombres.len())?, le32(b, i + 4).ok().filter(|n| *n < 1 << 16)?)) };
    let en = |i: usize| le32(b, i).map_or(0, |x| x as i32);
    if p.nombre_de(e.clase) == "SkeletalMesh" {
        // Lista de fichas del mismo tamaño que empiezan por el material y el nombre de su ranura.
        for i in 0..b.len().saturating_sub(16).min(1 << 20) {
            let n = en(i) as usize;
            if !(1..=1024).contains(&n) || !(es_material(p, en(i + 4)) || en(i + 4) == 0 && n > 1) || nombre(i + 8).is_none() { continue }
            // Con un tamaño equivocado, unos ceros parecen una ranura vacía: vale el que da más materiales.
            let llenas = |t: &usize| (0..n).filter(|k| en(i + 4 + k * t) != 0).count();
            let hay = (7..=18).rev().map(|k| k * 4).filter(|t| i + 4 + n * t <= b.len()).filter(|t| (0..n).all(|k| {
                let j = i + 4 + k * t;
                (en(j) == 0 || es_material(p, en(j))) && nombre(j + 4).is_some()
            })).max_by_key(llenas).filter(|t| llenas(t) > 0);
            if let Some(t) = hay && (n > 1 || es_material(p, en(i + 4))) { return (0..n).map(|k| i + 4 + k * t).map(|j| (en(j), j + 4)).collect() }
        }
        return vec![];
    }
    // En una estática son una propiedad: el material y dos veces el nombre de su ranura.
    let mut v = vec![];
    let mut i = 0;
    while i + 20 <= b.len().min(256 << 10) {
        if es_material(p, en(i)) && nombre(i + 4).is_some() && nombre(i + 4) == nombre(i + 12) { v.push((en(i), i + 4)); i += 20 } else { i += 1 }
    }
    v
}
