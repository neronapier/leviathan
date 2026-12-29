//! Sprites: qué trozo de qué textura es cada uno, y cómo sacarlo de ella tal como lo dibuja el juego.
use super::clases::{Campos, referencia_de};
use super::formas::Revision;
use super::malla;
use super::serie::Ref;
use crate::util::*;
use serde_json::Value;

/// Un trozo de una textura. Las medidas van en píxeles, con el origen abajo a la izquierda, como en Unity.
#[derive(Clone, Debug, Default)]
pub struct Trozo {
    pub textura: Ref,
    pub alfa: Ref,
    rect: [f32; 4],
    /// Dónde cae el trozo dentro del sprite entero: al empaquetar se quitan los bordes transparentes.
    desplazado: [f32; 2],
    escala: f32,
    ajustes: u32,
    /// Dónde cae el pivote en la hoja, si lo dice.
    pivote: Option<[f32; 2]>,
}
impl Trozo {
    fn empaquetado(&self) -> bool { self.ajustes & 1 != 0 }
    fn ajustado(&self) -> bool { self.ajustes >> 1 & 1 == 0 }
    fn giro(&self) -> u32 { self.ajustes >> 2 & 15 }
}
#[derive(Clone, Debug, Default)]
pub struct Sprite {
    pub trozo: Trozo,
    /// Atlas al que pertenece y su clave en él.
    pub atlas: Ref,
    pub clave: String,
    ancho: f32,
    alto: f32,
    poligono: bool,
    /// En píxeles, desde abajo a la izquierda.
    pivote: [f32; 2],
    /// Vértices en píxeles del sprite entero y, si los trae, su sitio en la textura de 0 a 1.
    puntos: Vec<[f32; 2]>,
    uv: Vec<[f32; 2]>,
    triangulos: Vec<[u32; 3]>,
}
fn dec(v: &Value) -> Res<f32> {
    v.as_f64().map(|x| x as f32).filter(|x| x.is_finite()).ok_or_else(|| "sprite con medidas imposibles".into())
}
fn par(v: &Value) -> Res<[f32; 2]> {
    Ok([dec(&v["x"])?, dec(&v["y"])?])
}
fn rect(v: &Value) -> Res<[f32; 4]> {
    Ok([dec(&v["x"])?, dec(&v["y"])?, dec(&v["width"])?, dec(&v["height"])?])
}
pub fn trozo(v: &Value) -> Res<Trozo> {
    Ok(Trozo {
        textura: referencia_de(&v["texture"]),
        alfa: referencia_de(&v["alphaTexture"]),
        rect: rect(&v["textureRect"])?,
        desplazado: par(&v["textureRectOffset"])?,
        // Una variante del atlas guarda la textura reducida y las medidas de la original.
        escala: v["downscaleMultiplier"].as_f64().map(|x| x as f32).filter(|x| *x > 0.0 && *x <= 1.0).unwrap_or(1.0),
        ajustes: v["settingsRaw"].as_u64().unwrap_or(0) as u32,
        pivote: dec(&v["uvTransform"]["y"]).ok().zip(dec(&v["uvTransform"]["w"]).ok()).map(|(x, y)| [x, y]),
    })
}
pub fn clave(v: &Value) -> String {
    let g = &v["first"];
    format!("{} {} {} {} {}", g["data[0]"], g["data[1]"], g["data[2]"], g["data[3]"], v["second"])
}
/// SpriteAtlas: la clave y el trozo de cada sprite que contiene.
pub fn atlas(c: &Campos) -> Vec<(String, Trozo)> {
    c.v["m_RenderDataMap"].as_array().into_iter().flatten().filter_map(|x| Some((clave(&x["first"]), trozo(&x["second"]).ok()?))).collect()
}
pub fn leer(c: &Campos, v: Revision, grande: bool) -> Res<Sprite> {
    let (r, d) = (rect(&c.v["m_Rect"])?, &c.v["m_RD"]);
    let ppu = dec(&c.v["m_PixelsToUnits"])?;
    // Antes de 5.4.2 el pivote solo está en el desplazamiento respecto al centro.
    let pivote = match par(&c.v["m_Pivot"]) {
        Ok(p) => [p[0] * r[2], p[1] * r[3]],
        Err(_) => { let o = par(&c.v["m_Offset"])?; [r[2] / 2.0 + o[0], r[3] / 2.0 + o[1]] }
    };
    let mut s = Sprite {
        trozo: trozo(d)?,
        atlas: referencia_de(&c.v["m_SpriteAtlas"]),
        clave: clave(&c.v["m_RenderDataKey"]),
        ancho: r[2],
        alto: r[3],
        pivote,
        poligono: c.v["m_IsPolygon"].as_bool() == Some(true),
        ..Default::default()
    };
    let pixel = |x: f32, y: f32| [x * ppu + pivote[0], y * ppu + pivote[1]];
    if let Some(a) = d["vertices"].as_array() {
        s.puntos = a.iter().map(|x| par(&x["pos"]).map(|p| pixel(p[0], p[1]))).collect::<Res<_>>()?;
        let i: Vec<u32> = d["indices"].as_array().into_iter().flatten().filter_map(|x| x.as_u64().map(|x| x as u32)).collect();
        s.triangulos = i.as_chunks::<3>().0.to_vec();
    } else {
        let m = malla::vertices(c, &d["m_VertexData"], None, v, grande)?;
        s.puntos = m.posiciones.as_chunks::<3>().0.iter().map(|p| pixel(p[0], p[1])).collect();
        if let Some((2, u)) = m.uv.first() { s.uv = u.as_chunks::<2>().0.to_vec() }
        let i = malla::indices(c.crudo(&d["m_IndexBuffer"]).unwrap_or_default(), 2, grande);
        s.triangulos = malla::partes(&d["m_SubMeshes"], &i, 2, m.n)?.into_iter().flatten().filter_map(|t| <[u32; 3]>::try_from(t).ok()).collect();
    }
    if s.triangulos.iter().flatten().any(|i| *i as usize >= s.puntos.len()) { return Err("la malla del sprite cita vértices que no están".into()) }
    Ok(s)
}

/// Imagen RGBA con la primera fila arriba.
pub struct Imagen {
    pub ancho: usize,
    pub alto: usize,
    pub rgba: Vec<u8>,
    /// Sale girada un cuarto de vuelta en un sentido que nada confirma.
    pub dudosa: bool,
}
impl Imagen {
    fn vacia(ancho: usize, alto: usize) -> Self { Imagen { ancho, alto, rgba: vec![0; ancho * alto * 4], dudosa: false } }
    fn copia(&self, x: usize, y: usize) -> [u8; 4] {
        let i = (y * self.ancho + x) * 4;
        [self.rgba[i], self.rgba[i + 1], self.rgba[i + 2], self.rgba[i + 3]]
    }
    fn pon(&mut self, x: usize, y: usize, p: [u8; 4]) {
        let i = (y * self.ancho + x) * 4;
        self.rgba[i..i + 4].copy_from_slice(&p);
    }
    /// La transparencia va en otra textura (ETC1 no la admite): se toma su brillo.
    pub fn con_alfa(mut self, a: &Imagen) -> Self {
        if (a.ancho, a.alto) == (self.ancho, self.alto) {
            for (p, q) in self.rgba.as_chunks_mut::<4>().0.iter_mut().zip(a.rgba.as_chunks::<4>().0) { p[3] = q[0] }
        }
        self
    }
}
/// Las ocho posiciones en que un trozo puede ir en la hoja. Con el origen arriba, el píxel de la hoja que va en `(x, y)`
/// de un trozo que ya derecho mide `w`×`h`.
fn sitio(giro: u32, x: usize, y: usize, w: usize, h: usize) -> (usize, usize) {
    let (a, b) = (w - 1 - x, h - 1 - y);
    match giro {
        1 => (a, y),
        2 => (x, b),
        3 => (a, b),
        // Un cuarto de vuelta a un lado, al otro y los reflejos de los dos.
        4 => (y, a),
        5 => (b, x),
        6 => (y, x),
        7 => (b, a),
        _ => (x, y),
    }
}
/// Pruebas de «¿cae este píxel en este triángulo?» que se hacen como mucho por sprite.
const MAX_PRUEBAS: usize = 1 << 28;

/// Saca el sprite de su hoja, derecho y del tamaño que tenía antes de empaquetarlo.
pub fn recortar(s: &Sprite, t: &Trozo, hoja: &Imagen) -> Res<Imagen> {
    let e = t.escala;
    let (aw, ah) = (hoja.ancho as f32, hoja.alto as f32);
    let r = t.rect.map(|x| x * e);
    // Los bordes pueden caer entre dos píxeles: se toma el que los contiene, sin salir de la hoja.
    let entre = |i: f32, n: f32, tope: f32| { let a = (i + 0.01).floor().clamp(0.0, tope); (a as usize, (i + n - 0.01).ceil().clamp(a, tope) as usize) };
    let ((x0, x1), (y0, y1)) = (entre(r[0], r[2], aw), entre(r[1], r[3], ah));
    let (rw, rh) = (x1 - x0, y1 - y0);
    if rw == 0 || rh == 0 { return Err("el sprite no ocupa nada de su textura".into()) }
    let medida = |x: f32| (x * e).round().clamp(0.0, 32768.0) as usize;
    let (mut w, mut h) = (medida(s.ancho), medida(s.alto));
    let mut d = [(t.desplazado[0] * e).round() as i64, (t.desplazado[1] * e).round() as i64];
    let (giro, seguro) = if t.empaquetado() { s.giro(t, hoja, [x0, y0, rw, rh], d) } else { (0, true) };
    let (tw, th) = if giro > 3 { (rh, rw) } else { (rw, rh) };
    // Un tamaño original que no contiene el trozo, o desmedido, no sirve: queda solo el trozo.
    let cabe = d[0] >= 0 && d[1] >= 0 && d[0] as usize + tw <= w + 1 && d[1] as usize + th <= h + 1;
    let original = cabe && w * h <= (hoja.ancho * hoja.alto * 4).clamp(1 << 22, 1 << 26);
    if !original { (w, h) = (tw, th) }
    let origen = if original { d } else { std::mem::take(&mut d) };
    let mut o = Imagen::vacia(w, h);
    o.dudosa = !seguro;
    let arriba = hoja.alto - y1;
    for y in 0..th {
        // Fila del sprite, contando desde arriba.
        let Some(fila) = usize::try_from(h as i64 - d[1] - th as i64 + y as i64).ok().filter(|f| *f < h) else { continue };
        for x in 0..tw.min(w.saturating_sub(d[0] as usize)) {
            let (a, b) = sitio(giro, x, y, tw, th);
            o.pon(d[0] as usize + x, fila, hoja.copia(x0 + a, arriba + b));
        }
    }
    if (t.empaquetado() && t.ajustado() || s.poligono) && !s.triangulos.is_empty() {
        let fuera = if original { [0.0, 0.0] } else { [origen[0] as f32, origen[1] as f32] };
        s.tapar(&mut o, e, fuera)?;
    }
    Ok(o)
}
impl Sprite {
    pub fn sin_sitio(&mut self) {
        self.uv.clear();
    }
    /// Cómo está girado en la hoja y si es seguro. Lo dicen los ajustes, pero si la malla trae su sitio en la textura, manda ella.
    /// Unity no documenta ningún cuarto de vuelta: de ese valor no se sabe el sentido, y sin malla solo lo delata el pivote.
    fn giro(&self, t: &Trozo, hoja: &Imagen, r: [usize; 4], d: [i64; 2]) -> (u32, bool) {
        let dicho = if t.giro() <= 4 { t.giro() } else { 0 };
        // Lo que se aparta de su sitio en la hoja, en píxeles desde abajo a la izquierda, un punto del sprite.
        let aparta = |g: u32, p: [f32; 2], sitio: [f32; 2]| -> f32 {
            let (w, h) = if g > 3 { (r[3], r[2]) } else { (r[2], r[3]) };
            let (w, h) = (w as f32, h as f32);
            let (x, y) = (p[0] * t.escala - d[0] as f32, h - (p[1] * t.escala - d[1] as f32));
            let (a, b) = match g { 1 => (w - x, y), 2 => (x, h - y), 3 => (w - x, h - y), 4 => (y, w - x), 5 => (h - y, x), 6 => (y, x), 7 => (h - y, w - x), _ => (x, y) };
            (a - (sitio[0] - r[0] as f32)).abs() + (b - (r[3] as f32 - (sitio[1] - r[1] as f32))).abs()
        };
        if self.uv.len() != self.puntos.len() || self.uv.len() < 3 || self.uv.iter().flatten().all(|x| *x == 0.0) {
            if dicho != 4 { return (dicho, true) }
            let mut v: Vec<(f32, u32)> = t.pivote.iter().flat_map(|q| [4, 5].map(|g| (aparta(g, self.pivote, q.map(|x| x * t.escala)), g))).collect();
            v.sort_by(|a, b| a.0.total_cmp(&b.0));
            return match v[..] { [(a, g), (b, _)] if a < 3.0 && b > a + 3.0 => (g, true), _ => (dicho, false) };
        }
        let error = |g: u32| self.puntos.iter().zip(&self.uv).map(|(p, u)| aparta(g, *p, [u[0] * hoja.ancho as f32, u[1] * hoja.alto as f32])).sum::<f32>() / self.uv.len() as f32;
        let mejor = (0..8).map(|g| (error(g), g != dicho, g)).min_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1))).unwrap_or((f32::MAX, false, dicho));
        let g = if mejor.0 < 2.0 && error(dicho) > mejor.0 + 1.0 { mejor.2 } else { dicho };
        (g, g < 4 || error(g) < 2.0)
    }
    /// Borra lo que queda fuera de la malla: en una hoja ajustada, ahí hay trozos de otros sprites.
    fn tapar(&self, o: &mut Imagen, escala: f32, fuera: [f32; 2]) -> Res<()> {
        let (w, h) = (o.ancho as f32, o.alto as f32);
        let mut dentro = vec![false; o.ancho * o.alto];
        let mut pruebas = 0usize;
        for t in &self.triangulos {
            let p = t.map(|i| { let p = self.puntos[i as usize]; [p[0] * escala - fuera[0], h - (p[1] * escala - fuera[1])] });
            let borde = |k: usize, tope: f32| {
                let (a, b) = (p[0][k].min(p[1][k]).min(p[2][k]), p[0][k].max(p[1][k]).max(p[2][k]));
                ((a - 1.0).floor().clamp(0.0, tope) as usize, (b + 1.0).ceil().clamp(0.0, tope) as usize)
            };
            let ((xa, xb), (ya, yb)) = (borde(0, w), borde(1, h));
            pruebas += (xb - xa) * (yb - ya);
            if pruebas > MAX_PRUEBAS { return Err("la malla del sprite es desmedida".into()) }
            let area = (p[1][0] - p[0][0]) * (p[2][1] - p[0][1]) - (p[1][1] - p[0][1]) * (p[2][0] - p[0][0]);
            let lados: [_; 3] = std::array::from_fn(|k| {
                let (a, b) = (p[k], p[(k + 1) % 3]);
                let (dx, dy) = (b[0] - a[0], b[1] - a[1]);
                let l = (dx * dx + dy * dy).sqrt().max(1e-6) * area.signum();
                (a, dx / l, dy / l)
            });
            for y in ya..yb {
                for x in xa..xb {
                    // Medio píxel de margen en diagonal: entra todo el que toque el triángulo.
                    let q = [x as f32 + 0.5, y as f32 + 0.5];
                    if lados.iter().all(|(a, dx, dy)| dx * (q[1] - a[1]) - dy * (q[0] - a[0]) >= -0.75) { dentro[y * o.ancho + x] = true }
                }
            }
        }
        for (p, d) in o.rgba.as_chunks_mut::<4>().0.iter_mut().zip(&dentro) {
            if !d { *p = [0; 4] }
        }
        Ok(())
    }
}

#[cfg(test)]
mod pruebas {
    use super::*;

    /// Hoja en la que cada píxel es distinto.
    fn hoja(w: usize, h: usize) -> Imagen {
        Imagen { ancho: w, alto: h, rgba: (0..w * h).flat_map(|i| [(i % w) as u8, (i / w) as u8, 7, 255]).collect(), dudosa: false }
    }
    fn trozo(giro: u32, rect: [f32; 4], ajustado: bool) -> Trozo {
        Trozo { rect, escala: 1.0, ajustes: 1 | (!ajustado as u32) << 1 | giro << 2, ..Default::default() }
    }

    /// Lo que se mete girado en una hoja sale derecho, y los ajustes equivocados los corrige la malla.
    #[test]
    fn giros() {
        // El sprite derecho mide 3×2 y cada píxel es distinto.
        let s: Vec<[u8; 4]> = (0..6).map(|i| [i + 1, 0, 0, 255]).collect();
        for g in 0..8 {
            let (w, h) = if g > 3 { (2, 3) } else { (3, 2) };
            let mut a = Imagen::vacia(8, 8);
            for y in 0..2 { for x in 0..3 { let (p, q) = sitio(g, x, y, 3, 2); assert!(p < w && q < h); a.pon(1 + p, 2 + q, s[y * 3 + x]); } }
            let r = [1.0, (8 - 2 - h) as f32, w as f32, h as f32];
            // Dónde cae cada esquina del sprite en la hoja, de 0 a 1 y con el origen abajo.
            let esquina = |x: f32, y: f32| {
                let (y, w, h) = (2.0 - y, 3.0, 2.0);
                let (p, q) = match g { 1 => (w - x, y), 2 => (x, h - y), 3 => (w - x, h - y), 4 => (y, w - x), 5 => (h - y, x), 6 => (y, x), 7 => (h - y, w - x), _ => (x, y) };
                [(1.0 + p) / 8.0, 1.0 - (2.0 + q) / 8.0]
            };
            let mut sp = Sprite { ancho: 3.0, alto: 2.0, ..Default::default() };
            if g < 5 { assert_eq!(recortar(&sp, &trozo(g, r, false), &a).unwrap().rgba, s.concat(), "{g}") }
            sp.puntos = vec![[0.0, 0.0], [3.0, 0.0], [3.0, 2.0], [0.0, 2.0]];
            sp.uv = sp.puntos.iter().map(|p| esquina(p[0], p[1])).collect();
            if g == 4 || g == 5 {
                // Sin malla, el sentido lo da el sitio del pivote; si está en el centro, nada lo confirma.
                let sin = Sprite { ancho: 3.0, alto: 2.0, pivote: [0.0, 0.0], ..Default::default() };
                let q = esquina(0.0, 0.0).map(|x| x * 8.0);
                let lejos = Sprite { pivote: [-6.0, 0.0], ..sin.clone() };
                let q6 = esquina(-6.0, 0.0).map(|x| x * 8.0);
                for (s2, q) in [(&sin, q), (&lejos, q6)] {
                    let o = recortar(s2, &Trozo { pivote: Some(q), ..trozo(4, r, false) }, &a).unwrap();
                    assert_eq!((o.rgba, o.dudosa), (s.concat(), false), "{g} por el pivote");
                }
                let centro = Sprite { pivote: [1.5, 1.0], ..sin };
                assert!(recortar(&centro, &Trozo { pivote: Some([2.0, 4.5]), ..trozo(4, r, false) }, &a).unwrap().dudosa);
                assert!(recortar(&centro, &trozo(4, r, false), &a).unwrap().dudosa);
            }
            // Un trozo de 3×2 dicho como 2×3 no cabe; los demás se corrigen con cualquier ajuste.
            assert_eq!(recortar(&sp, &trozo(0, r, false), &a).unwrap().rgba, s.concat(), "{g} por la malla");
        }
    }
    /// El borde transparente quitado vuelve a su sitio.
    #[test]
    fn tamano_original() {
        let t = Trozo { desplazado: [2.0, 1.0], ..trozo(0, [4.0, 4.0, 3.0, 2.0], false) };
        let o = recortar(&Sprite { ancho: 10.0, alto: 6.0, ..Default::default() }, &t, &hoja(16, 16)).unwrap();
        assert_eq!((o.ancho, o.alto), (10, 6));
        // La fila de abajo del trozo queda una por encima de la última.
        assert_eq!((o.copia(2, 4), o.copia(4, 3)), ([4, 11, 7, 255], [6, 10, 7, 255]));
        assert_eq!(o.rgba.chunks(4).filter(|p| p[3] > 0).count(), 6);
        // Un tamaño original imposible se ignora.
        let o = recortar(&Sprite { ancho: 30000.0, alto: 30000.0, ..Default::default() }, &t, &hoja(16, 16)).unwrap();
        assert_eq!((o.ancho, o.alto), (3, 2));
    }
    /// En una hoja ajustada, lo que no cubre la malla es de otro sprite.
    #[test]
    fn malla_ajustada() {
        let s = Sprite { ancho: 40.0, alto: 40.0, puntos: vec![[0.0, 0.0], [40.0, 0.0], [0.0, 40.0]], triangulos: vec![[0, 1, 2]], ..Default::default() };
        let o = recortar(&s, &trozo(0, [10.0, 10.0, 40.0, 40.0], true), &hoja(64, 64)).unwrap();
        // El triángulo de abajo a la izquierda se queda; la esquina de arriba a la derecha, no.
        assert!(o.copia(0, 39)[3] == 255 && o.copia(38, 39)[3] == 255 && o.copia(1, 3)[3] == 255);
        assert!(o.copia(39, 0)[3] == 0 && o.copia(25, 10)[3] == 0);
        let lleno = recortar(&s, &trozo(0, [10.0, 10.0, 40.0, 40.0], false), &hoja(64, 64)).unwrap();
        assert!(lleno.rgba.chunks(4).all(|p| p[3] == 255));
    }
}
