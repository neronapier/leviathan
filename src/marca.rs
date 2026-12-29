//! La marca de Leviathan: una serpiente enroscada en el mar, y su nombre con letras propias.
//!
//! Se dibuja aquí, a cualquier tamaño, para la ventana y para los instalables (`xtask/src/icono.rs` incluye este archivo).
//! Solo usa la biblioteca estándar.
type Punto = [f32; 2];
type Forma = Vec<Punto>;

/// Lado del lienzo en el que está dibujada la marca.
const LADO: f32 = 512.0;
/// Verde profundo, hueso y agua.
pub const FONDO: [u8; 3] = [0x0f, 0x4a, 0x47];
pub const HUESO: [u8; 3] = [0xf2, 0xea, 0xd6];
pub const AGUA: [u8; 3] = [0x62, 0xc4, 0xb6];
/// Hasta este tamaño, los dientes y el ojo no caben en un píxel y solo ensucian.
const PEQUENO: u32 = 32;

/// Contorno a partir de órdenes `M`, `L`, `C` y `Z` con coordenadas absolutas.
fn contorno(t: &str) -> Vec<Forma> {
    let (mut r, mut n): (Vec<Forma>, Vec<f32>) = (vec![], vec![]);
    let mut orden = 'M';
    for w in t.split_whitespace() {
        if let Some(c) = w.chars().next().filter(char::is_ascii_alphabetic) {
            orden = c;
            if c == 'M' { r.push(vec![]) }
            continue;
        }
        n.extend(w.parse::<f32>());
        let Some(f) = r.last_mut() else { continue };
        if orden == 'C' && n.len() == 6 {
            let a = f.last().copied().unwrap_or_default();
            f.extend((1..=16).map(|k| {
                let (t, u) = (k as f32 / 16.0, 1.0 - k as f32 / 16.0);
                [0, 1].map(|i| u * u * u * a[i] + 3.0 * u * u * t * n[i] + 3.0 * u * t * t * n[2 + i] + t * t * t * n[4 + i])
            }));
            n.clear();
        } else if orden != 'C' && n.len() == 2 {
            f.push([n[0], n[1]]);
            n.clear();
        }
    }
    r
}
fn arco(c: Punto, r: f32, de: f32, a: f32, pasos: usize) -> impl Iterator<Item = Punto> {
    (0..=pasos).map(move |k| {
        let g = (de + (a - de) * k as f32 / pasos as f32).to_radians();
        [c[0] + r * g.cos(), c[1] + r * g.sin()]
    })
}

/// Cuánto cubren las formas, unidas, cada píxel de una imagen de `w` por `h`. `e`: píxeles por unidad de dibujo.
fn cubrir(formas: &[Forma], w: u32, h: u32, e: f32, [ox, oy]: Punto) -> Vec<f32> {
    const FILAS: u32 = 8;
    let mut v = vec![0f32; (w * h) as usize];
    let mut tramos: Vec<Punto> = vec![];
    for sub in 0..h * FILAS {
        let y = ((sub as f32 + 0.5) / FILAS as f32 - oy) / e;
        tramos.clear();
        for f in formas {
            let mut x: Vec<f32> = f.iter().zip(f.iter().cycle().skip(1)).filter(|(a, b)| (a[1] > y) != (b[1] > y)).map(|(a, b)| a[0] + (y - a[1]) / (b[1] - a[1]) * (b[0] - a[0])).collect();
            x.sort_by(f32::total_cmp);
            tramos.extend(x.chunks_exact(2).map(|p| [(p[0] * e + ox).clamp(0.0, w as f32), (p[1] * e + ox).clamp(0.0, w as f32)]));
        }
        tramos.sort_by(|a, b| a[0].total_cmp(&b[0]));
        let mut hasta = 0f32;
        for &[a, b] in &tramos {
            let a = a.max(hasta);
            hasta = hasta.max(b);
            for x in a as u32..(b.ceil() as u32).min(w) {
                v[(sub / FILAS * w + x) as usize] += (b.min(x as f32 + 1.0) - a.max(x as f32)).max(0.0) / FILAS as f32;
            }
        }
    }
    v.iter_mut().for_each(|x| *x = x.min(1.0));
    v
}

/// Lo que cubren la serpiente y el mar en un cuadrado de lado `n`.
pub fn marca(n: u32) -> [Vec<f32>; 2] {
    let chica = n <= PEQUENO;
    let (c, radio, grueso, cabeza) = if chica { ([250.0, 288.0], 160.0, 50.0, 1.2) } else { ([256.0, 262.0], 176.0, 42.0, 1.0) };
    // El cuerpo se afina hacia la cola.
    let lado = |s: f32| (0..=90).map(move |i| {
        let t = i as f32 / 90.0;
        let (g, r) = ((-28.0 + 286.0 * t).to_radians(), radio + s * grueso * t.powf(0.62));
        [c[0] + r * g.cos(), c[1] + r * g.sin()]
    });
    let mut serpiente = vec![lado(1.0).chain(lado(-1.0).collect::<Vec<_>>().into_iter().rev()).collect::<Forma>()];
    let g = 258f32.to_radians();
    let (x, y, giro) = (c[0] + radio * g.cos(), c[1] + radio * g.sin(), (258f32 + 90.0).to_radians());
    let poner = |t: &str| contorno(t).into_iter().map(|f| f.into_iter().map(|[a, b]| [x + cabeza * (a * giro.cos() - b * giro.sin()), y + cabeza * (a * giro.sin() + b * giro.cos())]).collect()).collect::<Vec<Forma>>();
    let mut huecos = vec![];
    if chica {
        serpiente.extend(poner("M -6 -42 C 24 -66 62 -66 92 -50 L 146 -26 L 142 4 L 62 -2 L 56 12 L 124 36 C 96 58 40 62 -6 42 Z M 34 -44 L -30 -88 L -30 -16 Z"));
    } else {
        serpiente.extend(poner("M -6 -42 C 24 -66 62 -66 92 -50 L 150 -24 C 160 -18 162 -8 158 4 L 144 -2 L 132 26 L 116 -2 L 98 -4 L 88 16 L 76 -4 C 64 -4 56 2 54 10 C 72 24 98 32 126 34 C 96 58 40 62 -6 42 Z M 30 -46 L -34 -84 L -30 -20 Z"));
        huecos = poner("M 50 -30 C 62 -42 78 -42 92 -34 C 82 -24 64 -20 50 -30 Z");
    }
    let mar = if chica {
        vec![arco([250.0, 285.0], 99.0, -16.0, 196.0, 40).collect()]
    } else {
        let mut m = contorno("M 146 268 C 170 268 172 246 196 246 C 220 246 222 268 256 268 C 290 268 290 246 314 246 C 338 246 342 268 366 268").remove(0);
        m.extend(arco([256.0, 268.0], 110.0, 0.0, 180.0, 48));
        vec![m]
    };
    let e = n as f32 / LADO;
    let mut s = cubrir(&serpiente, n, n, e, [0.0; 2]);
    s.iter_mut().zip(cubrir(&huecos, n, n, e, [0.0; 2])).for_each(|(a, h)| *a *= 1.0 - h);
    [s, cubrir(&mar, n, n, e, [0.0; 2])]
}

/// Aire que la marca lleva a cada lado, por unidad de lado.
pub const AIRE: f32 = 38.0 / LADO;
/// Ancho del nombre por cada unidad de alto.
pub const PROPORCION: f32 = 762.0 / 100.0;
/// El nombre, con `alto` píxeles. Devuelve el ancho y lo que cubre cada píxel.
pub fn nombre(alto: u32) -> (u32, Vec<f32>) {
    // (ancho, hasta la siguiente, trazos). La A no lleva travesaño, sino una luna.
    const A: (f32, &str) = (82.0, "M 5 95 L 41 5 L 77 95 M 41 77 L 41 77");
    const N: (f32, &str) = (70.0, "M 5 95 L 5 40 C 5 -6 65 -6 65 40 L 65 95");
    const LETRAS: [((f32, &str), f32); 9] = [
        ((52.0, "M 5 5 L 5 75 C 5 88 12 95 25 95 L 50 95"), 30.0),
        ((56.0, "M 52 5 L 25 5 C 12 5 5 12 5 25 L 5 75 C 5 88 12 95 25 95 L 52 95 M 5 50 L 44 50"), 20.0),
        ((82.0, "M 5 5 L 41 95 L 77 5"), 24.0),
        ((10.0, "M 5 5 L 5 95"), 24.0),
        (A, 12.0),
        ((70.0, "M 5 5 L 65 5 M 35 5 L 35 95"), 30.0),
        ((70.0, "M 5 5 L 5 95 M 65 5 L 65 95 M 5 50 L 65 50"), 24.0),
        (A, 24.0),
        (N, 0.0),
    ];
    let e = alto as f32 / 100.0;
    // Fina en grande; en pequeño, el trazo no baja de lo que se lee.
    let r = (1.1 / e).clamp(4.5, 9.0);
    let (mut x, mut formas) = (0.0, vec![]);
    for ((ancho, t), sep) in LETRAS {
        for f in contorno(t) {
            let luna = f.len() == 2 && f[0] == f[1];
            for p in f.windows(2) {
                let [a, b] = [p[0], p[1]].map(|q| [q[0] + x, q[1]]);
                let g = (b[1] - a[1]).atan2(b[0] - a[0]).to_degrees();
                let r = if luna { r * 2.0 } else { r };
                formas.push(arco(b, r, g - 90.0, g + 90.0, 12).chain(arco(a, r, g + 90.0, g + 270.0, 12)).collect());
            }
        }
        x += ancho + sep;
    }
    let ancho = (PROPORCION * alto as f32).ceil() as u32;
    (ancho, cubrir(&formas, ancho, alto, e * 0.99, [0.0, alto as f32 * 0.005]))
}

/// Icono de la aplicación: píxeles RGBA de un cuadrado de lado `n` con las esquinas redondas.
pub fn icono(n: u32) -> Vec<u8> {
    // La marca se dibuja más grande de lo que ocupa para que caiga centrada en píxeles enteros.
    let m = ((n as f32 * if n <= PEQUENO { 0.9 } else { 0.82 }).round() as u32).max(1);
    let d = (n - m) / 2;
    let [s, a] = marca(m);
    let (lado, r) = (n as f32, n as f32 * 0.22);
    let mut v = Vec::with_capacity((n * n * 4) as usize);
    for y in 0..n {
        for x in 0..n {
            let k = (x >= d && y >= d && x < d + m && y < d + m).then(|| ((y - d) * m + x - d) as usize);
            let (s, a) = k.map_or((0.0, 0.0), |k| (s[k], a[k]));
            for i in 0..3 {
                let c = FONDO[i] as f32 + (AGUA[i] as f32 - FONDO[i] as f32) * a;
                v.push((c + (HUESO[i] as f32 - c) * s).round() as u8);
            }
            let f = |p: u32| ((p as f32 + 0.5 - lado / 2.0).abs() - (lado / 2.0 - r)).max(0.0);
            v.push(((r + 0.5 - f(x).hypot(f(y))).clamp(0.0, 1.0) * 255.0).round() as u8);
        }
    }
    v
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn se_dibuja_a_cualquier_tamano() {
        for n in [1, 2, 7, 16, 24, 32, 33, 48, 256] {
            let v = icono(n);
            assert_eq!(v.len(), (n * n * 4) as usize);
            if n < 16 { continue }
            let pinta = |c: [u8; 3]| v.chunks(4).filter(|p| (0..3).all(|i| p[i].abs_diff(c[i]) < 24)).count() * 100 / (n * n) as usize;
            // Se tienen que ver las tres cosas: fondo, serpiente y mar.
            assert!(pinta(FONDO) > 25 && pinta(HUESO) > 8 && pinta(AGUA) > 3, "{n}: {} {} {}", pinta(FONDO), pinta(HUESO), pinta(AGUA));
            assert_eq!(v[3], 0, "la esquina es transparente");
        }
    }
    #[test]
    fn el_nombre_cabe_en_su_sitio() {
        for h in [8, 20, 40, 100] {
            let (w, v) = nombre(h);
            assert_eq!(v.len(), (w * h) as usize);
            let hay = |x: u32| (0..h).any(|y| v[(y * w + x) as usize] > 0.3);
            assert!((0..w / 20).any(hay) && (w - w / 20..w).any(hay));
        }
    }
}
