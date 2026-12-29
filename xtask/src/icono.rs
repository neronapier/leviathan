//! El icono de los instalables: el mismo emblema que dibuja `src/gui/tema.rs::icono` en la ventana, a cualquier tamaño.
use anyhow::Result;

const HOJA: [f32; 3] = [0x14 as f32, 0x20 as f32, 0x24 as f32];
const TENUE: [f32; 3] = [0x93 as f32, 0xa9 as f32, 0xaa as f32];
const ACENTO: [f32; 3] = [0x5f as f32, 0xc3 as f32, 0xcf as f32];

/// Píxeles RGBA de un icono de lado `n`.
pub fn rgba(n: u32) -> Vec<u8> {
    let (e, base) = (128.0 / n as f32, 84.0f32);
    let borde_suave = |x: f32| (x / e).clamp(0.0, 1.0);
    // Muy pequeño, el trazo de siempre no llega a un píxel.
    let grueso = if n <= 24 { 6.0 } else { 4.0 };
    let mut v = Vec::with_capacity((n * n * 4) as usize);
    for y in 0..n {
        for x in 0..n {
            let (px, py) = ((x as f32 + 0.5) * e, (y as f32 + 0.5) * e);
            let lomo = [(34.0f32, 24.0f32), (75.0, 15.0), (102.0, 9.0)].iter().map(|&(cx, r)| if py > base { 99.0 } else { ((px - cx).hypot((py - base) / 1.35) - r).abs() }).fold(99.0, f32::min);
            let lomo = borde_suave(grueso + e / 2.0 - lomo);
            let agua = if (10.0..118.0).contains(&px) { borde_suave(1.5 + e / 2.0 - (py - base - 6.0).abs()) } else { 0.0 };
            let (dx, dy) = ((px - 64.0).abs() - 42.0, (py - 64.0).abs() - 42.0);
            let borde = borde_suave(22.0 + e / 2.0 - dx.max(0.0).hypot(dy.max(0.0)));
            for k in 0..3 {
                let c = HOJA[k] + (TENUE[k] - HOJA[k]) * agua;
                v.push((c + (ACENTO[k] - c) * lomo).round() as u8);
            }
            v.push((borde * 255.0) as u8);
        }
    }
    v
}
pub fn png(n: u32) -> Result<Vec<u8>> {
    let mut v = Vec::new();
    let mut e = png::Encoder::new(&mut v, n, n);
    e.set_color(png::ColorType::Rgba);
    e.set_depth(png::BitDepth::Eight);
    e.write_header()?.write_image_data(&rgba(n))?;
    Ok(v)
}
/// Icono de Windows: mapas de bits hasta 64 y PNG en 256, como espera el sistema.
pub fn ico() -> Result<Vec<u8>> {
    let partes = [16u32, 20, 24, 32, 40, 48, 64, 256].iter().map(|&n| Ok((n, if n == 256 { png(n)? } else { dib(n) }))).collect::<Result<Vec<_>>>()?;
    let mut v = vec![0, 0, 1, 0, partes.len() as u8, 0];
    let mut pos = 6 + 16 * partes.len();
    for (n, b) in &partes {
        v.extend([*n as u8, *n as u8, 0, 0, 1, 0, 32, 0]);
        v.extend((b.len() as u32).to_le_bytes());
        v.extend((pos as u32).to_le_bytes());
        pos += b.len();
    }
    partes.iter().for_each(|p| v.extend(&p.1));
    Ok(v)
}
fn dib(n: u32) -> Vec<u8> {
    let mut v = Vec::new();
    // El alto cuenta también la máscara, que va a cero: manda el canal alfa.
    for x in [40, n, n * 2, 1 | 32 << 16, 0, 0, 0, 0, 0, 0] { v.extend(x.to_le_bytes()) }
    let p = rgba(n);
    p.chunks(n as usize * 4).rev().for_each(|f| f.chunks(4).for_each(|c| v.extend([c[2], c[1], c[0], c[3]])));
    v.resize(v.len() + (n.div_ceil(32) * 4 * n) as usize, 0);
    v
}
/// Icono de macOS.
pub fn icns() -> Result<Vec<u8>> {
    let mut c = Vec::new();
    for (t, n) in [(b"ic11", 32), (b"ic12", 64), (b"ic07", 128), (b"ic13", 256), (b"ic08", 256), (b"ic14", 512), (b"ic09", 512), (b"ic10", 1024)] {
        let p = png(n)?;
        c.extend(t);
        c.extend((p.len() as u32 + 8).to_be_bytes());
        c.extend(p);
    }
    let mut v = b"icns".to_vec();
    v.extend((c.len() as u32 + 8).to_be_bytes());
    v.extend(c);
    Ok(v)
}

#[cfg(test)]
mod pruebas {
    #[test]
    fn contenedores_bien_formados() {
        let v = super::ico().unwrap();
        for k in 0..v[4] as usize {
            let e = &v[6 + 16 * k..22 + 16 * k];
            let [l, p] = [8, 12].map(|i| u32::from_le_bytes(e[i..i + 4].try_into().unwrap()) as usize);
            assert!(p + l <= v.len());
            assert!(v[p..].starts_with(if e[0] == 0 { b"\x89PNG" } else { &[40, 0, 0, 0] }));
        }
        let v = super::icns().unwrap();
        assert_eq!(u32::from_be_bytes(v[4..8].try_into().unwrap()) as usize, v.len());
    }
}
