//! El icono de los instalables: el mismo que el de la ventana, a cualquier tamaño.
use anyhow::Result;

#[allow(dead_code)]
#[path = "../../src/marca.rs"]
mod marca;
use marca::icono as rgba;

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
