//! Guarda la marca de Leviathan en PNG: `marca <carpeta>`. Los iconos, a todos sus tamaños, y el nombre en claro y en oscuro.
use leviathan::marca;

fn main() -> anyhow::Result<()> {
    let d = std::path::PathBuf::from(std::env::args().nth(1).unwrap_or_else(|| "marca".into()));
    std::fs::create_dir_all(&d)?;
    for n in [16, 20, 24, 32, 48, 64, 128, 256, 512, 1024] {
        image::save_buffer(d.join(format!("icono-{n}.png")), &marca::icono(n), n, n, image::ColorType::Rgba8)?;
    }
    // Marca y nombre juntos, con fondo transparente.
    let (n, h) = (480u32, 192u32);
    let ([s, m], (w, t)) = (marca::marca(n), marca::nombre(h));
    let (dx, dy, ancho) = (n + 76, n * 52 / 100 - h / 2, n + 76 + w);
    for (nombre, tinta, agua) in [("logotipo-claro.png", marca::FONDO, [0x3f, 0x9d, 0x92]), ("logotipo-oscuro.png", marca::HUESO, marca::AGUA)] {
        let mut v = vec![0u8; (ancho * n * 4) as usize];
        for (i, p) in v.chunks_exact_mut(4).enumerate() {
            let (x, y) = (i as u32 % ancho, i as u32 / ancho);
            let (c, a) = if x < n {
                let k = (y * n + x) as usize;
                if m[k] > s[k] { (agua, m[k]) } else { (tinta, s[k]) }
            } else if x >= dx && (dy..dy + h).contains(&y) {
                (tinta, t[((y - dy) * w + x - dx) as usize])
            } else {
                continue;
            };
            p[..3].copy_from_slice(&c);
            p[3] = (a * 255.0).round() as u8;
        }
        image::save_buffer(d.join(nombre), &v, ancho, n, image::ColorType::Rgba8)?;
    }
    Ok(())
}
