//! machacar veces archivo…: altera cada archivo al azar y lo abre; avisa de panics y de lo que tarda.
//! `a+b` abre los dos juntos (ejecutable y metadatos) y altera uno cada vez.
use std::time::Instant;
fn main() {
    let mut a = std::env::args().skip(1);
    let veces: u64 = a.next().unwrap().parse().unwrap();
    std::panic::set_hook(Box::new(|i| eprintln!("PANICO {}", i.location().unwrap())));
    for p in a {
        if let Some(p) = p.strip_prefix("dentro:") {
            dentro(p, veces);
            continue;
        }
        let v: Vec<(String, Vec<u8>)> = p.split('+').map(|p| (p.rsplit('/').next().unwrap().to_string(), std::fs::read(p).unwrap())).collect();
        let (mut s, mut peor, mut salen, t0) = (0x9e3779b97f4a7c15u64, 0.0f64, 0, Instant::now());
        let mut n = |t: usize| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s % t.max(1) as u64) as usize };
        for k in 0..veces as usize {
            let mut w = v.clone();
            let c = k % w.len();
            let x = &mut w[c].1;
            if n(5) == 0 { x.truncate(n(x.len() + 1)); }
            let z = if n(2) == 0 { x.len().min(1024) } else { x.len() };
            for _ in 0..1 + n(8) { if z < 4 { break; } let i = n(z - 3); match n(4) { 0 => x[i] = n(256) as u8, 1 => x[i..i + 4].fill(255), 2 => x[i..i + 4].fill(0), _ => x[i] ^= 1 << n(8) } }
            let t = Instant::now();
            let m = lev_juegos::Memoria::nueva(w);
            lev_juegos::detectar(&m);
            lev_juegos::extraer(&m, &mut |_| salen += 1);
            peor = peor.max(t.elapsed().as_secs_f64());
        }
        println!("{:7.2}s peor {:6.3}s salen {salen} {p}", t0.elapsed().as_secs_f64(), peor);
    }
}

/// Altera el contenido ya descomprimido de un guion o una escena y lo convierte.
fn dentro(p: &str, veces: u64) {
    use lev_juegos::{godot, renpy};
    use std::io::Read;
    let b = std::fs::read(p).unwrap();
    let le = |i: usize| u32::from_le_bytes(b[i..i + 4].try_into().unwrap()) as usize;
    let mut d = vec![];
    let tipo = if b.starts_with(b"RENPY") {
        flate2::read::ZlibDecoder::new(&b[le(14)..le(14) + le(18)]).read_to_end(&mut d).unwrap();
        0
    } else if b.starts_with(b"GDSC") && le(4) >= 100 && le(8) > 0 {
        ruzstd::decoding::StreamingDecoder::new(&b[12..]).unwrap().read_to_end(&mut d).unwrap();
        d.splice(0..0, [&b[..8], &[0; 4]].concat());
        1
    } else {
        d = b.clone();
        if b.starts_with(b"GDSC") { 1 } else { 2 }
    };
    let (mut s, mut peor, mut ok, mut mayor, t0) = (0x9e3779b97f4a7c15u64, 0.0f64, 0, 0, Instant::now());
    let mut n = |t: usize| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s % t.max(1) as u64) as usize };
    for _ in 0..veces {
        let mut x = d.clone();
        if n(6) == 0 { x.truncate(n(x.len() + 1)); }
        for _ in 0..1 + n(4) { if x.len() < 4 { break; } let i = n(x.len() - 3); match n(5) { 0 => x[i] = n(256) as u8, 1 => x[i..i + 4].fill(255), 2 => x[i..i + 4].fill(0), 3 => x[i] = b"h.()]}ubae\x81R"[n(12)], _ => x[i] ^= 1 << n(8) } }
        let t = Instant::now();
        let r = match tipo {
            0 => {
                let mut z = flate2::write::ZlibEncoder::new(vec![], flate2::Compression::fast());
                std::io::Write::write_all(&mut z, &x).unwrap();
                let z = z.finish().unwrap();
                let mut v = b"RENPY RPC2".to_vec();
                for k in [1, 34, z.len() as u32, 0, 0, 0] { v.extend(k.to_le_bytes()); }
                v.extend(z);
                renpy::guion::fuente(&v).map(|f| f.texto.len())
            }
            1 => godot::guion::fuente(&x).map(|t| t.len()),
            _ => godot::escena::texto(&x).map(|t| t.texto.len()),
        };
        if let Ok(k) = r { ok += 1; mayor = mayor.max(k); }
        peor = peor.max(t.elapsed().as_secs_f64());
    }
    println!("{:7.2}s peor {:6.3}s salen {ok}/{veces} (mayor {mayor} bytes) {p}", t0.elapsed().as_secs_f64(), peor);
}
