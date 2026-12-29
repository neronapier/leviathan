use std::time::Instant;
fn main() {
    let mut a = std::env::args().skip(1);
    let veces: u64 = a.next().unwrap().parse().unwrap();
    std::panic::set_hook(Box::new(|i| eprintln!("PANICO {}", i.location().unwrap())));
    for p in a {
        let b = std::fs::read(&p).unwrap();
        let (mut s, mut ok, mut peor, t0) = (0x9e3779b97f4a7c15u64, 0, 0.0f64, Instant::now());
        let mut n = |t: usize| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s % t.max(1) as u64) as usize };
        for _ in 0..veces {
            let mut v = b.clone();
            if n(4) == 0 { v.truncate(n(b.len() + 1)); }
            let z = if n(2) == 0 { v.len().min(512) } else { v.len() };
            for _ in 0..1 + n(8) { if z < 4 { break; } let i = n(z - 3); match n(4) { 0 => v[i] = n(256) as u8, 1 => v[i..i + 4].fill(255), 2 => v[i..i + 4].fill(0), _ => v[i] ^= 1 << n(8) } }
            let t = Instant::now();
            ok += lev_recursos::interpretar(&v).is_ok() as u32;
            peor = peor.max(t.elapsed().as_secs_f64());
        }
        println!("{:7.2}s peor {:6.3}s ok {ok}/{veces} {p}", t0.elapsed().as_secs_f64(), peor);
    }
}
