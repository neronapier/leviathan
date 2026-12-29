//! Descompresor de BC6H (alto rango, coma flotante de 16 bits).

/// Reparto de los 16 píxeles en dos grupos, uno por cada una de las 32 formas.
const FORMAS: [u16; 32] = [
    0xcccc, 0x8888, 0xeeee, 0xecc8, 0xc880, 0xfeec, 0xfec8, 0xec80, 0xc800, 0xffec, 0xfe80, 0xe800, 0xffe8, 0xff00, 0xfff0, 0xf000, 0xf710, 0x008e, 0x7100, 0x08ce, 0x008c, 0x7310, 0x3100, 0x8cce,
    0x088c, 0x3110, 0x6666, 0x366c, 0x17e8, 0x0ff0, 0x718e, 0x399c,
];
/// Píxel del segundo grupo cuyo índice ocupa un bit menos.
const ANCLAS: [u8; 32] = [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 2, 8, 2, 2, 8, 8, 15, 2, 8, 2, 2, 8, 8, 2, 2];
const PESOS3: [i32; 8] = [0, 9, 18, 27, 37, 46, 55, 64];
const PESOS4: [i32; 16] = [0, 4, 9, 13, 17, 21, 26, 30, 34, 38, 43, 47, 51, 55, 60, 64];

struct Modo {
    id: u8,
    /// Bits del primer extremo y de las diferencias en R, G y B.
    bits: u32,
    dif: [u32; 3],
    /// Los demás extremos se guardan como diferencias.
    relativo: bool,
    /// Orden de los bits: canal, extremo y bits (el primero es el de menor peso).
    orden: &'static str,
}
const MODOS: [Modo; 14] = [
    Modo { id: 0, bits: 10, dif: [5, 5, 5], relativo: true, orden: "g2:4 b2:4 b3:4 r0:0-9 g0:0-9 b0:0-9 r1:0-4 g3:4 g2:0-3 g1:0-4 b3:0 g3:0-3 b1:0-4 b3:1 b2:0-3 r2:0-4 b3:2 r3:0-4 b3:3" },
    Modo { id: 1, bits: 7, dif: [6, 6, 6], relativo: true, orden: "g2:5 g3:4 g3:5 r0:0-6 b3:0 b3:1 b2:4 g0:0-6 b2:5 b3:2 g2:4 b0:0-6 b3:3 b3:5 b3:4 r1:0-5 g2:0-3 g1:0-5 g3:0-3 b1:0-5 b2:0-3 r2:0-5 r3:0-5" },
    Modo { id: 2, bits: 11, dif: [5, 4, 4], relativo: true, orden: "r0:0-9 g0:0-9 b0:0-9 r1:0-4 r0:10 g2:0-3 g1:0-3 g0:10 b3:0 g3:0-3 b1:0-3 b0:10 b3:1 b2:0-3 r2:0-4 b3:2 r3:0-4 b3:3" },
    Modo { id: 6, bits: 11, dif: [4, 5, 4], relativo: true, orden: "r0:0-9 g0:0-9 b0:0-9 r1:0-3 r0:10 g3:4 g2:0-3 g1:0-4 g0:10 g3:0-3 b1:0-3 b0:10 b3:1 b2:0-3 r2:0-3 b3:0 b3:2 r3:0-3 g2:4 b3:3" },
    Modo { id: 10, bits: 11, dif: [4, 4, 5], relativo: true, orden: "r0:0-9 g0:0-9 b0:0-9 r1:0-3 r0:10 b2:4 g2:0-3 g1:0-3 g0:10 b3:0 g3:0-3 b1:0-4 b0:10 b2:0-3 r2:0-3 b3:1 b3:2 r3:0-3 b3:4 b3:3" },
    Modo { id: 14, bits: 9, dif: [5, 5, 5], relativo: true, orden: "r0:0-8 b2:4 g0:0-8 g2:4 b0:0-8 b3:4 r1:0-4 g3:4 g2:0-3 g1:0-4 b3:0 g3:0-3 b1:0-4 b3:1 b2:0-3 r2:0-4 b3:2 r3:0-4 b3:3" },
    Modo { id: 18, bits: 8, dif: [6, 5, 5], relativo: true, orden: "r0:0-7 g3:4 b2:4 g0:0-7 b3:2 g2:4 b0:0-7 b3:3 b3:4 r1:0-5 g2:0-3 g1:0-4 b3:0 g3:0-3 b1:0-4 b3:1 b2:0-3 r2:0-5 r3:0-5" },
    Modo { id: 22, bits: 8, dif: [5, 6, 5], relativo: true, orden: "r0:0-7 b3:0 b2:4 g0:0-7 g2:5 g2:4 b0:0-7 g3:5 b3:4 r1:0-4 g3:4 g2:0-3 g1:0-5 g3:0-3 b1:0-4 b3:1 b2:0-3 r2:0-4 b3:2 r3:0-4 b3:3" },
    Modo { id: 26, bits: 8, dif: [5, 5, 6], relativo: true, orden: "r0:0-7 b3:1 b2:4 g0:0-7 b2:5 g2:4 b0:0-7 b3:5 b3:4 r1:0-4 g3:4 g2:0-3 g1:0-4 b3:0 g3:0-3 b1:0-5 b2:0-3 r2:0-4 b3:2 r3:0-4 b3:3" },
    Modo { id: 30, bits: 6, dif: [6, 6, 6], relativo: false, orden: "r0:0-5 g3:4 b3:0 b3:1 b2:4 g0:0-5 g2:5 b2:5 b3:2 g2:4 b0:0-5 g3:5 b3:3 b3:5 b3:4 r1:0-5 g2:0-3 g1:0-5 g3:0-3 b1:0-5 b2:0-3 r2:0-5 r3:0-5" },
    Modo { id: 3, bits: 10, dif: [10, 10, 10], relativo: false, orden: "r0:0-9 g0:0-9 b0:0-9 r1:0-9 g1:0-9 b1:0-9" },
    Modo { id: 7, bits: 11, dif: [9, 9, 9], relativo: true, orden: "r0:0-9 g0:0-9 b0:0-9 r1:0-8 r0:10 g1:0-8 g0:10 b1:0-8 b0:10" },
    Modo { id: 11, bits: 12, dif: [8, 8, 8], relativo: true, orden: "r0:0-9 g0:0-9 b0:0-9 r1:0-7 r0:11-10 g1:0-7 g0:11-10 b1:0-7 b0:11-10" },
    Modo { id: 15, bits: 16, dif: [4, 4, 4], relativo: true, orden: "r0:0-9 g0:0-9 b0:0-9 r1:0-3 r0:15-10 g1:0-3 g0:15-10 b1:0-3 b0:15-10" },
];

/// Los modos con el orden ya desmenuzado: por cada bit, (extremo, canal, peso).
pub struct Tabla(Vec<(&'static Modo, Vec<(u8, u8, u8)>)>);
impl Tabla {
    pub fn nueva() -> Self {
        let uno = |m: &'static Modo| {
            let mut v = vec![];
            for t in m.orden.split(' ') {
                let b = t.as_bytes();
                let (c, e) = (match b[0] { b'r' => 0, b'g' => 1, _ => 2 }, b[1] - b'0');
                let r = &t[3..];
                let (a, z) = r.split_once('-').unwrap_or((r, r));
                let (a, z): (u8, u8) = (a.parse().unwrap_or(0), z.parse().unwrap_or(0));
                if a <= z { (a..=z).for_each(|k| v.push((e, c, k))) } else { (z..=a).rev().for_each(|k| v.push((e, c, k))) }
            }
            (m, v)
        };
        Tabla(MODOS.iter().map(uno).collect())
    }
    /// Un bloque de 16 bytes: 16 píxeles RGB en coma flotante de 16 bits.
    pub fn bloque(&self, b: &[u8; 16], signo: bool) -> [[u16; 3]; 16] {
        let v = u128::from_le_bytes(*b);
        let id = if b[0] & 3 < 2 { b[0] & 3 } else { b[0] & 31 };
        // Los modos reservados dan negro.
        let Some((m, orden)) = self.0.iter().find(|m| m.0.id == id) else { return [[0; 3]; 16] };
        let mut p = if id < 2 { 2 } else { 5 };
        let mut bits = |n: u32| {
            p += n;
            (v >> (p - n) & ((1 << n) - 1)) as i32
        };
        let mut e = [[0i32; 3]; 4];
        orden.iter().for_each(|(x, c, k)| e[*x as usize][*c as usize] |= bits(1) << k);
        let dos = m.orden.contains("r3");
        let forma = if dos { bits(5) as usize } else { 0 };
        let extender = |x: i32, n: u32| x << (32 - n) >> (32 - n);
        for c in 0..3 {
            if signo {
                e[0][c] = extender(e[0][c], m.bits);
            }
            for k in 1..4 {
                if m.relativo {
                    let x = (e[0][c] + extender(e[k][c], m.dif[c])) & ((1 << m.bits) - 1);
                    e[k][c] = if signo { extender(x, m.bits) } else { x };
                } else if signo {
                    e[k][c] = extender(e[k][c], m.bits);
                }
            }
        }
        let e = e.map(|e| e.map(|x| ampliar(x, m.bits, signo)));
        std::array::from_fn(|i| {
            let g = if dos { (FORMAS[forma] >> i & 1) as usize } else { 0 };
            let ancla = i == 0 || dos && i == ANCLAS[forma] as usize;
            let w = if dos { PESOS3[bits(3 - ancla as u32) as usize] } else { PESOS4[bits(4 - ancla as u32) as usize] };
            std::array::from_fn(|c| {
                let x = (e[g * 2][c] * (64 - w) + e[g * 2 + 1][c] * w + 32) >> 6;
                match signo {
                    false => ((x * 31) >> 6) as u16,
                    true if x < 0 => 0x8000 | ((-x * 31) >> 5) as u16,
                    true => ((x * 31) >> 5) as u16,
                }
            })
        })
    }
}
/// Lleva un extremo a 16 bits.
fn ampliar(x: i32, bits: u32, signo: bool) -> i32 {
    if signo {
        if bits >= 16 || x == 0 {
            return x;
        }
        let a = x.abs();
        let v = if a >= (1 << (bits - 1)) - 1 { 0x7fff } else { ((a << 15) + 0x4000) >> (bits - 1) };
        return if x < 0 { -v } else { v };
    }
    match x {
        _ if bits >= 15 => x,
        0 => 0,
        x if x == (1 << bits) - 1 => 0xffff,
        x => ((x << 16) + 0x8000) >> bits,
    }
}
