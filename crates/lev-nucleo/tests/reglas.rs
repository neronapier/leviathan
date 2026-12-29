//! Cada simplificación debe dar el mismo valor que la expresión de partida, para cualquier entrada.
use lev_nucleo::{emular::*, func::hijos, ir::*, simple};

fn mez(x: &mut u64) -> u64 {
    *x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
const ANCHOS: [u8; 5] = [1, 8, 16, 32, 64];
const BIN: [B; 14] = [B::Add, B::Sub, B::Mul, B::And, B::Or, B::Xor, B::Shl, B::Shr, B::Sar, B::Eq, B::Ult, B::Slt, B::And, B::Xor];
fn constante(s: &mut u64, w: u8) -> u64 {
    let z = mez(s);
    masc(w) & match z % 8 { 0 => 0, 1 => 1, 2 => u64::MAX, 3 => 1 << (w - 1), 4 => !0xff, 5 => masc(w / 2), 6 => z >> 8 & 0x3f, _ => mez(s) }
}
/// Expresión al azar construida dos veces: tal cual y con las reglas.
fn azar(g: &mut Grafo, h: &mut Grafo, s: &mut u64, w: u8, prof: u32) -> (Id, Id) {
    let z = mez(s) % 12;
    if prof == 0 || z < 2 {
        if mez(s) % 3 == 0 {
            let k = constante(s, w);
            return (g.k(k, w), h.k(k, w));
        }
        let r = Reg((mez(s) % 3) as u8);
        let (a, b) = (g.reg(r), h.reg(r));
        return (g.un(U::Trunc, a, w), h.un(U::Trunc, b, w));
    }
    let p = prof - 1;
    match z {
        2 => { let (a, b) = azar(g, h, s, w, p); let o = if mez(s) % 2 == 0 { U::Not } else { U::Neg }; let o = if w == 1 { U::Not } else { o }; (g.un(o, a, w), simple::un(h, o, b, w)) }
        3 | 4 if w > 1 => {
            let c = ANCHOS[mez(s) as usize % ANCHOS.iter().position(|x| *x == w).unwrap()];
            let (a, b) = azar(g, h, s, c, p);
            let o = if mez(s) % 3 == 0 { U::Sext } else { U::Zext };
            (g.un(o, a, w), simple::un(h, o, b, w))
        }
        5 if w < 64 => {
            let c = ANCHOS[ANCHOS.iter().position(|x| *x == w).unwrap() + 1];
            let (a, b) = azar(g, h, s, c, p);
            (g.un(U::Trunc, a, w), simple::un(h, U::Trunc, b, w))
        }
        6 => {
            let ((c, d), (a, b), (x, y)) = (azar(g, h, s, 1, p), azar(g, h, s, w, p), azar(g, h, s, w, p));
            (g.si(c, a, x), simple::si(h, d, b, y))
        }
        _ => {
            let o = BIN[mez(s) as usize % BIN.len()];
            let c = if matches!(o, B::Eq | B::Ult | B::Slt) { if w != 1 { return azar(g, h, s, w, p) } ANCHOS[1 + mez(s) as usize % 4] } else { w };
            if w == 1 && matches!(o, B::Shl | B::Shr | B::Sar | B::Mul | B::Add | B::Sub) { return azar(g, h, s, w, p) }
            let (a, b) = azar(g, h, s, c, p);
            // Repetir operandos provoca las reglas que los comparan.
            let (x, y) = if mez(s) % 4 == 0 { (a, b) } else { azar(g, h, s, c, p) };
            (g.bin(o, a, x), simple::bin(h, o, b, y))
        }
    }
}
#[test]
fn las_reglas_conservan_el_valor() {
    let hilos: Vec<_> = (0..8u64).map(|t| std::thread::spawn(move || {
        let mut s = 77 + t * 1_000_003;
        let mut cambian = 0u32;
        for _ in 0..60_000 {
            let (mut g, mut h) = (Grafo::default(), Grafo::default());
            let w = ANCHOS[mez(&mut s) as usize % 5];
            let (a, b) = azar(&mut g, &mut h, &mut s, w, 5);
            assert_eq!(g.w(a), h.w(b));
            cambian += (format!("{:?}", g.n(a)) != format!("{:?}", h.n(b))) as u32;
            for _ in 0..12 {
                let mut regs = [0u64; Reg::N];
                for r in regs.iter_mut().take(3) { *r = if mez(&mut s) % 2 == 0 { constante(&mut s, 64) } else { constante(&mut s, 8) } }
                let (x, y) = (Evaluador::nuevo(&g, &regs).valor(a), Evaluador::nuevo(&h, &regs).valor(b));
                assert_eq!(x, y, "regs {:x?}\nantes {}\ndespués {}", &regs[..3], ver(&g, a), ver(&h, b));
            }
        }
        cambian
    })).collect();
    let n: u32 = hilos.into_iter().map(|h| h.join().unwrap()).sum();
    assert!(n > 10_000, "las reglas apenas se ejercitan: {n}");
}
fn ver(g: &Grafo, i: Id) -> String {
    match g.n(i) {
        Nodo::Const(c) => format!("{c:#x}:{}", g.w(i)),
        Nodo::Reg(r) => format!("r{}", r.0),
        n => format!("{}:{}({})", format!("{n:?}").split('(').nth(1).unwrap_or("").split(',').next().unwrap(), g.w(i), hijos(n).into_iter().map(|h| ver(g, h)).collect::<Vec<_>>().join(", ")),
    }
}

/// Con cada valor usado dos veces en el siguiente hay 2^n caminos: las reglas no pueden bajar por todos.
#[test]
fn los_nodos_compartidos_no_se_repiten() {
    let mut g = Grafo::default();
    let (r, k) = (g.reg(Reg(0)), g.k(0xffff, 64));
    let mut x = g.bin(B::And, r, k);
    for n in 0..200 {
        let k = g.k(0x9e37_79b9_7f4a_7c15 ^ n, 64);
        let y = g.bin(B::Mul, x, k);
        x = g.bin(if n % 2 == 0 { B::Xor } else { B::Add }, x, y);
    }
    let bajo = simple::un(&mut g, U::Trunc, x, 32);
    assert_eq!(g.w(bajo), 32);
    assert!(g.tam() < 5_000, "{}", g.tam());
}

/// Lo que se recorta con dos desplazamientos se ve como un valor corto: `(x << 48) >> 46` son sus 16 bits bajos por 4.
#[test]
fn dos_desplazamientos_recortan() {
    let mut g = Grafo::default();
    let r = g.reg(Reg(0));
    let corto = g.un(U::Trunc, r, 16);
    let corto = g.un(U::Zext, corto, 64);
    for (abajo, op, n) in [(46, B::Shl, 2), (50, B::Shr, 2)] {
        let (a, b, n) = (g.k(48, 64), g.k(abajo, 64), g.k(n, 64));
        let x = simple::bin(&mut g, B::Shl, r, a);
        let (x, y) = (simple::bin(&mut g, B::Shr, x, b), g.bin(op, corto, n));
        assert_eq!(x, y, "{}", ver(&g, x));
    }
}
