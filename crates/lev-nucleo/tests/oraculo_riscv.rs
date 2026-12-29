//! Contrasta la semántica de RISC-V (RV32 y RV64) con un emulador independiente: todas las palabras de 16
//! bits, palabras de 32 al azar y las de los binarios de LEV_BINARIOS_RISCV (rutas separadas por «:»).
use lev_nucleo::{emular::*, ir::*, riscv::{self, Xlen}};
use std::collections::{BTreeMap, HashMap};
use std::sync::{atomic::{AtomicU64, Ordering::Relaxed}, Mutex};
use unicorn_engine::{Arch, HookType, Mode, Prot, RegisterRISCV as V, Unicorn};

type Regs = [u64; Reg::TOTAL];
const IP: u64 = 0x2000_0000;

fn mez(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
/// Memoria inicial: función fija de la dirección.
fn byte(d: u64) -> u8 {
    mez(d >> 3).to_le_bytes()[(d & 7) as usize]
}
#[derive(Default)]
struct Mem(BTreeMap<u64, u8>);
impl Memoria for Mem {
    fn leer(&mut self, d: u64, n: u8) -> Option<u64> {
        Some((0..n as u64).rev().fold(0u64, |a, i| a << 8 | *self.0.get(&(d + i)).unwrap_or(&byte(d + i)) as u64))
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        (0..n as u64).for_each(|i| { self.0.insert(d + i, (v >> (8 * i)) as u8); });
        Some(())
    }
}

/// Sitio de los registros de prueba con el estado de coma flotante, y sus bits que se comparan.
const ESTADO: usize = Reg::TOTAL - 1;
const BITS: u64 = 0xff;
/// ¿Lee o cambia el estado de coma flotante?
fn de_estado(p: u32) -> bool {
    p & 0x7f == 0x73 && p >> 12 & 3 != 0 && matches!(p >> 20, 1..=3)
}
fn estado_inicial(r: &Regs, ptr: u8, mayor: bool) -> impl Iterator<Item = (u64, u8)> {
    let v = r[ESTADO] as u32;
    let b = if mayor { v.to_be_bytes() } else { v.to_le_bytes() };
    (0..4).map(move |i| (estado_fp(ptr) + i as u64, b[i]))
}
fn oraculo(code: &[u32], x: Xlen, regs: &Regs) -> Option<(Regs, u64, BTreeMap<u64, u8>)> {
    let modo = if x == Xlen::X32 { Mode::RISCV32 } else { Mode::RISCV64 };
    let mut u = Unicorn::new_with_data(Arch::RISCV, modo, Vec::<(u64, usize)>::new()).unwrap();
    let pag = |u: &mut Unicorn<Vec<(u64, usize)>>, d: u64| {
        let b = d & !0xfff;
        u.mem_map(b, 0x1000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x1000).map(|i| byte(b + i)).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, IP);
    let b: Vec<u8> = code.iter().flat_map(|p| p.to_le_bytes()[..riscv::largo(*p) as usize].to_vec()).collect();
    u.mem_write(IP, &b).unwrap();
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, _, d, n, _| { let a = pag(u, d); let f = d + n as u64 - 1; if f >> 12 != d >> 12 { pag(u, f); } a }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().push((d, n)); true }).unwrap();
    // Unidad de coma flotante encendida.
    let ms = u.reg_read(V::MSTATUS).unwrap();
    u.reg_write(V::MSTATUS, ms | 0x6000).unwrap();
    for i in 0..32 {
        u.reg_write(V::X0 as i32 + i as i32, regs[Reg::x(i).0 as usize]).unwrap();
        u.reg_write(V::F0 as i32 + i as i32, regs[Reg::v(i, false).0 as usize]).unwrap();
    }
    if de_estado(code[0]) { u.reg_write(V::FCSR, regs[ESTADO]).unwrap() }
    u.emu_start(IP, u64::MAX, 0, code.len()).ok()?;
    let mut s = *regs;
    for i in 0..32 {
        s[Reg::x(i).0 as usize] = u.reg_read(V::X0 as i32 + i as i32).unwrap() & if x == Xlen::X32 { 0xffff_ffff } else { u64::MAX };
        s[Reg::v(i, false).0 as usize] = u.reg_read(V::F0 as i32 + i as i32).unwrap();
    }
    // Unicorn no pone a uno los 32 bits altos al dar un f32, como pide la especificación; sus cargas sí.
    let p = code[0];
    if matches!(p & 0x7f, 0x43 | 0x47 | 0x4b | 0x4f | 0x53) && p >> 25 & 3 == 0 && (p & 0x7f != 0x53 || !matches!(p >> 27, 0x14 | 0x18 | 0x1c)) {
        s[Reg::v((p >> 7 & 31) as u8, false).0 as usize] |= 0xffff_ffff << 32;
    }
    let pc = u.reg_read(V::PC).unwrap() & if x == Xlen::X32 { 0xffff_ffff } else { u64::MAX };
    let mut m = BTreeMap::new();
    for (d, n) in u.get_data().clone() {
        let mut b = vec![0; n];
        u.mem_read(d, &mut b).unwrap();
        m.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
    }
    if de_estado(p) {
        let mut r = [0; Reg::TOTAL];
        r[ESTADO] = u.reg_read(V::FCSR).unwrap() & BITS;
        m.extend(estado_inicial(&r, if x == Xlen::X32 { 32 } else { 64 }, false));
    }
    Some((s, pc, m))
}

fn es_f32(p: u32) -> bool {
    // Origen de 32 bits: aritmética .S y FCVT.D.S.
    matches!(p & 0x7f, 0x43 | 0x47 | 0x4b | 0x4f | 0x53) && (p >> 25 & 3 == 0 || p >> 25 == 0x21)
}

fn registros(p: u32, x: Xlen, s: u64) -> Regs {
    const F: [f64; 22] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994,
        2147483648.0, -2147483648.0, 4294967295.5, 9223372036854775808.0, -9223372036854775808.0, 18446744073709551616.0, 1e-310, f64::NAN, -2.5, 16777217.0];
    let mut r = [0u64; Reg::TOTAL];
    r[ESTADO] = mez(s ^ 5) & BITS;
    for i in 0..32u8 {
        let z = mez(s ^ (i as u64) << 40);
        let v = match z % 6 {
            0 => z >> 58,
            1 => (z >> 58).wrapping_neg(),
            2 => 1 << (z >> 58),
            3 => [0, 0x8000_0000, 1 << 63, u64::MAX, 0xffff_ffff, 0x7fff_ffff, 0xffff_ffff_8000_0000][(z >> 8) as usize % 7],
            _ => mez(z),
        };
        r[Reg::x(i).0 as usize] = if i == 0 { 0 } else if x == Xlen::X32 { v & 0xffff_ffff } else { v };
        let z = mez(z ^ 9);
        r[Reg::v(i, false).0 as usize] = if es_f32(p) {
            // Unicorn no comprueba los 32 bits altos al leer: aquí siempre están bien, y aparte se prueba lo demás.
            0xffff_ffff << 32 | match z % 5 { 0..=2 => (F[(z >> 8) as usize % 22] as f32).to_bits() as u64, 3 => (z >> 8 & 0x7f_ffff) | [0, 0x7f80_0000, 0xff80_0000][(z >> 40) as usize % 3], _ => mez(z) >> 32 }
        } else {
            match z % 5 { 0..=2 => F[(z >> 8) as usize % 22].to_bits(), 3 => (z >> 12) | [0, 0x7ff << 52, 0xfff << 52][(z >> 8) as usize % 3], _ => mez(z) }
        };
    }
    // Las bases posibles apuntan a memoria válida; las atómicas exigen alineación.
    let base = |k: u64| 0x4000_0000 + (mez(s ^ k << 50) & 0xfff_fff0);
    let al = p & 0x7f == 0x2f;
    let mut pon = |n: u32, v: u64| if n != 0 { r[Reg::x(n as u8).0 as usize] = v };
    if p & 3 == 3 {
        if matches!(p & 0x7f, 3 | 7 | 0x23 | 0x27 | 0x2f | 0x67) {
            pon(p >> 15 & 31, base(1) + if al || p & 0x7f == 0x67 { 0 } else { s >> 9 & 7 });
        }
    } else {
        pon(2, base(1));
        match (p & 3, p >> 13 & 7) {
            (0, 1..) => pon((p >> 7 & 7) + 8, base(2) + (s >> 9 & 7)),
            (2, 4) => if p >> 2 & 31 == 0 { pon(p >> 7 & 31, base(2)) },
            _ => {}
        }
    }
    r
}

fn forma(p: u32) -> u32 {
    if p & 3 != 3 {
        return match (p & 3, p >> 13 & 7) { (1, 4) => p & 0xfc63, (2, 4) => p & 0xf003 | (p >> 2 & 31 == 0) as u32 * 4, _ => p & 0xe003 };
    }
    match p & 0x7f {
        0x37 | 0x17 | 0x6f => p & 0x7f,
        0x33 | 0x3b | 0x2f => p & 0xfe00_707f,
        0x53 if matches!(p >> 27, 8 | 0x18 | 0x1a | 0x1c | 0x1e | 0xb) => p & 0xfff0_707f,
        0x53 => p & 0xfe00_707f,
        0x43 | 0x47 | 0x4b | 0x4f => p & 0x0600_707f,
        0x13 | 0x1b if p >> 12 & 3 == 1 => p & 0xfc00_707f,
        0x73 => p,
        _ => p & 0x707f,
    }
}

fn nan_igual(a: u64, b: u64) -> bool {
    let d = f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan();
    let f = |a: u64| a >> 32 == 0xffff_ffff && f32::from_bits(a as u32).is_nan();
    if a >> 32 == 0xffff_ffff && b >> 32 == 0xffff_ffff { a == b || f(a) && f(b) } else { a == b || d }
}

fn propio(code: &[u32], x: Xlen, r0: &Regs) -> Option<(Regs, u64, BTreeMap<u64, u8>)> {
    let (mut r, mut m, mut pc) = (*r0, Mem::default(), IP);
    if de_estado(code[0]) { m.0.extend(estado_inicial(r0, if x == Xlen::X32 { 32 } else { 64 }, false)) }
    let mut aqui = IP;
    for p in code {
        let mut g = Grafo::default();
        let pasos = riscv::traducir(&mut g, aqui, *p, x).unwrap();
        aqui += riscv::largo(*p) as u64;
        pc = match paso(&g, &pasos[0], &mut r, &mut m, 0)? {
            Siguiente::Ir(d) => d.0,
            Siguiente::Llama { a, .. } | Siguiente::Retorna(a) => a,
        };
    }
    Some((r, pc, m.0))
}

fn compara(code: &[u32], x: Xlen, r0: &Regs) -> Option<String> {
    // Solo la aritmética puede diferir en la carga útil de un NaN; mínimo, máximo y movimientos, no.
    let p = code[0];
    let aritmetica = matches!(p & 0x7f, 0x43 | 0x47 | 0x4b | 0x4f) || p & 0x7f == 0x53 && matches!(p >> 27, 0..=3 | 8 | 0xb);
    match (propio(code, x, r0), oraculo(code, x, r0)) {
        (None, None) => None,
        (Some((r, pc, m)), Some((q, qpc, qm))) => {
            let mut e = vec![];
            for i in 64..160 {
                if r[i] != q[i] && !(aritmetica && i >= 96 && nan_igual(r[i], q[i])) {
                    e.push(format!("r{i}: {:x} frente a {:x}", r[i], q[i]));
                }
            }
            for d in m.keys().chain(qm.keys()) {
                let (a, b) = (m.get(d).copied().unwrap_or(byte(*d)), qm.get(d).copied().unwrap_or(byte(*d)));
                if a != b {
                    e.push(format!("[{d:x}]: {a:x} frente a {b:x}"));
                }
            }
            if pc != qpc {
                e.push(format!("destino {pc:x} frente a {qpc:x}"));
            }
            (!e.is_empty()).then(|| e.join("; "))
        }
        (a, b) => Some(format!("falla solo en uno: propio {}, oráculo {}", a.is_none(), b.is_none())),
    }
}

fn al_azar(i: u64) -> u32 {
    const OPS: [u32; 21] = [0x37, 0x17, 0x6f, 0x67, 0x63, 3, 0x23, 7, 0x27, 0x13, 0x1b, 0x33, 0x3b, 0x0f, 0x2f, 0x43, 0x47, 0x4b, 0x4f, 0x53, 0x53];
    let (z, y) = (mez(i), mez(mez(i)));
    let mut p = z as u32 & !0x7f | if y % 50 == 0 { z as u32 & 0x7f | 3 } else { OPS[(y >> 8) as usize % 21] };
    // Los campos de función, casi siempre entre los usuales.
    if y >> 20 & 7 != 0 && matches!(p & 0x7f, 0x13 | 0x1b | 0x33 | 0x3b) {
        p = p & 0x01ff_ffff | [0, 1, 0x20][(y >> 24) as usize % 3] << 25;
    }
    if p & 0x7f == 0x53 && y >> 28 & 3 != 0 {
        p = p & !(1 << 26 | 0x1c << 20);
    }
    if y >> 32 & 1 == 0 && matches!(p & 0x7f, 0x43 | 0x47 | 0x4b | 0x4f | 0x53) {
        p &= !(7 << 12);
    }
    p
}

fn codigo(ruta: &str) -> (Xlen, Vec<u32>) {
    use object::{Object, ObjectSection};
    let b = std::fs::read(ruta).unwrap();
    let o = object::File::parse(&*b).unwrap();
    let mut v = vec![];
    for s in o.sections().filter(|s| s.kind() == object::SectionKind::Text) {
        let d = s.data().unwrap();
        let mut k = 0;
        while k + 2 <= d.len() {
            let w = |k: usize| d.get(k..k + 2).map_or(0, |x| u16::from_le_bytes([x[0], x[1]]) as u32);
            let p = w(k) | w(k + 2) << 16;
            let n = riscv::largo(p);
            v.push(if n == 2 { p & 0xffff } else { p });
            k += n as usize;
        }
    }
    (if o.is_64() { Xlen::X64 } else { Xlen::X32 }, v)
}

#[test]
fn semantica_igual_al_oraculo() {
    let var = |n: &str, d: usize| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let por_forma = var("LEV_CASOS", 24);
    let mut formas: HashMap<(bool, u32), Vec<u32>> = HashMap::new();
    let mut huecos: HashMap<(bool, u32), u32> = HashMap::new();
    let traduce = |x: Xlen, p: u32| riscv::traducir(&mut Grafo::default(), IP, p, x).map(|_| ());
    for a in std::env::var("LEV_BINARIOS_RISCV").unwrap_or_default().split(':').filter(|a| !a.is_empty()) {
        let (x, ps) = codigo(a);
        let mut sin: HashMap<(&str, u32), u64> = HashMap::new();
        for p in &ps {
            match traduce(x, *p) {
                Err(e) => *sin.entry((e.1, forma(*p))).or_default() += 1,
                Ok(_) => {
                    let v = formas.entry((x == Xlen::X64, forma(*p))).or_default();
                    if v.len() < por_forma / 2 && !v.contains(p) {
                        v.push(*p);
                    }
                }
            }
        }
        let faltan: u64 = sin.values().sum();
        println!("{}: {} instrucciones, sin semántica {faltan} ({:.3} %)", a.rsplit('/').next().unwrap(), ps.len(), 100.0 * faltan as f64 / ps.len() as f64);
        let mut s: Vec<_> = sin.into_iter().collect();
        s.sort_by_key(|x| std::cmp::Reverse((x.1, x.0)));
        for ((m, f), n) in s.iter().take(var("LEV_LISTA", 6)) {
            println!("    {n} {f:08x} {m}");
        }
    }
    let reales = formas.len();
    for x in [Xlen::X32, Xlen::X64] {
        // Las cortas se recorren en un orden barajado, para que cada forma tenga casos variados.
        let cortas = (0..0x1_0000u32).map(|c| c.wrapping_mul(0x9e37) & 0xffff).filter(|c| c & 3 != 3);
        for p in cortas.chain((0..var("LEV_AZAR", 1_000_000) as u64).map(al_azar)) {
            match traduce(x, p) {
                Ok(_) => {
                    let v = formas.entry((x == Xlen::X64, forma(p))).or_default();
                    if v.len() < por_forma {
                        v.push(p);
                    }
                }
                Err(e) if e.1 == "sin asignar" => { huecos.entry((x == Xlen::X64, forma(p))).or_insert(p); }
                Err(_) => {}
            }
        }
    }
    println!("{} formas, {reales} de ellas en los binarios", formas.len());
    let lista: Vec<_> = formas.iter().flat_map(|(k, v)| v.iter().map(|p| (k.0, *p))).collect();
    let huecos: Vec<_> = huecos.iter().map(|(k, p)| (k.0, *p)).collect();
    let fallos = Mutex::new(BTreeMap::<(bool, u32), (u32, String)>::new());
    let (hechos, sig, admite) = (AtomicU64::new(0), AtomicU64::new(0), Mutex::new(vec![]));
    std::thread::scope(|sc| {
        for _ in 0..12 {
            sc.spawn(|| loop {
                let i = sig.fetch_add(1, Relaxed) as usize;
                let xl = |b| if b { Xlen::X64 } else { Xlen::X32 };
                if let Some((l, p)) = lista.get(i) {
                    for k in 0..24u64 {
                        let r = registros(*p, xl(*l), mez(k ^ (*p as u64) << 8));
                        // FMIN y FMAX con un NaN no callado: Unicorn sigue la versión 2.2, que daba NaN.
                        let nan_malo = |n: u32| { let v = r[Reg::v((*p >> n & 31) as u8, false).0 as usize]; if es_f32(*p) { v as u32 & 0x7fff_ffff > 0x7f80_0000 && v & 1 << 22 == 0 } else { v & !(1 << 63) > 0x7ff << 52 && v & 1 << 51 == 0 } };
                        if p & 0x7f == 0x53 && p >> 27 == 5 && (nan_malo(15) || nan_malo(20)) {
                            continue;
                        }
                        // Con base x0 la dirección cae en los extremos del espacio, donde Unicorn no puede poner memoria.
                        if p & 3 == 3 && matches!(p & 0x7f, 3 | 7 | 0x23 | 0x27 | 0x2f | 0x67) && p >> 15 & 31 == 0 {
                            continue;
                        }
                        hechos.fetch_add(1, Relaxed);
                        if let Some(e) = compara(&[*p], xl(*l), &r) {
                            fallos.lock().unwrap().entry((*l, forma(*p))).or_insert((0, format!("[{p:08x}] {e}"))).0 += 1;
                        }
                    }
                } else if let Some((l, p)) = huecos.get(i - lista.len()) {
                    if oraculo(&[*p], xl(*l), &registros(*p, xl(*l), 3)).is_some() {
                        admite.lock().unwrap().push((*l, *p));
                    }
                } else {
                    break;
                }
            });
        }
    });
    let mut a = admite.into_inner().unwrap();
    a.sort();
    println!("{} de {} formas «sin asignar» que el oráculo sí ejecuta: {:08x?}", a.len(), huecos.len(), &a[..a.len().min(60)]);
    let f = fallos.into_inner().unwrap();
    for ((l, k), (n, e)) in f.iter().take(60) {
        println!("{} {k:08x} x{n}: {}", if *l { 64 } else { 32 }, e.chars().take(230).collect::<String>());
    }
    println!("{} ejecuciones, {} formas con diferencias", hechos.load(Relaxed), f.len());
    assert!(f.is_empty());
}

#[test]
fn reservas_en_pareja() {
    for (x, f3) in [(Xlen::X32, 2), (Xlen::X64, 2), (Xlen::X64, 3)] {
        let lr = 2 << 27 | 10 << 15 | f3 << 12 | 11 << 7 | 0x2f;
        let sc = |rs1: u32| 3 << 27 | 12 << 20 | rs1 << 15 | f3 << 12 | 13 << 7 | 0x2f;
        for s in 0..64 {
            let mut r = registros(lr, x, mez(s));
            r[Reg::x(14).0 as usize] = 0x5000_0000;
            for c in [vec![lr, sc(10)], vec![lr, sc(14)], vec![lr, sc(10), sc(10)], vec![lr, 0x0000_0013, sc(10)]] {
                assert_eq!(compara(&c, x, &r), None, "{c:08x?}");
            }
        }
    }
}

/// Lo que Unicorn no sigue de la especificación vigente: un f32 mal guardado se lee como el NaN canónico, y
/// FMIN y FMAX dan el número aunque el otro sea un NaN no callado.
#[test]
fn nan_segun_la_especificacion() {
    let (malo, canon) = (0x1234_5678_3f80_0000u64, 0xffff_ffff_7fc0_0000u64);
    let r = |a: u64, b: u64| { let mut r = [0; Reg::TOTAL]; r[Reg::v(1, false).0 as usize] = a; r[Reg::v(2, false).0 as usize] = b; r };
    let f = |p: u32, a: u64, b: u64| propio(&[p], Xlen::X64, &r(a, b)).unwrap().0;
    let (v3, x3) = (Reg::v(3, false).0 as usize, Reg::x(3).0 as usize);
    let uno = 0xffff_ffff_3f80_0000u64;
    for p in 0..0x80u32 {
        for f3 in 0..3 {
            let p = p << 25 | 2 << 20 | 1 << 15 | f3 << 12 | 3 << 7 | 0x53;
            if p >> 25 & 3 == 0 && !matches!(p >> 27, 0x1c) && riscv::traducir(&mut Grafo::default(), IP, p, Xlen::X64).is_ok() {
                let (a, b) = (f(p, malo, uno), f(p, canon, uno));
                assert!(a[v3] == b[v3] || nan_igual(a[v3], b[v3]), "{p:08x}");
                assert_eq!(a[x3], b[x3], "{p:08x}");
            }
        }
    }
    let snan = 0xffff_ffff_7f80_0001u64;
    for f3 in 0..2 {
        let p = 5 << 27 | 2 << 20 | 1 << 15 | f3 << 12 | 3 << 7 | 0x53;
        assert_eq!(f(p, snan, uno)[v3], uno);
        assert_eq!(f(p, uno, snan)[v3], uno);
        assert_eq!(f(p, snan, snan)[v3], canon);
    }
}

/// fcsr, frm y fflags, de todas las formas.
#[test]
fn estado_de_coma_flotante() {
    for i in 0..6000u64 {
        let p = (mez(i) as u32 & 0xf_ff80) | [1, 2, 3, 5, 6, 7][i as usize % 6] << 12 | (1 + i as u32 / 6 % 3) << 20 | 0x73;
        let p = if i % 5 == 0 { p & !0xf_8000 } else { p };
        for x in [Xlen::X32, Xlen::X64] {
            assert_eq!(compara(&[p], x, &registros(p, x, mez(i ^ 0x55))), None, "{p:08x} {x:?}");
        }
    }
}

/// Ninguna palabra puede provocar un `panic`.
#[test]
fn cualquier_palabra() {
    for i in 0..2_000_000u64 {
        for x in [Xlen::X32, Xlen::X64] {
            let _ = riscv::traducir(&mut Grafo::default(), if i % 3 == 0 { u64::MAX - 1 } else { mez(i) }, mez(i ^ 0x77) as u32, x);
        }
    }
}
