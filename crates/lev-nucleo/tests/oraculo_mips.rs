//! Contrasta la semántica de MIPS32 y MIPS64 (versión 2, los dos órdenes de bytes) con un emulador
//! independiente: palabras al azar y las de los binarios de LEV_BINARIOS_MIPS (rutas separadas por «:»).
use lev_nucleo::{emular::*, ir::*, mips::{self, Modo}};
use std::collections::{BTreeMap, HashMap};
use std::sync::{atomic::{AtomicU64, Ordering::Relaxed}, Mutex};
use unicorn_engine::{Arch, HookType, MemType, Mips32CpuModel, Mips64CpuModel, Mode, Prot, RegisterMIPS as V, TlbType, Unicorn};

type Regs = [u64; Reg::TOTAL];
type Res = Option<(Regs, u64, BTreeMap<u64, u8>)>;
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
struct Mem(BTreeMap<u64, u8>, bool);
impl Memoria for Mem {
    fn leer(&mut self, d: u64, n: u8) -> Option<u64> {
        let v = |a: u64, i: u64| a << 8 | *self.0.get(&(d.wrapping_add(i))).unwrap_or(&byte(d.wrapping_add(i))) as u64;
        Some(if self.1 { (0..n as u64).fold(0, v) } else { (0..n as u64).rev().fold(0, v) })
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        (0..n as u64).for_each(|i| { self.0.insert(d.wrapping_add(i), (v >> (8 * if self.1 { n as u64 - 1 - i } else { i })) as u8); });
        Some(())
    }
}

/// Los modos que se prueban: 32 bits con registros reales de 32 y de 64, y 64 bits.
const fn m(x64: bool, mayor: bool, fr: bool, nan2008: bool) -> Modo { Modo { x64, mayor, fr, nan2008 } }
const MODOS: [Modo; 6] =
    [m(false, true, false, false), m(false, false, false, false), m(false, false, true, true), m(false, true, true, true), m(true, true, true, false), m(true, false, true, false)];
fn bytes(c: &[u32], m: Modo) -> Vec<u8> {
    c.iter().flat_map(|p| if m.mayor { p.to_be_bytes() } else { p.to_le_bytes() }).collect()
}

/// Con registros reales de 32 bits, el impar es la mitad alta del par.
fn de_real(r: &Regs, i: u8, m: Modo) -> u64 {
    if m.fr { r[Reg::v(i, false).0 as usize] } else { r[Reg::v(i & !1, false).0 as usize] >> (32 * (i & 1)) & 0xffff_ffff }
}

/// Un salto acaba al llegar a la primera instrucción de fuera.
/// Sitio de los registros de prueba con el estado de coma flotante, y sus bits que se comparan.
const ESTADO: usize = Reg::TOTAL - 1;
const BITS: u64 = 0x0101_f07f;
/// ¿Lee o cambia el estado de coma flotante?
fn de_estado(c: &[u32]) -> bool {
    c.len() == 1 && c[0] >> 26 == 0x11 && matches!(c[0] >> 21 & 31, 2 | 6)
}
fn estado_inicial(r: &Regs, ptr: u8, mayor: bool) -> impl Iterator<Item = (u64, u8)> {
    let v = r[ESTADO] as u32;
    let b = if mayor { v.to_be_bytes() } else { v.to_le_bytes() };
    (0..4).map(move |i| (estado_fp(ptr) + i as u64, b[i]))
}
fn oraculo(c: &[u32], m: Modo, regs: &Regs) -> Res {
    let modo = if m.x64 { Mode::MIPS64 } else { Mode::MIPS32 } | if m.mayor { Mode::BIG_ENDIAN } else { Mode::LITTLE_ENDIAN };
    let mut u = Unicorn::new_with_data(Arch::MIPS, modo, (Vec::<(u64, usize)>::new(), None)).unwrap();
    u.ctl_set_cpu_model(if m.x64 { Mips64CpuModel::MIPS64R2_GENERIC as i32 } else if m.nan2008 { Mips32CpuModel::P5600 as i32 } else { Mips32CpuModel::Model_74KF as i32 }).unwrap();
    // Direcciones tal cual, sin la unidad de memoria del modelo.
    u.ctl_set_tlb_type(TlbType::VIRTUAL).unwrap();
    let pag = |u: &mut Unicorn<(Vec<(u64, usize)>, Option<u64>)>, d: u64, nops: bool| {
        let b = d & !0xfff;
        u.mem_map(b, 0x1000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x1000).map(|i| if nops { 0 } else { byte(b + i) }).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, IP, true);
    u.mem_write(IP, &bytes(c, m)).unwrap();
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, t, d, n, _| { let e = t == MemType::FETCH_UNMAPPED; let a = pag(u, d, e); let f = d.wrapping_add(n as u64 - 1); if f >> 12 != d >> 12 { pag(u, f, e); } a }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().0.push((d, n)); true }).unwrap();
    let st = u.reg_read(V::CP0_STATUS).unwrap() & 0xffff_ffff & !(1 << 26);
    u.reg_write(V::CP0_STATUS, st | 1 << 29 | (m.fr as u64) << 26 | (m.x64 as u64) * 0xe0).unwrap();
    let cc = |i: u32| if i == 0 { 23 } else { 24 + i };
    let fs = u.reg_read(V::FCSR).unwrap();
    u.reg_write(V::FCSR, (0..8).fold(if de_estado(c) { fs & 0xc_0000 | regs[ESTADO] } else { fs }, |a, i| a | regs[mips::fcc(i).0 as usize] << cc(i))).unwrap();
    for i in 0..32 {
        u.reg_write(V::ZERO as i32 + i as i32, regs[Reg::x(i).0 as usize]).unwrap();
        u.reg_write(V::F0 as i32 + i as i32, de_real(regs, i, m)).unwrap();
    }
    u.reg_write(V::HI, regs[mips::HI.0 as usize]).unwrap();
    u.reg_write(V::LO, regs[mips::LO.0 as usize]).unwrap();
    u.reg_write(V::CP0_USERLOCAL, regs[Reg::TPIDR.0 as usize]).unwrap();
    if c.len() == 2 {
        u.add_code_hook(1, 0, |u, d, _| if !(IP..IP + 8).contains(&d) { u.get_data_mut().1.get_or_insert(d); u.emu_stop().unwrap(); }).unwrap();
    }
    u.emu_start(IP, 0xffff_fff0, 0, if c.len() == 2 { 4 } else { 1 }).ok()?;
    let w = if m.x64 { u64::MAX } else { 0xffff_ffff };
    let mut s = *regs;
    for i in 0..32 {
        s[Reg::x(i).0 as usize] = u.reg_read(V::ZERO as i32 + i as i32).unwrap() & w;
        let v = u.reg_read(V::F0 as i32 + i as i32).unwrap();
        let r = &mut s[Reg::v(if m.fr { i } else { i & !1 }, false).0 as usize];
        *r = if m.fr { v } else if i & 1 == 0 { v & 0xffff_ffff } else { *r | v << 32 };
    }
    s[mips::HI.0 as usize] = u.reg_read(V::HI).unwrap() & w;
    s[mips::LO.0 as usize] = u.reg_read(V::LO).unwrap() & w;
    let fs = u.reg_read(V::FCSR).unwrap();
    for i in 0..8 {
        s[mips::fcc(i).0 as usize] = fs >> cc(i) & 1;
    }
    let pc = if c.len() == 2 { u.get_data().1? } else { u.reg_read(V::PC).unwrap() } & w;
    let mut mm = BTreeMap::new();
    for (d, n) in u.get_data().0.clone() {
        let mut b = vec![0; n];
        u.mem_read(d, &mut b).ok()?;
        mm.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
    }
    if de_estado(c) {
        let mut r = [0; Reg::TOTAL];
        r[ESTADO] = fs & 0x0103_ffff;
        mm.extend(estado_inicial(&r, if m.x64 { 64 } else { 32 }, m.mayor));
    }
    Some((s, pc, mm))
}

fn propio(c: &[u32], m: Modo, r0: &Regs, ind: u64) -> Res {
    let (mut r, mut mem) = (*r0, Mem(BTreeMap::new(), m.mayor));
    if de_estado(c) { mem.0.extend(estado_inicial(r0, if m.x64 { 64 } else { 32 }, m.mayor)) }
    let mut g = Grafo::default();
    let pasos = mips::traducir(&mut g, IP, &bytes(c, m), m).unwrap();
    let mut k = 0;
    let pc = loop {
        match paso(&g, &pasos[k], &mut r, &mut mem, ind)? {
            Siguiente::Ir(d) if d.1 != 0 => { assert!(d.0 == IP && d.1 as usize > k); k = d.1 as usize }
            Siguiente::Ir(d) => break d.0,
            Siguiente::Llama { a, .. } | Siguiente::Retorna(a) => break a,
        }
    };
    Some((r, pc, mem.0))
}

/// Aritmética real, que puede dar un NaN de carga libre.
fn real(p: u32) -> bool {
    p >> 26 == 0x13 && p & 63 >= 32 || p >> 26 == 0x11 && p >> 21 & 31 >= 16 && matches!(p & 63, 0..=4 | 32 | 33)
}
fn nan_igual(a: u64, b: u64) -> bool {
    let f = |a: u32, b: u32| a == b || f32::from_bits(a).is_nan() && f32::from_bits(b).is_nan();
    f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan() || f(a as u32, b as u32) && f((a >> 32) as u32, (b >> 32) as u32)
}

fn compara(c: &[u32], m: Modo, r0: &Regs) -> Option<String> {
    let real = c.iter().any(|p| real(*p));
    let (p, p1) = (propio(c, m, r0, 0), propio(c, m, r0, u64::MAX));
    // Si la ranura usa como base el registro del salto, el destino sería una página de datos.
    if c.len() == 2 && c[0] >> 26 == 0 && (c[0] ^ c[1]) >> 21 & 31 == 0 && c[1] >> 26 >= 0x13 {
        return None;
    }
    if c.len() == 2 && p.as_ref().is_some_and(|x| (IP..IP + 8).contains(&x.1) || x.1 & 3 != 0) {
        return None;
    }
    // Poner a la vez una causa y su habilitación, o la causa «no implementada», es una excepción: aquí se supone que no hay.
    if de_estado(c) && c[0] >> 21 & 31 == 6 {
        let v = p.as_ref().map_or(0, |x| (0..4).rev().fold(0, |a, i| a << 8 | x.2[&(estado_fp(if m.x64 { 64 } else { 32 }) + if m.mayor { 3 - i } else { i })] as u32));
        if v >> 12 & (v >> 7 | 0x20) & 0x3f != 0 { return None }
    }
    match (p, p1, oraculo(c, m, r0)) {
        (None, _, None) => None,
        (Some((r, pc, mm)), Some((r1, ..)), Some((q, qpc, qm))) => {
            let mut e = vec![];
            for i in (64..184).filter(|i| !(162..176).contains(i)) {
                let sabe = !(r[i] ^ r1[i]);
                if (r[i] ^ q[i]) & sabe != 0 && !(real && (96..160).contains(&i) && nan_igual(r[i] & sabe, q[i] & sabe)) {
                    e.push(format!("r{i}: {:x} frente a {:x}", r[i], q[i]));
                }
            }
            for d in mm.keys().chain(qm.keys()) {
                let (a, b) = (mm.get(d).copied().unwrap_or(byte(*d)), qm.get(d).copied().unwrap_or(byte(*d)));
                if a != b {
                    e.push(format!("[{d:x}]: {a:x} frente a {b:x}"));
                }
            }
            if pc != qpc {
                e.push(format!("destino {pc:x} frente a {qpc:x}"));
            }
            (!e.is_empty()).then(|| e.join("; "))
        }
        (a, _, b) => Some(format!("falla solo en uno: propio {}, oráculo {}", a.is_none(), b.is_none())),
    }
}

fn registros(c: &[u32], m: Modo, s: u64) -> Regs {
    const F: [f64; 22] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994,
        2147483648.0, -2147483648.0, 2147483647.5, 9223372036854775808.0, -9223372036854775808.0, -2147483649.0, 1e-310, f64::NAN, -2.5, 16777217.0];
    let mut r = [0u64; Reg::TOTAL];
    r[ESTADO] = mez(s ^ 5) & BITS & !3;
    let w = if m.x64 { u64::MAX } else { 0xffff_ffff };
    // Las operaciones de 32 bits exigen registros con el signo extendido.
    let general = |z: u64| {
        let v = match z % 7 {
            0 => z >> 58,
            1 => (z >> 58).wrapping_neg(),
            2 => 1 << (z >> 58),
            3 => [0, 0x8000_0000, 1 << 63, u64::MAX, 0xffff_ffff, 0x7fff_ffff, 0xffff_ffff_8000_0000][(z >> 8) as usize % 7],
            _ => mez(z),
        };
        (if z >> 50 & 1 == 0 { v as i32 as u64 } else { v }) & w
    };
    for i in 1..32u8 {
        r[Reg::x(i).0 as usize] = general(mez(s ^ (i as u64) << 40));
    }
    (r[mips::HI.0 as usize], r[mips::LO.0 as usize], r[Reg::TPIDR.0 as usize]) = (general(mez(s ^ 77)), general(mez(s ^ 78)), general(mez(s ^ 79)));
    for i in 0..32u8 {
        let z = mez(s ^ 0x55 ^ (i as u64) << 41);
        let f = |z: u64| match z % 4 { 0 | 1 => (F[(z >> 8) as usize % 22] as f32).to_bits() as u64, 2 => (z >> 8 & 0x80ff_ffff) | [0, 0x7f80_0000, 0x3f80_0000][(z >> 40) as usize % 3], _ => mez(z) >> 32 };
        // Con registros de 32 bits, la pareja comparte la elección para que también salgan f64 con sentido.
        let par = mez(s ^ 0x66 ^ (i as u64 / 2) << 42);
        let v = if m.fr {
            if z & 1 == 0 { F[(z >> 8) as usize % 22].to_bits() } else { f(mez(z)) | f(mez(z ^ 1)) << 32 }
        } else if par & 1 == 0 {
            F[(par >> 8) as usize % 22].to_bits() >> (32 * (i & 1)) & 0xffff_ffff
        } else {
            f(mez(z))
        };
        if m.fr || i & 1 == 0 { r[Reg::v(i, false).0 as usize] = v } else { r[Reg::v(i - 1, false).0 as usize] |= v << 32 }
    }
    for i in 0..8 {
        r[mips::fcc(i).0 as usize] = mez(s) >> i & 1;
    }
    // El manual deja sin definir las operaciones de 32 bits con registros sin el signo extendido.
    for p in c.iter().filter(|_| m.x64) {
        let f = p & 63;
        if match p >> 26 { 0 => matches!(f, 2 | 3 | 6 | 7 | 0x18..=0x1b | 0x20..=0x23), 8 | 9 => true, 0x1c => f < 0x24, 0x1f => matches!(f, 0 | 4 | 0x20), _ => false } {
            for n in [p >> 21 & 31, p >> 16 & 31] {
                let x = &mut r[Reg::x(n as u8).0 as usize];
                *x = *x as i32 as u64;
            }
            if p >> 26 == 0x1c {
                for x in [mips::HI, mips::LO] {
                    r[x.0 as usize] = r[x.0 as usize] as i32 as u64;
                }
            }
        }
    }
    let base = |k: u64| 0x4000_0000 + (mez(s ^ k << 50) & 0xfff_fff0);
    for p in c {
        let (rs, rt) = (p >> 21 & 31, p >> 16 & 31);
        let mut pon = |n: u32, v: u64| if n != 0 { r[Reg::x(n as u8).0 as usize] = v };
        match p >> 26 {
            0 if matches!(p & 63, 8 | 9) => pon(rs, base(3)),
            0x13 if p & 63 < 32 => { pon(rt, mez(s) & 0xf8); pon(rs, base(2)) }
            // El desplazamiento puede no ser múltiplo del ancho: la base lo compensa, salvo en las parciales.
            o @ (0x1a | 0x1b | 0x20..=0x3f) => pon(rs, base(2) - if matches!(o, 0x1a | 0x1b | 0x22 | 0x26 | 0x2a | 0x2c..=0x2e) { mez(s) & 7 } else { *p as i16 as i64 as u64 & 7 } & w),
            _ => {}
        }
    }
    r
}

fn forma(p: u32) -> u32 {
    match p >> 26 {
        0 => p & 0xfc00_003f | if p & 63 < 8 { p & 0x0020_0040 } else { 0 },
        1 => p & 0xfc1f_0000,
        0x11 if p >> 21 & 31 == 8 => p & 0xffe3_0000,
        0x11 if p >> 21 & 31 < 8 => p & 0xffe0_0000,
        0x11 => p & 0xffe0_003f,
        0x1f if p & 63 >= 8 => p & 0xfc00_07ff,
        0x13 | 0x1c | 0x1f => p & 0xfc00_003f,
        _ => p & 0xfc00_0000,
    }
}
fn al_azar(i: u64) -> u32 {
    let (z, y) = (mez(i), mez(mez(i) ^ 3));
    let mut p = z as u32;
    match y % 10 {
        0..=2 => p &= 0x03ff_ffff,
        3 => p = p & 0x03ff_ffff | 0x0400_0000,
        4 | 5 => p = p & 0x03ff_ffff | 0x4400_0000 | (y & 0x100) as u32 * 0x20000,
        6 => p = p & 0x03ff_ffff | [0x4c00_0000, 0x7000_0000, 0x7c00_0000][(y >> 8) as usize % 3],
        _ => {}
    }
    // Campos que suelen ser cero.
    if y >> 16 & 1 == 0 { p &= !0x7c0; }
    if y >> 17 & 3 == 0 { p &= !0x3e0_0000; }
    if y >> 19 & 3 == 0 { p &= !0x1f_0000; }
    if y >> 21 & 3 == 0 { p &= !0xf800; }
    // Sin base no hay forma de compensar un desplazamiento sin alinear.
    // Tampoco se saltan a cero ni se toca la última página, que el emulador no sabe hacer.
    if p >> 26 >= 0x20 && p >> 21 & 31 == 0 { p &= !0x8007; }
    if p >> 26 == 0 && matches!(p & 63, 8 | 9) && p >> 21 & 31 == 0 { p |= 1 << 23; }
    p
}

fn traduce(c: &[u32], m: Modo) -> Result<(), lev_nucleo::arm64::NoSoportada> {
    mips::traducir(&mut Grafo::default(), IP, &bytes(c, m), m).map(|_| ())
}
fn salta(p: u32, m: Modo) -> bool {
    mips::largo(&bytes(&[p, 0], m), m) == Some(8)
}
fn codigo(ruta: &str) -> (Modo, Vec<u32>) {
    use object::{Object, ObjectSection};
    let b = std::fs::read(ruta).unwrap();
    let o = object::File::parse(&*b).unwrap();
    let object::FileFlags::Elf { e_flags, .. } = o.flags() else { panic!() };
    let m = Modo { x64: o.is_64(), mayor: !o.is_little_endian(), fr: o.is_64(), nan2008: e_flags.0 & 0x400 != 0 };
    let v = o.sections().filter(|s| s.kind() == object::SectionKind::Text).flat_map(|s| {
        s.data().unwrap().chunks_exact(4).map(|x| { let x = x.try_into().unwrap(); if m.mayor { u32::from_be_bytes(x) } else { u32::from_le_bytes(x) } }).collect::<Vec<_>>()
    }).collect();
    (m, v)
}

#[test]
fn semantica_igual_al_oraculo() {
    let var = |n: &str, d: usize| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let por_forma = var("LEV_CASOS", 8);
    let mut formas: HashMap<(usize, u32), Vec<Vec<u32>>> = HashMap::new();
    let mut huecos: BTreeMap<(usize, u32), Vec<u32>> = BTreeMap::new();
    for a in std::env::var("LEV_BINARIOS_MIPS").unwrap_or_default().split(':').filter(|a| !a.is_empty()) {
        let (m, ps) = codigo(a);
        let k = MODOS.iter().position(|x| *x == m).expect("modo sin probar");
        let mut sin: HashMap<(&str, u32), (u64, u32)> = HashMap::new();
        for (i, p) in ps.iter().enumerate() {
            // De un salto cuya ranura no se traduce se apunta la ranura.
            let c = if salta(*p, m) { vec![*p, *ps.get(i + 1).unwrap_or(&0)] } else { vec![*p] };
            match traduce(&c, m) {
                Err(e) => sin.entry((e.1, forma(e.0))).or_insert((0, e.0)).0 += 1,
                Ok(_) => {
                    let v = formas.entry((k, forma(*p))).or_default();
                    if v.len() < por_forma / 2 && !v.contains(&c) {
                        v.push(c);
                    }
                }
            }
        }
        let faltan: u64 = sin.values().map(|x| x.0).sum();
        println!("{}: {m:?} {} instrucciones, sin semántica {faltan} ({:.3} %)", a.rsplit('/').next().unwrap(), ps.len(), 100.0 * faltan as f64 / ps.len() as f64);
        let mut s: Vec<_> = sin.into_iter().collect();
        s.sort_by_key(|x| std::cmp::Reverse((x.1, x.0)));
        for ((e, f), (n, p)) in s.iter().take(var("LEV_LISTA", 6)) {
            println!("    {n} {f:08x} {e} (p. ej. {p:08x})");
        }
    }
    let reales = formas.len();
    for (k, m) in MODOS.into_iter().enumerate() {
        for i in 0..var("LEV_AZAR", 400_000) as u64 {
            let p = al_azar(i ^ (k as u64) << 50);
            let mut c = vec![p];
            if salta(p, m) {
                // Ranura: otra al azar que se traduzca.
                let r = (0..20).map(|j| al_azar(mez(i ^ j << 40))).find(|r| !salta(*r, m) && traduce(&[*r], m).is_ok()).unwrap_or(0);
                c.push(r);
            }
            match traduce(&c, m) {
                Ok(_) => {
                    let v = formas.entry((k, forma(p))).or_default();
                    if v.len() < por_forma {
                        v.push(c);
                    }
                }
                Err(e) if e.1 == "sin asignar" => { huecos.entry((k, forma(p))).or_insert(c); }
                Err(_) => {}
            }
        }
    }
    println!("{} formas, {reales} de ellas en los binarios", formas.len());
    let lista: Vec<_> = formas.iter().flat_map(|(k, v)| v.iter().map(|c| (*k, c))).collect();
    let huecos: Vec<_> = huecos.iter().map(|(k, c)| (k.0, c)).collect();
    let fallos = Mutex::new(BTreeMap::<(usize, u32), (u32, String)>::new());
    let (hechos, sig, admite) = (AtomicU64::new(0), AtomicU64::new(0), Mutex::new(vec![]));
    std::thread::scope(|sc| {
        for _ in 0..8 {
            sc.spawn(|| loop {
                let i = sig.fetch_add(1, Relaxed) as usize;
                if let Some((f, c)) = lista.get(i) {
                    for k in 0..var("LEV_VECES", 5) as u64 {
                        let r = registros(c, MODOS[f.0], mez(k ^ (c[0] as u64) << 8));
                        hechos.fetch_add(1, Relaxed);
                        if let Some(e) = compara(c, MODOS[f.0], &r) {
                            fallos.lock().unwrap().entry(*f).or_insert((0, format!("{c:08x?} {e}"))).0 += 1;
                        }
                    }
                } else if let Some((k, c)) = huecos.get(i - lista.len()) {
                    if oraculo(c, MODOS[*k], &registros(c, MODOS[*k], 3)).is_some() {
                        admite.lock().unwrap().push((*k, c[0]));
                    }
                } else {
                    break;
                }
            });
        }
    });
    let mut a = admite.into_inner().unwrap();
    a.sort();
    println!("{} de {} formas «sin asignar» que el oráculo sí ejecuta: {:08x?}", a.len(), huecos.len(), &a.iter().map(|x| (x.0, x.1)).take(var("LEV_HUECOS", 40)).collect::<Vec<_>>());
    let f = fallos.into_inner().unwrap();
    for (k, (n, e)) in f.iter().take(var("LEV_FALLOS", 60)) {
        println!("{k:x?} x{n}: {}", e.chars().take(230).collect::<String>());
    }
    println!("{} ejecuciones, {} formas con diferencias", hechos.load(Relaxed), f.len());
    assert!(f.is_empty());
}

/// Ninguna palabra puede provocar un `panic`.
#[test]
fn cualquier_palabra() {
    for i in 0..1_500_000u64 {
        let b: Vec<u8> = [mez(i), mez(i ^ 0x77 << 32)].iter().flat_map(|x| x.to_le_bytes()).take(i as usize % 10).collect();
        for m in MODOS {
            let dir = if i % 3 == 0 { u64::MAX - 3 } else { mez(i) & !3 };
            let _ = mips::traducir(&mut Grafo::default(), dir, &b, m);
        }
    }
}

/// CFC1 y CTC1 sobre FCSR y sus vistas.
#[test]
fn estado_de_coma_flotante() {
    let mut vistas = 0;
    for i in 0..6000u64 {
        let z = mez(i) as u32;
        let p = 0x4440_0000 | (z >> 5 & 1) << 23 | (z & 31) << 16 | [25, 26, 28, 31][z as usize >> 8 & 3] << 11;
        let m = MODOS[i as usize % MODOS.len()];
        let mut r = registros(&[p], m, mez(i ^ 0x55));
        // Lo que las vistas mandan escribir con ceros; el emulador, si no, no hace nada.
        r[Reg::x((z & 31) as u8).0 as usize] &= [0xff, 0x0003_f07c, 0x0f87, u64::MAX][z as usize >> 8 & 3];
        // Sin habilitar trampas, casi siempre.
        if i % 8 != 0 { r[Reg::x((z & 31) as u8).0 as usize] &= !0xf80 }
        assert_eq!(compara(&[p], m, &r), None, "{p:08x} {m:?}");
        vistas += oraculo(&[p], m, &r).is_some() as u32;
    }
    assert!(vistas > 5000, "{vistas}");
}
