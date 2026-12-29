//! Contrasta la semántica de A32 y Thumb-2 con un emulador independiente: todas las instrucciones cortas,
//! palabras al azar, bloques IT y las de los binarios de LEV_BINARIOS_ARM32 (rutas separadas por «:»).
use lev_nucleo::{arm32, emular::*, ir::*};
use std::collections::{BTreeMap, HashMap};
use std::sync::{atomic::{AtomicU64, Ordering::Relaxed}, Mutex};
use unicorn_engine::{Arch, ArmCpuModel, HookType, Mode, Prot, RegisterARM as V, Unicorn};

type Regs = [u64; Reg::TOTAL];
type Res = Option<(Regs, u64, BTreeMap<u64, u8>)>;
const IP: u64 = 0x2000_0000;
/// Desde aquí Unicorn no puede poner memoria: lo que llega no se compara.
const ALTO: u64 = 0xffff_f000;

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
        self.1 |= d + n as u64 > ALTO && d != estado_fp(32);
        Some((0..n as u64).rev().fold(0u64, |a, i| a << 8 | *self.0.get(&(d + i)).unwrap_or(&byte(d + i)) as u64))
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        self.1 |= d + n as u64 > ALTO && d != estado_fp(32);
        (0..n as u64).for_each(|i| { self.0.insert(d + i, (v >> (8 * i)) as u8); });
        Some(())
    }
}

/// Una o varias instrucciones: palabras y bytes de cada una (Thumb: primera mitad arriba).
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Cod { thumb: bool, ps: Vec<(u32, u8)> }
impl Cod {
    fn una(thumb: bool, p: u32) -> Cod {
        Cod { thumb, ps: vec![(p, if !thumb || p >> 16 != 0 { 4 } else { 2 })] }
    }
    fn bytes(&self) -> Vec<u8> {
        self.ps.iter().flat_map(|(p, n)| if !self.thumb { p.to_le_bytes().to_vec() } else if *n == 2 { (*p as u16).to_le_bytes().to_vec() } else { [(p >> 16) as u16, *p as u16].iter().flat_map(|h| h.to_le_bytes()).collect() }).collect()
    }
}

/// Sitio de los registros de prueba con el estado de coma flotante, y sus bits que se comparan.
const ESTADO: usize = Reg::TOTAL - 1;
const BITS: u64 = 0x0fc0_009f;
/// ¿Lee o cambia el estado de coma flotante?
fn de_estado(c: &Cod) -> bool {
    let v = |p: u32| p & 0x0fef_0fff == 0x0ee1_0a10 && p >> 12 & 15 != 15;
    c.ps.iter().any(|(p, n)| *n == 4 && v(*p))
}
/// Longitud, paso y trampas: el procesador del oráculo no los tiene, así que no se le escriben.
fn posibles(c: &Cod, r: &mut Regs) {
    if !de_estado(c) { return }
    for (p, n) in &c.ps {
        if *n == 4 && p & 0x0fff_0fff == 0x0ee1_0a10 { r[Reg::x((p >> 12 & 15) as u8).0 as usize] &= 0xf000_0000 | BITS }
    }
}
fn estado_inicial(r: &Regs, ptr: u8, mayor: bool) -> impl Iterator<Item = (u64, u8)> {
    let v = r[ESTADO] as u32;
    let b = if mayor { v.to_be_bytes() } else { v.to_le_bytes() };
    (0..4).map(move |i| (estado_fp(ptr) + i as u64, b[i]))
}
/// `hasta`: dirección en que parar un bloque IT, porque las instrucciones que anula no se cuentan.
fn oraculo(c: &Cod, regs: &Regs, hasta: u64) -> Res {
    let mut u = Unicorn::new_with_data(Arch::ARM, if c.thumb { Mode::THUMB } else { Mode::ARM }, Vec::<(u64, usize)>::new()).unwrap();
    u.ctl_set_cpu_model(ArmCpuModel::MAX as i32).unwrap();
    let pag = |u: &mut Unicorn<Vec<(u64, usize)>>, d: u64| {
        let b = d & 0xffff_f000;
        u.mem_map(b, 0x1000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x1000).map(|i| byte(b + i)).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, IP);
    u.mem_write(IP, &c.bytes()).unwrap();
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, _, d, n, _| { let a = pag(u, d); let f = d + n as u64 - 1; if f >> 12 != d >> 12 { pag(u, f); } a }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().push((d, n)); true }).unwrap();
    let r = u.reg_read(V::C1_C0_2).unwrap();
    u.reg_write(V::C1_C0_2, r | 0xf << 20).unwrap();
    u.reg_write(V::FPEXC, 0x4000_0000).unwrap();
    let ps = u.reg_read(V::CPSR).unwrap() & 0x07f0_ffff;
    let f = |v: [Reg; 4], b: u32| v.iter().enumerate().fold(0, |a, (i, r)| a | regs[r.0 as usize] << (b + i as u32));
    let ge = [0, 1, 2, 3].map(arm32::ge);
    let nzcv = [Reg::OF, Reg::CF, Reg::ZF, Reg::SF];
    let fcc = [3, 2, 1, 0].map(arm32::fcc);
    u.reg_write(V::CPSR, ps | f(nzcv, 28) | f(ge, 16)).unwrap();
    u.reg_write(V::FPSCR, f(fcc, 28) | if de_estado(c) { regs[ESTADO] } else { 0 }).unwrap();
    let gpr = |i: u8| if i < 13 { V::R0 as i32 + i as i32 } else if i == 13 { V::SP as i32 } else { V::LR as i32 };
    for i in 0..15 {
        u.reg_write(gpr(i), regs[Reg::x(i).0 as usize]).unwrap();
    }
    for i in 0..32 {
        u.reg_write(V::D0 as i32 + i as i32, regs[arm32::d(i).0 as usize]).unwrap();
    }
    if c.ps.len() == 1 {
        u.emu_start(IP | c.thumb as u64, 0xffff_fff0, 0, 1).ok()?;
    } else {
        u.emu_start(IP | c.thumb as u64, hasta & !1, 0, 8).ok()?;
    }
    let mut s = *regs;
    for i in 0..15 {
        s[Reg::x(i).0 as usize] = u.reg_read(gpr(i)).unwrap() & 0xffff_ffff;
    }
    for i in 0..32 {
        s[arm32::d(i).0 as usize] = u.reg_read(V::D0 as i32 + i as i32).unwrap();
    }
    let (ps, fs) = (u.reg_read(V::CPSR).unwrap(), u.reg_read(V::FPSCR).unwrap());
    for i in 0..4 {
        s[nzcv[i].0 as usize] = ps >> (28 + i) & 1;
        s[ge[i].0 as usize] = ps >> (16 + i) & 1;
        s[fcc[i].0 as usize] = fs >> (28 + i) & 1;
    }
    let pc = u.reg_read(V::PC).unwrap() & 0xffff_fffe | ps >> 5 & 1;
    let mut m = BTreeMap::new();
    for (d, n) in u.get_data().clone() {
        let mut b = vec![0; n];
        if u.mem_read(d, &mut b).is_err() { return None; }
        m.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
    }
    if de_estado(c) {
        let mut r = [0; Reg::TOTAL];
        r[ESTADO] = fs & BITS;
        m.extend(estado_inicial(&r, 32, false));
    }
    Some((s, pc, m))
}

fn propio(c: &Cod, r0: &Regs) -> Res {
    let (mut r, mut m) = (*r0, Mem::default());
    let b = c.bytes();
    if de_estado(c) { m.0.extend(estado_inicial(r0, 32, false)) }
    m.0.extend(b.iter().enumerate().map(|(i, x)| (IP + i as u64, *x)));
    let (ini, fin) = (IP | c.thumb as u64, IP + b.len() as u64);
    let mut pc = ini;
    while pc & !1 < fin && pc & !1 >= IP {
        let mut g = Grafo::default();
        let pasos = arm32::traducir(&mut g, pc, &b[(pc & !1) as usize - IP as usize..]).unwrap();
        let (aqui, mut k) = (pc, 0);
        loop {
            match paso(&g, &pasos[k], &mut r, &mut m, 0)? {
                Siguiente::Ir(d) if d.0 == aqui && d.1 != 0 => { assert!(d.1 as usize > k); k = d.1 as usize }
                Siguiente::Ir(d) => { assert_eq!(d.1, 0); pc = d.0; break }
                Siguiente::Llama { a, .. } | Siguiente::Retorna(a) => { pc = a; break }
            }
        }
        // Un salto dentro del propio código también termina la prueba.
        if pc <= aqui || pc & 1 != c.thumb as u64 || c.ps.len() == 1 || matches!(c.ps[0].0 >> 8, 0xbf) {
            break;
        }
    }
    Some((r, if m.1 { ALTO } else { pc }, m.0))
}

/// Mismos campos que en A32, si es de coma flotante o vectorial.
fn vectorial(c: &Cod, p: u32) -> Option<u32> {
    if !c.thumb {
        return (p >> 25 == 0x79 || p >> 26 & 3 == 3 && matches!(p >> 8 & 15, 10 | 11) && p >> 24 & 15 != 15).then_some(p);
    }
    match p >> 24 {
        0xef | 0xff => Some(0xf200_0000 | (p >> 28 & 1) << 24 | p & 0xff_ffff),
        0xec..=0xee | 0xfc..=0xfe if matches!(p >> 8 & 15, 10 | 11) => Some(p),
        _ => None,
    }
}
/// Operación aritmética real, que puede dar un NaN de carga libre.
fn real(c: &Cod, p: u32) -> bool {
    vectorial(c, p).is_some_and(|p| if p >> 28 == 15 && p >> 25 & 7 == 1 {
        let o = p >> 8 & 15;
        p >> 23 & 1 == 0 && o >= 12 || p >> 23 & 1 == 1 && p & 0x50 == 0x40 && p >> 20 & 3 != 3 && matches!(o, 1 | 5 | 9)
    } else {
        p >> 24 & 15 == 14 && p & 0x10 == 0
    })
}
fn nan_igual(a: u64, b: u64) -> bool {
    let f = |a: u32, b: u32| a == b || f32::from_bits(a).is_nan() && f32::from_bits(b).is_nan();
    f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan() || f(a as u32, b as u32) && f((a >> 32) as u32, (b >> 32) as u32)
}

fn compara(c: &Cod, r0: &Regs) -> Option<String> {
    let reales = c.ps.iter().any(|(p, _)| real(c, *p));
    let p = propio(c, r0);
    let hasta = p.as_ref().map_or(0, |x| x.1);
    if hasta >= ALTO || c.ps.len() > 1 && (IP..IP + c.bytes().len() as u64).contains(&hasta) {
        return None;
    }
    let destino = p.as_ref().map(|x| x.1);
    match (p, oraculo(c, r0, hasta)) {
        // Saltar a una dirección de A32 sin alinear no está definido.
        (Some((_, pc, _)), None) if pc & 3 == 2 => None,
        (None, None) => None,
        (Some((r, pc, m)), Some((q, qpc, qm))) => {
            let mut e = vec![];
            for i in (16..21).chain(64..79).chain(96..128).chain(176..180).chain(186..190) {
                if r[i] != q[i] && !(reales && (96..128).contains(&i) && nan_igual(r[i], q[i])) {
                    e.push(format!("r{i}: {:x} frente a {:x}", r[i], q[i]));
                }
            }
            for d in m.keys().chain(qm.keys()).filter(|d| !(IP..IP + 20).contains(d)) {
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
        (a, b) => Some(format!("falla solo en uno: propio {}, oráculo {}", a.is_none(), b.is_none()) + &format!(" ({destino:x?})")),
    }
}

fn registros(c: &Cod, s: u64) -> Regs {
    const F: [f64; 24] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994,
        2147483648.0, -2147483648.0, 4294967295.5, 65535.7, -32768.5, 1.1754943508222875e-38, 1e-310, f64::NAN, -2.5, 16777217.0, 1e-39, 1.0842021724855044e-19];
    let mut r = [0u64; Reg::TOTAL];
    r[ESTADO] = mez(s ^ 5) & BITS;
    for i in 0..15u8 {
        let z = mez(s ^ (i as u64) << 40);
        r[Reg::x(i).0 as usize] = 0xffff_ffff & match z % 7 {
            0 => z >> 58,
            1 => (z >> 58).wrapping_neg(),
            2 => 1 << (z >> 59),
            3 => [0, 0x8000_0000, 0xffff_ffff, 0x7fff_ffff, 0x8000_7fff, 0x7fff_8000, 0x8080_8080, 0x7f7f_7f7f][(z >> 8) as usize % 8],
            _ => mez(z),
        };
    }
    for i in 0..32u32 {
        let z = mez(s ^ 0x55 ^ (i as u64) << 41);
        let f = |z: u64| match z % 4 { 0 | 1 => (F[(z >> 8) as usize % 24] as f32).to_bits() as u64, 2 => (z >> 8 & 0x80ff_ffff) | [0, 0x7f80_0000, 0x3f80_0000][(z >> 40) as usize % 3], _ => mez(z) >> 32 };
        r[arm32::d(i).0 as usize] = match z % 6 {
            0 | 1 => F[(z >> 8) as usize % 24].to_bits(),
            2 | 3 => f(mez(z)) | f(mez(z ^ 1)) << 32,
            4 => u64::from_le_bytes(mez(z).to_le_bytes().map(|b| [0, 1, 0x7f, 0x80, 0xff, b, b & 31, b | 0xe0][(b >> 5) as usize])),
            _ => mez(z),
        };
    }
    for (i, k) in [16, 18, 19, 20, 176, 177, 178, 179, 186, 187, 188, 189].into_iter().enumerate() {
        r[k] = mez(s) >> i & 1;
    }
    // Las bases posibles, alineadas y lejos de los extremos; los índices, pequeños.
    let base = |k: u64| 0x4000_0000 + (mez(s ^ k << 50) & 0xfff_fff0);
    let indice = |k: u64| mez(s ^ k << 51) % 200;
    let mut pon = |n: u32, v: u64| if n < 15 { r[Reg::x(n as u8).0 as usize] = v };
    pon(13, base(1));
    for (p, n) in &c.ps {
        if *n == 2 {
            match p >> 12 {
                5 => { pon(p >> 6 & 7, indice(1)); pon(p >> 3 & 7, base(2)) }
                6..=8 => pon(p >> 3 & 7, base(2)),
                12 => pon(p >> 8 & 7, base(2)),
                _ => {}
            }
            continue;
        }
        let memoria = if c.thumb { matches!(p >> 25, 0x74 | 0x76 | 0x7c) && p >> 23 != 0x1f5 } else { matches!(p >> 25 & 7, 2..=4 | 6) || p >> 25 & 7 == 0 && p & 0x90 == 0x90 && (p & 0x60 != 0 || p >> 24 & 1 == 1) };
        let medios = !c.thumb && p >> 25 & 7 == 3 && p & 0x10 != 0;
        if memoria && !medios {
            pon(p & 15, indice(1) & if c.thumb || p >> 28 != 15 { !0 } else { !15 });
            pon(p >> 16 & 15, base(2));
        }
    }
    r
}

fn forma(c: &Cod) -> (u8, u32) {
    let p = c.ps[0].0;
    if c.thumb && c.ps[0].1 == 2 {
        return (1, p >> 6);
    }
    let t = 2 * c.thumb as u8;
    if let Some(p) = vectorial(c, p) {
        let m = if p >> 28 == 15 && p >> 25 & 7 == 1 {
            // Con imm6 importa el tamaño; con dos registros, el código está en 19-16.
            if p >> 23 & 1 == 0 { 0x0130_0f50 } else if p & 0x10 != 0 { 0x01b8_0fd0 } else if p >> 20 & 3 == 3 { 0x01bf_0fd0 } else { 0x0130_0f40 }
        } else if p >> 24 & 15 == 14 && p >> 20 & 0xb == 0xb { 0x0fbf_0fd0 } else { 0x0fb0_0f50 };
        return (3 + t, p & m | (p >> 28 == 15) as u32 * 0x1000_0000);
    }
    if !c.thumb {
        if p >> 24 == 0xf4 {
            return (6, p & 0xa0_0ff0 | (p & 15 == 15) as u32);
        }
        let m = match p >> 25 & 7 { 1 => 0x0ff0_0000, 2 | 4 => 0x0ff0_0000, 5 => 0x0f00_0000, _ => 0x0ff0_00f0 };
        return (if p >> 28 == 15 { 8 } else if p >> 28 == 14 { 0 } else { 9 }, p & m);
    }
    if p >> 24 == 0xf9 && p >> 20 & 1 == 0 {
        return (7, p & 0xa0_0ff0 | (p & 15 == 15) as u32);
    }
    (2, if p >> 27 == 0x1e && p >> 15 & 1 == 1 { p & 0xfbc0_d000 } else if p >> 27 == 0x1e { p & 0xfff0_0000 } else if p >> 25 == 0x7c { p & 0xfff0_0f00 } else { p & 0xfff0_00f0 } | (p >> 12 & 15 == 15) as u32)
}

fn al_azar(i: u64, thumb: bool) -> u32 {
    let (z, y) = (mez(i ^ (thumb as u64) << 60), mez(mez(i) ^ 5));
    let mut p = z as u32;
    // Los campos que suelen ser todo unos o ceros.
    if y & 3 == 0 { p |= 0xf000; }
    if y & 12 == 0 { p |= 0xf00; }
    if y & 48 == 0 { p &= !0xf00; }
    if y & 192 == 0 { p |= 0xf_0000; }
    if y & 0x300 == 0 { p &= !0xf000; }
    if y & 0xc00 == 0 { p &= !0xf_0000; }
    if y & 0x3000 == 0 { p &= !0xc0; }
    if thumb {
        if y >> 20 & 1 == 0 { p &= !0x8000; }
        p = p & 0x1fff_ffff | 0xe000_0000 | if p >> 27 & 3 == 0 { 0x0800_0000 } else { 0 };
        if y >> 21 & 3 == 0 { p = p & 0x10ff_ffff | 0xef00_0000; }
        if y >> 21 & 3 == 1 { p = p & 0xf0ff_f0ff | 0xe00 << 16 & 0x0f00_0000 | 0xa00 | (z >> 40) as u32 & 0x100; }
    } else {
        p = p & 0x0fff_ffff | match y >> 16 & 7 { 0 => p & 0xf000_0000, 1 | 2 => 0xf000_0000, _ => 0xe000_0000 };
        if y >> 19 & 3 == 0 { p = p & 0xf0ff_f0ff | 0x0e00_0a00 | (z >> 40) as u32 & 0x100; }
        if p >> 28 == 15 && y >> 21 & 1 == 0 { p = p & 0xf1ff_ffff | 0x0200_0000; }
    }
    p
}

/// Tramos de código de un binario: por las marcas $a, $t y $d si las tiene; si no, por trozos, el modo que
/// menos instrucciones deja sin traducir.
fn codigo(ruta: &str) -> (Vec<Cod>, bool) {
    use object::{Object, ObjectSection, ObjectSymbol};
    let b = std::fs::read(ruta).unwrap();
    let o = object::File::parse(&*b).unwrap();
    let mut v = vec![];
    let mut marcas: HashMap<usize, Vec<(u64, u8)>> = HashMap::new();
    for s in o.symbols() {
        if let (Ok(n), Some(i)) = (s.name_bytes(), s.section_index()) {
            if n.len() >= 2 && n[0] == b'$' && matches!(n[1], b'a' | b't' | b'd') && (n.len() == 2 || n[2] == b'.') {
                marcas.entry(i.0).or_default().push((s.address(), n[1]));
            }
        }
    }
    let barre = |d: &[u8], thumb: bool| {
        let (mut k, mut v) = (0, vec![]);
        while let Some(n) = d.get(k..).and_then(|b| arm32::largo(thumb as u64, b)) {
            let mut c = Cod { thumb, ps: vec![] };
            let fin = k + n as usize;
            while k < fin {
                let h = |k: usize| u16::from_le_bytes([d[k], d[k + 1]]) as u32;
                let (p, n) = if !thumb { (h(k) | h(k + 2) << 16, 4) } else if h(k) >> 11 >= 0x1d { (h(k) << 16 | h(k + 2), 4) } else { (h(k), 2) };
                c.ps.push((p, n));
                k += n as usize;
            }
            v.push(c);
        }
        v
    };
    let faltan = |v: &[Cod]| v.iter().filter(|c| traduce(c).is_err()).count() as f64 / v.len().max(1) as f64;
    for s in o.sections().filter(|s| s.kind() == object::SectionKind::Text) {
        let d = s.data().unwrap();
        if let Some(m) = marcas.get_mut(&s.index().0) {
            m.sort();
            for (i, (a, k)) in m.iter().enumerate() {
                let fin = m.get(i + 1).map_or(s.address() + d.len() as u64, |x| x.0);
                if *k != b'd' {
                    v.extend(barre(&d[(a - s.address()) as usize..(fin - s.address()) as usize], *k == b't'));
                }
            }
        } else if marcas.is_empty() {
            for t in d.chunks(1024) {
                let (x, y) = (barre(t, false), barre(t, true));
                v.extend(if faltan(&x) < faltan(&y) { x } else { y });
            }
        }
    }
    (v, !marcas.is_empty())
}
fn traduce(c: &Cod) -> Result<usize, lev_nucleo::arm64::NoSoportada> {
    arm32::traducir(&mut Grafo::default(), IP | c.thumb as u64, &c.bytes()).map(|v| v.len())
}

/// Desacuerdos conocidos de Unicorn con el manual.
fn excepcion(c: &Cod, _r: &Regs) -> bool {
    c.ps.iter().any(|(p, _)| {
        // YIELD, WFE y WFI lo paran.
        if c.thumb { p & 0xff0f == 0xbf00 && p & 0xf0 != 0 || p & 0xffff_fff8 == 0xf3af_8000 && p & 7 != 0 } else { p & 0x0fff_fff8 == 0x0320_f000 && p & 7 != 0 }
    })
}

#[test]
fn semantica_igual_al_oraculo() {
    let var = |n: &str, d: usize| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let por_forma = var("LEV_CASOS", 4);
    let mut formas: HashMap<(u8, u32), Vec<Cod>> = HashMap::new();
    let mut huecos: BTreeMap<(u8, u32), (u32, Cod)> = BTreeMap::new();
    for a in std::env::var("LEV_BINARIOS_ARM32").unwrap_or_default().split(':').filter(|a| !a.is_empty()) {
        let (cs, marcas) = codigo(a);
        let mut sin: HashMap<(&str, (u8, u32)), (u64, u32)> = HashMap::new();
        for c in &cs {
            match traduce(c) {
                Err(e) => sin.entry((e.1, forma(c))).or_insert((0, c.ps[0].0)).0 += 1,
                Ok(_) => {
                    let v = formas.entry(if c.ps.len() > 1 { (10, c.ps.iter().fold(0, |a, (p, n)| mez(a as u64 ^ if *n == 2 { p >> 8 } else { p >> 20 } as u64) as u32) % 1500) } else { forma(c) }).or_default();
                    if v.len() < por_forma / 2 && !v.contains(c) {
                        v.push(c.clone());
                    }
                }
            }
        }
        let faltan: u64 = sin.values().map(|x| x.0).sum();
        let t = cs.iter().filter(|c| c.thumb).count();
        println!("{}{}: {} instrucciones ({:.0} % Thumb), sin semántica {faltan} ({:.3} %)", a.rsplit('/').next().unwrap(), if marcas { "" } else { " [modo supuesto]" }, cs.len(), 100.0 * t as f64 / cs.len() as f64, 100.0 * faltan as f64 / cs.len() as f64);
        let mut s: Vec<_> = sin.into_iter().collect();
        s.sort_by_key(|x| std::cmp::Reverse((x.1, x.0)));
        for ((m, f), (n, p)) in s.iter().take(var("LEV_LISTA", 6)) {
            println!("    {n} {f:x?} {m} (p. ej. {p:08x})");
        }
    }
    let reales = formas.len();
    let azar = var("LEV_AZAR", 3_000_000) as u64;
    let cortas = (0..0x1_0000u32).map(|c| c.wrapping_mul(0x9e37) & 0xffff).filter(|c| c >> 11 < 0x1d && !(c >> 8 == 0xbf && c & 15 != 0));
    for c in cortas.map(|p| Cod::una(true, p)).chain((0..azar).flat_map(|i| [Cod::una(false, al_azar(i, false)), Cod::una(true, al_azar(i, true))])) {
        match traduce(&c) {
            Ok(_) => {
                let v = formas.entry(forma(&c)).or_default();
                if v.len() < por_forma {
                    v.push(c);
                }
            }
            Err(e) if e.1 == "sin asignar" => { huecos.entry(forma(&c)).or_insert((0, c)).0 += 1; }
            Err(_) => {}
        }
    }
    // Bloques IT de una a cuatro instrucciones al azar.
    let (mut bloques, mut i) = (0, 0u64);
    while bloques < var("LEV_IT", 2000) {
        i += 1;
        let z = mez(i ^ 0x1717);
        let (c, m) = ((z % 14) as u32, (z >> 8) as u32 % 15 + 1);
        let mut ps = vec![(0xbf00 | c << 4 | m, 2)];
        for j in 0..4 - m.trailing_zeros() as u64 {
            let y = mez(z ^ j << 9 ^ 0x99);
            let p = if y & 3 != 0 { (y >> 8) as u32 & 0xffff } else { al_azar(y >> 8, true) };
            let c = Cod::una(true, p);
            ps.push(c.ps[0]);
        }
        // Un NaN de carga libre no puede llegar a la instrucción siguiente.
        let nan = ps[1..ps.len() - 1].iter().any(|(p, n)| *n == 4 && real(&Cod::una(true, *p), *p));
        let ok = !nan && ps[1..].iter().all(|(p, n)| *n == 4 || p >> 11 < 0x1d && !(p >> 8 == 0xbf && p & 15 != 0));
        let c = Cod { thumb: true, ps };
        if ok && traduce(&c).is_ok() {
            formas.entry((11, bloques as u32)).or_default().push(c);
            bloques += 1;
        }
    }
    // Seguidas de A32 con la misma condición que mueven la pila, y bloques IT iguales.
    for i in 0..600u64 {
        let (z, cond) = (mez(i ^ 0x2929), (i % 14) as u32);
        let mueve = |z: u64, t: bool| match (z % 3, t) {
            (0, false) => (0x028d_d000 | (z >> 8) as u32 & 0x3f, 4),
            (1, false) => (0x08bd_0000 | (z >> 8) as u32 & 0x1fff | 1, 4),
            (_, false) => (0x0cbd_0b00 | ((z >> 8) as u32 & 7) << 12 | 2 * ((z >> 16) as u32 % 4 + 1), 4),
            (0, true) => (0xb000 | (z >> 8) as u32 & 0x3f, 2),
            (1, true) => (0xbc00 | (z >> 8) as u32 & 0xff | 1, 2),
            (_, true) => (0xecbd_0b00 | ((z >> 8) as u32 & 7) << 12 | 2 * ((z >> 16) as u32 % 4 + 1), 4),
        };
        let t = i & 1 == 1;
        let n = 2 + z as usize % 2;
        let mut ps: Vec<_> = (0..n).map(|k| mueve(mez(z ^ k as u64), t)).collect();
        if t {
            let m = (0..n - 1).fold(0, |m, k| m | (cond & 1) << (3 - k)) | 1 << (4 - n);
            ps.insert(0, (0xbf00 | cond << 4 | m, 2));
        } else {
            ps.iter_mut().for_each(|p| p.0 |= cond << 28);
        }
        let c = Cod { thumb: t, ps };
        assert!(traduce(&c).is_ok(), "{:08x?}", c.ps);
        formas.entry((12, i as u32)).or_default().push(c);
    }
    // Llamadas hechas con `mov lr, pc` y un salto.
    for i in 0..200u64 {
        let z = mez(i ^ 0x3131);
        let q = match i % 4 { 0 => 0xea00_0000 | (z >> 8) as u32 & 0xff_ffff, 1 => 0xe12f_ff10 | z as u32 % 13, 2 => 0xe1a0_f000 | z as u32 % 13, _ => 0xe590_f000 | (z as u32 % 13) << 16 | (z >> 8) as u32 & 0xffc };
        let c = Cod { thumb: false, ps: vec![(0xe1a0_e00f, 4), (q, 4)] };
        assert!(traduce(&c).is_ok(), "{q:08x}");
        formas.entry((13, i as u32)).or_default().push(c);
    }
    println!("{} formas, {reales} de ellas en los binarios", formas.len());
    let lista: Vec<_> = formas.iter().flat_map(|(k, v)| v.iter().map(|c| (*k, c))).collect();
    let huecos: Vec<_> = huecos.values().map(|x| &x.1).collect();
    let fallos = Mutex::new(BTreeMap::<(u8, u32), (u32, String)>::new());
    let (hechos, sig, admite, saltados) = (AtomicU64::new(0), AtomicU64::new(0), Mutex::new(vec![]), AtomicU64::new(0));
    std::thread::scope(|sc| {
        for _ in 0..12 {
            sc.spawn(|| loop {
                let i = sig.fetch_add(1, Relaxed) as usize;
                if let Some((f, c)) = lista.get(i) {
                    for k in 0..var("LEV_VECES", 5) as u64 {
                        let mut r = registros(c, mez(k ^ (c.ps[0].0 as u64) << 8));
                        posibles(c, &mut r);
                        if excepcion(c, &r) {
                            saltados.fetch_add(1, Relaxed);
                            continue;
                        }
                        hechos.fetch_add(1, Relaxed);
                        if let Some(e) = compara(c, &r) {
                            fallos.lock().unwrap().entry(*f).or_insert((0, format!("{:08x?} {e}", c.ps.iter().map(|x| x.0).collect::<Vec<_>>()))).0 += 1;
                        }
                    }
                } else if let Some(c) = huecos.get(i - lista.len()) {
                    if oraculo(c, &registros(c, 3), 0).is_some() {
                        admite.lock().unwrap().push((c.thumb, c.ps[0].0));
                    }
                } else {
                    break;
                }
            });
        }
    });
    let mut a = admite.into_inner().unwrap();
    a.sort();
    println!("{} de {} formas «sin asignar» que el oráculo sí ejecuta: {:08x?}", a.len(), huecos.len(), &a[..a.len().min(var("LEV_HUECOS", 40))]);
    let f = fallos.into_inner().unwrap();
    for (k, (n, e)) in f.iter().take(var("LEV_FALLOS", 60)) {
        println!("{k:x?} x{n}: {}", e.chars().take(230).collect::<String>());
    }
    println!("{} ejecuciones ({} apartadas), {} formas con diferencias", hechos.load(Relaxed), saltados.load(Relaxed), f.len());
    assert!(f.is_empty());
}

/// Ninguna secuencia de bytes puede provocar un `panic`.
#[test]
fn cualquier_palabra() {
    for i in 0..3_000_000u64 {
        let b: Vec<u8> = [mez(i), mez(i ^ 0x77 << 32), mez(i ^ 0x78 << 32)].iter().flat_map(|x| x.to_le_bytes()).take(i as usize % 25).collect();
        let dir = if i % 3 == 0 { 0xffff_fffc } else { mez(i ^ 9) & 0xffff_fffc };
        for t in [0, 1] {
            let _ = arm32::traducir(&mut Grafo::default(), dir | t, &b);
        }
    }
}

#[test]
fn reservas_en_pareja() {
    // LDREX r4, [r0] y STREX r3, r6, [r0 u otro]; con 64 bits, r4-r5 y r6-r7. En Thumb, las mismas.
    let (mut bien, mut mal) = (0, 0);
    for k in 0..4u32 {
        let lr = 0xe190_4f9f | k << 21;
        let sc = |rn: u32| 0xe180_3f96 | k << 21 | rn << 16;
        let w = [0, 7, 4, 5][k as usize];
        let (tl, ts) = if k == 0 { (0xe850_4f00, 0xe840_6300) } else { (0xe8d0_0f0f | 4 << 12 | w << 4 | if k == 1 { 5 << 8 } else { 0xf00 }, 0xe8c0_0003 | 6 << 12 | w << 4 | if k == 1 { 7 << 8 } else { 0xf00 }) };
        let tl = if k == 1 { tl & !0xa00 } else { tl };
        for (thumb, l, s) in [(false, lr, [sc(0), sc(1)]), (true, tl, [ts, ts | 1 << 16])] {
            for v in 0..32 {
                for seg in [vec![s[0]], vec![s[1]], vec![s[0], s[0]]] {
                    let c = Cod { thumb, ps: std::iter::once(l).chain(seg).map(|p| (p, 4)).collect() };
                    let mut r = registros(&c, mez(v));
                    r[Reg::x(0).0 as usize] = 0x4000_0100;
                    r[Reg::x(1).0 as usize] = 0x4000_0200;
                    assert_eq!(compara(&c, &r), None, "{c:08x?}");
                    let f = propio(&c, &r).unwrap();
                    assert_eq!(f.1 & !1, IP + c.bytes().len() as u64, "{c:08x?}");
                    if f.0[Reg::x(3).0 as usize] == 0 { bien += 1 } else { mal += 1 }
                }
            }
        }
    }
    assert_eq!((bien, mal), (256, 512));
}

/// VMRS y VMSR sobre FPSCR, con y sin condición.
#[test]
fn estado_de_coma_flotante() {
    for i in 0..6000u64 {
        let z = mez(i) as u32;
        let (thumb, rt) = (i % 2 == 0, [0, 1, 5, 12, 14][z as usize % 5]);
        let cond = if thumb || i % 3 == 0 { 0xe } else { z >> 8 & 15 };
        let p = (if cond == 15 { 14 } else { cond }) << 28 | 0x0ee1_0a10 | (z >> 12 & 1) << 20 | rt << 12;
        let c = Cod::una(thumb, p);
        let mut r = registros(&c, mez(i ^ 0x55));
        posibles(&c, &mut r);
        assert_eq!(compara(&c, &r), None, "{p:08x} {thumb}");
    }
}
