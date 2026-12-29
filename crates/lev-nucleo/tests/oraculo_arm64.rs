//! Contrasta la semántica de ARM64 con un emulador independiente: palabras al azar, que recorren todo
//! el espacio de codificación, y las de los binarios de LEV_BINARIOS_ARM64 (rutas separadas por «:»).
use lev_nucleo::{arm64, emular::*, ir::*};
use std::collections::{BTreeMap, HashMap};
use std::sync::{atomic::{AtomicU64, Ordering::Relaxed}, Mutex};
use unicorn_engine::{Arch, Arm64CpuModel, HookType, Mode, Prot, RegisterARM64 as A, Unicorn};

type Regs = [u64; Reg::TOTAL];
const IP: u64 = 0x2000_0000;
/// Sitio de los registros de prueba con FPCR y FPSR, y sus bits que se comparan: las trampas y lo que solo sirve a AArch32 no.
const ESTADO: usize = Reg::TOTAL - 1;
const DE_FPCR: u64 = 0x07c8_0000;
const DE_FPSR: u64 = 0x0800_009f;
fn de_estado(p: u32) -> bool { p & 0xffdf_ffc0 == 0xd51b_4400 }
fn estado_inicial(r: &Regs) -> impl Iterator<Item = (u64, u8)> {
    (r[ESTADO] as u32).to_le_bytes().into_iter().enumerate().map(|(i, b)| (estado_fp(64) + i as u64, b))
}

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
        (0..n as u64).rev().try_fold(0u64, |a, i| {
            let d = d.checked_add(i).filter(|x| *x < 1 << 47 || d == estado_fp(64))?;
            Some(a << 8 | *self.0.get(&d).unwrap_or(&byte(d)) as u64)
        })
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        for i in 0..n as u64 {
            self.0.insert(d.checked_add(i).filter(|x| *x < 1 << 47 || d == estado_fp(64))?, (v >> (8 * i)) as u8);
        }
        Some(())
    }
}
fn gpr(i: usize) -> i32 {
    match i {
        29 => A::X29 as i32,
        30 => A::X30 as i32,
        31 => A::SP as i32,
        _ => A::X0 as i32 + i as i32,
    }
}
const NZCV: [(Reg, u32); 4] = [(Reg::SF, 31), (Reg::ZF, 30), (Reg::CF, 29), (Reg::OF, 28)];

fn oraculo(code: &[u32], regs: &Regs) -> Option<(Regs, u64, BTreeMap<u64, u8>)> {
    let mut u = Unicorn::new_with_data(Arch::ARM64, Mode::LITTLE_ENDIAN, Vec::<(u64, usize)>::new()).unwrap();
    u.ctl_set_cpu_model(Arm64CpuModel::MAX as i32).unwrap();
    // QEMU traduce también lo que hay en el destino de un salto, y aborta el proceso con algunas palabras
    // reservadas (0x5ef86880): ahí se ponen NOP, que no se llegan a ejecutar. Un salto no lee memoria.
    let salto = es_salto(code[0]);
    let pag = move |u: &mut Unicorn<Vec<(u64, usize)>>, d: u64| {
        let b = d & !0xfff;
        u.mem_map(b, 0x1000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x1000).map(|i| if salto { 0xd503_201fu32.to_le_bytes()[i as usize & 3] } else { byte(b + i) }).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, IP);
    u.mem_write(IP, &code.iter().flat_map(|p| p.to_le_bytes()).collect::<Vec<_>>()).unwrap();
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, _, d, n, _| {
        d < (1 << 47) - 64 && { let a = pag(u, d); let f = d + n as u64 - 1; if f >> 12 != d >> 12 { pag(u, f); } a }
    }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().push((d, n)); true }).unwrap();
    u.reg_write(A::CPACR_EL1, 3 << 20).unwrap();
    for i in 0..32 {
        u.reg_write(gpr(i), regs[Reg::x(0).0 as usize + i]).unwrap();
        let v = Reg::v(i as u8, false).0 as usize;
        let b: Vec<u8> = regs[v..v + 2].iter().flat_map(|v| v.to_le_bytes()).collect();
        u.reg_write_long(A::Q0 as i32 + i as i32, &b).unwrap();
    }
    u.reg_write(A::NZCV, NZCV.iter().fold(0, |a, (r, b)| a | regs[r.0 as usize] << b)).unwrap();
    u.reg_write(A::TPIDR_EL0, regs[Reg::TPIDR.0 as usize]).unwrap();
    if de_estado(code[0]) {
        u.reg_write(A::FPCR, regs[ESTADO] & DE_FPCR).unwrap();
        u.reg_write(A::FPSR, regs[ESTADO] & DE_FPSR).unwrap();
    }
    u.emu_start(IP, u64::MAX, 0, code.len()).ok()?;
    let mut s = *regs;
    for i in 0..32 {
        s[Reg::x(0).0 as usize + i] = u.reg_read(gpr(i)).unwrap();
        let v = Reg::v(i as u8, false).0 as usize;
        let b = u.reg_read_long(A::Q0 as i32 + i as i32).unwrap();
        s[v] = u64::from_le_bytes(b[..8].try_into().unwrap());
        s[v + 1] = u64::from_le_bytes(b[8..16].try_into().unwrap());
    }
    let f = u.reg_read(A::NZCV).unwrap();
    for (r, b) in NZCV {
        s[r.0 as usize] = f >> b & 1;
    }
    s[Reg::TPIDR.0 as usize] = u.reg_read(A::TPIDR_EL0).unwrap();
    let pc = u.reg_read(A::PC).unwrap();
    let mut m = BTreeMap::new();
    for (d, n) in u.get_data().clone() {
        let mut b = vec![0; n];
        u.mem_read(d, &mut b).unwrap();
        m.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
    }
    if de_estado(code[0]) {
        s[ESTADO] = u.reg_read(A::FPCR).unwrap() | u.reg_read(A::FPSR).unwrap();
        m.extend(estado_inicial(&s));
        s[ESTADO] = regs[ESTADO];
    }
    Some((s, pc, m))
}

fn es_memoria(p: u32) -> bool { p >> 25 & 5 == 4 }
fn es_salto(p: u32) -> bool { p >> 26 & 7 == 5 }

fn registros(p: u32, s: u64) -> Regs {
    const F: [f64; 24] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994,
        2147483648.0, -2147483648.0, 4294967295.5, 4294967296.0, 9223372036854775808.0, -9223372036854775808.0, 18446744073709551616.0,
        1e-310, f64::NAN, -2.5, 16777217.0, 1.0000000000000002];
    let mut r = [0u64; Reg::TOTAL];
    let vec0 = Reg::v(0, false).0 as usize;
    for (k, v) in r.iter_mut().enumerate() {
        let x = mez(s ^ (k as u64) << 40);
        let f32s = |x: u64| match x % 9 { 0 => 0x7f80_0001, 1 => 0x0000_0123, _ => (F[(x >> 8) as usize % 24] as f32).to_bits() as u64 };
        *v = match (k, x % 7) {
            (0..=23, _) => x >> 9 & 1,
            _ if k >= vec0 && k < vec0 + 64 => match x % 7 {
                0 | 1 => F[(x >> 8) as usize % 24].to_bits(),
                2 | 3 => f32s(mez(x)) << 32 | f32s(mez(x + 1)),
                4 => u64::from_le_bytes(mez(x).to_le_bytes().map(|b| [0, 1, 0x7f, 0x80, 0xff, 3, b, b][b as usize >> 3 & 7])),
                5 if x >> 60 == 0 => 0x7ff0_0000_0000_0001,
                _ => mez(x),
            },
            (_, 0) => x >> 58,
            (_, 1) => (x >> 58).wrapping_neg(),
            (_, 2) => 1 << (x >> 58),
            (_, 3) => [0, 0x8000_0000, 1 << 63, u64::MAX, 0xffff_ffff, 0x7fff_ffff][(x >> 8) as usize % 6],
            _ => mez(x),
        };
    }
    let x0 = Reg::x(0).0 as usize;
    // Los registros que forman direcciones deben apuntar a memoria válida; las exclusivas exigen alineación.
    let base = 0x4000_0000 + (mez(s) & 0xfff_fff0);
    let rn = (p >> 5 & 31) as usize;
    if es_memoria(p) {
        let alineada = p >> 24 & 0x3f == 8 || p >> 24 & 0x3f == 0x38 && p >> 21 & 1 == 1 && p >> 10 & 3 == 0;
        if s % 3 == 0 && rn != (p >> 16 & 31) as usize {
            r[x0 + (p >> 16 & 31) as usize] = (mez(s + 1) % 0x2000).wrapping_sub(0x1000);
        } else if p >> 27 & 7 == 7 && p >> 21 & 1 == 1 && p >> 10 & 3 == 2 {
            r[x0 + (p >> 16 & 31) as usize] = mez(s + 1) >> 24;
        }
        r[x0 + rn] = base + if alineada { 0 } else { s >> 7 & 15 };
    } else if es_salto(p) {
        r[x0 + rn] = base;
    }
    r[Reg::MON_TAM.0 as usize] = 0;
    if de_estado(p) {
        r[ESTADO] &= DE_FPCR | DE_FPSR;
        // El procesador del oráculo no tiene todos los campos.
        if p & 31 != 31 { r[x0 + (p & 31) as usize] &= 0xffff_ffff_0000_0000 | DE_FPCR | DE_FPSR }
    }
    r
}

/// Campos que distinguen una instrucción de otra, sin registros ni la mayoría de los inmediatos.
fn forma(p: u32) -> u32 {
    let alto_immh = |p: u32| if p >> 19 & 15 == 0 { p & 0xf << 15 } else { 1 << (31 - (p & 15 << 19).leading_zeros()) };
    match p >> 25 & 15 {
        8 | 9 => p & 0xffc0_0000,
        10 | 11 if p >> 24 == 0xd5 => p & 0xffff_ffe0,
        10 | 11 if p >> 24 == 0x54 => p & 0xff00_001f,
        10 | 11 => p & 0xffe0_0000,
        4 | 6 | 12 | 14 if p >> 24 & 0x3b == 0x39 => p & 0xffc0_0000,
        4 | 6 | 12 | 14 if p >> 27 & 7 == 5 => p & 0xffc0_0000,
        4 | 6 | 12 | 14 if p >> 27 & 7 == 3 => p & 0xff00_0000,
        4 | 6 | 12 | 14 => p & 0xffe0_fc00,
        5 | 13 if p >> 24 & 0x10 == 0 => p & 0xffe0_0000,
        5 | 13 => p & 0xffe0_fc00,
        _ if p >> 24 & 0x9f == 0x0f && p >> 23 & 1 == 0 && p >> 10 & 1 == 1 => p & 0xff80_fc00 | alto_immh(p),
        _ if p >> 24 & 0x1f == 0x1f => p & 0xffe0_8000,
        _ if p >> 21 & 1 == 1 && p >> 10 & 3 != 3 && p >> 10 & 1 == 0 && (p >> 17 & 15 == 0 || p >> 17 & 15 == 8 || p >> 24 & 0x5f == 0x1e) => p & 0xffff_fc00,
        _ => p & 0xffe0_fc00,
    }
}

fn nan_igual(a: u64, b: u64) -> bool {
    let d = f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan();
    let h = |s: u32| { let (x, y) = ((a >> s) as u32, (b >> s) as u32); x == y || f32::from_bits(x).is_nan() && f32::from_bits(y).is_nan() };
    a == b || d || h(0) && h(32)
}

/// Ejecuta las palabras una tras otra con la semántica propia.
fn propio(code: &[u32], r0: &Regs) -> Option<(Regs, u64, BTreeMap<u64, u8>)> {
    let (mut r, mut m, mut pc) = (*r0, Mem::default(), IP);
    if de_estado(code[0]) { m.0.extend(estado_inicial(r0)) }
    for (i, p) in code.iter().enumerate() {
        let mut g = Grafo::default();
        let pasos = arm64::traducir(&mut g, IP + 4 * i as u64, *p).unwrap();
        pc = match paso(&g, &pasos[0], &mut r, &mut m, 0)? {
            Siguiente::Ir(d) => d.0,
            Siguiente::Llama { a, .. } => a,
            Siguiente::Retorna(d) => d,
        };
    }
    Some((r, pc, m.0))
}

fn compara(code: &[u32], r0: &Regs) -> Option<String> {
    let real = code[0] >> 25 & 7 == 7;
    match (propio(code, r0), oraculo(code, r0)) {
        (None, None) => None,
        (Some((r, pc, m)), Some((q, qpc, qm))) => {
            let mut e = vec![];
            for x in 0..Reg::TOTAL {
                if x == Reg::MON_DIR.0 as usize || x == Reg::MON_TAM.0 as usize {
                    continue;
                }
                if r[x] != q[x] && !(real && x >= 96 && nan_igual(r[x], q[x])) {
                    e.push(format!("r{x}: {:x} frente a {:x}", r[x], q[x]));
                }
            }
            for d in m.keys().chain(qm.keys()) {
                let (x, y) = (m.get(d).copied().unwrap_or(byte(*d)), qm.get(d).copied().unwrap_or(byte(*d)));
                if x != y {
                    e.push(format!("[{d:x}]: {x:x} frente a {y:x}"));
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

/// LDSMAX y LDSMIN de menos de 64 bits: Unicorn 2.1.5 compara la memoria extendida con ceros, contra la
/// definición de Arm. Se comprueba la memoria con una referencia propia, y del oráculo, lo demás.
fn extremo_con_signo(p: u32, r0: &Regs) -> Option<String> {
    let (d, s) = (r0[Reg::x((p >> 5 & 31) as u8).0 as usize], p >> 16 & 31);
    let s = if s == 31 { 0 } else { r0[Reg::x(s as u8).0 as usize] } as i64;
    let m = |n: u64| (0..n).rev().fold(0i64, |a, i| a << 8 | byte(d + i) as i64);
    let (n, a, s) = match p >> 30 { 0 => (1, m(1) as i8 as i64, s as i8 as i64), 1 => (2, m(2) as i16 as i64, s as i16 as i64), _ => (4, m(4) as i32 as i64, s as i32 as i64) };
    let v = if p >> 12 & 1 == 0 { a.max(s) } else { a.min(s) };
    let (r, pc, mp) = propio(&[p], r0)?;
    let (q, qpc, _) = oraculo(&[p], r0)?;
    let bien = (0..96).all(|x| r[x] == q[x]) && pc == qpc && mp == (0..n).map(|i| (d + i, (v >> (8 * i)) as u8)).collect();
    (!bien).then(|| "extremo con signo".into())
}

/// Palabras de las secciones ejecutables de un ELF de 64 bits.
fn codigo(b: &[u8]) -> Vec<u32> {
    let q = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap()) as usize;
    let (sh, n) = (q(40), u16::from_le_bytes([b[60], b[61]]) as usize);
    (0..n).map(|k| sh + 64 * k).filter(|s| b[s + 4] == 1 && b[s + 8] & 4 != 0)
        .flat_map(|s| b[q(s + 24)..q(s + 24) + q(s + 32)].chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()))).collect()
}

#[test]
fn semantica_igual_al_oraculo() {
    let var = |n: &str, d: usize| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (por_forma, azar) = (var("LEV_CASOS", 4), var("LEV_AZAR", 6_000_000));
    let mut formas: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut huecos: HashMap<u32, Vec<u32>> = HashMap::new();
    for a in std::env::var("LEV_BINARIOS_ARM64").unwrap_or_default().split(':').filter(|a| !a.is_empty()) {
        let ps = codigo(&std::fs::read(a).unwrap());
        let mut sin: HashMap<(&str, u32), u64> = HashMap::new();
        for p in &ps {
            match arm64::traducir(&mut Grafo::default(), IP, *p) {
                Err(e) => *sin.entry((e.1, forma(*p))).or_default() += 1,
                Ok(_) => {
                    let v = formas.entry(forma(*p)).or_default();
                    if v.len() < por_forma && !v.contains(p) {
                        v.push(*p);
                    }
                }
            }
        }
        let mut s: Vec<_> = sin.into_iter().collect();
        s.sort_by_key(|x| std::cmp::Reverse((x.1, x.0)));
        let faltan: u64 = s.iter().map(|x| x.1).sum();
        println!("{a}: {} instrucciones, sin semántica {faltan} ({:.3} %)", ps.len(), 100.0 * faltan as f64 / ps.len() as f64);
        for ((m, f), n) in s.iter().take(var("LEV_LISTA", 6)) {
            println!("    {n} {f:08x} {m}");
        }
    }
    let reales = formas.len();
    for i in 0..azar as u64 {
        let mut p = mez(i) as u32;
        // La mitad, en el espacio de SIMD y coma flotante, que es el más poblado.
        if i % 2 == 0 {
            p = p & !(7 << 25) | 7 << 25;
        }
        let (m, tope) = match arm64::traducir(&mut Grafo::default(), IP, p) {
            Ok(_) => (&mut formas, por_forma),
            Err(e) if e.1.contains("sin asignar") => (&mut huecos, 1),
            Err(_) => continue,
        };
        let v = m.entry(forma(p)).or_default();
        if v.len() < tope {
            v.push(p);
        }
    }
    println!("{} formas, {reales} de ellas en los binarios", formas.len());

    let lista: Vec<_> = formas.values().flatten().copied().collect();
    let huecos: Vec<_> = huecos.values().flatten().copied().collect();
    let fallos = Mutex::new(BTreeMap::<u32, (u32, String)>::new());
    let (hechos, admite) = (AtomicU64::new(0), Mutex::new(vec![]));
    let sig = AtomicU64::new(0);
    std::thread::scope(|sc| {
        for _ in 0..12 {
            sc.spawn(|| loop {
                let i = sig.fetch_add(1, Relaxed) as usize;
                if let Some(p) = lista.get(i) {
                    for k in 0..24u64 {
                        hechos.fetch_add(1, Relaxed);
                        let r = registros(*p, mez(k ^ (*p as u64) << 8));
                        let con_signo = p & 0x3f20_ec00 == 0x3820_4000 && p >> 30 < 3;
                        if let Some(e) = if con_signo { extremo_con_signo(*p, &r) } else { compara(&[*p], &r) } {
                            fallos.lock().unwrap().entry(forma(*p)).or_insert((0, format!("[{p:08x}] {e}"))).0 += 1;
                        }
                    }
                } else if let Some(p) = huecos.get(i - lista.len()) {
                    // Lo declarado sin asignar tampoco debería ejecutarlo el oráculo; solo es informativo.
                    if oraculo(&[*p], &registros(*p, 3)).is_some() {
                        admite.lock().unwrap().push(*p);
                    }
                } else {
                    break;
                }
            });
        }
    });
    let mut a = admite.into_inner().unwrap();
    a.sort();
    println!("{} de {} formas «sin asignar» que el oráculo sí ejecuta: {:08x?}", a.len(), huecos.len(), &a[..a.len().min(var("LEV_LISTA", 6) * 10)]);
    let f = fallos.into_inner().unwrap();
    for (k, (n, e)) in f.iter().take(var("LEV_FALLOS", 60)) {
        println!("{k:08x} x{n}: {}", e.chars().take(230).collect::<String>());
    }
    println!("{} ejecuciones, {} formas con diferencias", hechos.load(Relaxed), f.len());
    assert!(f.is_empty());
}

/// MRS y MSR sobre FPCR y FPSR, solas y una tras otra: cambiar uno no toca el otro.
#[test]
fn estado_de_coma_flotante() {
    for i in 0..6000u64 {
        let z = mez(i) as u32;
        let una = |z: u32| 0xd51b_4400 | (z & 1) << 21 | (z >> 1 & 1) << 5 | [0, 1, 5, 30, 31][(z >> 2) as usize % 5];
        let c = [una(z), una(z >> 8), una(z >> 16)];
        let mut r = registros(c[0], mez(i ^ 0x55));
        for p in c { if p & 31 != 31 { r[Reg::x((p & 31) as u8).0 as usize] &= DE_FPCR | DE_FPSR } }
        assert_eq!(compara(&c[..1 + i as usize % 3], &r), None, "{c:08x?}");
    }
}

/// Carga y guarda exclusivas seguidas, para que el monitor esté cerrado sobre la misma dirección.
#[test]
fn exclusivas_en_pareja() {
    let mut n = 0;
    for t in 0..4u32 {
        for (par, ord) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            if par == 1 && t < 2 {
                continue;
            }
            let base = t << 30 | 0x0800_0000 | par << 21 | ord << 15 | 1 << 5;
            let (rt2, rs) = (if par == 1 { 3 } else { 31 }, 31);
            let ld = base | 1 << 22 | rs << 16 | rt2 << 10 | 2;
            let st = base | 6 << 16 | (if par == 1 { 5 } else { 31 }) << 10 | 4;
            // Otra dirección (x7 en vez de x1): la guarda debe fallar.
            let otra = st & !(31 << 5) | 7 << 5;
            for s in 0..32 {
                let mut r = registros(ld, mez(s));
                r[Reg::x(7).0 as usize] = 0x5000_0000;
                for c in [vec![ld, st], vec![ld, otra], vec![ld, st, st], vec![ld, 0xd503_3f5f, st]] {
                    assert_eq!(compara(&c, &r), None, "{c:08x?}");
                    n += 1;
                }
            }
        }
    }
    println!("{n} secuencias exclusivas");
}

/// Ninguna palabra puede provocar un `panic`, y traducir es determinista.
#[test]
fn cualquier_palabra() {
    for i in 0..3_000_000u64 {
        let p = mez(i ^ 0x55) as u32;
        let (mut a, mut b) = (Grafo::default(), Grafo::default());
        let d = if i % 3 == 0 { u64::MAX - 3 } else { mez(i) & !3 };
        assert_eq!(format!("{:?}", arm64::traducir(&mut a, d, p)).len(), format!("{:?}", arm64::traducir(&mut b, d, p)).len());
    }
}
