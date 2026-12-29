//! Contrasta la semántica de SPARC (V8 y V9) con un emulador independiente: palabras al azar y las de los binarios de
//! LEV_BINARIOS_SPARC (rutas separadas por «:»). El emulador solo deja ver los registros generales; los demás se ponen y
//! se recogen con instrucciones, antes y después de la que se prueba.
use lev_nucleo::{emular::*, ir::*, sparc::{self, Modo}};
use std::collections::{BTreeMap, HashMap};
use std::sync::Mutex;
use unicorn_engine::{Arch, HookType, MemType, Mode, Prot, RegisterSPARC as V, Sparc32CpuModel, Sparc64CpuModel, TlbType, Unicorn};

type Regs = [u64; Reg::TOTAL];
type Res = Option<(Regs, u64, BTreeMap<u64, u8>)>;
const IP: u64 = 0x2000_0000;
/// Donde se dejan los registros que no se ven desde fuera.
const S: u64 = 0x6000_0000;
/// Dirección a la que no se llega: en V9 el emulador no siempre se detiene en la de parada, y se cuentan instrucciones.
const FIN: u64 = 0xffff_fff0;
const NOP: u32 = 0x0100_0000;
/// V8, V9 y V8+, que se ejecuta como V9 y se compara en 32 bits.
const MODOS: [Modo; 3] = [Modo { x64: false, v9: false }, Modo { x64: true, v9: true }, Modo { x64: false, v9: true }];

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
        Some((0..n as u64).fold(0, |a, i| a << 8 | *self.0.get(&(d.wrapping_add(i))).unwrap_or(&byte(d.wrapping_add(i))) as u64))
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        (0..n as u64).for_each(|i| { self.0.insert(d.wrapping_add(i), (v >> (8 * (n as u64 - 1 - i))) as u8); });
        Some(())
    }
}
fn bytes(c: &[u32]) -> Vec<u8> {
    c.iter().flat_map(|p| p.to_be_bytes()).collect()
}
fn op3(p: u32) -> u32 { p >> 19 & 63 }
/// Sitio de los registros de prueba con el estado de coma flotante, y sus bits que se comparan.
const ESTADO: usize = Reg::TOTAL - 1;
const BITS: u64 = 0xcf80_03ff;
/// Versión del procesador de 32 bits en el estado, que no cambia.
const VERSION: u64 = 0x0008_0000;
/// ¿Lee o cambia el estado de coma flotante?
fn de_estado(c: &[u32]) -> bool {
    c[0] >> 30 == 3 && matches!(op3(c[0]), 0x21 | 0x25)
}
fn mem(o: u32, rd: u32, n: u32) -> u32 { 3 << 30 | rd << 25 | o << 19 | 1 << 14 | 1 << 13 | n }
fn arit(o: u32, rd: u32, rs1: u32, i: u32) -> u32 { 2 << 30 | rd << 25 | o << 19 | rs1 << 14 | 1 << 13 | i }
fn real(k: u32) -> u32 { 2 * k & 0x1e | k >> 4 }
fn general(k: u8) -> i32 {
    [V::G0, V::O0, V::L0, V::I0][k as usize >> 3] as i32 + (k & 7) as i32
}
/// El emulador de V9 arranca sin permiso para la coma flotante y no deja darlo: se busca su sitio en el estado guardado,
/// que está justo detrás del registro ASI, el único que cambia al escribirlo. `Context` no sirve: para SPARC el
/// emulador no declara el tamaño del estado y lo guarda vacío.
fn activa_reales(u: &mut Unicorn<Datos>) {
    unsafe extern "C" {
        fn uc_context_save(u: *mut core::ffi::c_void, c: *mut u64) -> i32;
        fn uc_context_restore(u: *mut core::ffi::c_void, c: *const u64) -> i32;
    }
    /// Bytes del estado: más allá del permiso y menos que el estado entero.
    const N: usize = 7680;
    fn guarda(u: &Unicorn<Datos>) -> Vec<u64> {
        let mut c = vec![0u64; N / 8 + 32];
        c[0] = N as u64;
        // El primer campo es el tamaño de los datos, que van tras una cabecera de menos de 256 bytes.
        assert_eq!(unsafe { uc_context_save(u.get_handle().cast(), c.as_mut_ptr()) }, 0);
        c
    }
    static SITIO: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let mut c = guarda(u);
    let k = *SITIO.get_or_init(|| {
        let [a, b] = [0x11u32, 0x99].map(|n| {
            u.mem_write(IP + 0x800, &bytes(&[arit(0x30, 3, 0, n)])).unwrap();
            u.emu_start(IP + 0x800, FIN, 0, 1).unwrap();
            guarda(u).iter().flat_map(|p| p.to_le_bytes()).collect::<Vec<u8>>()
        });
        let v: Vec<usize> = (0..a.len()).filter(|i| a[*i] == 0x11 && b[*i] == 0x99).collect();
        assert_eq!(v.len(), 1);
        v[0] + 4
    });
    let mut pon = |k: usize, v: u64| c[k / 8] |= v << (8 * (k % 8));
    // Coma flotante, y ventanas libres y limpias para que `save` no salte al sistema.
    pon(k, 0x10);
    pon(k + 12, 5);
    pon(k + 28, 7);
    assert_eq!(unsafe { uc_context_restore(u.get_handle().cast(), c.as_ptr()) }, 0);
}
#[derive(Default)]
struct Datos { escritas: Vec<(u64, usize)>, fuera: Option<u64>, probando: bool }

/// Ejecuta las instrucciones de `c`, que son una o un salto con su ranura; con `todas`, una detrás de otra.
fn oraculo(c: &[u32], m: Modo, regs: &Regs, todas: bool) -> Res {
    // El SPARC del emulador no admite varios hilos, ni con un emulador en cada uno.
    static UNO: Mutex<()> = Mutex::new(());
    let _uno = UNO.lock().unwrap_or_else(|e| e.into_inner());
    let modo = if m.v9 { Mode::SPARC64 } else { Mode::SPARC32 } | Mode::BIG_ENDIAN;
    let mut u = Unicorn::new_with_data(Arch::SPARC, modo, Datos::default()).unwrap();
    u.ctl_set_cpu_model(if m.v9 { Sparc64CpuModel::SUN_ULTRASPARC_T2 as i32 } else { Sparc32CpuModel::LEON3 as i32 }).unwrap();
    u.ctl_set_tlb_type(TlbType::VIRTUAL).unwrap();
    let pag = |u: &mut Unicorn<Datos>, d: u64, nops: bool| {
        let b = d & !0x1fff;
        u.mem_map(b, 0x2000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x2000).map(|i| if nops { NOP.to_be_bytes()[i as usize & 3] } else { byte(b + i) }).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, IP, true);
    pag(&mut u, S, false);
    let n = if m.v9 { 32 } else { 16 };
    let (mut antes, mut luego) = (vec![], vec![]);
    if m.v9 { antes.push(arit(0x30, 6, 0, 4)) }
    for k in 0..n {
        antes.push(mem(0x23, real(k), 0x100 + 8 * k));
        luego.push(mem(0x27, real(k), 0x100 + 8 * k));
    }
    let (lee, pone) = if m.v9 { (0x0b, 0x0e) } else { (0, 4) };
    antes.extend([mem(0x21, m.v9 as u32, 0), mem(lee, 2, 8), arit(0x30, 0, 2, 0)]);
    luego.extend([mem(0x25, m.v9 as u32, 0), arit(0x28, 2, 0, 0) & !(1 << 13), mem(pone, 2, 8)]);
    if m.v9 {
        antes.extend([mem(lee, 2, 16), arit(0x30, 2, 2, 0)]);
        luego.extend([arit(0x28, 2, 2, 0) & !(1 << 13), mem(pone, 2, 16)]);
    }
    u.mem_write(IP, &bytes(c)).unwrap();
    u.mem_write(IP + 0xc00, &bytes(&luego)).unwrap();
    let fsr = (0..if m.v9 { 4 } else { 1 }).fold(if de_estado(c) { regs[ESTADO] } else { 0 }, |a, n| {
        let que = (0..4).find(|q| regs[sparc::fcc(n, *q).0 as usize] != 0).unwrap();
        a | [1u64, 2, 3, 0][que as usize] << if n == 0 { 10 } else { 30 + 2 * n }
    });
    let cond = |r: [Reg; 4]| r.iter().fold(0, |a, r| a << 1 | regs[r.0 as usize]);
    let icc = cond([Reg::SF, Reg::ZF, Reg::OF, Reg::CF]);
    let palabra = |u: &mut Unicorn<Datos>, d: u64, v: u64| if m.v9 { u.mem_write(d, &v.to_be_bytes()) } else { u.mem_write(d, &(v as u32).to_be_bytes()) }.unwrap();
    palabra(&mut u, S, fsr);
    palabra(&mut u, S + 8, regs[sparc::Y.0 as usize]);
    palabra(&mut u, S + 16, cond(sparc::XCC) << 4 | icc);
    for k in 0..n {
        u.mem_write(S + 0x100 + 8 * k as u64, &regs[Reg::v(k as u8, false).0 as usize].to_be_bytes()).unwrap();
    }
    if !m.v9 {
        // Modo supervisor y coma flotante.
        u.reg_write(V::PSR, 0x1080).unwrap();
    }
    if m.v9 { activa_reales(&mut u) }
    u.mem_write(IP + 0x800, &bytes(&antes)).unwrap();
    u.reg_write(V::G1, S).unwrap();
    u.emu_start(IP + 0x800, FIN, 0, antes.len()).unwrap_or_else(|e| panic!("{e:?} en {:x} {m:?}", u.reg_read(V::PC).unwrap()));
    if !m.v9 {
        u.reg_write(V::PSR, 0x1080 | icc << 20).unwrap();
    }
    let sesgo = |k: u8| if m.x64 && matches!(k, 14 | 30) { sparc::SESGO } else { 0 };
    for k in 1..32 {
        u.reg_write(general(k), regs[Reg::x(k).0 as usize].wrapping_sub(sesgo(k))).unwrap();
    }
    let indirecto = c[0] >> 30 == 2 && op3(c[0]) == 0x38 && !todas;
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, t, d, n, _| { if t == MemType::FETCH_UNMAPPED && indirecto { u.get_data_mut().fuera = Some(d); return false } let e = t == MemType::FETCH_UNMAPPED; let a = pag(u, d, e); let f = d.wrapping_add(n as u64 - 1); if f >> 13 != d >> 13 { pag(u, f, e); } a }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { let x = u.get_data_mut(); if x.probando { x.escritas.push((d, n)) } true }).unwrap();
    u.get_data_mut().probando = true;
    let salta = c.len() == 2 && !todas;
    // Un punto de parada tras `jmpl` estropea el contador de programa del emulador: se para al no encontrar el destino.
    if indirecto {
        let _ = u.emu_start(IP, FIN, 0, 0);
        u.get_data().fuera?;
    } else {
    u.add_code_hook(1, 0, |u, d, _| { let x = u.get_data_mut(); if x.probando && !(IP..IP + 8).contains(&d) { x.fuera.get_or_insert(d); u.emu_stop().unwrap(); } }).unwrap();
    u.emu_start(IP, FIN, 0, if salta { 4 } else { c.len() }).ok()?;
    }
    u.get_data_mut().probando = false;
    let w = if m.x64 { u64::MAX } else { 0xffff_ffff };
    let mut s = *regs;
    for k in 1..32 {
        s[Reg::x(k).0 as usize] = u.reg_read(general(k)).unwrap().wrapping_add(sesgo(k)) & w;
    }
    let pc = if salta { u.get_data().fuera? } else { u.reg_read(V::PC).unwrap() } & w;
    let mut mm = BTreeMap::new();
    for (d, n) in u.get_data().escritas.clone() {
        let mut b = vec![0; n];
        u.mem_read(d, &mut b).ok()?;
        mm.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
    }
    let mut pon = |rs: [Reg; 4], v: u64| rs.into_iter().enumerate().for_each(|(i, r)| s[r.0 as usize] = v >> (3 - i) & 1);
    const ICC: [Reg; 4] = [Reg::SF, Reg::ZF, Reg::OF, Reg::CF];
    if !m.v9 { pon(ICC, u.reg_read(V::PSR).unwrap() >> 20) }
    u.reg_write(V::G1, S).unwrap();
    u.emu_start(IP + 0xc00, FIN, 0, luego.len()).ok()?;
    let palabra = |u: &Unicorn<Datos>, d: u64| { let mut b = [0; 8]; u.mem_read(d, &mut b).unwrap(); let v = u64::from_be_bytes(b); if m.v9 { v } else { v >> 32 } };
    if m.v9 { let v = palabra(&u, S + 16); pon(ICC, v); pon(sparc::XCC, v >> 4) }
    s[sparc::Y.0 as usize] = palabra(&u, S + 8);
    let fsr = palabra(&u, S);
    for n in 0..if m.v9 { 4 } else { 1 } {
        let v = fsr >> if n == 0 { 10 } else { 30 + 2 * n } & 3;
        for q in 0..4 { s[sparc::fcc(n, q).0 as usize] = (v == [1, 2, 3, 0][q as usize]) as u64 }
    }
    for k in 0..n {
        let mut b = [0; 8];
        u.mem_read(S + 0x100 + 8 * k as u64, &mut b).unwrap();
        s[Reg::v(k as u8, false).0 as usize] = u64::from_be_bytes(b);
    }
    if de_estado(c) { mm.extend((0..4).map(|i| (estado_fp(if m.x64 { 64 } else { 32 }) + i, (fsr & (BITS | VERSION)).to_be_bytes()[4 + i as usize]))) }
    Some((s, pc, mm))
}

/// Muy de vez en cuando (una de cada veinte mil) el emulador se queja sin motivo, y al repetir lo mismo no: vale la
/// primera vez que acaba.
fn insiste(c: &[u32], m: Modo, regs: &Regs, todas: bool) -> Res {
    (0..4).find_map(|_| oraculo(c, m, regs, todas))
}

fn propio(c: &[u32], m: Modo, r0: &Regs, ind: u64) -> Res {
    let (mut r, mut mem) = (*r0, Mem::default());
    if de_estado(c) { mem.0.extend((0..4).map(|i| (estado_fp(if m.x64 { 64 } else { 32 }) + i, r0[ESTADO].to_be_bytes()[4 + i as usize]))) }
    let mut g = Grafo::default();
    let pasos = sparc::traducir(&mut g, IP, &bytes(c), m).unwrap();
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
fn aritmetica_real(p: u32) -> bool {
    p >> 30 == 2 && op3(p) == 0x34 && p >> 5 & 0x1ff >= 0x20
}
fn nan_igual(a: u64, b: u64) -> bool {
    let f = |a: u32, b: u32| a == b || f32::from_bits(a).is_nan() && f32::from_bits(b).is_nan();
    f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan() || f(a as u32, b as u32) && f((a >> 32) as u32, (b >> 32) as u32)
}
/// `flushw`: el emulador salta al sistema para vaciar las ventanas, que aquí ya están en la pila.
fn vacia(p: u32) -> bool {
    p >> 30 == 2 && op3(p) == 0x2b
}
fn ventana(c: &[u32]) -> bool {
    c.iter().any(|p| p >> 30 == 2 && matches!(op3(*p), 0x39 | 0x3c | 0x3d))
}
fn compara(c: &[u32], m: Modo, r0: &Regs) -> Option<String> {
    // Un NaN negativo que se convierte a entero: el manual pide el mínimo y el emulador da el máximo.
    let a_int = |p: &u32| p >> 30 == 2 && op3(*p) == 0x34 && matches!(p >> 5 & 0x1ff, 0x81 | 0x82 | 0xd1 | 0xd2) && {
        let (n, doble) = (p & 31, p >> 5 & 3 == 2);
        let v = r0[Reg::v(if doble { (n & 0x1e | (n & 1) << 5) / 2 } else { n / 2 } as u8, false).0 as usize];
        if doble { v >> 63 == 1 && f64::from_bits(v).is_nan() } else { let v = (if n & 1 == 0 { v >> 32 } else { v }) as u32; v >> 31 == 1 && f32::from_bits(v).is_nan() }
    };
    if c.iter().any(a_int) {
        return None;
    }
    let real = c.iter().any(|p| aritmetica_real(*p));
    let (p, p1) = (propio(c, m, r0, 0), propio(c, m, r0, u64::MAX));
    if c.len() == 2 && p.as_ref().is_some_and(|x| (IP..IP + 8).contains(&x.1) || x.1 & 3 != 0) {
        return None;
    }
    let o = if p.is_some() { insiste(c, m, r0, false) } else { oraculo(c, m, r0, false) };
    match (p, p1, o) {
        (None, _, None) => None,
        (Some((r, pc, mm)), Some((r1, ..)), Some((q, qpc, qm))) => diferencias((&r, &r1, pc, &mm), (&q, qpc, &qm), real, m),
        (a, _, b) => Some(format!("falla solo en uno: propio {}, oráculo {}", a.is_none(), b.is_none())),
    }
}
type Mapa = BTreeMap<u64, u8>;
fn diferencias((r, r1, pc, mm): (&Regs, &Regs, u64, &Mapa), (q, qpc, qm): (&Regs, u64, &Mapa), real: bool, m: Modo) -> Option<String> {
    let mut e = vec![];
    for i in (16..21).chain(64..177).chain(if m.x64 { 186..190 } else { 0..0 }) {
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

fn registros(c: &[u32], m: Modo, s: u64) -> Regs {
    const F: [f64; 22] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994,
        2147483648.0, -2147483648.0, 2147483647.5, 9223372036854775808.0, -9223372036854775808.0, -2147483649.0, 1e-310, f64::NAN, -2.5, 16777217.0];
    let mut r = [0u64; Reg::TOTAL];
    r[ESTADO] = mez(s ^ 5) & BITS & 0x3fff_ffff | if m.v9 { 0 } else { VERSION };
    let w = if m.x64 { u64::MAX } else { 0xffff_ffff };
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
    r[sparc::Y.0 as usize] = match mez(s ^ 77) % 3 { 0 => 0, 1 => 0xffff_ffff, _ => mez(s ^ 78) >> 32 };
    for i in 0..32u8 {
        let z = mez(s ^ 0x55 ^ (i as u64) << 41);
        let f = |z: u64| match z % 4 { 0 | 1 => (F[(z >> 8) as usize % 22] as f32).to_bits() as u64, 2 => (z >> 8 & 0x80ff_ffff) | [0, 0x7f80_0000, 0x3f80_0000][(z >> 40) as usize % 3], _ => mez(z) >> 32 };
        r[Reg::v(i, false).0 as usize] = if z & 1 == 0 { F[(z >> 8) as usize % 22].to_bits() } else { f(mez(z)) | f(mez(z ^ 1)) << 32 };
    }
    for n in 0..4 {
        r[sparc::fcc(n, (mez(s) >> (2 * n) & 3) as u32).0 as usize] = 1;
    }
    for (k, x) in [Reg::SF, Reg::ZF, Reg::OF, Reg::CF].into_iter().chain(sparc::XCC).enumerate() {
        r[x.0 as usize] = mez(s) >> (8 + k) & 1;
    }
    let base = |k: u64| 0x4000_0000 + (mez(s ^ k << 50) & 0xfff_fff0);
    for p in c {
        let salta = p >> 30 == 2 && matches!(op3(*p), 0x38 | 0x39);
        if p >> 30 != 3 && !salta {
            continue;
        }
        let (rs1, rs2) = (p >> 14 & 31, p & 31);
        let i = if p >> 13 & 1 == 1 { signo(*p as u64 & 0x1fff, 13) as u64 } else { 0 };
        let mut pon = |n: u32, v: u64| if n != 0 { r[Reg::x(n as u8).0 as usize] = v.wrapping_add(if m.x64 && matches!(n, 14 | 30) { sparc::SESGO } else { 0 }) & w };
        if p >> 13 & 1 == 0 && !matches!(op3(*p), 0x3c | 0x3e) { pon(rs2, mez(s) & 0xf0) }
        pon(rs1, base(2 + salta as u64) - (i & 7) & !(p >> 13 & 1 ^ 1) as u64 | 0);
    }
    r
}

fn forma(p: u32) -> u32 {
    match p >> 30 {
        0 if p >> 22 & 7 == 4 => 4 << 22,
        0 => p & 0xffc0_0000,
        1 => 1 << 30,
        2 if matches!(op3(p), 0x34..=0x36) => p & 0xc1f8_3fe0,
        2 if matches!(op3(p), 0x2c | 0x2f) => p & 0xc1fc_3c00,
        2 if op3(p) == 0x3a => p & 0xfff8_207f,
        2 if (0x25..=0x27).contains(&op3(p)) => p & 0xc1f8_3000,
        _ => p & 0xc1f8_2000,
    }
}
fn al_azar(i: u64, m: Modo) -> u32 {
    let (z, y) = (mez(i), mez(mez(i) ^ 3));
    let mut p = z as u32;
    // Operaciones lógicas de VIS.
    if m.v9 && y % 32 == 1 {
        return p & 0x3e07_c01f | 2 << 30 | 0x36 << 19 | (0x60 | (y >> 8) as u32 & 31) << 5;
    }
    // Reales con el código de operación entre los que existen.
    if y % 4 == 0 {
        let o = [0x01, 0x02, 0x05, 0x06, 0x09, 0x0a, 0x29, 0x2a, 0x41, 0x42, 0x45, 0x46, 0x49, 0x4a, 0x4d, 0x4e, 0x69, 0x81, 0x82, 0x84, 0x88, 0xc4, 0xc6, 0xc8, 0xc9, 0xd1, 0xd2, 0x51, 0x52, 0x55, 0x56][(y >> 8) as usize % 31];
        p = p & 0x3e07_c01f | 2 << 30 | if (0x51..0x57).contains(&o) { 0x35 } else { 0x34 } << 19 | o << 5;
        if !(0x41..0x80).contains(&o) { p &= !0x7_c000 }
        if (0x51..0x57).contains(&o) { p &= if m.v9 { !(0x1c << 25) } else { !(0x1f << 25) } }
        return p;
    }
    if y >> 16 & 1 == 0 && p >> 13 & 1 == 0 { p &= !0x1fe0 }
    // Sin base no hay forma de compensar un desplazamiento sin alinear, ni se salta a cero.
    if p >> 30 == 3 && matches!(op3(p), 0x3c | 0x3e) { p = p & !0x3fe0 | 0x1000 }
    if p >> 30 == 3 || p >> 30 == 2 && matches!(op3(p), 0x38 | 0x39) {
        if p >> 14 & 31 == 0 { p |= 1 << 17 }
        if p >> 13 & 1 == 0 && p >> 14 & 31 == p & 31 { p ^= 1 }
    }
    p
}

/// Comparación de un registro con cero con la condición reservada: el emulador lee fuera de su tabla y se cae.
fn rcond_reservada(p: u32) -> bool {
    let r = match p >> 30 {
        0 if p >> 22 & 7 == 3 => p >> 25 & 7,
        2 if op3(p) == 0x2f || op3(p) == 0x35 && matches!(p >> 5 & 0x1f, 5..=7) => p >> 10 & 7,
        _ => 1,
    };
    r & 3 == 0
}
fn traduce(c: &[u32], m: Modo) -> Result<(), lev_nucleo::arm64::NoSoportada> {
    sparc::traducir(&mut Grafo::default(), IP, &bytes(c), m).map(|_| ())
}
fn codigo(ruta: &str) -> (Modo, Vec<u32>) {
    use object::{Object, ObjectSection};
    let b = std::fs::read(ruta).unwrap();
    let o = object::File::parse(&*b).unwrap();
    let v = o.sections().filter(|s| s.kind() == object::SectionKind::Text && !s.name().unwrap_or("").starts_with(".plt")).flat_map(|s| s.data().unwrap().chunks_exact(4).map(|x| u32::from_be_bytes(x.try_into().unwrap())).collect::<Vec<_>>()).collect();
    (Modo { x64: o.is_64(), v9: true }, v)
}

#[test]
fn igual_que_el_emulador() {
    let var = |n: &str, d: usize| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let por_forma = var("LEV_POR_FORMA", 6);
    let mut formas: HashMap<(usize, u32), Vec<Vec<u32>>> = HashMap::new();
    let mut huecos: HashMap<(usize, u32), Vec<u32>> = HashMap::new();
    for a in std::env::var("LEV_BINARIOS_SPARC").unwrap_or_default().split(':').filter(|x| !x.is_empty()) {
        let (m, ps) = codigo(a);
        let k = if m.x64 { 1 } else { 2 };
        let mut sin: HashMap<(&'static str, u32), (u64, u32)> = HashMap::new();
        for (i, p) in ps.iter().enumerate() {
            let salta = sparc::es_salto(*p) && !sparc::sin_ranura(*p);
            let c = if salta { vec![*p, ps.get(i + 1).copied().unwrap_or(NOP)] } else { vec![*p] };
            match traduce(&c, m) {
                Ok(_) => { let v = formas.entry((k, forma(*p))).or_default(); if v.len() < por_forma && !v.contains(&c) { v.push(c) } }
                Err(e) => { let x = sin.entry((e.1, forma(e.0))).or_insert((0, *p)); x.0 += 1 }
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
            let p = al_azar(i ^ (k as u64) << 50, m);
            let mut c = vec![p];
            if sparc::es_salto(p) && !sparc::sin_ranura(p) {
                // Ranura: otra al azar que se traduzca.
                c.push((0..20).map(|j| al_azar(mez(i ^ j << 40), m)).find(|r| !sparc::es_salto(*r) && !(p >> 30 >= 1 && r >> 30 == 3) && !de_estado(&[*r]) && !vacia(*r) && traduce(&[p, *r], m).is_ok()).unwrap_or(NOP));
            }
            // El emulador no tiene ventanas que recuperar: van en su propia prueba.
            if ventana(&c) || vacia(p) {
                continue;
            }
            match traduce(&c, m) {
                Ok(_) => { let v = formas.entry((k, forma(p))).or_default(); if v.len() < por_forma { v.push(c) } }
                Err(e) if e.1 == "sin asignar" && !rcond_reservada(e.0) => { huecos.entry((k, forma(p))).or_insert(c); }
                Err(_) => {}
            }
        }
    }
    println!("{} formas, {reales} de ellas en los binarios", formas.len());
    let lista: Vec<_> = formas.iter().flat_map(|(k, v)| v.iter().filter(|c| !ventana(c)).map(|c| (*k, c))).collect();
    let huecos: Vec<_> = huecos.iter().map(|(k, c)| (k.0, c)).collect();
    let (mut f, mut hechos, mut a) = (BTreeMap::<(usize, u32), (u32, String)>::new(), 0, vec![]);
    for (q, c) in &lista {
        for k in 0..var("LEV_VECES", 5) as u64 {
            hechos += 1;
            if let Some(e) = compara(c, MODOS[q.0], &registros(c, MODOS[q.0], mez(k ^ (c[0] as u64) << 8))) {
                f.entry(*q).or_insert((0, format!("{c:08x?} {e}"))).0 += 1;
            }
        }
    }
    a.extend(huecos.iter().filter(|(k, c)| oraculo(c, MODOS[*k], &registros(c, MODOS[*k], 3), false).is_some()).map(|(k, c)| (*k, c[0])));
    a.sort();
    println!("{} de {} formas «sin asignar» que el oráculo sí ejecuta: {:08x?}", a.len(), huecos.len(), &a.iter().take(var("LEV_HUECOS", 40)).collect::<Vec<_>>());
    for (k, (n, e)) in f.iter().take(var("LEV_FALLOS", 60)) {
        println!("{k:x?} x{n}: {}", e.chars().take(230).collect::<String>());
    }
    println!("{} ejecuciones, {} formas con diferencias", hechos, f.len());
    assert!(f.is_empty());
}

/// `save` y `restore` seguidas dejan lo que haya en los registros propios de quien llama, y cada una pasa lo que debe.
#[test]
fn ventanas() {
    for i in 0..4000u64 {
        let z = mez(i);
        let m = MODOS[i as usize & 1];
        let imm = |z: u64, o: u32| 2 << 30 | (z as u32 & 0x3e07_ffff) | 1 << 13 | o << 19;
        // La pila nueva queda por debajo de la de quien llama.
        let c = [2 << 30 | 14 << 25 | 0x3c << 19 | 14 << 14 | 1 << 13 | (-((z & 0x7f0) as i32 + 0x100)) as u32 & 0x1fff, imm(mez(z), 0x3d)];
        let mut r = registros(&c, m, z);
        r[Reg::x(14).0 as usize] = 0x5000_0000 + (z >> 32 & 0xffff0);
        let (mut p, mut mem) = (r, Mem::default());
        let mut p1 = r;
        let mut m1 = Mem::default();
        for (k, x) in c.iter().enumerate() {
            let mut g = Grafo::default();
            let pasos = sparc::traducir(&mut g, IP + 4 * k as u64, &x.to_be_bytes(), m).unwrap();
            paso(&g, &pasos[0], &mut p, &mut mem, 0).unwrap();
            paso(&g, &pasos[0], &mut p1, &mut m1, u64::MAX).unwrap();
            let (q, qpc, _) = insiste(&c[..=k], m, &r, true).unwrap();
            assert_eq!(diferencias((&p, &p1, IP + 4 * k as u64 + 4, &Mapa::new()), (&q, qpc, &Mapa::new()), false, m), None, "{k} {c:08x?} {m:?}");
        }
        // Lo recuperado no depende de lo que quedara en la ventana nueva.
        assert!((64..96).all(|k| p[k] == p1[k] || k == 64 + (c[1] >> 25 & 31) as usize), "{c:08x?}");
    }
}

/// Ninguna palabra puede provocar un `panic`.
#[test]
fn cualquier_palabra() {
    for i in 0..1_500_000u64 {
        let b: Vec<u8> = [mez(i), mez(i ^ 0x77 << 32)].iter().flat_map(|x| x.to_le_bytes()).take(i as usize % 14).collect();
        for m in MODOS {
            let dir = if i % 3 == 0 { u64::MAX - 3 } else { mez(i) & !3 };
            let _ = sparc::traducir(&mut Grafo::default(), dir, &b, m);
        }
    }
}
