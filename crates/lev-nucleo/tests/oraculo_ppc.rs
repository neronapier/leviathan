//! Contrasta la semántica de PowerPC (32 bits, y 64 en los dos órdenes de bytes) con un emulador
//! independiente: palabras al azar y las de los binarios de LEV_BINARIOS_PPC (rutas separadas por «:»).
use lev_nucleo::{emular::*, ir::*, ppc::{self, Modo}};
use std::collections::{BTreeMap, HashMap};
use std::sync::{atomic::{AtomicU64, Ordering::Relaxed}, Mutex};
use unicorn_engine::{Arch, HookType, Mode, PpcCpuModel, Prot, RegisterPPC as P, TlbType, Unicorn};

type Regs = [u64; Reg::TOTAL];
type Res = Option<(Regs, u64, BTreeMap<u64, u8>)>;
const IP: u64 = 0x2000_0000;
/// Código que carga y guarda XER y los vectores, y su memoria.
const AUX: u64 = 0x3000_0000;
const DATOS: u64 = 0x3001_0000;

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
struct Mem(BTreeMap<u64, u8>, Vec<u64>, bool);
impl Memoria for Mem {
    fn leer(&mut self, d: u64, n: u8) -> Option<u64> {
        self.1.extend([d, d.wrapping_add(n as u64 - 1)]);
        let v = |a: u64, i: u64| a << 8 | *self.0.get(&(d.wrapping_add(i))).unwrap_or(&byte(d.wrapping_add(i))) as u64;
        Some(if self.2 { (0..n as u64).fold(0, v) } else { (0..n as u64).rev().fold(0, v) })
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        self.1.extend([d, d.wrapping_add(n as u64 - 1)]);
        (0..n as u64).for_each(|i| { self.0.insert(d.wrapping_add(i), (v >> (8 * if self.2 { n as u64 - 1 - i } else { i })) as u8); });
        Some(())
    }
}

const MODOS: [Modo; 3] = [Modo { x64: false, mayor: true }, Modo { x64: true, mayor: true }, Modo { x64: true, mayor: false }];

/// Sitio de los registros de prueba con el estado de coma flotante, y sus bits que se comparan.
const ESTADO: usize = Reg::TOTAL - 1;
const BITS: u64 = 0x9fff_f7ff;
/// ¿Lee o cambia el estado de coma flotante?
fn de_estado(p: u32) -> bool {
    p >> 26 == 63 && matches!(p >> 1 & 0x3ff, 38 | 64 | 70 | 134 | 583 | 711)
}
fn estado_inicial(r: &Regs, ptr: u8, mayor: bool) -> impl Iterator<Item = (u64, u8)> {
    let v = r[ESTADO] as u32;
    let b = if mayor { v.to_be_bytes() } else { v.to_le_bytes() };
    (0..4).map(move |i| (estado_fp(ptr) + i as u64, b[i]))
}
type Uc = Unicorn<'static, Vec<(u64, usize)>>;
fn pagina(u: &mut Unicorn<Vec<(u64, usize)>>, d: u64) -> bool {
    let b = d & !0xfff;
    u.mem_map(b, 0x1000, Prot::ALL).is_ok() && {
        let v: Vec<u8> = (0..0x1000).map(|i| byte(b + i)).collect();
        u.mem_write(b, &v).is_ok()
    }
}
/// `grande`: un procesador de 64 bits, que también puede estar en modo de 32.
struct Oraculo { u: Uc, m: Modo, grande: bool }
impl Oraculo {
    fn nuevo(m: Modo, grande: bool) -> Self {
        let modo = if grande { Mode::PPC64 } else { Mode::PPC32 } | Mode::BIG_ENDIAN;
        let mut u: Uc = Unicorn::new_with_data(Arch::PPC, modo, vec![]).unwrap();
        // Con 64 bits el emulador se equivoca de modelo al elegirlo; el suyo por omisión es POWER10.
        if !grande {
            u.ctl_set_cpu_model(PpcCpuModel::UC_CPU_PPC32_7447A_V1_2 as i32).unwrap();
        }
        u.ctl_set_tlb_type(TlbType::VIRTUAL).unwrap();
        u.mem_map(IP, 0x1000, Prot::ALL).unwrap();
        u.mem_map(AUX, 0x20000, Prot::ALL).unwrap();
        u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, |u, _, d, n, _| {
            let f = d.wrapping_add(n as u64 - 1);
            pagina(u, d) | pagina(u, f)
        }).unwrap();
        u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().push((d, n)); true }).unwrap();
        // r3 lleva XER, r4 recorre la memoria; se usan antes de fijar los registros y después de leerlos.
        let nv = if grande { 64u32 } else { 32 };
        let (carga, guarda) = if grande { (0x7c00_2698u32, 0x7c00_2798u32) } else { (0x7c00_20ce, 0x7c00_21ce) };
        for (sitio, xer, v) in [(AUX, 0x7c61_03a6u32, carga), (AUX + 0x1000, 0x7c61_02a6, guarda)] {
            let mut c = vec![xer];
            for n in 0..nv {
                c.extend([v | (n & 31) << 21 | n >> 5, 0x3884_0010]);
            }
            // Una escritura condicional cierra la reserva.
            c.push(0x7c60_212d);
            let b: Vec<u8> = c.iter().flat_map(|p| p.to_be_bytes()).collect();
            u.mem_write(sitio, &b).unwrap();
        }
        Oraculo { u, m, grande }
    }
    fn msr(&mut self, le: bool) {
        let v = if self.grande { (self.m.x64 as u64) << 63 | 1 << 23 } else { 0 } | 1 << 25 | 1 << 13 | le as u64;
        self.u.reg_write(P::MSR, v).unwrap();
    }
    fn aux(&mut self, sitio: u64) {
        self.msr(false);
        self.u.reg_write(P::R4, DATOS).unwrap();
        let n = if self.grande { 130 } else { 66 };
        if let Err(e) = self.u.emu_start(sitio, sitio + 4 * n, 0, 0) {
            panic!("{e:?} en {:x} {:x} {:?}", self.u.reg_read(P::PC).unwrap(), self.u.reg_read(P::MSR).unwrap(), self.m);
        }
    }
    /// Índice en memoria de cada vector.
    fn vectores(&self) -> std::ops::Range<u32> { if self.grande { 0..64 } else { 32..64 } }

    /// `toca`: direcciones que usará; dar su página de antemano evita fallos del emulador al crearlas a medias.
    fn ejecuta(&mut self, p: u32, regs: &Regs, toca: &[u64]) -> Res {
        let m = self.m;
        for d in toca {
            pagina(&mut self.u, *d);
        }
        let vale = |r: Reg| regs[r.0 as usize];
        let v: Vec<u8> = self.vectores().flat_map(|n| [vale(ppc::vsr(n, 0)), vale(ppc::vsr(n, 1))]).flat_map(|x| x.to_be_bytes()).collect();
        self.u.mem_write(DATOS, &v).unwrap();
        self.u.reg_write(P::R3, vale(ppc::SO) << 31 | vale(ppc::OV) << 30 | vale(ppc::CA) << 29).unwrap();
        self.aux(AUX);
        if !self.grande {
            for n in 0..32 {
                self.u.reg_write(P::FPR0 as i32 + n as i32, vale(ppc::vsr(n, 0))).unwrap();
            }
        }
        for n in 0..32u8 {
            self.u.reg_write(P::R0 as i32 + n as i32, vale(Reg::x(n))).unwrap();
        }
        self.u.reg_write(P::LR, vale(ppc::LR)).unwrap();
        self.u.reg_write(P::CTR, vale(ppc::CTR)).unwrap();
        self.u.reg_write(P::CR, (0..32).fold(0, |a, i| a << 1 | vale(ppc::cr(i)))).unwrap();
        self.msr(!m.mayor);
        self.u.mem_write(IP, &if m.mayor { p.to_be_bytes() } else { p.to_le_bytes() }).unwrap();
        self.u.ctl_remove_cache(IP, IP + 4).unwrap();
        if de_estado(p) { self.u.reg_write(P::FPSCR, regs[ESTADO]).unwrap() }
        self.u.get_data_mut().clear();
        let bien = self.u.emu_start(IP, 0xffff_fff0, 0, 1).is_ok();
        let w = masc(if m.x64 { 64 } else { 32 });
        let mut s = *regs;
        let pc = self.u.reg_read(P::PC).unwrap() & w;
        for n in 0..32u8 {
            s[Reg::x(n).0 as usize] = self.u.reg_read(P::R0 as i32 + n as i32).unwrap() & w;
            if !self.grande {
                s[ppc::vsr(n as u32, 0).0 as usize] = self.u.reg_read(P::FPR0 as i32 + n as i32).unwrap();
            }
        }
        s[ppc::LR.0 as usize] = self.u.reg_read(P::LR).unwrap() & w;
        s[ppc::CTR.0 as usize] = self.u.reg_read(P::CTR).unwrap() & w;
        let cr = self.u.reg_read(P::CR).unwrap();
        for i in 0..32 {
            s[ppc::cr(i).0 as usize] = cr >> (31 - i) & 1;
        }
        // Memoria escrita, que se deja como estaba.
        let mut mm = BTreeMap::new();
        // Algunas escrituras no avisan: también se mira donde escribe la semántica propia.
        let mut escrito = self.u.get_data().clone();
        escrito.extend(toca.iter().filter(|d| **d & !0xfff != IP).map(|d| (d & !7, 8)));
        for (d, n) in &escrito {
            let mut b = vec![0; *n];
            if self.u.mem_read(*d, &mut b).is_ok() {
                mm.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
            }
        }
        for (d, n) in escrito {
            if mm.contains_key(&d) {
                self.u.mem_write(d, &(0..n as u64).map(|i| byte(d + i)).collect::<Vec<_>>()).unwrap();
            }
        }
        if de_estado(p) {
            let mut r = [0; Reg::TOTAL];
            r[ESTADO] = self.u.reg_read(P::FPSCR).unwrap() & BITS;
            mm.extend(estado_inicial(&r, if m.x64 { 64 } else { 32 }, m.mayor));
            self.u.reg_write(P::FPSCR, 0).unwrap();
        }
        self.aux(AUX + 0x1000);
        let xer = self.u.reg_read(P::R3).unwrap();
        for (r, i) in [(ppc::SO, 31), (ppc::OV, 30), (ppc::CA, 29)] {
            s[r.0 as usize] = xer >> i & 1;
        }
        let mut b = vec![0u8; v.len()];
        self.u.mem_read(DATOS, &mut b).unwrap();
        for (i, n) in self.vectores().enumerate() {
            for j in 0..2 {
                let k = 16 * i + 8 * j;
                s[ppc::vsr(n, j as u32).0 as usize] = u64::from_be_bytes(b[k..k + 8].try_into().unwrap());
            }
        }
        bien.then_some((s, pc, mm))
    }
}

fn propio(p: u32, m: Modo, r0: &Regs, ind: u64, toca: &mut Vec<u64>) -> Res {
    let (mut r, mut mem) = (*r0, Mem(BTreeMap::new(), vec![], m.mayor));
    let estado = estado_fp(if m.x64 { 64 } else { 32 });
    if de_estado(p) { mem.0.extend(estado_inicial(r0, if m.x64 { 64 } else { 32 }, m.mayor)) }
    let mut g = Grafo::default();
    let pasos = ppc::traducir(&mut g, IP, p, m).unwrap();
    let mut k = 0;
    let pc = loop {
        let s = paso(&g, &pasos[k], &mut r, &mut mem, ind);
        toca.extend(mem.1.drain(..).filter(|d| *d & !15 != estado));
        match s? {
            Siguiente::Ir(d) if d.1 != 0 => { assert!(d.0 == IP && d.1 as usize > k); k = d.1 as usize }
            Siguiente::Ir(d) => break d.0,
            Siguiente::Llama { a, .. } | Siguiente::Retorna(a) => break a,
        }
    };
    toca.push(pc);
    Some((r, pc, mem.0))
}

/// Aritmética real, que puede dar un NaN de carga libre: 64, un f64 (o dos); 32, f32 en cada palabra.
fn real(p: u32) -> u32 {
    let (x, v) = (p >> 1 & 0x3ff, p >> 2 & 0x1ff);
    match p >> 26 {
        59 => 64,
        // Este oráculo calla los NaN de xscvspdpn, que el manual conserva.
        60 if v == 331 => 64,
        63 if x & 31 >= 18 || matches!(x, 12 | 392 | 424 | 456 | 488) => 64,
        60 if p >> 4 & 3 == 3 => 0,
        60 => {
            let y = p >> 3 & 0xff;
            let arit = y & 0x9f < 32 && matches!(y & 31, 0 | 8 | 16 | 24 | 1 | 9 | 17 | 25) || matches!(y & 0x9f, 129 | 137 | 145 | 153);
            if arit || matches!(y, 160 | 168 | 224 | 232 | 192 | 200) { return if y & 0x60 == 0x40 { 32 } else { 64 } }
            match v { 265 | 393 | 139 | 137 | 153 | 169 | 185 | 171 => 32, 281 | 329 | 75 | 11 | 73 | 89 | 105 | 121 | 107 | 203 | 201 | 217 | 233 | 249 | 235 | 457 => 64, _ => 0 }
        }
        _ => 0,
    }
}
fn nan_igual(a: u64, b: u64, e: u32) -> bool {
    let f = |a: u32, b: u32| a == b || f32::from_bits(a).is_nan() && f32::from_bits(b).is_nan();
    if e == 64 { f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan() } else { f(a as u32, b as u32) && f((a >> 32) as u32, (b >> 32) as u32) }
}

/// Casos en que este oráculo contradice al manual: las conversiones a entero de valores positivos que no caben
/// (los trata como NaN en vez de saturar) y xscmpudp y xscmpodp con NaN (activan también GT; fcmpu no).
fn aparta(p: u32, r: &Regs) -> bool {
    let (x, v) = (p >> 1 & 0x3ff, p >> 2 & 0x1ff);
    let b = p >> 11 & 31 | if p >> 26 == 60 { (p & 2) << 4 } else { 0 };
    let a = p >> 16 & 31 | (p & 4) << 3;
    let b = [r[ppc::vsr(b, 0).0 as usize], r[ppc::vsr(b, 1).0 as usize]];
    let tope = match (p >> 26, x, v) {
        (60, _, _) if matches!(p >> 3 & 0xff, 35 | 43) && p >> 4 & 3 != 3 => return f64::from_bits(b[0]).is_nan() || f64::from_bits(r[ppc::vsr(a, 0).0 as usize]).is_nan(),
        (63, 14 | 15, _) | (60, _, 88 | 216 | 152) => 31,
        (63, 142 | 143, _) | (60, _, 72 | 200 | 136) => 32,
        (63, 814 | 815, _) | (60, _, 344 | 472) => 63,
        (63, 942 | 943, _) | (60, _, 328 | 456) => 64,
        _ => return false,
    };
    // Con margen de una unidad por el redondeo.
    let tope = 2f64.powi(tope) - 1.0;
    if p >> 26 == 60 && matches!(v, 152 | 136) {
        return b.iter().any(|b| f32::from_bits(*b as u32) as f64 >= tope || f32::from_bits((b >> 32) as u32) as f64 >= tope);
    }
    b.iter().any(|b| f64::from_bits(*b) >= tope)
}
/// El oráculo redondea dos veces los productos con suma en simple: lo que daría así.
fn dos_redondeos(p: u32, r: &Regs) -> Option<u64> {
    if p >> 26 != 59 || p >> 1 & 31 < 28 {
        return None;
    }
    let f = |n: u32| f64::from_bits(r[ppc::vsr(p >> n & 31, 0).0 as usize]);
    let v = f(16).mul_add(f(6), if p & 2 == 0 { -f(11) } else { f(11) }) as f32 as f64;
    Some((if p & 4 != 0 { -v } else { v }).to_bits())
}

fn compara(o: &mut Oraculo, p: u32, r0: &Regs) -> Option<String> {
    let m = o.m;
    // Con tres valores de lo indefinido: menor, igual y mayor que 0.
    let mut toca = vec![];
    let [r, r1, r2] = [0, u64::MAX, 1].map(|i| propio(p, m, r0, i, &mut toca));
    let r1 = r1.zip(r2);
    match (r, r1, o.ejecuta(p, r0, &toca)) {
        (None, _, None) => None,
        // Con una excepción pendiente y habilitada, el emulador se detiene aunque MSR diga que no.
        (Some((_, _, mm)), _, None) if de_estado(p) && {
            let b = [0, 1, 2, 3].map(|i| mm[&(estado_fp(if m.x64 { 64 } else { 32 }) + i)]);
            let v = if m.mayor { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) };
            (v | (v & 0x01f8_0700 != 0) as u32 * 0x2000_0000) >> 22 & v & 0xf8 != 0
        } => None,
        (Some((r, pc, mm)), Some(((r1, ..), (r2, ..))), Some((q, qpc, qm))) => {
            let mut e = vec![];
            // La reserva no se ve desde fuera; `reservas_en_pareja` la prueba.
            for i in (0..200).filter(|i| !matches!(i, 193 | 194)) {
                let sabe = !(r[i] ^ r1[i] | r[i] ^ r2[i]);
                let nan = real(p);
                let vector = (0..64).any(|n| (0..2).any(|h| ppc::vsr(n, h).0 as usize == i));
                if (r[i] ^ q[i]) & sabe != 0 && Some(q[i]) != dos_redondeos(p, r0) && !(nan > 0 && vector && nan_igual(r[i] & sabe, q[i] & sabe, nan)) {
                    e.push(format!("r{i}: {:x} frente a {:x}", r[i], q[i]));
                }
            }
            for d in mm.keys().chain(qm.keys()) {
                let (a, b) = (mm.get(d).copied().unwrap_or(byte(*d)), qm.get(d).copied().unwrap_or(byte(*d)));
                // El emulador quita FI al tocar el FPSCR.
                let fi = estado_fp(if m.x64 { 64 } else { 32 }) + if m.mayor { 1 } else { 2 };
                if a != b && !(*d == fi && a | 2 == b | 2) {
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

/// Las que exigen operandos representables en simple.
fn en_simple(p: u32) -> bool {
    let (x, y) = (p >> 1 & 0x3ff, p >> 3 & 0xff);
    match p >> 26 {
        59 => !matches!(x, 846 | 974),
        52 | 53 => true,
        61 => p & 3 == 3,
        31 => matches!(x, 663 | 695 | 652),
        60 => y & 0xe0 == 0 && matches!(y, 0 | 8 | 16 | 24 | 1 | 9 | 17 | 25) || matches!(y, 129 | 137 | 145 | 153) || matches!(p >> 2 & 0x1ff, 11 | 267),
        _ => false,
    }
}
fn registros(p: u32, m: Modo, s: u64) -> Regs {
    const F: [f64; 22] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994,
        2147483648.0, -2147483648.0, 2147483647.5, 9223372036854775808.0, -9223372036854775808.0, -2147483649.0, 1e-310, f64::NAN, -2.5, 16777217.0];
    let mut r = [0u64; Reg::TOTAL];
    r[ESTADO] = mez(s ^ 5) & BITS;
    let w = masc(if m.x64 { 64 } else { 32 });
    let general = |z: u64| {
        let v = match z % 7 {
            0 => z >> 58,
            1 => (z >> 58).wrapping_neg(),
            2 => 1 << (z >> 58),
            3 => [0, 0x8000_0000, 1 << 63, u64::MAX, 0xffff_ffff, 0x7fff_ffff, 0xffff_ffff_8000_0000, i64::MAX as u64][(z >> 8) as usize % 8],
            _ => mez(z),
        };
        (if z >> 50 & 1 == 0 { v as i32 as u64 } else { v }) & w
    };
    for i in 0..32u8 {
        r[Reg::x(i).0 as usize] = general(mez(s ^ (i as u64) << 40));
    }
    let simple = en_simple(p);
    for i in 0..128u32 {
        let z = mez(s ^ 0x55 ^ (i as u64) << 41);
        let f = |z: u64| match z % 4 { 0 | 1 => (F[(z >> 8) as usize % 22] as f32).to_bits() as u64, 2 => (z >> 8 & 0x80ff_ffff) | [0, 0x7f80_0000, 0x3f80_0000][(z >> 40) as usize % 3], _ => mez(z) >> 32 };
        r[ppc::vsr(i / 2, i & 1).0 as usize] = if simple {
            // Los NaN de memoria conservan sus bits: aquí ya están en doble.
            (f32::from_bits(f(mez(z)) as u32) as f64).to_bits()
        } else {
            match z & 7 {
                0..=2 => F[(z >> 8) as usize % 22].to_bits(),
                3 | 4 => f(mez(z)) | f(mez(z ^ 1)) << 32,
                5 => mez(z) & 0x1f1f_1f1f_1f1f_1f1f,
                6 => [0, u64::MAX, 0x8000_7fff_00ff_ff00, 0x0101_0101_0101_0101][(z >> 8) as usize % 4],
                _ => mez(z),
            }
        };
    }
    if mez(s) & 3 == 0 {
        // Vectores iguales, para las comparaciones.
        let (a, b) = (p >> 16 & 31, p >> 11 & 31);
        for h in 0..2 {
            r[ppc::vsr(b + 32, h).0 as usize] = r[ppc::vsr(a + 32, h).0 as usize];
        }
    }
    for i in 0..32 {
        r[ppc::cr(i).0 as usize] = mez(s ^ 9) >> i & 1;
    }
    for (i, x) in [ppc::SO, ppc::OV, ppc::CA].into_iter().enumerate() {
        r[x.0 as usize] = mez(s ^ 10) >> i & 1;
    }
    r[ppc::LR.0 as usize] = 0x1000_0000 + (mez(s ^ 11) & 0xfff_fffc);
    r[ppc::CTR.0 as usize] = if mez(s ^ 12) & 3 == 0 && p >> 26 == 16 { 1 } else { 0x5000_0000 + (mez(s ^ 12) & 0xfff_fffc) };
    let (ra, rb) = (p >> 16 & 31, p >> 11 & 31);
    let base = 0x4000_0000 + (mez(s ^ 13) & 0xfff_fff0);
    let mut pon = |n: u32, v: u64| r[Reg::x(n as u8).0 as usize] = v & w;
    match p >> 26 {
        32..=58 | 61 | 62 => pon(ra, base + (mez(s) & 3)),
        31 if memoria(p) => {
            // Las reservas exigen direcciones alineadas.
            let a = if matches!(p >> 1 & 0x3ff, 20 | 52 | 84 | 116 | 150 | 214 | 694 | 726) { 0 } else { mez(s) & 15 };
            if ra == 0 { pon(rb, base + a) } else if ra == rb { pon(rb, base / 2 & !15) } else { pon(rb, (mez(s) >> 8 & 0xf0).wrapping_sub(0x80)); pon(ra, base + a) }
        }
        _ => {}
    }
    r
}
fn memoria(p: u32) -> bool {
    let x = p >> 1 & 0x3ff;
    p >> 26 == 31 && (matches!(x & 31, 20..=23) && !matches!(x, 598 | 854 | 1014) || matches!(x & 31, 12 | 13) && x != 13 || matches!(x, 7 | 39 | 71 | 103 | 135 | 167 | 199 | 231 | 359 | 487))
}

fn forma(p: u32) -> u32 {
    let o = p & 0xfc00_0000;
    match p >> 26 {
        4 if p & 63 >= 32 => o | p & 63,
        4 => o | p & 0x7ff | if p & 0x7ff == 0x602 { p & 0x1f_0000 } else { 0 },
        16 => o | p & 0x03c0_0003,
        18 => o | p & 3,
        19 => o | p & 0x7ff | if p >> 1 & 15 == 0 { p & 0x03c0_0000 } else { 0 },
        30 => o | p & 0x1f,
        31 if p >> 1 & 31 == 15 => o | 30,
        31 => o | p & 0x7ff,
        59 | 63 => o | if p >> 1 & 31 >= 18 { p & 0x3f } else { p & 0x7ff },
        60 => o | if p >> 4 & 3 == 3 { 0x30 } else { p & 0x7f8 | if p >> 2 & 0x1ff == 475 { p & 0x1f_0000 } else { 0 } | if p >> 3 & 31 == 10 || p >> 3 & 31 == 2 { 0 } else { p & 4 } },
        57 | 58 | 61 | 62 => o | p & 3,
        10 | 11 => o | p & 0x0020_0000,
        _ => o,
    }
}
fn al_azar(i: u64) -> u32 {
    let (z, y) = (mez(i), mez(mez(i) ^ 3));
    let mut p = z as u32;
    let op = match y % 16 { 0..=3 => 4, 4..=7 => 31, 8..=10 => 60, 11 => 63, 12 => 59, 13 => 19, _ => p >> 26 };
    p = p & 0x03ff_ffff | op << 26;
    if y >> 8 & 3 != 0 && matches!(op, 31 | 59 | 63) { p &= !1; }
    if y >> 16 & 3 == 0 { p &= !0x1f_0000; }
    if y >> 18 & 3 == 0 { p &= !0xf800; }
    if y >> 20 & 3 == 0 { p &= !0x0060_0000; }
    if y >> 22 & 7 == 0 { p &= !0x07c0; }
    p
}

fn traduce(p: u32, m: Modo) -> Result<(), lev_nucleo::arm64::NoSoportada> {
    ppc::traducir(&mut Grafo::default(), IP, p, m).map(|_| ())
}
fn codigo(ruta: &str) -> (Modo, Vec<u32>) {
    use object::{Object, ObjectSection};
    let b = std::fs::read(ruta).unwrap();
    let o = object::File::parse(&*b).unwrap();
    let m = Modo { x64: o.is_64(), mayor: !o.is_little_endian() };
    let v = o.sections().filter(|s| s.kind() == object::SectionKind::Text).flat_map(|s| {
        s.data().unwrap().chunks_exact(4).map(|x| { let x = x.try_into().unwrap(); if m.mayor { u32::from_be_bytes(x) } else { u32::from_le_bytes(x) } }).collect::<Vec<_>>()
    }).collect();
    (m, v)
}

#[test]
fn semantica_igual_al_oraculo() {
    let var = |n: &str, d: usize| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let por_forma = var("LEV_CASOS", 6);
    let mut formas: HashMap<(usize, u32), Vec<u32>> = HashMap::new();
    let mut huecos: BTreeMap<(usize, u32), (u32, &str)> = BTreeMap::new();
    for a in std::env::var("LEV_BINARIOS_PPC").unwrap_or_default().split(':').filter(|a| !a.is_empty()) {
        let (m, ps) = codigo(a);
        let k = MODOS.iter().position(|x| *x == m).expect("modo sin probar");
        let mut sin: HashMap<(&str, u32), (u64, u32)> = HashMap::new();
        // Los ceros son relleno.
        for p in ps.iter().filter(|p| **p != 0) {
            match traduce(*p, m) {
                Err(e) => sin.entry((e.1, forma(*p))).or_insert((0, *p)).0 += 1,
                Ok(_) => {
                    let v = formas.entry((k, forma(*p))).or_default();
                    if v.len() < por_forma / 2 && !v.contains(p) {
                        v.push(*p);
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
        for i in 0..var("LEV_AZAR", 700_000) as u64 {
            let p = al_azar(i ^ (k as u64) << 50);
            match traduce(p, m) {
                Ok(_) => {
                    let v = formas.entry((k, forma(p))).or_default();
                    if v.len() < por_forma {
                        v.push(p);
                    }
                }
                Err(e) if !e.1.contains("campo reservado") => { huecos.entry((k, forma(p))).or_insert((p, e.1)); }
                Err(_) => {}
            }
        }
    }
    println!("{} formas, {reales} de ellas en los binarios", formas.len());
    let mut lista: Vec<_> = formas.iter().flat_map(|(k, v)| v.iter().map(|c| (*k, *c))).collect();
    lista.sort();
    let huecos: Vec<_> = huecos.iter().map(|(k, c)| (k.0, c.0, c.1)).collect();
    let fallos = Mutex::new(BTreeMap::<(usize, u32), (u32, String)>::new());
    let (hechos, apartadas, sig, admite) = (AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), Mutex::new(vec![]));
    std::thread::scope(|sc| {
        for _ in 0..var("LEV_HILOS", 8) {
            sc.spawn(|| {
                let mut os = [None, None, None, None];
                loop {
                    let i = sig.fetch_add(1, Relaxed) as usize;
                    if let Some((f, p)) = lista.get(i) {
                        // Una máquina que vive mucho acaba fallando.
                        if i % 200 < 8 { os = [None, None, None, None]; }
                        // Lo que el modelo de 32 bits no tiene se prueba en uno de 64 en modo de 32.
                        let mut j = f.0;
                        let o = os[j].get_or_insert_with(|| Oraculo::nuevo(MODOS[j], j > 0));
                        let r = registros(*p, MODOS[f.0], 1);
                        let mut toca = vec![];
                        let _ = propio(*p, MODOS[f.0], &r, 0, &mut toca);
                        if j == 0 && o.ejecuta(*p, &r, &toca).is_none() { j = 3; }
                        let o = os[j].get_or_insert_with(|| Oraculo::nuevo(MODOS[0], true));
                        for k in 0..var("LEV_VECES", 5) as u64 {
                            let r = registros(*p, MODOS[f.0], mez(k ^ (*p as u64) << 8));
                            if aparta(*p, &r) {
                                apartadas.fetch_add(1, Relaxed);
                                continue;
                            }
                            hechos.fetch_add(1, Relaxed);
                            if let Some(e) = compara(o, *p, &r) {
                                fallos.lock().unwrap().entry(*f).or_insert((0, format!("{p:08x} {e}"))).0 += 1;
                            }
                        }
                    } else if let Some((k, p, e)) = huecos.get(i - lista.len()) {
                        // En una máquina nueva: puede dejarla en cualquier estado.
                        if Oraculo::nuevo(MODOS[*k], *k > 0).ejecuta(*p, &registros(*p, MODOS[*k], 3), &[]).is_some() {
                            admite.lock().unwrap().push((*k, *p, *e));
                        }
                    } else {
                        break;
                    }
                }
            });
        }
    });
    let mut a = admite.into_inner().unwrap();
    a.sort();
    println!("{} de {} formas rechazadas que el oráculo sí ejecuta", a.len(), huecos.len());
    if var("LEV_HUECOS", 0) > 0 {
        a.iter().for_each(|x| println!("hueco {} {:08x} {}", x.0, x.1, x.2));
    }
    let f = fallos.into_inner().unwrap();
    for (k, (n, e)) in f.iter().take(var("LEV_FALLOS", 60)) {
        println!("{k:x?} x{n}: {}", e.chars().take(230).collect::<String>());
    }
    println!("{} ejecuciones, {} apartadas, {} formas con diferencias", hechos.load(Relaxed), apartadas.load(Relaxed), f.len());
    assert!(f.is_empty());
}

/// Reserva y escritura condicional seguidas: solo escribe con la misma dirección y ancho.
#[test]
fn reservas_en_pareja() {
    for m in MODOS {
        for (lee, escribe) in [(0x7c60_2028u32, 0x7c80_292du32), (0x7c60_2028, 0x7c80_212d)] {
            let mut r = [0; Reg::TOTAL];
            (r[Reg::x(4).0 as usize], r[Reg::x(5).0 as usize]) = (0x4000_0000, 0x4000_0010);
            let mut mem = Mem(BTreeMap::new(), vec![], m.mayor);
            for p in [lee, escribe] {
                let mut g = Grafo::default();
                let s = ppc::traducir(&mut g, IP, p, m).unwrap();
                paso(&g, &s[0], &mut r, &mut mem, 0).unwrap();
            }
            assert_eq!(r[ppc::cr(2).0 as usize], (escribe & 0xf800 == 0x2000) as u64);
        }
    }
}

/// Ninguna palabra puede provocar un `panic`.
#[test]
fn cualquier_palabra() {
    for i in 0..3_000_000u64 {
        let p = if i & 1 == 0 { mez(i) as u32 } else { al_azar(i) };
        for m in MODOS {
            let _ = ppc::traducir(&mut Grafo::default(), if i % 5 == 0 { u64::MAX - 3 } else { mez(i) & !3 }, p, m);
        }
    }
}

/// Cada registro tiene su propio número, por debajo de los que usa el resto del crate, y le cabe su valor.
#[test]
fn numeros_distintos() {
    let mut v: Vec<Reg> = (0..32).map(Reg::x).chain((0..64).flat_map(|n| [ppc::vsr(n, 0), ppc::vsr(n, 1)])).chain([ppc::LR, ppc::CTR, Reg::MON_DIR, Reg::MON_TAM]).collect();
    assert!(v.iter().all(|r| r.ancho() == 64));
    v.extend((0..32).map(ppc::cr).chain([ppc::CA, ppc::SO, ppc::OV]));
    let n = v.len();
    v.sort();
    v.dedup();
    assert!(v.len() == n && v.iter().all(|r| r.0 < 200 && *r != Reg::CANARIO));
}

/// Las que leen o cambian el FPSCR.
#[test]
fn estado_de_coma_flotante() {
    for m in MODOS {
        let mut o = Oraculo::nuevo(m, m.x64);
        for i in 0..4000u64 {
            let z = mez(i) as u32;
            let (x, campos) = [(38, z & 31 << 21), (70, z & 31 << 21), (64, z & 0x039c_0000), (134, z & 0x0380_f000), (583, z & 31 << 21), (711, z & 0x03fe_f800)][i as usize % 6];
            let p = 63 << 26 | campos | x << 1;
            // El emulador no admite el modo no IEEE (NI).
            if x == 38 && p >> 21 & 31 == 29 || p >> 21 & 31 == 28 && x == 134 && p >> 14 & 1 != 0 { continue }
            let r = registros(p, m, mez(i ^ 0x55));
            assert_eq!(compara(&mut o, p, &r), None, "{p:08x} {m:?} estado {:x}", r[ESTADO]);
        }
        // `mtfsfi 7, 0, 1`: la mitad alta ya está a cero. Con otro valor cambiaría el redondeo decimal, que no se sigue.
        let cero = 0xff81_010c;
        assert_eq!(compara(&mut o, cero, &registros(cero, m, 7)), None, "{m:?}");
        assert!(ppc::traducir(&mut Grafo::default(), IP, 0xff81_110c, m).is_err(), "{m:?}");
    }
}
