//! Contrasta SSE4, AVX, AVX2, FMA3 y x87 con el propio procesador: el emulador de `oraculo.rs` no conoce
//! las VEX. Las instrucciones se montan aquí a partir de la tabla de códigos, con registros y datos al azar y
//! toda la memoria dentro de un búfer propio; nunca se ejecuta código de los programas analizados.
#![cfg(all(target_arch = "x86_64", unix))]
use iced_x86::{code_asm::*, Code, Decoder, DecoderOptions, Encoder, EncodingKind, Instruction, MemorySize, OpKind, Register};
use lev_nucleo::{emular::*, f80, ir::*, x86};
use std::collections::{BTreeMap, HashMap};

const MEM: usize = 256;
#[repr(C, align(64))]
#[derive(Clone)]
struct Estado {
    gpr: [u64; 16],
    banderas: u64,
    _a: [u64; 7],
    ymm: [[u64; 4]; 16],
    fpu: [u8; 128],
    mem: [u8; MEM],
}
const FLAGS: [(Reg, u32); 6] = [(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7), (Reg::OF, 11), (Reg::DF, 10)];
/// Registros generales libres; RSI apunta a la memoria y RDI al estado.
const LIBRES: [usize; 7] = [0, 1, 2, 8, 9, 10, 11];

fn mez(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
struct Azar(u64);
impl Azar {
    fn n(&mut self) -> u64 { self.0 = self.0.wrapping_add(1); mez(self.0) }
    fn hasta(&mut self, n: u64) -> u64 { self.n() % n }
    fn f64(&mut self) -> f64 {
        const F: [f64; 20] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994, 2147483648.0, -2147483648.0,
            9223372036854775808.0, 1e-310, f64::NAN, -2.5, 16777217.0, 1.0000000000000002];
        F[self.hasta(20) as usize]
    }
    fn palabra(&mut self) -> u64 {
        match self.hasta(7) {
            0 | 1 => self.f64().to_bits(),
            2 | 3 => ((self.f64() as f32).to_bits() as u64) << 32 | (self.f64() as f32).to_bits() as u64,
            4 => u64::from_le_bytes(self.n().to_le_bytes().map(|b| [0, 1, 0x7f, 0x80, 0xff, 3, b, b][b as usize >> 3 & 7])),
            5 => self.hasta(70),
            _ => self.n(),
        }
    }
    fn f80(&mut self) -> (u64, u16) {
        let m = match self.hasta(6) {
            0 => 1 << 63,
            1 => u64::MAX << self.hasta(64),
            2 => 1 << 63 | self.n() >> self.hasta(64),
            3 => 1 << 63 | self.n() << self.hasta(64),
            4 => (1u64 << 63 | self.n()) ^ (1 << self.hasta(63)),
            _ => 1 << 63 | self.n(),
        };
        let e = match self.hasta(16) {
            0 => return (0, (self.hasta(2) << 15) as u16),
            1 => return (1 << 63, (0x7fff | self.hasta(2) << 15) as u16),
            2 => return (self.n() | self.hasta(2) << 63, (0x7fff | self.hasta(2) << 15) as u16),
            // Subnormales y codificaciones no admitidas.
            3 => return (self.n() >> self.hasta(64), (self.hasta(2) << 15) as u16),
            4 => return (self.n() >> 1, self.n() as u16),
            5 => self.hasta(0x7fff),
            6 => 1 + self.hasta(130),
            7 => 0x7ffe - self.hasta(130),
            // Límites de f32 y f64.
            8 => 0x3fff - 126 - 26 + self.hasta(30),
            9 => 0x3fff - 1022 - 55 + self.hasta(60),
            10 => 0x3fff + [127, 128, 1023, 1024, 15, 31, 63][self.hasta(7) as usize],
            _ => 0x3fff - 3 + self.hasta(68),
        };
        (m, (e | self.hasta(2) << 15) as u16)
    }
}

fn estado(z: &mut Azar) -> Estado {
    let mut e = Estado { gpr: [0; 16], banderas: 0x202, _a: [0; 7], ymm: [[0; 4]; 16], fpu: [0; 128], mem: [0; MEM] };
    e.gpr.iter_mut().for_each(|r| *r = z.palabra());
    e.ymm.iter_mut().flatten().for_each(|r| *r = z.palabra());
    for (_, b) in &FLAGS[..5] {
        e.banderas |= z.hasta(2) << b;
    }
    for c in e.mem.chunks_mut(16) {
        let v = if z.hasta(2) == 0 { let (m, x) = z.f80(); m as u128 | (x as u128) << 64 } else { z.palabra() as u128 | (z.palabra() as u128) << 64 };
        c.copy_from_slice(&v.to_le_bytes());
    }
    let cw = if z.hasta(4) == 0 { 0x7f | z.hasta(4) << 10 | [0, 0x200, 0x300, 0x300][z.hasta(4) as usize] } else { 0x37f };
    let (sw, llena) = (z.n() as u16 & 0x7f00, z.hasta(3));
    // Un bit de ocupado por registro físico.
    let tag = (0..8).fold(0u16, |t, k| t | if match llena { 0 => false, 1 => true, _ => z.hasta(2) == 0 } { 3 } else { 0 } << (2 * k));
    e.fpu[0..2].copy_from_slice(&(cw as u16).to_le_bytes());
    e.fpu[4..6].copy_from_slice(&sw.to_le_bytes());
    e.fpu[8..10].copy_from_slice(&tag.to_le_bytes());
    for k in 0..8 {
        let (m, x) = z.f80();
        e.fpu[28 + 10 * k..36 + 10 * k].copy_from_slice(&m.to_le_bytes());
        e.fpu[36 + 10 * k..38 + 10 * k].copy_from_slice(&x.to_le_bytes());
    }
    e
}

fn a_regs(e: &Estado, mem: u64) -> [u64; Reg::TOTAL] {
    let mut r = [0; Reg::TOTAL];
    for k in LIBRES {
        r[k] = e.gpr[k];
    }
    r[6] = mem;
    for (x, b) in FLAGS {
        r[x.0 as usize] = e.banderas >> b & 1;
    }
    for n in 0..16u8 {
        for (k, x) in [Reg::xmm(n, false), Reg::xmm(n, true), Reg::ymm(n, false), Reg::ymm(n, true)].into_iter().enumerate() {
            r[x.0 as usize] = e.ymm[n as usize][k];
        }
    }
    let w = |o: usize| u16::from_le_bytes([e.fpu[o], e.fpu[o + 1]]) as u64;
    let (sw, tag) = (w(4), w(8));
    let tope = sw >> 11 & 7;
    r[Reg::CW.0 as usize] = w(0);
    r[Reg::TOPE.0 as usize] = tope;
    for (n, b) in [(0, 8), (1, 9), (2, 10), (3, 14)] {
        r[Reg::cc(n).0 as usize] = sw >> b & 1;
    }
    for n in 0..8u8 {
        let o = 28 + 10 * n as usize;
        r[Reg::st(n, false).0 as usize] = u64::from_le_bytes(e.fpu[o..o + 8].try_into().unwrap());
        r[Reg::st(n, true).0 as usize] = w(o + 8);
        r[Reg::vacio(n).0 as usize] = (tag >> (2 * ((n as u64 + tope) % 8)) & 3 == 3) as u64;
    }
    r
}

struct Mem {
    base: u64,
    b: [u8; MEM],
}
impl Memoria for Mem {
    fn leer(&mut self, d: u64, n: u8) -> Option<u64> {
        let o = usize::try_from(d.checked_sub(self.base)?).ok()?;
        Some(self.b.get(o..o.checked_add(n as usize)?)?.iter().rev().fold(0, |a, x| a << 8 | *x as u64))
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        let o = usize::try_from(d.checked_sub(self.base)?).ok()?;
        self.b.get_mut(o..o.checked_add(n as usize)?)?.copy_from_slice(&v.to_le_bytes()[..n as usize]);
        Some(())
    }
}

/// Instrucción de ese código con operandos al azar, o None si no se sabe montar.
fn monta(c: Code, z: &mut Azar) -> Option<Instruction> {
    let mut i = Instruction::default();
    i.set_code(c);
    for n in 0..c.op_code().op_count() {
        let t = format!("{:?}", c.op_code().op_kind(n));
        let vec = |z: &mut Azar, b: Register| b + z.hasta(16) as i32;
        let ent = |z: &mut Azar| LIBRES[z.hasta(7) as usize] as i32;
        if t == "mem" || t.ends_with("_or_mem") && z.hasta(2) == 0 {
            i.set_op_kind(n, OpKind::Memory);
            i.set_memory_base(Register::RSI);
            let d = 32 * z.hasta(4);
            i.set_memory_displacement64(d);
            i.set_memory_displ_size(if d == 0 { 0 } else { 1 });
            continue;
        }
        if t == "imm8" {
            i.set_op_kind(n, OpKind::Immediate8);
            // La mitad, pequeños: los índices y cuentas útiles.
            i.set_immediate8(if z.hasta(2) == 0 { z.hasta(33) } else { z.n() } as u8);
            continue;
        }
        let r = match &t[..] {
            "xmm0" => Register::XMM0,
            "st0" => Register::ST0,
            "sti_opcode" => Register::ST0 + z.hasta(8) as i32,
            "ax" => Register::AX,
            _ if t.starts_with("xmm") => vec(z, Register::XMM0),
            _ if t.starts_with("ymm") => vec(z, Register::YMM0),
            _ if t.starts_with("r64") => Register::RAX + ent(z),
            _ if t.starts_with("r32") => Register::EAX + ent(z),
            _ if t.starts_with("r16") => Register::AX + ent(z),
            _ => return None,
        };
        i.set_op_kind(n, OpKind::Register);
        i.set_op_register(n, r);
    }
    let mut e = Encoder::new(64);
    e.encode(&i, 0x1000).ok()?;
    let b = e.take_buffer();
    let i = Decoder::with_ip(64, &b, 0x1000, DecoderOptions::NONE).decode();
    (i.code() == c).then_some(i)
}

/// Función que carga el estado, ejecuta la instrucción y guarda el estado.
fn trampolin(i: &Instruction) -> Vec<u8> {
    use registers::gpr64::*;
    use registers::ymm::*;
    let g = [(rax, 0), (rcx, 1), (rdx, 2), (r8, 8), (r9, 9), (r10, 10), (r11, 11)];
    let y = [ymm0, ymm1, ymm2, ymm3, ymm4, ymm5, ymm6, ymm7, ymm8, ymm9, ymm10, ymm11, ymm12, ymm13, ymm14, ymm15];
    let (oy, of, om) = (std::mem::offset_of!(Estado, ymm), std::mem::offset_of!(Estado, fpu), std::mem::offset_of!(Estado, mem));
    let mut a = CodeAssembler::new(64).unwrap();
    a.frstor(dword_ptr(rdi + of)).unwrap();
    for (k, r) in y.iter().enumerate() {
        a.vmovdqu(*r, ymmword_ptr(rdi + oy + 32 * k)).unwrap();
    }
    a.lea(rsi, qword_ptr(rdi + om)).unwrap();
    a.push(qword_ptr(rdi + 128)).unwrap();
    a.popfq().unwrap();
    for (r, k) in g {
        a.mov(r, qword_ptr(rdi + 8 * k)).unwrap();
    }
    a.add_instruction(*i).unwrap();
    for (r, k) in g {
        a.mov(qword_ptr(rdi + 8 * k), r).unwrap();
    }
    a.pushfq().unwrap();
    a.pop(qword_ptr(rdi + 128)).unwrap();
    for (k, r) in y.iter().enumerate() {
        a.vmovdqu(ymmword_ptr(rdi + oy + 32 * k), *r).unwrap();
    }
    a.fnsave(dword_ptr(rdi + of)).unwrap();
    a.vzeroupper().unwrap();
    a.ret().unwrap();
    a.assemble(0).unwrap()
}

fn nan_igual(a: u64, b: u64) -> bool {
    let d = f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan();
    let h = |s: u32| { let (x, y) = ((a >> s) as u32, (b >> s) as u32); x == y || f32::from_bits(x).is_nan() && f32::from_bits(y).is_nan() };
    a == b || d || h(0) && h(32)
}
fn nan80(m: u64, e: u64) -> bool {
    f80::F80::nuevo(m, e).es_nan()
}

#[test]
fn semantica_igual_al_procesador() {
    let faltan = [("avx", is_x86_feature_detected!("avx")), ("avx2", is_x86_feature_detected!("avx2")), ("fma", is_x86_feature_detected!("fma")), ("bmi1", is_x86_feature_detected!("bmi1")), ("bmi2", is_x86_feature_detected!("bmi2")), ("sse4.1", is_x86_feature_detected!("sse4.1"))];
    if faltan.iter().any(|x| !x.1) {
        println!("OMITIDA: el procesador no tiene {faltan:?}");
        return;
    }
    let var = |n: &str, d: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let (variantes, veces) = (var("LEV_VARIANTES", 24), var("LEV_VECES", 30));
    let mut z = Azar(var("LEV_SEMILLA", 1) << 32);
    let (mut casos, mut buf) = (vec![], vec![]);
    let mut cuenta: HashMap<&str, usize> = HashMap::new();
    for c in Code::values() {
        let o = c.op_code();
        let op = o.op_code();
        let x87 = o.table() == iced_x86::OpCodeTableKind::Normal && (0xd8..=0xdf).contains(&if op > 0xff { op >> 8 } else { op });
        let xmm = (0..o.op_count()).any(|k| format!("{:?}", o.op_kind(k)).starts_with("xmm"));
        if !o.mode64() || !(c.encoding() == EncodingKind::VEX || c.encoding() == EncodingKind::Legacy && (x87 || xmm)) {
            continue;
        }
        let mut hay = false;
        for _ in 0..variantes {
            let Some(i) = monta(c, &mut z) else { continue };
            let mut g = Grafo::default();
            let Ok(p) = x86::traducir_ampliado(&mut g, &i) else { continue };
            hay = true;
            casos.push((c, i, g, p, buf.len()));
            buf.extend(trampolin(&i));
        }
        if hay {
            *cuenta.entry(if x87 { "x87" } else if c.encoding() == EncodingKind::VEX { "VEX" } else { "SSE" }).or_default() += 1;
        }
    }
    let mut hoja = memmap2::MmapMut::map_anon(buf.len()).unwrap();
    hoja.copy_from_slice(&buf);
    let hoja = hoja.make_exec().unwrap();
    let (mut fallos, mut hechos, mut sabidos) = (BTreeMap::<String, (u32, String)>::new(), 0u64, 0u64);
    for (c, i, g, p, o) in &casos {
        if std::env::var("LEV_TRAZA").is_ok() { eprintln!("{i} {c:?}"); }
        let repite = if (Code::Fadd_m32fp as u32..=Code::Fistp_m64int as u32).contains(&(*c as u32)) { 20 } else { 1 };
        for _ in 0..veces * repite {
            let ini = estado(&mut z);
            let mut fin = ini.clone();
            // SAFETY: el trampolín respeta el convenio C y la instrucción solo toca registros
            // volátiles o `fin.mem`, porque RSI es la única base y los desplazamientos caben en él.
            unsafe {
                let f: extern "sysv64" fn(*mut Estado) = std::mem::transmute(hoja.as_ptr().add(*o));
                f(&mut fin);
            }
            let base = fin.mem.as_ptr() as u64;
            let corre = |ind: u64| {
                let (mut r, mut m) = (a_regs(&ini, base), Mem { base, b: ini.mem });
                paso(g, &p[0], &mut r, &mut m, ind).map(|_| (r, m.b))
            };
            hechos += 1;
            let mut e = vec![];
            if let (Some((r, m)), Some((r1, m1))) = (corre(0), corre(u64::MAX)) {
                let q = a_regs(&fin, base);
                sabidos += (r == r1 && m == m1) as u64;
                for x in 0..Reg::TOTAL {
                    let sabe = !(r[x] ^ r1[x]);
                    if (r[x] ^ q[x]) & sabe == 0 || (32..96).contains(&x) && nan_igual(r[x], q[x]) {
                        continue;
                    }
                    if (160..176).contains(&x) {
                        let n = (x - 160) % 8;
                        let nan = |r: &[u64; Reg::TOTAL]| nan80(r[160 + n], r[168 + n]);
                        if q[176 + n] == 1 || nan(&r) && nan(&q) {
                            continue;
                        }
                    }
                    e.push(format!("r{x}: {:x} frente a {:x}", r[x], q[x]));
                }
                let malo = (0..MEM).filter(|k| m[*k] == m1[*k] && m[*k] != fin.mem[*k]).collect::<Vec<_>>();
                if let Some(k) = malo.first() {
                    let k = i.memory_displacement64() as usize & !31 | k & 24;
                    let l = |b: &[u8; MEM], n: usize| b[k..k + n].iter().rev().fold(0u128, |a, x| a << 8 | *x as u128);
                    let nan = |b: &[u8; MEM]| match i.memory_size() {
                        MemorySize::Float32 => f32::from_bits(l(b, 4) as u32).is_nan(),
                        MemorySize::Float64 => f64::from_bits(l(b, 8) as u64).is_nan(),
                        MemorySize::Float80 => nan80(l(b, 8) as u64, (l(b, 10) >> 64) as u64),
                        _ => false,
                    };
                    if !(nan(&m) && nan(&fin.mem)) {
                        e.push(format!("memoria {malo:?}: {:x} frente a {:x}", l(&m, 8), l(&fin.mem, 8)));
                    }
                }
            } else {
                e.push("acceso fuera del búfer".into());
            }
            if !e.is_empty() {
                fallos.entry(format!("{c:?}")).or_insert((0, format!("{i}  {}", e.join("; ")))).0 += 1;
            }
        }
    }
    for (k, (n, e)) in fallos.iter().take(var("LEV_FALLOS", 60) as usize) {
        println!("{k} x{n}: {}", e.chars().take(260).collect::<String>());
    }
    println!("{hechos} ejecuciones ({:.1} % sin nada indefinido), {cuenta:?} códigos, {} con diferencias", 100.0 * sabidos as f64 / hechos as f64, fallos.len());
    assert!(fallos.is_empty());
}
