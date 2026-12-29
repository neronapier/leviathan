//! Contrasta la semántica de cada instrucción con un emulador independiente, usando
//! instrucciones tomadas de programas reales y registros al azar.
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, OpKind, Register};
use lev_nucleo::{emular::*, ir::*, x86};
use std::collections::{BTreeMap, HashMap};
use unicorn_engine::{Arch, HookType, Mode, Prot, RegisterX86 as R, Unicorn};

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
            let d = d.checked_add(i).filter(|d| *d < 1 << 47)?;
            Some(a << 8 | *self.0.get(&d).unwrap_or(&byte(d)) as u64)
        })
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        for i in 0..n as u64 {
            self.0.insert(d.checked_add(i).filter(|d| *d < 1 << 47)?, (v >> (8 * i)) as u8);
        }
        Some(())
    }
}
const GPR: [R; 16] = [R::RAX, R::RCX, R::RDX, R::RBX, R::RSP, R::RBP, R::RSI, R::RDI, R::R8, R::R9, R::R10, R::R11, R::R12, R::R13, R::R14, R::R15];
const FLAGS: [(Reg, u32); 6] = [(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7), (Reg::OF, 11), (Reg::DF, 10)];

fn oraculo(code: &[u8], ip: u64, regs: &[u64; Reg::TOTAL]) -> Option<([u64; Reg::TOTAL], u64, BTreeMap<u64, u8>)> {
    let mut u = Unicorn::new_with_data(Arch::X86, Mode::MODE_64, Vec::<(u64, usize)>::new()).unwrap();
    let pag = |u: &mut Unicorn<Vec<(u64, usize)>>, d: u64| {
        let b = d & !0xfff;
        u.mem_map(b, 0x1000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x1000).map(|i| byte(b + i)).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, ip);
    u.mem_write(ip, code).unwrap();
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, _, d, n, _| {
        d < (1 << 47) - 64 && { let a = pag(u, d); let f = d + n as u64 - 1; if f >> 12 != d >> 12 { pag(u, f); } a }
    }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().push((d, n)); true }).unwrap();
    for (i, r) in GPR.iter().enumerate() {
        u.reg_write(*r, regs[i]).unwrap();
    }
    let ef = FLAGS.iter().fold(2, |a, (r, b)| a | regs[r.0 as usize] << b);
    u.reg_write(R::EFLAGS, ef).unwrap();
    u.reg_write(R::FS_BASE, regs[Reg::FS.0 as usize]).unwrap();
    u.reg_write(R::GS_BASE, regs[Reg::GS.0 as usize]).unwrap();
    for i in 0..16 {
        let b: Vec<u8> = [regs[32 + 2 * i], regs[33 + 2 * i]].iter().flat_map(|v| v.to_le_bytes()).collect();
        u.reg_write_long(R::XMM0 as i32 + i as i32, &b).unwrap();
    }
    u.emu_start(ip, u64::MAX, 0, 1).ok()?;
    let mut s = *regs;
    for (i, r) in GPR.iter().enumerate() {
        s[i] = u.reg_read(*r).unwrap();
    }
    let ef = u.reg_read(R::EFLAGS).unwrap();
    for (r, b) in FLAGS {
        s[r.0 as usize] = ef >> b & 1;
    }
    for i in 0..16 {
        let b = u.reg_read_long(R::XMM0 as i32 + i as i32).unwrap();
        s[32 + 2 * i] = u64::from_le_bytes(b[..8].try_into().unwrap());
        s[33 + 2 * i] = u64::from_le_bytes(b[8..16].try_into().unwrap());
    }
    let ip = u.reg_read(R::RIP).unwrap();
    let mut m = BTreeMap::new();
    for (d, n) in u.get_data().clone() {
        let mut b = vec![0; n];
        u.mem_read(d, &mut b).unwrap();
        m.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
    }
    Some((s, ip, m))
}

fn registros(i: &Instruction, s: u64) -> [u64; Reg::TOTAL] {
    let mut r = [0u64; Reg::TOTAL];
    for (k, v) in r.iter_mut().enumerate() {
        let x = mez(s ^ (k as u64) << 40);
        const F: [f64; 8] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, 1e300, 0.5];
        *v = match (k, x % 5) {
            (16..=21, _) => x >> 9 & 1,
            (22 | 23, _) => 0x7000_0000 + (x >> 8 & 0xfff0),
            (32.., 0) => F[(x >> 8 & 7) as usize].to_bits(),
            (32.., 1) => ((F[(x >> 8 & 7) as usize] as f32).to_bits() as u64) << 32 | (F[(x >> 16 & 7) as usize] as f32).to_bits() as u64,
            (_, 0) => x >> 58,
            (_, 1) => (x >> 58).wrapping_neg(),
            (_, 2) => 1 << (x >> 58),
            _ => mez(x),
        };
    }
    r[21] = (s % 7 == 0) as u64;
    r[4] = 0x5000_0000 + (mez(s) & 0xff_fff0);
    // Los registros que forman direcciones deben apuntar a memoria válida.
    let usa_mem = |k: u32| !matches!(i.op_kind(k), OpKind::Register | OpKind::NearBranch64) && !(OpKind::Immediate8 as u32..=OpKind::Immediate32to64 as u32).contains(&(i.op_kind(k) as u32));
    if (0..i.op_count()).any(usa_mem) || i.code() == iced_x86::Code::Leaveq {
        for g in [i.memory_base(), i.memory_index(), Register::RSI, Register::RDI, Register::RBP] {
            if g.is_gpr() {
                r[g.full_register().number()] = 0x4000_0000 + (mez(s ^ g as u64) & 0xfff_ffff);
            }
        }
        if i.has_rep_prefix() || i.has_repne_prefix() {
            r[1] = mez(s) % 4;
        }
    }
    r
}

fn nan_igual(a: u64, b: u64) -> bool {
    let d = f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan();
    let h = |s: u32| { let (x, y) = ((a >> s) as u32, (b >> s) as u32); x == y || f32::from_bits(x).is_nan() && f32::from_bits(y).is_nan() };
    a == b || d || h(0) && h(32)
}

#[test]
fn semantica_igual_al_oraculo() {
    let archivos: Vec<String> = std::env::var("LEV_BINARIOS").map(|v| v.split(':').map(String::from).collect()).unwrap_or_else(|_| vec!["/usr/bin/bash".into(), "/usr/lib/libm.so.6".into(), "/usr/lib/libc.so.6".into()]);
    let por_forma: usize = std::env::var("LEV_CASOS").ok().and_then(|v| v.parse().ok()).unwrap_or(6);
    let mut formas: HashMap<String, Vec<Vec<u8>>> = HashMap::new();
    let (mut total, mut sin): (u64, HashMap<String, u64>) = (0, HashMap::new());
    for a in &archivos {
        let Ok(b) = std::fs::read(a) else { continue };
        // Zona de código: primer segmento ejecutable del ELF.
        let q = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap()) as usize;
        let (ph, n) = (q(32), u16::from_le_bytes([b[56], b[57]]) as usize);
        let Some((o, t)) = (0..n).map(|k| ph + 56 * k).find(|p| b[*p] == 1 && b[p + 4] & 1 == 1).map(|p| (q(p + 8), q(p + 32))) else { continue };
        let mut d = Decoder::with_ip(64, &b[o..o + t], 0x10_0000, DecoderOptions::NONE);
        while d.can_decode() {
            let p = d.position();
            let i = d.decode();
            if i.is_invalid() {
                continue;
            }
            total += 1;
            let mut g = Grafo::default();
            if x86::traducir_ampliado(&mut g, &i).is_err() {
                *sin.entry(format!("{:?}", i.mnemonic())).or_default() += 1;
                continue;
            }
            // Unicorn no conoce AVX, y la pila x87 es relativa: ambas van en `oraculo_procesador.rs`.
            let vectorial = i.code().encoding() == iced_x86::EncodingKind::VEX && !(i.op0_register().is_gpr() && (1..i.op_count()).all(|k| !i.op_register(k).is_vector_register()));
            let x87 = b[o + p..o + d.position()].iter().find(|x| !matches!(x, 0x26 | 0x2e | 0x36 | 0x3e | 0x40..=0x4f | 0x64..=0x67 | 0xf0..=0xf3)).is_some_and(|x| *x == 0x9b || (0xd8..=0xdf).contains(x));
            if vectorial || x87 {
                continue;
            }
            let forma = format!("{:?}{:?}{}{}", i.code(), i.memory_segment(), i.has_rep_prefix(), i.op0_register() == i.op1_register());
            let v = formas.entry(forma).or_default();
            let c = b[o + p..o + d.position()].to_vec();
            if v.len() < por_forma && !v.contains(&c) {
                v.push(c);
            }
        }
    }
    let mut s: Vec<_> = sin.iter().collect();
    s.sort_by_key(|x| std::cmp::Reverse(*x.1));
    let faltan: u64 = s.iter().map(|x| x.1).sum();
    println!("{total} instrucciones, {} formas, sin semántica {:.3} %: {:?}", formas.len(), 100.0 * faltan as f64 / total as f64, &s[..s.len().min(40)]);

    let lista: Vec<_> = formas.into_iter().flat_map(|(f, v)| v.into_iter().map(move |c| (f.clone(), c))).collect();
    let hilos = 8;
    let trozo = lista.len().div_ceil(hilos);
    let fallos = std::sync::Mutex::new(BTreeMap::<String, (u32, String)>::new());
    let hechos = std::sync::atomic::AtomicU64::new(0);
    std::thread::scope(|sc| {
        for parte in lista.chunks(trozo) {
            let (fallos, hechos) = (&fallos, &hechos);
            sc.spawn(move || {
                for (forma, c) in parte {
                    let ip = 0x2000_0000;
                    let i = Decoder::with_ip(64, c, ip, DecoderOptions::NONE).decode();
                    let mut g = Grafo::default();
                    let pasos = x86::traducir_ampliado(&mut g, &i).unwrap();
                    for k in 0..24u64 {
                        let r0 = registros(&i, mez(k ^ c.iter().fold(7, |a, b| mez(a ^ *b as u64))));
                        let or = oraculo(c, ip, &r0);
                        let corre = |ind: u64| {
                            let (mut r, mut m) = (r0, Mem::default());
                            let mut parte = 0;
                            loop {
                                match paso(&g, &pasos[parte], &mut r, &mut m, ind)? {
                                    // El oráculo ejecuta una sola iteración de REP.
                                    Siguiente::Ir(Destino(d, 1)) if d == ip => parte = 1,
                                    f => return Some((r, m.0, f)),
                                }
                            }
                        };
                        let (a, b) = (corre(0), corre(u64::MAX));
                        hechos.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let mal = match (&a, &b, &or) {
                            (None, _, None) => None,
                            // El destino al azar puede no ser ejecutable; HLT exige privilegios.
                            (_, _, None) if i.flow_control() != FlowControl::Next => None,
                            _ if i.mnemonic() == iced_x86::Mnemonic::Hlt => None,
                            (Some((r, m, f)), Some((r1, ..)), Some((q, qip, qm))) => {
                                let mut e = vec![];
                                // Fallos de Unicorn, comprobados en el procesador (`oraculo_procesador.rs`): BLSI invierte
                                // CF, y BZHI borra el último bit si el índice pasa del ancho (CF = 1) y pone CF si es el del último bit.
                                let ajeno = |x: usize| match i.mnemonic() {
                                    iced_x86::Mnemonic::Blsi => x == 16,
                                    iced_x86::Mnemonic::Bzhi if r[16] == 1 => x != 16,
                                    iced_x86::Mnemonic::Bzhi => x == 16 && r0[i.op2_register().full_register().number()] & 0xff == i.op0_register().size() as u64 * 8 - 1,
                                    _ => false,
                                };
                                for x in (0..64).filter(|x| !ajeno(*x)) {
                                    if (24..32).contains(&x) || r[x] != r1[x] {
                                        continue;
                                    }
                                    let ig = if x >= 32 { nan_igual(r[x], q[x]) } else { r[x] == q[x] };
                                    if !ig {
                                        e.push(format!("r{x}: {:x} frente a {:x}", r[x], q[x]));
                                    }
                                }
                                if m != qm && m.iter().any(|(d, v)| qm.get(d) != Some(v)) {
                                    e.push(format!("memoria {:x?} frente a {:x?}", m, qm));
                                }
                                let fip = match *f { Siguiente::Ir(d) => d.0, Siguiente::Llama { a, .. } => a, Siguiente::Retorna(d) => d };
                                if fip != *qip && i.flow_control() != FlowControl::Next {
                                    e.push(format!("destino {fip:x} frente a {qip:x}"));
                                }
                                (!e.is_empty()).then(|| e.join("; "))
                            }
                            _ => Some(format!("falla solo en uno: propio {}, oráculo {}", a.is_none(), or.is_none())),
                        };
                        if let Some(e) = mal {
                            let mut f = fallos.lock().unwrap();
                            f.entry(forma.clone()).or_insert((0, format!("{i} [{c:02x?}] {e}"))).0 += 1;
                        }
                    }
                }
            });
        }
    });
    let f = fallos.into_inner().unwrap();
    for (k, (n, e)) in f.iter().take(60) {
        println!("{k} x{n}: {}", &e[..e.len().min(260)]);
    }
    println!("{} ejecuciones, {} formas con diferencias", hechos.load(std::sync::atomic::Ordering::Relaxed), f.len());
    assert!(f.is_empty());
}
