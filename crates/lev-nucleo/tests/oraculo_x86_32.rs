//! Como `oraculo.rs`, para el modo de 32 bits. Los programas se dan en LEV_BINARIOS_X86_32 (rutas ELF o PE
//! separadas por «:»); sin ellos no hay de dónde tomar instrucciones y solo se comprueban las propias.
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
            let d = d.checked_add(i).filter(|d| *d < 1 << 32)?;
            Some(a << 8 | *self.0.get(&d).unwrap_or(&byte(d)) as u64)
        })
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        for i in 0..n as u64 {
            self.0.insert(d.checked_add(i).filter(|d| *d < 1 << 32)?, (v >> (8 * i)) as u8);
        }
        Some(())
    }
}
const GPR: [R; 8] = [R::EAX, R::ECX, R::EDX, R::EBX, R::ESP, R::EBP, R::ESI, R::EDI];
/// Fuera del alcance de los registros al azar.
const GDT: u64 = 0x1000;
const FLAGS: [(Reg, u32); 6] = [(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7), (Reg::OF, 11), (Reg::DF, 10)];

fn oraculo(code: &[u8], ip: u64, regs: &[u64; Reg::TOTAL]) -> Option<([u64; Reg::TOTAL], u64, BTreeMap<u64, u8>)> {
    let mut u = Unicorn::new_with_data(Arch::X86, Mode::MODE_32, Vec::<(u64, usize)>::new()).unwrap();
    let pag = |u: &mut Unicorn<Vec<(u64, usize)>>, d: u64| {
        let b = d & !0xfff;
        u.mem_map(b, 0x1000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x1000).map(|i| byte(b + i)).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, ip);
    u.mem_write(ip, code).unwrap();
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, _, d, n, _| {
        d < (1 << 32) - 64 && { let a = pag(u, d); let f = d + n as u64 - 1; if f >> 12 != d >> 12 { pag(u, f); } a }
    }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().push((d, n)); true }).unwrap();
    for (i, r) in GPR.iter().enumerate() {
        u.reg_write(*r, regs[i]).unwrap();
    }
    let ef = FLAGS.iter().fold(2, |a, (r, b)| a | regs[r.0 as usize] << b);
    u.reg_write(R::EFLAGS, ef).unwrap();
    // La base de FS y GS solo se puede fijar con descriptores; al cargarlos hay que cargar todos.
    let desc = |base: u64, acc: u64| 0xffff | (base & 0xff_ffff) << 16 | acc << 40 | 0xcf << 48 | (base >> 24 & 0xff) << 56;
    let tabla = [0, desc(0, 0x9b), desc(0, 0x93), desc(regs[Reg::FS.0 as usize], 0x93), desc(regs[Reg::GS.0 as usize], 0x93)];
    u.mem_map(GDT, 0x1000, Prot::ALL).unwrap();
    u.mem_write(GDT, &tabla.iter().flat_map(|d| d.to_le_bytes()).collect::<Vec<_>>()).unwrap();
    let mut mmr = [0u8; 24];
    mmr[8..16].copy_from_slice(&GDT.to_le_bytes());
    mmr[16..20].copy_from_slice(&0xfffu32.to_le_bytes());
    u.reg_write_long(R::GDTR, &mmr).unwrap();
    for (s, n) in [(R::CS, 1), (R::SS, 2), (R::DS, 2), (R::ES, 2), (R::FS, 3), (R::GS, 4)] {
        u.reg_write(s, n << 3).unwrap();
    }
    // Cargar SS no debe cambiar ESP.
    u.reg_write(R::ESP, regs[4]).unwrap();
    let st = |n: u8| (regs[Reg::st(n, false).0 as usize], regs[Reg::st(n, true).0 as usize]);
    u.reg_write(R::FPSW, regs[Reg::TOPE.0 as usize] << 11).unwrap();
    u.reg_write(R::FPCW, regs[Reg::CW.0 as usize]).unwrap();
    for n in 0..8 {
        let (m, e) = st(n);
        let b: Vec<u8> = m.to_le_bytes().into_iter().chain((e as u16).to_le_bytes()).collect();
        u.reg_write_long(R::ST0 as i32 + n as i32, &b).unwrap();
    }
    let tag = (0..8).fold(0, |t, n| t | (3 * regs[Reg::vacio(n).0 as usize]) << (2 * ((n as u64 + regs[Reg::TOPE.0 as usize]) % 8)));
    u.reg_write(R::FPTAG, tag).unwrap();
    for i in 0..8 {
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
    let (sw, tag) = (u.reg_read(R::FPSW).unwrap(), u.reg_read(R::FPTAG).unwrap());
    s[Reg::TOPE.0 as usize] = sw >> 11 & 7;
    s[Reg::CW.0 as usize] = u.reg_read(R::FPCW).unwrap();
    for (n, b) in [(0, 8), (1, 9), (2, 10), (3, 14)] {
        s[Reg::cc(n).0 as usize] = sw >> b & 1;
    }
    for n in 0..8u8 {
        let b = u.reg_read_long(R::ST0 as i32 + n as i32).unwrap();
        s[Reg::st(n, false).0 as usize] = u64::from_le_bytes(b[..8].try_into().unwrap());
        s[Reg::st(n, true).0 as usize] = u16::from_le_bytes([b[8], b[9]]) as u64;
        s[Reg::vacio(n).0 as usize] = (tag >> (2 * ((n as u64 + (sw >> 11 & 7)) % 8)) & 3 == 3) as u64;
    }
    for i in 0..8 {
        let b = u.reg_read_long(R::XMM0 as i32 + i as i32).unwrap();
        s[32 + 2 * i] = u64::from_le_bytes(b[..8].try_into().unwrap());
        s[33 + 2 * i] = u64::from_le_bytes(b[8..16].try_into().unwrap());
    }
    let ip = u.reg_read(R::EIP).unwrap();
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
    for v in &mut r[..8] {
        *v &= 0xffff_ffff;
    }
    for n in 0..8u8 {
        let x = mez(s ^ (n as u64) << 50);
        const V: [f64; 8] = [0.0, -1.0, 2.5, 1e10, 0.1, -3.75, 1e-3, 65535.5];
        let v = if x & 1 == 0 { V[(x >> 8 & 7) as usize].to_bits() } else { (x >> 9 & 0xfff_ffff_ffff_ffff) | (1023 - 20 + (x >> 40 & 63)) << 52 };
        for (e, p) in [(false, 0), (true, 1)] {
            r[Reg::st(n, e).0 as usize] = lev_nucleo::f80::opera(X::DeF64, p, [v, 0, 0, 0], 64);
        }
        // Unicorn no comprueba si un registro está vacío: solo hay lugares libres cuando se mete.
        // El desbordamiento de la pila se contrasta en `oraculo_procesador.rs`.
        let mete = i.fpu_stack_increment_info().increment() < 0;
        r[Reg::vacio(n).0 as usize] = (n >= 6 && mete) as u64;
        r[Reg::cc(n % 4).0 as usize] = 0;
    }
    r[Reg::TOPE.0 as usize] = mez(s ^ 77) % 8;
    r[Reg::CW.0 as usize] = 0x37f;
    r[21] = (s % 7 == 0) as u64;
    r[4] = 0x5000_0000 + (mez(s) & 0xff_fff0);
    // Los registros que forman direcciones deben apuntar a memoria válida.
    let usa_mem = |k: u32| !matches!(i.op_kind(k), OpKind::Register | OpKind::NearBranch32) && !(OpKind::Immediate8 as u32..=OpKind::Immediate32to64 as u32).contains(&(i.op_kind(k) as u32));
    if (0..i.op_count()).any(usa_mem) || i.code() == iced_x86::Code::Leaved {
        for g in [i.memory_base(), i.memory_index(), Register::ESI, Register::EDI, Register::EBP] {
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
    let archivos = std::env::var("LEV_BINARIOS_X86_32").unwrap_or_default();
    let por_forma: usize = std::env::var("LEV_CASOS").ok().and_then(|v| v.parse().ok()).unwrap_or(6);
    let mut formas: HashMap<String, Vec<Vec<u8>>> = HashMap::new();
    let (mut total, mut sin): (u64, HashMap<String, u64>) = (0, HashMap::new());
    // Lo raro en compiladores: se comprueba siempre.
    const PROPIAS: [&[u8]; 14] = [
        &[0x60], &[0x61], &[0x9c], &[0x9d], &[0x9e], &[0x9f], &[0xc9], &[0xc2, 8, 0], &[0xc8, 0x20, 0, 0], &[0xe2, 4], &[0xe1, 4], &[0xe0, 4], &[0xe3, 4], &[0x8f, 0x44, 0x24, 8],
    ];
    let mut trozos: Vec<(String, Vec<u8>)> = vec![("propias".into(), PROPIAS.concat())];
    for a in archivos.split(':').filter(|a| !a.is_empty()) {
        use object::{Object, ObjectSection};
        let b = std::fs::read(a).unwrap();
        let o = object::File::parse(&*b).unwrap();
        assert!(!o.is_64());
        trozos.extend(o.sections().filter(|s| s.kind() == object::SectionKind::Text).map(|s| (a.into(), s.data().unwrap().to_vec())));
    }
    let mut por_archivo: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
    for (a, b) in &trozos {
        let antes = (total, sin.values().sum::<u64>());
        let o = 0;
        let mut d = Decoder::with_ip(32, b, 0x10_0000, DecoderOptions::NONE);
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
            // Unicorn no conoce AVX: va en `oraculo_procesador.rs`, con la misma semántica.
            let vectorial = i.code().encoding() == iced_x86::EncodingKind::VEX && !(i.op0_register().is_gpr() && (1..i.op_count()).all(|k| !i.op_register(k).is_vector_register()));
            // F7 /1 es otro TEST, que Unicorn no conoce. FPREM lo calcula en doble precisión y pierde los últimos bits: con los
            // 8 casos en que difería, el procesador da lo mismo que esta semántica. Se contrasta en `oraculo_procesador.rs`.
            if vectorial || i.mnemonic() == iced_x86::Mnemonic::Fprem || format!("{:?}", i.code()).ends_with("F7r1") || format!("{:?}", i.code()).ends_with("F6r1") {
                continue;
            }
            let forma = format!("{:?}{:?}{}{}", i.code(), i.memory_segment(), i.has_rep_prefix(), i.op0_register() == i.op1_register());
            let v = formas.entry(forma).or_default();
            let c = b[o + p..o + d.position()].to_vec();
            if v.len() < por_forma && !v.contains(&c) {
                v.push(c);
            }
        }
        let c = por_archivo.entry(a.rsplit('/').next().unwrap()).or_default();
        *c = (c.0 + total - antes.0, c.1 + sin.values().sum::<u64>() - antes.1);
    }
    for (a, (t, f)) in &por_archivo {
        println!("{a}: {t} instrucciones, sin semántica {f} ({:.3} %)", 100.0 * *f as f64 / *t as f64);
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
                    let i = Decoder::with_ip(32, c, ip, DecoderOptions::NONE).decode();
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
                            (Some((r, m, f)), Some((r1, m1, _)), Some((q, qip, qm))) => {
                                let mut e = vec![];
                                for x in 0..Reg::TOTAL {
                                    if (24..32).contains(&x) || (160..176).contains(&x) && r[176 + (x - 160) % 8] == 1 {
                                        continue;
                                    }
                                    // De la palabra de control, solo los bits con significado.
                                    let sabe = !(r[x] ^ r1[x]) & if x == Reg::CW.0 as usize { 0x1f3f } else { u64::MAX };
                                    let nan80 = |r: &[u64; Reg::TOTAL]| { let n = (x - 160) % 8; lev_nucleo::f80::F80::nuevo(r[160 + n], r[168 + n]).es_nan() };
                                    if (160..176).contains(&x) && nan80(r) && nan80(q) {
                                        continue;
                                    }
                                    let ig = if (32..64).contains(&x) { nan_igual(r[x], q[x]) } else { (r[x] ^ q[x]) & sabe == 0 };
                                    if !ig {
                                        e.push(format!("r{x}: {:x} frente a {:x}", r[x], q[x]));
                                    }
                                }
                                // Fuera de rango, Unicorn satura FISTTP de 32 bits; el procesador da 8000_0000 (comprobado).
                                // RET n: Unicorn extiende n con signo; el procesador, con ceros (comprobado).
                                if i.mnemonic() == iced_x86::Mnemonic::Ret && i.immediate16() > 0x7fff && r[4] == q[4] + 0x1_0000 {
                                    e.retain(|x: &String| !x.starts_with("r4:"));
                                }
                                let sin_rango = i.mnemonic() == iced_x86::Mnemonic::Fisttp && m.values().rev().enumerate().all(|(k, b)| *b == if k == 0 { 0x80 } else { 0 });
                                if !sin_rango && m.iter().any(|(d, v)| m1.get(d) == Some(v) && qm.get(d) != Some(v)) {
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
