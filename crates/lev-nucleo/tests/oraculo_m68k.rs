//! Contrasta la semántica de m68k (68020 en adelante y 68881) con un emulador independiente: instrucciones al azar y las de
//! los binarios de LEV_BINARIOS_M68K (rutas separadas por «:»). El emulador no deja ver los registros reales: se ponen y se
//! recogen con instrucciones, antes y después de la que se prueba.
use lev_nucleo::{emular::*, ir::*, m68k::{self, EXT}};
use std::collections::{BTreeMap, HashMap};
use unicorn_engine::{Arch, HookType, M68kCpuModel, MemType, Mode, Prot, RegisterM68K as V, Unicorn};

type Regs = [u64; Reg::TOTAL];
type Mapa = BTreeMap<u64, u8>;
type Res = Option<(Regs, u64, Mapa)>;
const IP: u64 = 0x2000_0000;
/// Donde se dejan los registros que no se ven desde fuera.
const S: u64 = 0x6000_0000;
const FIN: u64 = 0xffff_fff0;
/// Sitio de los registros de prueba con el de control de coma flotante.
const ESTADO: usize = Reg::TOTAL - 1;
const CC: [Reg; 4] = [Reg(186), Reg(187), Reg(188), Reg(189)];
const CCR: [Reg; 5] = [Reg::CF, Reg::OF, Reg::ZF, Reg::SF, EXT];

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
struct Mem(Mapa, bool, Vec<u8>);
/// Direcciones que no sirven para comparar: los extremos y el código con el que se ponen y se recogen los registros.
fn vedada(c: &[u8], d: u64) -> bool {
    d >= 0xffff_0000 && !(de_estado(c) && d == estado_fp(32)) || d < 0x1_0000 || (IP + 0x7f0..IP + 0xc20).contains(&d) || (S - 8..S + 0x100).contains(&d)
}
/// Byte inicial: en la página de la instrucción está su código, y detrás, `nop`.
fn inicial(c: &[u8], d: u64) -> u8 {
    if d >> 13 == IP >> 13 { let i = (d - IP) as usize; c.get(i).copied().unwrap_or([0x4e, 0x71][i & 1]) } else { byte(d) }
}
impl Memoria for Mem {
    fn leer(&mut self, d: u64, n: u8) -> Option<u64> {
        self.1 |= vedada(&self.2, d);
        Some((0..n as u64).fold(0, |a, i| a << 8 | self.0.get(&(d + i)).copied().unwrap_or_else(|| inicial(&self.2, d + i)) as u64))
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        self.1 |= vedada(&self.2, d);
        (0..n as u64).for_each(|i| { self.0.insert(d + i, (v >> (8 * (n as u64 - 1 - i))) as u8); });
        Some(())
    }
}
fn pal(c: &[u8], i: usize) -> u32 { m68k::palabra(c, i).unwrap_or(0) }
fn es_real(c: &[u8]) -> bool { pal(c, 0) >> 9 == 0x79 }
/// ¿Lee o cambia el registro de control de coma flotante?
fn de_estado(c: &[u8]) -> bool { pal(c, 0) >> 6 == 0x3c8 && matches!(pal(c, 2) >> 13, 4 | 5) }
fn dato(k: u8) -> i32 { V::D0 as i32 + k as i32 }
fn direccion(k: u8) -> i32 { V::A0 as i32 + k as i32 }
#[derive(Default)]
struct Datos { escritas: Vec<(u64, usize)> }

fn oraculo(c: &[u8], regs: &Regs) -> Res {
    let mut u = Unicorn::new_with_data(Arch::M68K, Mode::BIG_ENDIAN, Datos::default()).unwrap();
    // Los productos y dividendos de 64 bits solo están en el 68020, que aquí no lleva coprocesador.
    let real = pal(c, 0) >> 7 != 0x98;
    u.ctl_set_cpu_model(if real { M68kCpuModel::M68040 } else { M68kCpuModel::M68020 } as i32).unwrap();
    let pag = |u: &mut Unicorn<Datos>, d: u64, nops: bool| {
        let b = d & 0xffff_e000;
        u.mem_map(b, 0x2000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x2000).map(|i| if nops { [0x4e, 0x71][i as usize & 1] } else { byte(b + i) }).collect(); u.mem_write(b, &v).is_ok() }
    };
    pag(&mut u, IP, true);
    pag(&mut u, S, false);
    // FMOVEM.X (a0),fp0-fp7; FMOVE.L 96(a0),fpsr; FMOVE.L 100(a0),fpcr; MOVE 104(a0),ccr, y lo contrario.
    let antes = [0xf210u16, 0xd0ff, 0xf228, 0x8800, 96, 0xf228, 0x9000, 100, 0x44e8, 104];
    let antes = antes[if real { 0 } else { 8 }..].iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<_>>();
    let luego = [0x40e8u16, 104, 0xf210, 0xf0ff, 0xf228, 0xa800, 96, 0xf228, 0xb000, 100];
    let luego = luego[..if real { 10 } else { 2 }].iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<_>>();
    u.mem_write(IP, c).unwrap();
    u.mem_write(IP + 0x800, &antes).unwrap();
    u.mem_write(IP + 0xc00, &luego).unwrap();
    for k in 0..8u8 {
        let [m, e] = [false, true].map(|e| regs[Reg::st(k, e).0 as usize]);
        u.mem_write(S + 12 * k as u64, &[&(e as u32).rotate_left(16).to_be_bytes()[..], &m.to_be_bytes()].concat()).unwrap();
    }
    let cc = (0..4).fold(0u32, |a, k| a | (regs[CC[k].0 as usize] as u32) << (27 - k));
    u.mem_write(S + 96, &cc.to_be_bytes()).unwrap();
    u.mem_write(S + 100, &(if de_estado(c) { regs[ESTADO] as u32 } else { 0 }).to_be_bytes()).unwrap();
    let ccr = (0..5).fold(0, |a, k| a | regs[CCR[k].0 as usize] << k) as u16;
    u.mem_write(S + 104, &ccr.to_be_bytes()).unwrap();
    // Cambiar de modo cambia de pila: antes que los registros.
    u.reg_write(V::SR, 0x2700).unwrap();
    u.reg_write(V::A0, S).unwrap();
    u.emu_start(IP + 0x800, IP + 0x800 + antes.len() as u64, 0, 5).unwrap_or_else(|e| panic!("{e:?} en {:x}", u.reg_read(V::PC).unwrap()));
    for k in 0..8 {
        u.reg_write(dato(k), regs[Reg::x(k).0 as usize]).unwrap();
        u.reg_write(direccion(k), regs[Reg::x(8 + k).0 as usize]).unwrap();
    }
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, t, d, n, _| { let e = t == MemType::FETCH_UNMAPPED; let a = pag(u, d, e); let f = d + n as u64 - 1; a | (f >> 13 != d >> 13 && pag(u, f, e)) }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().escritas.push((d, n)); true }).unwrap();
    // Contando instrucciones, el emulador deja las condiciones sin poner al día si la última no salta.
    let sigue = IP + c.len() as u64;
    let mut g = Grafo::default();
    match m68k::traducir(&mut g, IP, c) {
        Ok((ps, _)) if ps[0].fin == Fin::Sigue(Destino(sigue, 0)) => u.emu_start(IP, sigue, 0, 3),
        _ => u.emu_start(IP, FIN, 0, 1),
    }.map_err(|e| if std::env::var("LEV_VER").is_ok() { eprintln!("{e:?} {c:02x?} pc {:x}", u.reg_read(V::PC).unwrap()) }).ok()?;
    let mut s = *regs;
    for k in 0..8 {
        s[Reg::x(k).0 as usize] = u.reg_read(dato(k)).unwrap() & 0xffff_ffff;
        s[Reg::x(8 + k).0 as usize] = u.reg_read(direccion(k)).unwrap() & 0xffff_ffff;
    }
    let pc = u.reg_read(V::PC).unwrap() & 0xffff_ffff;
    let mut mm = BTreeMap::new();
    for (d, n) in std::mem::take(&mut u.get_data_mut().escritas) {
        let mut b = vec![0; n];
        u.mem_read(d, &mut b).ok()?;
        mm.extend(b.into_iter().enumerate().map(|(i, x)| (d + i as u64, x)));
    }
    u.reg_write(V::A0, S).unwrap();
    u.emu_start(IP + 0xc00, IP + 0xc00 + luego.len() as u64, 0, 5).ok()?;
    let lee = |u: &Unicorn<Datos>, d: u64, n: usize| { let mut b = [0; 8]; u.mem_read(d, &mut b[8 - n..]).unwrap(); u64::from_be_bytes(b) };
    for k in 0..if real { 8u8 } else { 0 } {
        s[Reg::st(k, true).0 as usize] = lee(&u, S + 12 * k as u64, 2);
        s[Reg::st(k, false).0 as usize] = lee(&u, S + 12 * k as u64 + 4, 8);
    }
    let sr = lee(&u, S + 104, 2);
    for k in 0..5 { s[CCR[k].0 as usize] = sr >> k & 1 }
    let v = lee(&u, S + 96, 4);
    for k in 0..if real { 4 } else { 0 } { s[CC[k].0 as usize] = v >> (27 - k) & 1 }
    if de_estado(c) { let v = lee(&u, S + 100, 4) as u32 & 0xfff0; mm.extend((0..4).map(|i| (estado_fp(32) + i, v.to_be_bytes()[i as usize]))) }
    Some((s, pc, mm))
}

/// El resultado y si ha tocado los extremos de la memoria, donde el emulador no puede tener páginas.
fn propio(c: &[u8], r0: &Regs, ind: u64) -> (Res, bool) {
    let (mut r, mut mem) = (*r0, Mem(Mapa::new(), false, c.to_vec()));
    if de_estado(c) { mem.0.extend((0..4).map(|i| (estado_fp(32) + i, r0[ESTADO].to_be_bytes()[4 + i as usize]))) }
    let mut g = Grafo::default();
    let (pasos, _) = m68k::traducir(&mut g, IP, c).unwrap();
    assert_eq!(pasos.len(), 1);
    let mut p = pasos[0].clone();
    let vuelta = p.fin == Fin::Retorna;
    if vuelta { p.fin = Fin::Sigue(Destino(mem.leer(r0[Reg::x(15).0 as usize], 4).unwrap(), 0)) }
    let pc = match paso(&g, &p, &mut r, &mut mem, ind) {
        None => return (None, mem.1),
        Some(Siguiente::Ir(d)) => d.0,
        Some(Siguiente::Llama { a, .. } | Siguiente::Retorna(a)) => a,
    };
    (Some((r, pc, mem.0)), mem.1)
}
/// Los infinitos y los NaN de 80 bits, sin lo que el procesador no mira.
fn normal((m, e): (u64, u64)) -> (u64, u64) {
    if e & 0x7fff == 0x7fff { if m << 1 == 0 { (0, e) } else { (1, 0x7fff) } } else { (m, e) }
}
/// Lo que el emulador hace mal, según el manual: en ADDX, SUBX, CMPM, CAS y FMOVE de un byte no mantiene par la pila, y en memoria
/// distingue los desplazamientos aritméticos de los lógicos por un bit que es de la dirección.
fn mal_hecho(c: &[u8]) -> bool {
    let p = pal(c, 0);
    let pila = p & 7 == 7 || p >> 9 & 7 == 7;
    let byte_real = p >> 6 == 0x3c8 && matches!(p & 0x3f, 0x1f | 0x27) && matches!(pal(c, 2) & 0xfc00, 0x5800 | 0x7800);
    // FDBcc y FMOVE a FPCR de un inmediato no los conoce, y con FPCR y una pila que baja se equivoca.
    let sin_hacer = p & 0xfff8 == 0xf248 || de_estado(c) && (p == 0xf23c || p & 0x38 == 0x20);
    byte_real || sin_hacer || matches!(p, 0xadf | 0xae7) || pila && matches!(p & 0xf1f8, 0x9108 | 0xd108 | 0xb108) || p & 0xfcc0 == 0xe0c0 && p >> 3 & 1 != p >> 9 & 1
}
fn compara(c: &[u8], r0: &Regs) -> Option<String> {
    if mal_hecho(c) { return None }
    // FSGLDIV solo promete algo con operandos de 24 bits.
    if es_real(c) && pal(c, 2) & 0xa07f == 0x24 {
        let corto = |k: u32| r0[Reg::st(k as u8 & 7, false).0 as usize] << 24 == 0;
        let x = pal(c, 2);
        if !corto(x >> 7) || !if x >> 14 & 1 == 0 { corto(x >> 10) } else { matches!(x >> 10 & 7, 1 | 4 | 6) } { return None }
    }
    let ((p, raro), (p1, _)) = (propio(c, r0, 0), propio(c, r0, u64::MAX));
    if raro { return None }
    match (p, p1, oraculo(c, r0)) {
        (None, _, None) => None,
        // Un NaN que pasa a entero da parte de su carga, que no se fija. Con 8 y 16 bits, el emulador no se queda en el extremo.
        _ if es_real(c) && matches!(pal(c, 2) & 0xfc00, 0x6000 | 0x7000 | 0x7800) && {
            let k = (pal(c, 2) >> 7 & 7) as u8;
            let v = [Reg::st(k, false), Reg::st(k, true)].map(|q| r0[q.0 as usize]);
            let w = match pal(c, 2) >> 10 & 7 { 0 => 64, 4 => 16, _ => 8 };
            let x = lev_nucleo::f80::opera(X::AEntero(0), 0, [v[0], v[1], 0, 0], 64);
            normal((v[0], v[1])) == (1, 0x7fff) || signo(x, w) as u64 != x || pal(c, 2) >> 10 & 7 != 0 && pal(c, 0) & 0x38 == 0
        } => None,
        // Un destino impar es un error que da la instrucción siguiente, y en los extremos no hay páginas.
        (Some(p), ..) if p.1 & 1 == 1 || vedada(c, p.1) => None,
        (Some((r, pc, mm)), Some((r1, ..)), Some((q, qpc, qm))) => diferencias(c, r0, (&r, &r1, pc, &mm), (&q, qpc, &qm)),
        (a, _, b) => Some(format!("falla solo en uno: propio {}, oráculo {}", a.is_none(), b.is_none())),
    }
}
fn diferencias(c: &[u8], r0: &Regs, (r, r1, pc, mm): (&Regs, &Regs, u64, &Mapa), (q, qpc, qm): (&Regs, u64, &Mapa)) -> Option<String> {
    let mut e = vec![];
    let en = |r: &Regs, k: u8| (r[Reg::st(k, false).0 as usize], r[Reg::st(k, true).0 as usize]);
    // Al pasar un NaN corto a 80 bits, el emulador puede dejar un infinito; y a los números de memoria sin normalizar, que
    // aquí son NaN, les da valor. En FSGLMUL y FSGLDIV no mira si un operando es infinito.
    let es_nan = |k: u8| es_real(c) && normal(en(r, k)) == (1, 0x7fff) && (en(q, k).1 & 0x7fff == 0x7fff || pal(c, 2) >> 10 == 0x12 || pal(c, 2) & 0xa07f == 0x24)
        || es_real(c) && matches!(pal(c, 2) & 0xa07f, 0x24 | 0x27) && en(r, k).1 & 0x7fff == 0x7fff
        || es_real(c) && pal(c, 2) & 0xa07f == 0x24 && en(r, k).0 == 0 && en(r0, k).0 != 0;
    let raro = es_nan((pal(c, 2) >> 7 & 7) as u8);
    for i in (16..21).chain(64..80).chain(186..190) {
        let sabe = !(r[i] ^ r1[i]);
        // La condición real: con un NaN, el signo no cuenta; FMOVECR la cambia y guardar un real no, al revés que en el
        // emulador. Y en un ASL de memoria deja siempre a cero el desbordamiento.
        let x = pal(c, 2);
        let libre = match i {
            186..190 if es_real(c) && pal(c, 0) >> 6 & 7 == 0 => raro || x >> 13 == 3 || x >> 10 == 0x17 || i == 186 && r[189] & q[189] == 1,
            20 => pal(c, 0) & 0xffc0 == 0xe1c0,
            // El signo de un NaN no se fija.
            64..72 if es_real(c) && x & 0xfc00 == 0x6400 => [r[i], q[i]].iter().all(|v| f32::from_bits(*v as u32).is_nan()),
            _ => false,
        };
        if (r[i] ^ q[i]) & sabe != 0 && !libre { e.push(format!("r{i}: {:x} frente a {:x}", r[i], q[i])) }
    }
    for k in 0..8u8 {
        let f = |r: &Regs| (r[Reg::st(k, false).0 as usize], r[Reg::st(k, true).0 as usize]);
        let nan = es_nan(k);
        if normal(f(r)) != normal(f(q)) && !nan { e.push(format!("fp{k}: {:x?} frente a {:x?} (era {:x?})", f(r), f(q), f(r0))) }
    }
    let lee = |m: &Mapa, d: u64, n: u64| (0..n).fold(0u64, |a, i| a << 8 | *m.get(&(d + i)).unwrap_or(&inicial(c, d + i)) as u64);
    // Un NaN o un infinito guardados.
    let ini = mm.keys().next().copied();
    let igual = es_real(c) && pal(c, 2) >> 13 == 3 && ini.is_some_and(|d| match pal(c, 2) >> 10 & 7 {
        1 => { let [a, b] = [mm, qm].map(|m| f32::from_bits(lee(m, d, 4) as u32)); a.is_nan() && b.is_nan() }
        5 => { let [a, b] = [mm, qm].map(|m| f64::from_bits(lee(m, d, 8))); a.is_nan() && b.is_nan() }
        2 => { let [a, b] = [mm, qm].map(|m| normal((lee(m, d + 4, 8), lee(m, d, 2)))); a == b }
        _ => false,
    });
    for d in mm.keys().chain(qm.keys()).filter(|_| !igual) {
        let (a, b) = (mm.get(d).copied().unwrap_or(inicial(c, *d)), qm.get(d).copied().unwrap_or(inicial(c, *d)));
        if a != b { e.push(format!("[{d:x}]: {a:x} frente a {b:x}")) }
    }
    if pc != qpc { e.push(format!("destino {pc:x} frente a {qpc:x}")) }
    (!e.is_empty()).then(|| e.join("; "))
}

fn registros(c: &[u8], s: u64) -> Regs {
    const F: [f64; 24] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994,
        2147483648.0, -2147483648.0, 2147483647.5, 9223372036854775808.0, -9223372036854775808.0, -2147483649.0, 1e-310, f64::NAN, -2.5, 16777217.0, 127.5, -32768.5];
    let mut r = [0u64; Reg::TOTAL];
    r[ESTADO] = mez(s ^ 5) & 0xfff0;
    let general = |z: u64| (match z % 7 {
        0 => z >> 58,
        1 => (z >> 58).wrapping_neg(),
        2 => 1 << (z >> 59),
        3 => [0, 0x8000_0000, 0xffff_8000, 0xffff_ffff, 0xffff, 0x7fff_ffff, 0x7fff][(z >> 8) as usize % 7],
        _ => mez(z),
    }) & 0xffff_ffff;
    for i in 0..8u8 { r[Reg::x(i).0 as usize] = general(mez(s ^ (i as u64) << 40)) }
    for i in 8..16u8 {
        let z = mez(s ^ (i as u64) << 40);
        r[Reg::x(i).0 as usize] = if z % 8 == 0 && i < 15 { general(mez(z)) } else { 0x4000_0000 + (z >> 8 & 0xfff_ffff) };
    }
    // Una pila impar no existe.
    r[Reg::x(15).0 as usize] &= !1;
    for i in 0..8u8 {
        let z = mez(s ^ 0x55 ^ (i as u64) << 41);
        let (m, e) = match z % 4 {
            0 | 1 => { let v = F[(z >> 8) as usize % F.len()].to_bits(); [0, 1].map(|p| lev_nucleo::f80::opera(X::DeF64, p, [v, 0, 0, 0], 64)).into() }
            2 => (1 << 63 | mez(z) & !0 << (z >> 8 & 63), 0x3fff + (z >> 20 & 31) | (z >> 30 & 1) << 15),
            _ => (1 << 63 | mez(z), 0x3fff - 90 + (z >> 20) % 180 | (z >> 30 & 1) << 15),
        };
        r[Reg::st(i, false).0 as usize] = m;
        r[Reg::st(i, true).0 as usize] = e;
    }
    for (k, x) in CC.into_iter().enumerate() { r[x.0 as usize] = (mez(s) >> 9 & 7 == k as u64 + 1) as u64 }
    for (k, x) in CCR.into_iter().enumerate() { r[x.0 as usize] = mez(s) >> (16 + k) & 1 }
    // Dividir y comparar valores parecidos.
    if mez(s ^ 9) & 3 == 0 { let n = pal(c, 0) as u8 & 7; r[Reg::x(n).0 as usize] = r[Reg::x((pal(c, 0) >> 9) as u8 & 7).0 as usize] }
    r
}
/// Lo que distingue unas instrucciones de otras: el código sin los registros.
fn forma(c: &[u8]) -> (u32, u32) {
    let p = pal(c, 0);
    let modo = if p >> 3 & 7 == 7 { p & 0x3f } else { p & 0x38 };
    match p >> 12 {
        0 if p & 0x100 == 0 => (p & 0xffc0 | modo, 0),
        1..=3 => (p & 0xf1c0 | modo, 0),
        4 if p & 0xf80 == 0xc00 => (p & 0xffc0 | modo, pal(c, 2) & 0xc00),
        4 if p & 0xf00 == 0xe00 => (p & 0xfff8, 0),
        4 => (p & 0xffc0 | modo, 0),
        5 if p & 0xc0 == 0xc0 => (p & 0xffc0 | modo, 0),
        6 => (p & 0xff00, (p & 0xff == 0) as u32 + 2 * (p & 0xff == 0xff) as u32),
        7 => (0x7000, 0),
        0xe if p & 0xc0 == 0xc0 => (p & 0xffc0 | modo, pal(c, 2) & 0x820),
        0xe => (p & 0xf1f8, 0),
        0xf if p >> 6 == 0x3c8 => { let e = pal(c, 2); (p & 0xffc0 | modo, match e >> 13 { 0 | 2 => e & 0xe07f | if e >> 13 == 2 { e & 0x1c00 } else { 0 }, 3 => e & 0xfc00, _ => e & 0xf800 }) }
        0xf if p >> 6 == 0x3c9 => (p & 0xffc0 | modo, pal(c, 2) & 0x3f),
        0xf => (p & 0xffff, 0),
        _ => (p & 0xf1c0 | modo, 0),
    }
}
fn al_azar(i: u64) -> Vec<u8> {
    let (z, y) = (mez(i), mez(mez(i) ^ 3));
    let mut c: Vec<u8> = [z, mez(z), mez(z ^ 7)].iter().flat_map(|x| x.to_be_bytes()).take(22).collect();
    let mut pon = |k: usize, v: u32| { c[2 * k] = (v >> 8) as u8; c[2 * k + 1] = v as u8 };
    let (p, e) = ((z >> 48) as u32, (z >> 32 & 0xffff) as u32);
    match y % 8 {
        // Coprocesador, con códigos y condiciones que existen.
        0 | 1 => {
            let o = [0u32, 1, 3, 4, 0x18, 0x1a, 0x20, 0x21, 0x22, 0x23, 0x24, 0x26, 0x27, 0x28, 0x38, 0x3a][(y >> 8) as usize % 16];
            match y >> 16 & 15 {
                0..=4 => { pon(0, 0xf200); pon(1, e & 0x1f80 | o) }
                5..=8 => { pon(0, 0xf200 | p & 0x3f); pon(1, 0x4000 | e & 0x1f80 | o) }
                9 => { pon(0, 0xf200); pon(1, 0x5c00 | e & 0x380 | (y >> 24) as u32 & 0x3f) }
                10 => { pon(0, 0xf200 | p & 0x3f); pon(1, 0x6000 | e & 0x1f80) }
                11 => { pon(0, 0xf200 | p & 0x3f); pon(1, 0xc000 | e & 0x38ff) }
                12 => { pon(0, 0xf200 | p & 0x3f); pon(1, 0x9000 | e & 0x2000) }
                13 => { pon(0, 0xf240 | p & 0x3f); pon(1, e & 0x1f) }
                _ => pon(0, 0xf280 | p & 0x5f),
            }
        }
        2 => { pon(0, 0xe8c0 | p & 0x73f); pon(1, e & 0x7fff & if e & 0x800 != 0 { !0x600 } else { !0 } & if e & 0x20 != 0 { !0x18 } else { !0 }) }
        3 => { pon(0, 0x4c00 | p & 0x7f); pon(1, e & 0x7c07) }
        _ => {}
    }
    c
}
fn traduce(c: &[u8]) -> Result<usize, lev_nucleo::arm64::NoSoportada> {
    m68k::traducir(&mut Grafo::default(), IP, c).map(|x| x.1 as usize)
}

#[test]
fn igual_que_el_emulador() {
    let var = |n: &str, d: usize| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    let por_forma = var("LEV_POR_FORMA", 4);
    let mut formas: HashMap<(u32, u32), Vec<Vec<u8>>> = HashMap::new();
    let mut huecos: BTreeMap<(u32, u32), Vec<u8>> = BTreeMap::new();
    for a in std::env::var("LEV_BINARIOS_M68K").unwrap_or_default().split(':').filter(|x| !x.is_empty()) {
        use object::{Object, ObjectSection};
        let b = std::fs::read(a).unwrap();
        let o = object::File::parse(&*b).unwrap();
        let (mut total, mut faltan) = (0u64, 0u64);
        let mut sin: HashMap<(&'static str, (u32, u32)), (u64, Vec<u8>)> = HashMap::new();
        for s in o.sections().filter(|s| s.kind() == object::SectionKind::Text && !s.name().unwrap_or("").starts_with(".plt")) {
            let d = s.data().unwrap();
            let mut i = 0;
            while i + 2 <= d.len() {
                let c = &d[i..d.len().min(i + 22)];
                total += 1;
                match traduce(c) {
                    Ok(n) => { let v = formas.entry(forma(c)).or_default(); if v.len() < por_forma && !v.contains(&c[..n].to_vec()) { v.push(c[..n].to_vec()) } i += n }
                    // Sin saber su largo se sigue por la palabra siguiente: las que falten salen de más.
                    Err(e) => { let x = sin.entry((e.1, forma(c))).or_insert((0, c[..c.len().min(8)].to_vec())); x.0 += 1; faltan += 1; i += 2 }
                }
            }
        }
        println!("{}: {total} instrucciones, sin semántica {faltan} ({:.3} %)", a.rsplit('/').next().unwrap(), 100.0 * faltan as f64 / total as f64);
        let mut s: Vec<_> = sin.into_iter().collect();
        s.sort_by_key(|x| std::cmp::Reverse((x.1.0, x.0)));
        for ((e, f), (n, p)) in s.iter().take(var("LEV_LISTA", 10)) { println!("    {n} {f:04x?} {e} (p. ej. {p:02x?})") }
    }
    let reales = formas.len();
    for i in 0..var("LEV_AZAR", 600_000) as u64 {
        let c = al_azar(i);
        match traduce(&c) {
            Ok(n) => { let v = formas.entry(forma(&c)).or_default(); if v.len() < por_forma { v.push(c[..n].to_vec()) } }
            Err(e) if e.1 == "sin asignar" || e.1.contains("no admite") || e.1.contains("no se puede escribir") => { huecos.entry(forma(&c)).or_insert(c); }
            Err(_) => {}
        }
    }
    println!("{} formas, {reales} de ellas en los binarios", formas.len());
    let mut lista: Vec<_> = formas.iter().flat_map(|(k, v)| v.iter().map(move |c| (*k, c))).collect();
    lista.sort();
    let veces = var("LEV_VECES", 4) as u64;
    let trozos: Vec<_> = lista.chunks(lista.len().div_ceil(var("LEV_HILOS", 6)).max(1)).collect();
    let salen: Vec<BTreeMap<(u32, u32), (u32, String)>> = std::thread::scope(|s| {
        let h: Vec<_> = trozos.iter().map(|t| s.spawn(move || {
            let mut f = BTreeMap::new();
            for (q, c) in t.iter() {
                for k in 0..veces {
                    if let Some(e) = compara(c, &registros(c, mez(k ^ (pal(c, 0) as u64) << 8 ^ (pal(c, 2) as u64) << 30))) {
                        f.entry(*q).or_insert((0, format!("{c:02x?} {e}"))).0 += 1;
                    }
                }
            }
            f
        })).collect();
        h.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut f: BTreeMap<(u32, u32), (u32, String)> = BTreeMap::new();
    for m in salen { for (k, v) in m { f.entry(k).or_insert((0, v.1)).0 += v.0 } }
    for (k, (n, e)) in f.iter().take(var("LEV_FALLOS", 60)) { println!("{k:04x?} x{n}: {}", e.chars().take(230).collect::<String>()) }
    println!("{} ejecuciones, {} formas con diferencias", lista.len() as u64 * veces, f.len());
    // Aparte y si se pide: con algunas que no existen, el emulador se cae.
    if std::env::var("LEV_HUECOS").is_ok() {
        for (k, c) in &huecos {
            println!("{k:04x?} «sin asignar» {c:02x?}: {}", if oraculo(c, &registros(c, 3)).is_some() { "el emulador la ejecuta" } else { "tampoco" });
        }
    }
    assert!(f.is_empty());
}

/// Ningunos bytes pueden provocar un `panic`.
#[test]
fn cualquier_palabra() {
    for i in 0..1_500_000u64 {
        let b: Vec<u8> = [mez(i), mez(i ^ 0x77 << 32), mez(i ^ 0x78 << 32)].iter().flat_map(|x| x.to_le_bytes()).take(i as usize % 25).collect();
        let _ = m68k::traducir(&mut Grafo::default(), if i % 3 == 0 { 0xffff_fffe } else { mez(i) & !1 }, &b);
    }
}
