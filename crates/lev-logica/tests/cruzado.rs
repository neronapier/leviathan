//! Control independiente de cómo lee N3 el original: las fórmulas con las que se aceptó cada demostración se evalúan
//! con entradas concretas y se comparan con la ejecución de los bytes en un emulador ajeno (Unicorn), que no usa ni
//! el decodificador ni la semántica de este programa. Se para en cada llamada, en cada llegada a un bucle, en cada
//! vuelta y al terminar, y en cada parada deben coincidir el camino, los registros y toda la memoria escrita.
//! LEV_PROGRAMAS: programas separados por `:`, además de las funciones de muestra; LEV_ENTRADAS; LEV_SOLO.
#[path = "../../lev-nucleo/tests/comun/mod.rs"]
mod comun;
mod util;
use comun::Prog;
use lev_logica::funciones::resumen::*;
use lev_nucleo::{convenio::Arq, emular::{self, Evaluador}, func::*, ir::*, verificar::Imagen};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::rc::Rc;
// Unicorn necesita libatomic para la comparación de 16 bytes.
#[link(name = "atomic")]
unsafe extern "C" {}
use unicorn_engine::{Arch, Arm64CpuModel, HookType, Mode, Prot, RegisterARM64 as A, RegisterX86 as X, Unicorn};
use util::*;

const MAGIA: u64 = 0x6f00_0000_0000;
const PILA: u64 = 0x7000_0000_0000;
const DATOS: u64 = 0x2000_0000_0000;
const HILO: u64 = 0x3000_0000_0000;
const X64: [X; 16] = [X::RAX, X::RCX, X::RDX, X::RBX, X::RSP, X::RBP, X::RSI, X::RDI, X::R8, X::R9, X::R10, X::R11, X::R12, X::R13, X::R14, X::R15];
const EFLAGS: [(Reg, u32); 6] = [(Reg::CF, 0), (Reg::PF, 2), (Reg::ZF, 6), (Reg::SF, 7), (Reg::OF, 11), (Reg::DF, 10)];
const NZCV: [(Reg, u32); 4] = [(Reg::SF, 31), (Reg::ZF, 30), (Reg::CF, 29), (Reg::OF, 28)];

fn mez(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
/// Un valor de los que aparecen en los programas: puntero, número pequeño, cero, extremo o cualquiera.
fn valor(z: u64) -> u64 {
    match z % 10 {
        0..=3 => DATOS + (z >> 8 & 0x3f_fff8),
        4 | 5 => z >> 20 & 15,
        6 => 0,
        7 => [u64::MAX, 1 << 31, 1 << 63, 0x7fff_ffff, 0xffff_ffff, 1.5f64.to_bits(), 2.0f32.to_bits() as u64, 0x80][(z >> 20 & 7) as usize],
        8 => z >> 32,
        _ => mez(z),
    }
}
/// Contenido de la memoria antes de empezar.
fn inicial(p: &Prog, semilla: u64, d: u64) -> u8 {
    // En la cima de la pila, la dirección a la que hay que volver.
    if (PILA..PILA + 8).contains(&d) && p.convenio().enlace.is_none() {
        return MAGIA.to_le_bytes()[(d - PILA) as usize];
    }
    p.byte(d).unwrap_or_else(|| (valor(mez(semilla ^ d >> 3)) >> (8 * (d & 7))) as u8)
}
type Memoria = Rc<BTreeMap<u64, u8>>;
struct Foto { regs: [u64; Reg::TOTAL], mem: Memoria }
struct Caso<'a> {
    p: &'a Prog,
    r: &'a Resumen,
    semilla: u64,
    /// Registros al entrar; memoria que ha cambiado desde entonces.
    ini: [u64; Reg::TOTAL],
    ahora: Memoria,
    /// Estado en la última vez que se pasó por cada suceso.
    fotos: BTreeMap<usize, Foto>,
    res: BTreeMap<usize, [u64; 3]>,
}
#[derive(Default, Debug, Clone)]
struct Cuenta { ejecuciones: usize, completas: usize, paradas: BTreeMap<&'static str, usize>, registros: usize, bytes: usize }

impl Caso<'_> {
    fn byte(&self, m: &Memoria, d: u64) -> u8 {
        m.get(&d).copied().unwrap_or_else(|| inicial(self.p, self.semilla, d))
    }
    /// Compara lo que dice el modelo al llegar a `punto` con el estado real.
    fn compara(&self, punto: Punto, regs: &[u64; Reg::TOTAL], n: &mut Cuenta) -> Result<(), String> {
        let mut ini = self.ini;
        ini[Reg::CANARIO.0 as usize] = (0..8).fold(0, |a, k| a | (self.byte(&Rc::default(), HILO + 0x28 + k) as u64) << (8 * k));
        let mut ev = Evaluador::nuevo(&self.r.g, &ini);
        let divs: BTreeMap<u32, Efecto> = self.r.efectos.iter().filter_map(|e| if let Efecto::Dividir { q, .. } = e { Some((*q, *e)) } else { None }).collect();
        // En el orden en que se crearon: cada uno solo depende de los anteriores.
        for t in 0..self.r.g.tmps {
            if let Some(Efecto::Dividir { q, r, w, signo, hi, lo, d }) = divs.get(&t) {
                let (h, l, d) = (ev.valor(*hi), ev.valor(*lo), ev.valor(*d));
                let (a, b) = emular::dividir(h, l, d, *w, *signo).unwrap_or((0, 0));
                ev.tmps.extend([(*q, a), (*r, b)]);
            }
            let Some(s) = self.r.simbolos.get(&t) else { continue };
            let v = match *s {
                Simbolo::Byte(d, None) => { let d = ev.valor(d); self.byte(&Rc::default(), d) as u64 }
                Simbolo::Byte(d, Some(s)) => { let d = ev.valor(d); self.fotos.get(&s).map_or(0, |f| self.byte(&f.mem, d) as u64) }
                Simbolo::Registro(s, r) => self.fotos.get(&s).map_or(0, |f| f.regs[r.0 as usize]),
                Simbolo::Ranura(s, o, n) => self.fotos.get(&s).map_or(0, |f| (0..n as u64).fold(0, |a, k| a | (self.byte(&f.mem, (PILA as i64 + o) as u64 + k) as u64) << (8 * k))),
                Simbolo::Resultado(s, k) => self.res.get(&s).map_or(0, |r| r[k as usize]),
            };
            ev.tmps.insert(t, v);
        }
        let candidatas: Vec<&Parada> = self.r.paradas.iter().filter(|x| x.punto == punto).collect();
        let ciertas: Vec<&&Parada> = candidatas.iter().filter(|x| ev.valor(x.guarda) == 1).collect();
        let [x] = ciertas[..] else { return Err(format!("{punto:?}: el modelo no llega aquí ({} de {} posibles)", ciertas.len(), candidatas.len())) };
        if punto == Punto::Trampa {
            return Ok(());
        }
        let cambiados: BTreeMap<Reg, (Id, bool)> = x.regs.iter().map(|r| (r.0, (r.1, r.2))).collect();
        let arm = self.p.convenio().arq == Arq::Arm64;
        for r in if arm { 64..160u8 } else { 0..64 }.map(Reg).chain(if arm { vec![Reg::SF, Reg::ZF, Reg::CF, Reg::OF] } else { vec![] }) {
            if !arm && (22..32).contains(&r.0) {
                continue;
            }
            let v = match cambiados.get(&r) {
                Some((_, true)) => continue,
                Some((i, _)) => ev.valor(*i),
                None => self.ini[r.0 as usize],
            };
            n.registros += 1;
            if v != regs[r.0 as usize] {
                return Err(format!("{punto:?}: {r:?} vale {:x} y el modelo dice {v:x}", regs[r.0 as usize]));
            }
        }
        // La memoria: desde el último suceso, las escrituras que dice el modelo.
        let hechas: Vec<&Escritura> = x.mem.iter().filter(|e| ev.valor(e.guarda) == 1).collect();
        let desde = hechas.iter().rposition(|e| e.suceso.is_some());
        let base = desde.and_then(|k| hechas[k].suceso).and_then(|s| self.fotos.get(&s)).map_or_else(Rc::default, |f| f.mem.clone());
        let mut m: BTreeMap<u64, u8> = BTreeMap::new();
        for e in &hechas[desde.map_or(0, |k| k + 1)..] {
            let (d, v) = (ev.valor(e.dir), ev.valor(e.val));
            m.extend((0..e.bytes).map(|k| (d.wrapping_add(k), (v >> (8 * k)) as u8)));
        }
        for d in m.keys().chain(self.ahora.keys()) {
            let (real, dice) = (self.byte(&self.ahora, *d), m.get(d).copied().unwrap_or_else(|| self.byte(&base, *d)));
            n.bytes += 1;
            if real != dice {
                return Err(format!("{punto:?}: en {d:x} hay {real:02x} y el modelo dice {dice:02x}"));
            }
        }
        Ok(())
    }
}

type Uc<'a> = Unicorn<'a, Vec<(u64, usize)>>;
fn gpr(i: u8) -> i32 {
    match i { 29 => A::X29 as i32, 30 => A::X30 as i32, 31 => A::SP as i32, _ => A::X0 as i32 + i as i32 }
}
fn pon(u: &mut Uc, arm: bool, r: &[u64; Reg::TOTAL]) {
    let largo = |a: usize| -> Vec<u8> { r[a..a + 2].iter().flat_map(|v| v.to_le_bytes()).collect() };
    if arm {
        (0..32).for_each(|i| { u.reg_write(gpr(i), r[64 + i as usize]).unwrap(); u.reg_write_long(A::Q0 as i32 + i as i32, &largo(96 + 2 * i as usize)).unwrap() });
        u.reg_write(A::NZCV, NZCV.iter().fold(0, |a, (x, b)| a | r[x.0 as usize] << b)).unwrap();
    } else {
        X64.iter().enumerate().for_each(|(i, x)| u.reg_write(*x, r[i]).unwrap());
        (0..16).for_each(|i| u.reg_write_long(X::XMM0 as i32 + i as i32, &largo(32 + 2 * i)).unwrap());
        u.reg_write(X::EFLAGS, EFLAGS.iter().fold(2, |a, (x, b)| a | r[x.0 as usize] << b)).unwrap();
    }
}
fn toma(u: &Uc, arm: bool, r: &mut [u64; Reg::TOTAL]) {
    let largo = |b: &[u8]| [0, 8].map(|k| u64::from_le_bytes(b[k..k + 8].try_into().unwrap()));
    if arm {
        for i in 0..32u8 {
            r[64 + i as usize] = u.reg_read(gpr(i)).unwrap();
            r[96 + 2 * i as usize..98 + 2 * i as usize].copy_from_slice(&largo(&u.reg_read_long(A::Q0 as i32 + i as i32).unwrap()));
        }
        let f = u.reg_read(A::NZCV).unwrap();
        NZCV.iter().for_each(|(x, b)| r[x.0 as usize] = f >> b & 1);
    } else {
        X64.iter().enumerate().for_each(|(i, x)| r[i] = u.reg_read(*x).unwrap());
        (0..16).for_each(|i| r[32 + 2 * i..34 + 2 * i].copy_from_slice(&largo(&u.reg_read_long(X::XMM0 as i32 + i as i32).unwrap())));
        let f = u.reg_read(X::EFLAGS).unwrap();
        EFLAGS.iter().for_each(|(x, b)| r[x.0 as usize] = f >> b & 1);
    }
}
/// ¿Usa la instrucción una dirección que no puede existir?
fn no_canonica(p: &Prog, pc: u64, regs: &[u64; Reg::TOTAL]) -> bool {
    use iced_x86::{Decoder, OpKind, Register};
    let Some(i) = p.codigo(pc).map(|b| Decoder::with_ip(64, b, pc, 0).decode()) else { return false };
    (0..i.op_count()).filter(|k| i.op_kind(*k) == OpKind::Memory && i.mnemonic() != iced_x86::Mnemonic::Lea).any(|k| {
        let d = i.virtual_address(k, 0, |r, _, _| Some(match r {
            Register::FS => HILO,
            Register::GS => HILO + 0x10_0000,
            r if r.is_segment_register() => 0,
            r if r.is_gpr() => { let v = regs[r.full_register().number()]; if r.size() == 8 { v } else { v as u32 as u64 } }
            _ => 0,
        }));
        d.is_some_and(|d| (1 << 47..=u64::MAX - (1 << 47)).contains(&d))
    })
}
/// Ejecuta la función paso a paso con una entrada. `Err` es un desacuerdo.
fn ejecuta(p: &Prog, dir: u64, r: &Resumen, semilla: u64, n: &mut Cuenta) -> Result<(), String> {
    let conv = p.convenio();
    let arm = conv.arq == Arq::Arm64;
    let mut u: Uc = Unicorn::new_with_data(if arm { Arch::ARM64 } else { Arch::X86 }, if arm { Mode::LITTLE_ENDIAN } else { Mode::MODE_64 }, vec![]).unwrap();
    if arm { u.ctl_set_cpu_model(Arm64CpuModel::MAX as i32).unwrap() }
    let pag = move |u: &mut Uc, d: u64| {
        let b = d & !0xfff;
        u.mem_map(b, 0x1000, Prot::ALL).is_ok() && { let v: Vec<u8> = (0..0x1000).map(|i| inicial(p, semilla, b + i)).collect(); u.mem_write(b, &v).is_ok() }
    };
    u.add_mem_hook(HookType::MEM_UNMAPPED, 1, 0, move |u, _, d, n, _| {
        (0x1000..(1 << 47) - 64).contains(&d) && { let a = pag(u, d); let f = d + n as u64 - 1; let b = f >> 12 != d >> 12 && pag(u, f); if a || b { u.get_data_mut().push((0, 0)) } false }
    }).unwrap();
    u.add_mem_hook(HookType::MEM_WRITE, 1, 0, |u, _, d, n, _| { u.get_data_mut().push((d, n)); true }).unwrap();
    let mut regs = [0u64; Reg::TOTAL];
    let mut z = mez(semilla);
    for k in if arm { 64..160 } else { 0..64 } {
        z = mez(z);
        regs[k] = valor(z);
    }
    for f in [16, 17, 18, 19, 20] { z = mez(z); regs[f] = z & 1; }
    regs[21..32].fill(0);
    regs[conv.sp.0 as usize] = PILA;
    let mut c = Caso { p, r, semilla, ini: regs, ahora: Rc::default(), fotos: BTreeMap::new(), res: BTreeMap::new() };
    if arm {
        regs[94] = MAGIA;
        regs[Reg::TPIDR.0 as usize] = HILO;
        u.reg_write(A::CPACR_EL1, 3 << 20).unwrap();
        u.reg_write(A::TPIDR_EL0, HILO).unwrap();
        c.ini = regs;
        pag(&mut u, PILA);
    } else {
        regs[Reg::FS.0 as usize] = HILO;
        regs[Reg::GS.0 as usize] = HILO + 0x10_0000;
        u.reg_write(X::FS_BASE, HILO).unwrap();
        u.reg_write(X::GS_BASE, HILO + 0x10_0000).unwrap();
        c.ini = regs;
        pag(&mut u, PILA);
    }
    pon(&mut u, arm, &regs);
    let (mut pc, mut antes) = (dir, 0u64);
    n.ejecuciones += 1;
    for _ in 0..4000 {
        let cuenta = |n: &mut Cuenta, q| *n.paradas.entry(q).or_default() += 1;
        toma(&u, arm, &mut regs);
        // Llegada a una función llamada.
        let sigue = p.codigo(antes).and_then(|b| if arm { Some(4) } else { Some(iced_x86::Decoder::with_ip(64, b, antes, 0).decode().len() as u64) }).map_or(0, |n| antes + n);
        if let Some(s) = r.hechos.iter().position(|h| h.destino.is_some() && h.ins == antes && pc != sigue) {
            c.compara(Punto::Suceso(s), &regs, n)?;
            c.destino(s, pc)?;
            cuenta(n, "llamadas");
            let h = &r.hechos[s];
            if !h.vuelve {
                n.completas += 1;
                return Ok(());
            }
            // Lo que haría la función: cambiar registros, memoria y su parte de la pila, y devolver algo.
            let sp = regs[conv.sp.0 as usize];
            let a = if arm { regs[94] } else { let mut b = [0; 8]; u.mem_read(sp, &mut b).unwrap(); u64::from_le_bytes(b) };
            let mut azar = || { z = mez(z); z };
            for x in &h.cambia { if x.0 < 160 && x.ancho() == 64 { regs[x.0 as usize] = azar() } }
            let v = [valor(azar()), valor(azar()), valor(azar())];
            c.res.insert(s, v);
            let corto = |v: u64, w: u8, z: u64| if w == 64 { v } else { v & masc(w) | z << w };
            let flot = conv.flot.map_or(0, |r| r.0 as usize);
            match h.ret {
                Ret::Entero(w) => regs[conv.ent.0 as usize] = corto(v[0], w, azar()),
                Ret::Flotante(w) => regs[flot] = corto(v[1], w, azar()),
                Ret::Par => { regs[conv.ent.0 as usize] = v[0]; regs[conv.seg.0 as usize] = v[2] }
                Ret::Desconocido => { regs[conv.ent.0 as usize] = v[0]; regs[flot] = v[1] }
                Ret::ParFlot => { regs[flot] = v[1]; regs[conv.segundo(h.ret).0 as usize] = v[2] }
                Ret::Nada | Ret::Real80 => {}
                Ret::Varios(..) => unreachable!("solo Go devuelve varios resultados, y aquí no hay funciones de Go"),
            }
            let mut cambios: Vec<(u64, u8)> = vec![];
            let ajenas: Vec<u64> = c.ahora.keys().copied().filter(|d| !(PILA - (1 << 24)..PILA + 0x1000).contains(d) && p.constante(*d, 8).is_none() && p.codigo(*d).is_none()).collect();
            for _ in 0..4 { if !ajenas.is_empty() { let d = ajenas[(azar() % ajenas.len() as u64) as usize]; cambios.push((d, azar() as u8)) } }
            for _ in 0..8 { cambios.push((DATOS + (azar() & 0x3f_ffff), azar() as u8)) }
            for o in &h.visibles { if azar() % 3 == 0 { cambios.push(((PILA as i64 + o) as u64, azar() as u8)) } }
            // La dirección de retorno de una llamada final es la de esta función.
            if a != MAGIA { for o in (h.muerto - 40).max(-0x800)..h.muerto { if azar() % 2 == 0 { cambios.push(((PILA as i64 + o) as u64, azar() as u8)) } } }
            for (d, b) in cambios {
                if u.mem_read(d, &mut [0]).is_err() { pag(&mut u, d); }
                u.mem_write(d, &[b]).unwrap();
                Rc::make_mut(&mut c.ahora).insert(d, b);
            }
            if !arm { regs[4] = sp + 8 }
            pon(&mut u, arm, &regs);
            c.fotos.insert(s, Foto { regs, mem: c.ahora.clone() });
            // La llamada ya terminó: que la vuelta no se tome por otra llegada.
            antes = 0;
            pc = a;
            continue;
        }
        if pc == MAGIA {
            c.compara(Punto::Retorno, &regs, n)?;
            cuenta(n, "retornos");
            n.completas += 1;
            return Ok(());
        }
        if let Some(s) = r.hechos.iter().position(|h| h.destino.is_none() && h.ins == pc) {
            let dentro = r.hechos[s].cuerpo.contains(&antes) || antes == 0 && c.fotos.contains_key(&s);
            c.compara(if dentro { Punto::Vuelta(s) } else { Punto::Suceso(s) }, &regs, n)?;
            cuenta(n, if dentro { "vueltas" } else { "entradas en bucles" });
            c.fotos.insert(s, Foto { regs, mem: c.ahora.clone() });
        }
        u.get_data_mut().clear();
        if !arm && no_canonica(p, pc, &regs) {
            // El procesador falla; Unicorn recorta la dirección y sigue.
            return Ok(());
        }
        // Un acceso a medias entre una página que está y otra que no saldría mal: se ponen y se repite la instrucción.
        let mut r1 = u.emu_start(pc, u64::MAX, 0, 1);
        for _ in 0..4 {
            if r1.is_ok() || !u.get_data().contains(&(0, 0)) { break }
            u.get_data_mut().clear();
            pon(&mut u, arm, &regs);
            r1 = u.emu_start(pc, u64::MAX, 0, 1);
        }
        if r1.is_err() {
            let es_trampa = p.codigo(pc).is_some_and(|b| if arm { b[..4] == [0x20, 0, 0x20, 0xd4] } else { b[..2] == [0x0f, 0x0b] });
            if es_trampa {
                c.compara(Punto::Trampa, &regs, n)?;
                cuenta(n, "trampas");
                n.completas += 1;
            }
            // División imposible, dirección que no puede existir o instrucción que el emulador no conoce.
            return Ok(());
        }
        for (d, k) in u.get_data().clone() {
            let mut b = vec![0; k];
            u.mem_read(d, &mut b).unwrap();
            Rc::make_mut(&mut c.ahora).extend(b.into_iter().enumerate().map(|(k, b)| (d + k as u64, b)));
        }
        antes = pc;
        pc = u.pc_read().unwrap();
    }
    Ok(())
}
impl Caso<'_> {
    /// La función a la que se llega es la que dice el modelo.
    fn destino(&self, s: usize, pc: u64) -> Result<(), String> {
        let Some(d) = self.r.hechos[s].destino else { return Ok(()) };
        match self.r.g.constante(d) {
            Some(k) if k != pc => Err(format!("llama a {pc:x} y el modelo dice {k:x}")),
            _ => Ok(()),
        }
    }
}

fn contrasta(nombre: &str, ruta: &str, entradas: u64) -> (Cuenta, Vec<String>) {
    let (p, fs) = abre(ruta);
    let r: Vec<_> = fs.par_iter().filter_map(|(d, f, c)| {
        let r = demostrar_y_resumir(&p, f, c, esfuerzo());
        if let (Err(e), true) = (&r, std::env::var("LEV_LISTA").is_ok()) { println!("  {nombre} {}: {e}", p.func[d]) }
        let (_, r) = r.ok()?;
        if r.repetidas { return None }
        let mut n = Cuenta::default();
        let mal = (0..entradas).find_map(|k| ejecuta(&p, *d, &r, mez(*d) ^ k, &mut n).err().map(|e| format!("{nombre} {} (entrada {k}): {e}", p.func[d])));
        Some((n, mal))
    }).collect();
    let mut t = Cuenta::default();
    let k = r.len();
    let completas = r.iter().filter(|x| x.0.completas > 0).count();
    for (n, _) in &r {
        t.ejecuciones += n.ejecuciones;
        t.completas += n.completas;
        t.registros += n.registros;
        t.bytes += n.bytes;
        n.paradas.iter().for_each(|(q, k)| *t.paradas.entry(q).or_default() += k);
    }
    println!("{nombre}: {k} funciones con N3 ({completas} con alguna ejecución entera), {t:?}");
    (t, r.into_iter().filter_map(|x| x.1).collect())
}
#[test]
fn las_formulas_dicen_lo_que_pasa() {
    let entradas = std::env::var("LEV_ENTRADAS").ok().and_then(|x| x.parse().ok()).unwrap_or(30);
    let mut mal = vec![];
    for (para, o) in [Para::SysV, Para::Win64, Para::Arm64].into_iter().flat_map(|p| ["-O0", "-O2"].map(|o| (p, o))) {
        let Some(ruta) = compila(para, o) else { continue };
        let (n, m) = contrasta(&format!("{para:?} {o}"), &ruta, entradas);
        assert!(n.completas > 200, "casi nada termina: {n:?}");
        mal.extend(m);
    }
    for ruta in std::env::var("LEV_PROGRAMAS").iter().flat_map(|x| x.split(':')).filter(|x| !x.is_empty()) {
        mal.extend(contrasta(ruta.rsplit('/').next().unwrap(), ruta, entradas).1);
    }
    assert!(mal.is_empty(), "{} desacuerdos:\n{}", mal.len(), mal.join("\n"));
}
