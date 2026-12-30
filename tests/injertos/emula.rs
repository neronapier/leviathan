//! Ejecuta un programa estático de ARM64 en un emulador, con las llamadas al sistema que hacen falta para calcular,
//! imprimir y leer o escribir archivos. Sirve para los injertos en un equipo que no es ARM.
use object::{Object, ObjectSegment};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::unix::fs::{FileExt, MetadataExt};
use unicorn_engine::{Arch, Arm64CpuModel, Mode, Prot, RegisterARM64 as A, Unicorn};
#[link(name = "atomic")]
unsafe extern "C" {}

const PILA: u64 = 0x7f00_0000_0000;
const TAM_PILA: u64 = 8 << 20;
/// A menos de 128 MiB del programa y de los injertos, que es a donde llega un salto.
const CUENTA: u64 = 0x300_0000;

struct Sistema { salida: Vec<u8>, archivos: BTreeMap<u64, File>, fin: u64, mapa: u64, codigo: Option<i32>, dir: std::path::PathBuf, raro: Option<u64>, bloques: u64 }

fn cadena(u: &Unicorn<Sistema>, mut d: u64) -> String {
    let mut v = vec![];
    let mut b = [0];
    while u.mem_read(d, &mut b).is_ok() && b[0] != 0 { v.push(b[0]); d += 1 }
    String::from_utf8_lossy(&v).into_owned()
}
fn sistema(u: &mut Unicorn<Sistema>) {
    let x = |k: i32| u.reg_read(A::X0 as i32 + k).unwrap();
    let (n, a, b, c, d) = (x(8), x(0), x(1), x(2), x(3));
    let error = |e: i64| (-e) as u64;
    let fallo = |e: std::io::Error| (-(e.raw_os_error().unwrap_or(5) as i64)) as u64;
    let r = match n {
        // openat, unlinkat
        56 | 35 => {
            let r = u.get_data().dir.join(cadena(u, b));
            if n == 35 { std::fs::remove_file(r).map_or_else(fallo, |_| 0) } else {
                let f = c;
                let o = std::fs::OpenOptions::new().read(f & 3 != 1).write(f & 3 != 0).create(f & 0o100 != 0).truncate(f & 0o1000 != 0).append(f & 0o2000 != 0).open(r);
                match o { Ok(f) => { let s = u.get_data_mut(); let k = (3..).find(|k| !s.archivos.contains_key(k)).unwrap(); s.archivos.insert(k, f); k } Err(e) => fallo(e) }
            }
        }
        57 => { u.get_data_mut().archivos.remove(&a); 0 }
        62 => match u.get_data_mut().archivos.get_mut(&a) {
            Some(f) => f.seek(match c { 0 => SeekFrom::Start(b), 1 => SeekFrom::Current(b as i64), _ => SeekFrom::End(b as i64) }).unwrap_or_else(fallo),
            None => error(29),
        },
        63 => {
            let mut v = vec![0; c as usize];
            let l = u.get_data_mut().archivos.get_mut(&a).map_or(Ok(0), |f| f.read(&mut v));
            match l { Ok(l) => { u.mem_write(b, &v[..l]).unwrap(); l as u64 } Err(e) => fallo(e) }
        }
        // write, writev
        64 | 66 => {
            let mut v = vec![];
            let trozos = if n == 64 { vec![(b, c)] } else { (0..c).map(|k| { let mut t = [0; 16]; u.mem_read(b + 16 * k, &mut t).unwrap(); (u64::from_le_bytes(t[..8].try_into().unwrap()), u64::from_le_bytes(t[8..].try_into().unwrap())) }).collect() };
            let mut bien = true;
            for (p, l) in trozos { let mut t = vec![0; (l as usize).min(1 << 26)]; bien &= u.mem_read(p, &mut t).is_ok(); v.extend(t) }
            let s = u.get_data_mut();
            if !bien { error(14) } else if a <= 2 { if a == 1 { s.salida.extend(&v) } v.len() as u64 } else { match s.archivos.get_mut(&a) { Some(f) => f.write(&v).map_or_else(fallo, |l| l as u64), None => error(9) } }
        }
        // pread64, pwrite64, ftruncate
        67 => {
            let mut v = vec![0; c as usize];
            let l = u.get_data().archivos.get(&a).map_or(Ok(0), |f| f.read_at(&mut v, d));
            match l { Ok(l) => { u.mem_write(b, &v[..l]).unwrap(); l as u64 } Err(e) => fallo(e) }
        }
        68 => {
            let mut v = vec![0; c as usize];
            if u.mem_read(b, &mut v).is_err() { error(14) } else { u.get_data().archivos.get(&a).map_or(error(9), |f| f.write_at(&v, d).map_or_else(fallo, |l| l as u64)) }
        }
        46 => u.get_data().archivos.get(&a).map_or(error(9), |f| f.set_len(b).map_or_else(fallo, |_| 0)),
        // fstat, newfstatat: sin fechas
        80 | 79 => {
            let vacia = n == 79 && d & 0x1000 != 0 && cadena(u, b).is_empty();
            let (l, clase, nodo) = if n == 80 || vacia {
                match u.get_data().archivos.get(&a) { Some(f) => { let m = f.metadata().unwrap(); (m.len(), 0o100644u32, m.ino()) } None => (0, 0o010600, a) }
            } else {
                match std::fs::metadata(u.get_data().dir.join(cadena(u, b))) { Ok(m) => (m.len(), if m.is_dir() { 0o040755 } else { 0o100644 }, m.ino()), Err(e) => return u.reg_write(A::X0, fallo(e)).unwrap() }
            };
            let mut s = [0u8; 128];
            s[0..8].copy_from_slice(&1u64.to_le_bytes());
            s[8..16].copy_from_slice(&nodo.to_le_bytes());
            s[16..20].copy_from_slice(&clase.to_le_bytes());
            s[20..24].copy_from_slice(&1u32.to_le_bytes());
            s[48..56].copy_from_slice(&l.to_le_bytes());
            s[56..60].copy_from_slice(&4096u32.to_le_bytes());
            s[64..72].copy_from_slice(&l.div_ceil(512).to_le_bytes());
            u.mem_write(if n == 80 { b } else { c }, &s).unwrap();
            0
        }
        // faccessat, renameat
        48 => { let r = u.get_data().dir.join(cadena(u, b)); std::fs::metadata(r).map_or_else(fallo, |_| 0) }
        38 => { let r = |d| u.get_data().dir.join(cadena(u, d)); std::fs::rename(r(b), r(d)).map_or_else(fallo, |_| 0) }
        // getcwd; readlinkat: nada es un enlace
        17 => { u.mem_write(a, b"/\0").unwrap(); 2 }
        78 => error(22),
        // fcntl, fsync, fdatasync, fchmodat, fchownat, fchmod, fchown, utimensat, umask
        25 | 82 | 83 | 53 | 54 | 52 | 55 | 88 | 166 => 0,
        // getuid, geteuid, getgid, getegid
        174..=177 => 1000,
        93 | 94 => { u.get_data_mut().codigo = Some(a as i32 & 255); u.emu_stop().unwrap(); 0 }
        96 => 100,
        // set_robust_list, futex, rseq, sigaltstack, rt_sigaction, rt_sigprocmask, madvise, mprotect, munmap
        99 | 98 | 132 | 134 | 135 | 233 | 226 | 215 => 0,
        293 => error(38),
        // clock_gettime: siempre la misma hora
        113 => { u.mem_write(b, &[1_000_000u64.to_le_bytes(), [0; 8]].concat()).unwrap(); 0 }
        131 | 129 => { u.get_data_mut().codigo = Some(134); u.emu_stop().unwrap(); 0 }
        172 | 178 => 100,
        214 => { let s = u.get_data_mut(); if a == 0 { s.fin } else { let (de, a_) = (s.fin.next_multiple_of(4096), a.next_multiple_of(4096)); s.fin = s.fin.max(a); if a_ > de { u.mem_map(de, a_ - de, Prot::ALL).unwrap() } a } }
        222 => { let l = b.next_multiple_of(4096); let s = u.get_data_mut(); let p = s.mapa; s.mapa += l + 4096; if l > 1 << 30 { error(12) } else { u.mem_map(p, l, Prot::ALL).unwrap(); if d & 0x20 == 0 { return u.reg_write(A::X0, error(19)).unwrap() } p } }
        261 => { if d != 0 { u.mem_write(d, &[(8u64 << 20).to_le_bytes(), u64::MAX.to_le_bytes()].concat()).unwrap() } 0 }
        278 => { u.mem_write(a, &vec![7; b as usize]).unwrap(); b }
        29 => error(25),
        216 | 160 => error(38),
        _ => { u.get_data_mut().raro = Some(n); error(38) }
    };
    u.reg_write(A::X0, r).unwrap();
}

/// Salida y código al terminar, y cuántas veces se entró en las funciones cambiadas. `cambios`: original -> nueva; `tope`: bloques.
pub fn ejecutar(elf: &[u8], args: &[String], dir: &std::path::Path, imagen: Option<(u64, &[u8])>, cambios: &[(u64, u64)], tope: u64) -> ((Option<i32>, Vec<u8>), u64) {
    let o = object::File::parse(elf).unwrap();
    let s = Sistema { salida: vec![], archivos: BTreeMap::new(), fin: 0, mapa: 0x5000_0000_0000, codigo: None, dir: dir.into(), raro: None, bloques: 0 };
    let mut u = Unicorn::new_with_data(Arch::ARM64, Mode::LITTLE_ENDIAN, s).unwrap();
    u.ctl_set_cpu_model(Arm64CpuModel::A72 as i32).unwrap();
    let pon = |u: &mut Unicorn<Sistema>, d: u64, v: &[u8], t: u64| {
        for p in ((d & !4095)..(d + t).next_multiple_of(4096)).step_by(4096) { u.mem_map(p, 4096, Prot::ALL).ok(); }
        u.mem_write(d, v).unwrap();
    };
    for s in o.segments() {
        pon(&mut u, s.address(), s.data().unwrap(), s.size());
        let f = (s.address() + s.size()).next_multiple_of(4096);
        let x = u.get_data_mut();
        x.fin = x.fin.max(f);
    }
    pon(&mut u, PILA - TAM_PILA, &[], TAM_PILA);
    pon(&mut u, CUENTA, &[], 1 << 16);
    if let Some((d, v)) = imagen { pon(&mut u, d, v, v.len() as u64) }
    // Cada cambio pasa por un escalón que cuenta la entrada: solo toca X16 y X17, que son para eso.
    for (k, (de, a)) in cambios.iter().enumerate() {
        let e = CUENTA + 64 + 32 * k as u64;
        let b = |de: u64, a: u64| 0x1400_0000 | ((a.wrapping_sub(de) >> 2) as u32 & 0x3ff_ffff);
        let c: [u32; 5] = [0xd2a0_6010 /* movz x16, #0x300, lsl 16 */, 0xf940_0211, 0x9100_0631, 0xf900_0211, b(e + 16, *a)];
        u.mem_write(e, &c.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>()).unwrap();
        u.mem_write(*de, &b(*de, e).to_le_bytes()).unwrap();
    }
    // argc, argv, entorno y vector auxiliar.
    let mut sp = PILA - (1 << 18) - 4096;
    let mut pos = PILA - (1 << 18);
    let mut dirs = vec![];
    for a in args { u.mem_write(pos, a.as_bytes()).unwrap(); dirs.push(pos); pos += a.len() as u64 + 1 }
    let aux = [(6u64, 4096u64), (25, PILA - 64), (3, 0), (16, 3), (0, 0)];
    let v: Vec<u64> = [args.len() as u64].into_iter().chain(dirs).chain([0, 0]).chain(aux.iter().filter(|x| x.0 != 3).flat_map(|x| [x.0, x.1])).collect();
    sp -= v.len() as u64 * 8 + 8 & !15;
    sp &= !15;
    u.mem_write(sp, &v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()).unwrap();
    u.reg_write(A::SP, sp).unwrap();
    u.reg_write(A::CPACR_EL1, 3 << 20).unwrap();
    u.add_intr_hook(|u, n| if n == 2 { sistema(u) } else { u.emu_stop().unwrap() }).unwrap();
    // El tope es en bloques de instrucciones, para que no dependa de la carga del equipo.
    u.add_block_hook(1, 0, move |u, _, _| { let s = u.get_data_mut(); s.bloques += 1; if s.bloques > tope { u.emu_stop().unwrap() } }).unwrap();
    let r = u.emu_start(o.entry(), 0, 0, 0);
    let mut n = [0; 8];
    u.mem_read(CUENTA, &mut n).unwrap();
    if std::env::var_os("LEV_VERBOSO").is_some() { println!("    emulador: {r:?} en {:x}, llamada desconocida {:?}", u.pc_read().unwrap(), u.get_data().raro) }
    let s = u.get_data_mut();
    ((s.codigo, std::mem::take(&mut s.salida)), u64::from_le_bytes(n))
}
