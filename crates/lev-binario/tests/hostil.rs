//! Archivos truncados y alterados: puede haber error, nunca `panic` ni bloqueo.
//! Con `LEV_MUESTRAS=<carpeta>` se usan además los archivos de esa carpeta, y con `LEV_RONDAS` y `LEV_SEMILLA`, otros cambios.

mod comun;
use comun::compilar;
use lev_binario::{cargar, cargar_con_pdb};
use rayon::prelude::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

struct Azar(u64);
impl Azar {
    fn sig(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn hasta(&mut self, n: usize) -> usize {
        (self.sig() % n.max(1) as u64) as usize
    }
}

fn alterar(b: &[u8], a: &mut Azar) -> Vec<u8> {
    let mut v = b.to_vec();
    if a.hasta(4) == 0 {
        v.truncate(a.hasta(b.len()));
    }
    if v.is_empty() {
        return v;
    }
    for _ in 0..1 + a.hasta(12) {
        // La mitad de los cambios van a las cabeceras, que es donde más daño hacen.
        let zona = if a.hasta(2) == 0 { v.len().min(2048) } else { v.len() };
        let p = a.hasta(zona);
        match a.hasta(4) {
            0 => v[p] ^= 1 << a.hasta(8),
            1 => v[p] = a.sig() as u8,
            k => {
                let x = [0u32, u32::MAX, 0x7fff_ffff, 0x8000_0000, 1, 0xffff_fff0, a.sig() as u32][a.hasta(7)].to_le_bytes();
                let n = if k == 2 { 4 } else { 8 };
                for (i, c) in v[p..].iter_mut().take(n).enumerate() {
                    *c = x[i % 4];
                }
            }
        }
    }
    v
}

#[test]
fn truncados_y_mutados() {
    comun::cabeceras("hostil");
    let mut m: Vec<(String, Vec<u8>)> = vec![];
    for (n, cc, op) in [
        ("elf", "gcc", &["-O1", "-g", "-fcf-protection"][..]),
        ("elf32", "gcc", &["-O1", "-m32", "-fno-asynchronous-unwind-tables"]),
        ("elf.o", "gcc", &["-c", "-g"]),
        ("relr", "clang", &["-O2", "-pie", "-Wl,-z,pack-relative-relocs"]),
        ("arm64.o", "clang", &["--target=aarch64-linux-gnu", "-Icab", "-nostdinc", "-c", "-O2", "-g"]),
        ("mach.o", "clang", &["--target=arm64-apple-macos13", "-Icab", "-nostdinc", "-c", "-O2", "-g"]),
        ("pe.exe", "x86_64-w64-mingw32-gcc", &["-O1"]),
        ("pe32.exe", "i686-w64-mingw32-gcc", &["-O1", "-s"]),
        ("coff.obj", "x86_64-w64-mingw32-gcc", &["-c", "-g"]),
    ] {
        m.extend(compilar("hostil", n, cc, op).map(|b| (n.to_string(), b)));
    }
    let mut pdb = None;
    if let Some(d) = std::env::var_os("LEV_MUESTRAS") {
        for e in std::fs::read_dir(d).unwrap() {
            let r = e.unwrap().path();
            let Ok(b) = std::fs::read(&r) else { continue };
            if r.extension().is_some_and(|e| e == "pdb") { pdb = Some(b) } else { m.push((r.display().to_string(), b)) }
        }
    }
    assert!(!m.is_empty());
    let rondas: u64 = std::env::var("LEV_RONDAS").ok().and_then(|r| r.parse().ok()).unwrap_or(400);
    let semilla = std::env::var("LEV_SEMILLA").ok().and_then(|r| r.parse().ok()).unwrap_or(0x9e37_79b9_7f4a_7c15);
    let lento = Duration::from_secs(20);
    let cuenta = AtomicU64::new(0);
    let malos = Mutex::new(vec![]);
    // Hilos corrientes, cada uno con su propio grupo de rayon: si se anidaran en el común, la espera de una carga se
    // rellenaría con otras, lo que falsea el tiempo y acumula pila.
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |n| n.get()) {
            s.spawn(|| {
                let g = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
                loop {
                    let k = cuenta.fetch_add(1, Ordering::Relaxed);
                    let i = k / m.len() as u64;
                    if i >= rondas {
                        return;
                    }
                    let (n, b) = &m[(k % m.len() as u64) as usize];
                    let v = alterar(b, &mut Azar(semilla ^ ((i + 1) * 0x1_0000_01b3)));
                    let (r, t) = g.install(|| {
                        let t = Instant::now();
                        (std::panic::catch_unwind(|| cargar(&v).map(|b| b.funciones.len())), t.elapsed())
                    });
                    if r.is_err() || t > lento {
                        // Se guarda para poder repetirlo.
                        let copia = comun::carpeta("hostil").join(format!("malo-{k}"));
                        std::fs::write(&copia, &v).unwrap();
                        malos.lock().unwrap().push(format!("{n} #{i}: panic {:?}, {t:?}, {}", r.is_err(), copia.display()));
                    }
                }
            });
        }
    });
    let malos = malos.into_inner().unwrap();
    assert!(malos.is_empty(), "{} fallos:\n{}", malos.len(), malos.join("\n"));
    if let (Some(p), Some((_, b))) = (pdb, m.iter().find(|m| m.0.ends_with("sqlite-pdb.exe"))) {
        (0..rondas.min(100)).into_par_iter().for_each(|i| {
            let _ = cargar_con_pdb(b, Some(&alterar(&p, &mut Azar(i * 77 + 5))));
        });
    }
}

#[test]
fn restos() {
    for b in [&b""[..], b"\x7fELF", b"MZ", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe\0\0\0\x01", b"\x64\x86", b"\0\0\xff\xff", b"texto corriente"] {
        assert!(cargar(b).is_err());
        let mut largo = b.to_vec();
        largo.resize(4096, 0xff);
        let _ = cargar(&largo);
        largo[b.len()..].fill(0);
        let _ = cargar(&largo);
    }
}

#[test]
fn nombres_al_azar() {
    use lev_binario::{Arquitectura, Formato, nombres::legible};
    let bases = ["_ZNSt6vectorIiSaIiEE9push_backERKi", "$s4main6FiguraC4areaSdvg", "$sSUss17FixedWidthIntegerRzrlEyxqd__cSzRd__lufCSu_SiTg5", "?area@Figura@@UEBANXZ", "_RNvNtCs1234_7mycrate3foo3bar"];
    (0..200_000u64).into_par_iter().for_each(|i| {
        let mut a = Azar(i * 31 + 7);
        let mut v = bases[a.hasta(bases.len())].as_bytes().to_vec();
        for _ in 0..1 + a.hasta(6) {
            let p = 2 + a.hasta(v.len() - 2);
            let c = b"_0129AaSsyyGgtIEVCxzqQRlFZTd"[a.hasta(28)];
            if a.hasta(3) == 0 { v.insert(p, c) } else { v[p] = c }
        }
        legible(&String::from_utf8(v).unwrap(), Formato::Elf, Arquitectura::X86_64);
    });
}
