//! Lo común a las pruebas de N3: compilar las funciones de muestra, cargar un programa y elegir el alcance.
#![allow(dead_code)]
use crate::comun::Prog;
use lev_logica::funciones::{Alcance, Esfuerzo};
use lev_nucleo::{c::FuncionC, func::*, generar::generar, programa::*};
use rayon::prelude::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Para { SysV, Win64, Arm64 }
/// x86-64 con gcc, Win64 con mingw o ARM64 con clang y lld; los dos últimos, sin biblioteca de C.
pub fn compila(para: Para, o: &str) -> Option<String> {
    // Cada llamada, a un archivo distinto: las pruebas corren a la vez.
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let s = format!("{}/funciones_{para:?}{o}_{}_{}{}", env!("CARGO_TARGET_TMPDIR"), std::process::id(), N.fetch_add(1, std::sync::atomic::Ordering::Relaxed), if para == Para::Win64 { ".exe" } else { "" });
    let (orden, suyos): (_, &[&str]) = match para {
        Para::SysV => ("gcc", &["-fcf-protection=none", "-mpopcnt"]),
        Para::Win64 => ("x86_64-w64-mingw32-gcc", &["-nostdlib", "-mpopcnt", "-fno-builtin", "-fno-stack-protector", "-Wl,-e,suma"]),
        Para::Arm64 => ("clang", &["--target=aarch64-linux-gnu", "-fuse-ld=lld", "-nostdlib", "-fPIE", "-pie", "-fno-stack-protector", "-fno-builtin", "-Wl,-e,main"]),
    };
    let r = std::process::Command::new(orden).args(suyos).args([o, "-fno-inline", "-w", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/funciones.c"), "-o", &s]).status();
    r.is_ok_and(|r| r.success()).then_some(s)
}
/// LEV_ALCANCE elige ampliaciones (`llamadas,bucles,arm64`; vacío, ninguna); sin ella, todas.
pub fn esfuerzo() -> Esfuerzo {
    let alcance = std::env::var("LEV_ALCANCE").map_or(Alcance::TODO, |a| Alcance { llamadas: a.contains("llamadas"), bucles: a.contains("bucles"), arm64: a.contains("arm64") });
    Esfuerzo { alcance, ..Default::default() }
}
pub fn abre(ruta: &str) -> (Prog, Vec<(u64, Func, FuncionC)>) {
    let p = Prog::abrir(ruta);
    let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
    estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
    let solo = std::env::var("LEV_SOLO").unwrap_or_default();
    let fs = dirs.par_iter().filter(|d| solo.is_empty() || solo.split(',').any(|s| s == p.func[d])).filter_map(|d| {
        let f = construir_seguro(&p, *d).ok()?;
        let c = catch_unwind(AssertUnwindSafe(|| generar(&f, &p))).ok()?.ok()?;
        Some((*d, f, c))
    }).collect();
    (p, fs)
}
