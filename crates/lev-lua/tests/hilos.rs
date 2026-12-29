//! Muchas llamadas simultáneas desde rayon no deben multiplicar los hilos del proceso.

use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

fn hilos() -> usize {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    s.lines().find_map(|l| l.strip_prefix("Threads:")).unwrap().trim().parse().unwrap()
}

#[test]
fn llamadas_simultaneas_no_multiplican_los_hilos() {
    let muestras = muestras();
    let (fin, tope) = (AtomicBool::new(false), AtomicUsize::new(0));
    std::thread::scope(|s| {
        s.spawn(|| {
            while !fin.load(Relaxed) {
                tope.fetch_max(hilos(), Relaxed);
                std::thread::sleep(std::time::Duration::from_micros(200));
            }
        });
        // La pila ocupada en cada tarea delata las llamadas anidadas.
        let malas = (0..3000)
            .into_par_iter()
            .filter(|i| {
                let lastre = std::hint::black_box([*i as u8; 64 << 10]);
                lev_lua::decompilar(&muestras[i % muestras.len()]).is_err() || std::hint::black_box(&lastre)[0] != *i as u8
            })
            .count();
        tope.fetch_max(hilos(), Relaxed);
        fin.store(true, Relaxed);
        assert_eq!(malas, 0);
    });
    // Grupo global, grupo del motor y, por llamada en curso, un hilo que espera y otro que quizá aún está saliendo.
    let limite = 4 * std::thread::available_parallelism().unwrap().get() + 4;
    println!("3000 llamadas: máximo de {} hilos (límite {limite})", tope.load(Relaxed));
    assert!(tope.load(Relaxed) <= limite);
}

fn muestras() -> Vec<Vec<u8>> {
    use luna_core::{version::LuaVersion, vm::Vm};
    [LuaVersion::Lua51, LuaVersion::Lua53, LuaVersion::Lua55].into_iter().map(|v| {
        let mut vm = Vm::new(v);
        let r = vm.eval(&format!("return string.dump(assert(load{}([==[{}]==])))", if v == LuaVersion::Lua51 { "string" } else { "" }, include_str!("programas/cierres.lua"))).unwrap();
        let luna_core::runtime::Value::Str(s) = r[0] else { panic!("sin volcado") };
        s.as_bytes().to_vec()
    }).collect()
}
