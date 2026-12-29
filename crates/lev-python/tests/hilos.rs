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
                lev_python::decompilar(&muestras[i % muestras.len()]).is_err() || std::hint::black_box(&lastre)[0] != *i as u8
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

/// Los programas propios, compilados con el Python instalado.
fn muestras() -> Vec<Vec<u8>> {
    let d = std::env::temp_dir().join(format!("lev-python-hilos-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let v = ["basico", "desde_3_10"]
        .iter()
        .map(|n| {
            let (f, c) = (format!("{}/tests/programas/{n}.py", env!("CARGO_MANIFEST_DIR")), d.join(n));
            let r = std::process::Command::new("python3").args(["-I", "-c", "import py_compile, sys; py_compile.compile(sys.argv[1], sys.argv[2], doraise=True)", &f]).arg(&c).status().unwrap();
            assert!(r.success());
            std::fs::read(c).unwrap()
        })
        .collect();
    let _ = std::fs::remove_dir_all(d);
    v
}
