//! Uso: levpy archivo.pyc…            escribe el resultado
//!      levpy --lote lista.txt salida  decompila cada línea «entrada<TAB>nombre» en salida/nombre
use rayon::prelude::*;
use std::sync::atomic::{AtomicUsize, Ordering};

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.first().is_some_and(|x| x == "--lote") {
        let lista = std::fs::read_to_string(&a[1]).expect("lista");
        let (rec, fal, err) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
        let t = std::time::Instant::now();
        lista.lines().collect::<Vec<_>>().par_iter().for_each(|l| {
            let (e, s) = l.split_once('\t').expect("entrada<TAB>salida");
            let b = std::fs::read(e).expect("lectura");
            match lev_python::decompilar_con_recuento(&b) {
                Ok((r, c)) => {
                    rec.fetch_add(c.recuperados, Ordering::Relaxed);
                    fal.fetch_add(c.fallidos, Ordering::Relaxed);
                    let d = format!("{}/{s}", a[2]);
                    std::fs::write(&d, &r.archivos[0].texto).expect("escritura");
                    std::fs::write(format!("{d}.notas"), r.notas.join("\n")).expect("escritura");
                }
                Err(m) => {
                    err.fetch_add(1, Ordering::Relaxed);
                    eprintln!("{e}: {m}");
                }
            }
        });
        println!("códigos recuperados {}, fallidos {}, archivos ilegibles {}, {:.2?}", rec.into_inner(), fal.into_inner(), err.into_inner(), t.elapsed());
        return;
    }
    if a.first().is_some_and(|x| x == "--grafo") {
        let b = std::fs::read(&a[1]).expect("lectura");
        print!("{}", lev_python::volcar_grafo(&b, &a[2]).unwrap_or_else(|e| e));
        return;
    }
    for f in &a {
        let b = std::fs::read(f).expect("lectura");
        match lev_python::decompilar(&b) {
            Ok(s) => {
                print!("{}", s.archivos[0].texto);
                s.notas.iter().for_each(|n| eprintln!("nota: {n}"));
            }
            Err(e) => eprintln!("{f}: {e}"),
        }
    }
}
