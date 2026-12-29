//! Toda regla fija se demuestra para cada ancho; toda forma mágica, para constantes reales.
use lev_logica::Veredicto;
use lev_saturacion::{magia, reglas};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

pub fn paralelo(n: usize, f: impl Fn(usize) + Sync) {
    let sig = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..6 {
            s.spawn(|| {
                loop {
                    let k = sig.fetch_add(1, Relaxed);
                    if k >= n {
                        break;
                    }
                    f(k);
                }
            });
        }
    });
}

#[test]
fn todas_las_reglas_se_leen() {
    for f in reglas::REGLAS {
        reglas::instanciar(f).unwrap();
    }
    for (n, a, i, d, c, _) in magia::filas() {
        for an in a.lista() {
            reglas::instanciar_en(&n, an, &i, &d, &c).unwrap();
        }
    }
    // Compilar una regla exige que el lado derecho no use variables que el izquierdo no tenga.
    assert_eq!(reglas::compiladas().len(), reglas::todas().len());
    let magicas: usize = magia::filas().iter().map(|f| f.1.lista().len()).sum();
    assert_eq!(magia::compiladas().len(), magicas);
    println!("{} reglas fijas, {} instancias; {} formas mágicas, {magicas} instancias", reglas::REGLAS.len(), reglas::todas().len(), magia::filas().len());
}

#[test]
fn todas_las_reglas_estan_demostradas() {
    let r = reglas::todas();
    let mal = Mutex::new(vec![]);
    paralelo(r.len(), |k| {
        let t = std::time::Instant::now();
        let v = magia::probar(&r[k], 100_000);
        if v != Ok(Veredicto::Demostrado) {
            println!("SIN DEMOSTRAR {} {v:x?} {:?}", r[k].nombre, t.elapsed());
            mal.lock().unwrap().push(format!("{}: {v:x?}", r[k].nombre));
        } else if t.elapsed().as_secs() >= 2 {
            println!("lenta: {} {:?}", r[k].nombre, t.elapsed());
        }
    });
    let mut mal = mal.into_inner().unwrap();
    mal.sort();
    assert!(mal.is_empty(), "{} sin demostrar de {}:\n{}", mal.len(), r.len(), mal.join("\n"));
}
