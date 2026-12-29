//! Mide cuántas alteraciones del C da por buenas (N2) el verificador en programas reales, con el convenio de cada uno,
//! también el de Go, y cuáles de ellas distingue una búsqueda mayor.
//! LEV_PROGRAMAS=a:b SALE=archivo [CADA=n] [PREVIAS=medida anterior] cargo test --release --lib mutantes -- --ignored
#[path = "../crates/lev-nucleo/tests/comun/muta.rs"]
mod muta;
use super::{Comun, Prog};
use lev_nucleo::{func::Entorno, generar::generar, programa::construir_seguro, verificar::*};
use rayon::prelude::*;
use std::{collections::HashSet, panic::{catch_unwind, AssertUnwindSafe}, sync::Arc};

const POR_FUNCION: usize = 16;

#[test]
#[ignore = "es una medida: necesita LEV_PROGRAMAS y SALE"]
fn mide() {
    let v = |n: &str| std::env::var(n).ok();
    let (Some(rutas), Some(sale)) = (v("LEV_PROGRAMAS"), v("SALE")) else { return println!("sin LEV_PROGRAMAS y SALE no se mide nada") };
    // Lo que escapaba antes se mira aunque ahora se detecte, para distinguir una mejora de un cambio de nivel.
    let previas = v("PREVIAS").map(|p| std::fs::read_to_string(p).unwrap()).unwrap_or_default();
    let previas: HashSet<&str> = previas.lines().filter_map(|l| l.split_once(" PASA ").map(|x| x.0)).collect();
    let cada: usize = v("CADA").map_or(1, |c| c.parse().unwrap());
    let mut todo = vec![];
    for ruta in rutas.split(':') {
        let b = std::fs::read(ruta).unwrap();
        let p = Prog::con(Arc::new(Comun::nuevo(lev_binario::cargar(&b).unwrap(), &b)), Default::default(), Default::default());
        let nom = ruta.rsplit('/').next().unwrap();
        let dirs: Vec<u64> = p.bin.funciones.iter().map(|f| f.dir).filter(|d| p.nombres.contains_key(d) && p.codigo(*d).is_some()).collect();
        p.estabilizar(&dirs);
        let r: Vec<Vec<String>> = dirs.par_iter().step_by(cada).filter_map(|&d| {
            let mut f = construir_seguro(&p, d).ok()?;
            if let Some(x) = p.duda_de(d) { f.dudas.insert(x.into()); }
            let c = catch_unwind(AssertUnwindSafe(|| generar(&f, &p))).ok()?.ok()?;
            let pasa = |c: &_| { let r = comparar(&p, d, &f, c, 200); r.dif.is_none() && limitaciones(&r, 30, 1.0).is_empty() };
            let n2 = pasa(&c);
            let n = (0..).take_while(|n| muta::mutante(&c, *n).is_some()).count();
            let q = n.min(POR_FUNCION);
            Some((0..q).map(|k| k * n / q).filter_map(|k| {
                let id = format!("{nom} {d:x} {k}");
                let antes = previas.contains(&id[..]);
                if !n2 && !antes { return None }
                let (g, _) = muta::mutante(&c, k as i64)?;
                let pasa = n2 && pasa(&g);
                if !pasa && !antes { return Some(format!("{id} CAZADO")) }
                let mas = Esfuerzo { casos: 2000, trabajo: 10_000_000, semilla: 77 };
                let distinto = comparar_con(&p, d, &f, &g, mas).dif.is_some();
                Some(format!("{id} {} {}", if pasa { "PASA" } else { "NOPASA" }, if distinto { "DISTINTO" } else { "igual" }))
            }).collect())
        }).collect();
        todo.extend(r.into_iter().flatten());
    }
    let cuenta = |t: &str| todo.iter().filter(|l| l.ends_with(t)).count();
    println!("{} alteraciones, {} escapan", todo.len(), cuenta(" PASA DISTINTO"));
    std::fs::write(sale, todo.join("\n") + "\n").unwrap();
}
