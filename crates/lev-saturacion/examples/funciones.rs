//! Coste de `funcion::simplificar` por función: `funciones ELF...`.
#[path = "../../lev-nucleo/tests/comun/mod.rs"]
mod comun;
use lev_nucleo::{func::*, programa::*};
use lev_saturacion::funcion::{opciones, simplificar};
use rayon::prelude::*;

fn main() {
    lev_saturacion::funcion::preparar();
    for ruta in std::env::args().skip(1) {
        let p = comun::Prog::abrir(&ruta);
        let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
        estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
        let mut v: Vec<_> = dirs.par_iter().filter_map(|d| {
            if std::env::var("LEV_SOLO").is_ok_and(|s| !s.split(',').any(|x| x == p.func[d])) { return None }
            let mut f = construir_seguro(&p, *d).ok()?;
            let t = std::time::Instant::now();
            let r = simplificar(&mut f, &opciones());
            Some((t.elapsed().as_secs_f64(), p.func[d].clone(), r))
        }).collect();
        v.sort_by(|a, b| b.0.total_cmp(&a.0));
        let s = |g: fn(&lev_saturacion::funcion::Cambio) -> usize| v.iter().map(|x| g(&x.2)).sum::<usize>();
        println!("{ruta}: {:.1} s de hilo; miradas {}, cambiadas {}, símbolos {} -> {}", v.iter().map(|x| x.0).sum::<f64>(), s(|c| c.miradas), s(|c| c.cambiadas), s(|c| c.antes.simbolos as usize), s(|c| c.despues.simbolos as usize));
        for x in v.iter().take(8) { println!("  {:.2} s {}: {:?}", x.0, x.1, x.2) }
    }
}
