//! Fiabilidad de N2 y N3 sobre programas: cuántas funciones alcanzan cada nivel y cuántos cambios del C se les escapan.
//! LEV_PROGRAMAS: separados por `:`; LEV_MUTANTES: por función (10); LEV_SOLO: funciones elegidas.
//! De cada mutante sale una línea `M programa función clase nivel veredicto`, para agrupar por programa. `clase`: 1 y 2,
//! la función solo es N2 si no se exige que las decisiones, o las fronteras, se noten; 3, cumple todo.
#[path = "../../lev-nucleo/tests/comun/mod.rs"]
mod comun;
mod mutar;
mod util;
use lev_logica::funciones::{Alcance, Esfuerzo, demostrar_funcion};
use lev_nucleo::verificar::{self, SinEfecto, comparar, comparar_con, limitaciones};
use mutar::mutante;
use rayon::prelude::*;
use std::panic::{AssertUnwindSafe, catch_unwind};
use util::*;

#[test]
#[ignore = "medida, no comprobación"]
fn muestra() {
    let tope: usize = std::env::var("LEV_MUTANTES").ok().and_then(|x| x.parse().ok()).unwrap_or(10);
    for ruta in std::env::var("LEV_PROGRAMAS").expect("LEV_PROGRAMAS").split(':') {
        let nombre = ruta.rsplit('/').next().unwrap();
        let (p, fs) = abre(ruta);
        let otros = |r: &verificar::Resultado| limitaciones(r, 30, 1.0).iter().any(|x| !x.contains("no se ha visto que importe"));
        let rs: Vec<(usize, bool, bool)> = fs.par_iter().map(|(d, f, c)| {
            let r = comparar(&p, *d, f, c, 200);
            let k = if r.dif.is_some() || otros(&r) { 0 } else if r.sin_efecto.iter().any(|x| x.1 == SinEfecto::Ninguno) { 1 } else if !r.sin_efecto.is_empty() { 2 } else { 3 };
            let n3 = r.dif.is_none() && catch_unwind(AssertUnwindSafe(|| demostrar_funcion(&p, f, c, Esfuerzo::default()).is_ok())).unwrap_or(false);
            (k, n3, r.dif.is_some())
        }).collect();
        let n = |g: &dyn Fn(&(usize, bool, bool)) -> bool| rs.iter().filter(|x| g(x)).count();
        println!("F {nombre} funciones {} distintas {} n2_sin_influencia {} n2 {} n3 {} n3_no_n2 {}", fs.len(), n(&|x| x.2), n(&|x| x.0 > 0), n(&|x| x.0 == 3), n(&|x| x.1), n(&|x| x.1 && x.0 < 3));
        let ms: Vec<_> = fs.iter().zip(&rs).filter(|x| x.1.0 > 0 || x.1.1).flat_map(|((d, f, c), r)| {
            let (total, texto) = ((0..).take_while(|n| mutante(c, *n).is_some()).count(), c.escribir());
            let q = total.min(tope);
            (0..q).filter_map(|k| mutante(c, (k * total / q) as i64)).filter(|m| m.0.escribir() != texto).map(|m| (*d, f, m, *r)).collect::<Vec<_>>()
        }).collect();
        let vs: Vec<&str> = ms.par_iter().map(|(d, f, (g, _), r)| {
            catch_unwind(AssertUnwindSafe(|| {
                let demuestra = |a: Alcance| demostrar_funcion(&p, f, g, Esfuerzo { alcance: a, ..Default::default() }).is_ok();
                let con_n3 = r.1 && demuestra(Alcance::default());
                let v = comparar(&p, *d, f, g, 200);
                if v.dif.is_some() { return if con_n3 { "ESCAPA_N3" } else { "detectado" } }
                if r.0 > 0 && otros(&v) { return "degradado" }
                // Segunda opinión con mucho más presupuesto y otras entradas.
                let hay = comparar_con(&p, *d, f, g, verificar::Esfuerzo { casos: 4000, trabajo: 20_000_000, semilla: 77 }).dif.is_some();
                match (hay, con_n3) { (true, true) => "ESCAPA_N3", (true, false) if r.0 == 0 => "detectado", (true, false) => "ESCAPA", (false, true) => "equivalente", _ => if demuestra(Alcance::TODO) { "equivalente" } else { "dudoso" } }
            })).unwrap_or("invalido")
        }).collect();
        for ((d, _, (_, que), r), v) in ms.iter().zip(&vs) {
            println!("M {nombre} {} {} {} {v} {:.90}", p.func[d], r.0, if r.1 { "N3" } else { "N2" }, que.replace('\n', " "));
        }
    }
}
