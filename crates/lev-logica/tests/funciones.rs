//! Nivel N3 con funciones compiladas de verdad, y con su C estropeado a propósito.
//! LEV_PROGRAMAS: ELF separados por `:` (medida); LEV_MUTANTES: cuántos por función demostrada; LEV_SOLO.
#[path = "../../lev-nucleo/tests/comun/mod.rs"]
mod comun;
mod mutar;
use comun::Prog;
use lev_logica::funciones::{Alcance, Esfuerzo, Prueba, demostrar_funcion};
use lev_nucleo::{c::FuncionC, func::*, generar::generar, programa::*, verificar::{self, comparar_con}};
use mutar::mutante;
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;

/// LEV_ALCANCE elige ampliaciones (`llamadas,bucles,arm64`; vacío, ninguna); sin ella, todas.
fn esfuerzo() -> Esfuerzo {
    let alcance = std::env::var("LEV_ALCANCE").map_or(Alcance::TODO, |a| Alcance { llamadas: a.contains("llamadas"), bucles: a.contains("bucles"), arm64: a.contains("arm64") });
    Esfuerzo { alcance, ..Default::default() }
}
fn abre(ruta: &str) -> (Prog, Vec<(u64, Func, FuncionC)>) {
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
/// ¿Encuentra el verificador por ejecución una diferencia?
fn difiere(p: &Prog, d: u64, f: &Func, c: &FuncionC) -> Option<String> {
    comparar_con(p, d, f, c, verificar::Esfuerzo { casos: 4000, trabajo: 4_000_000, semilla: 77 }).dif
}
/// x86-64 con gcc, o ARM64 con clang y lld, sin biblioteca de C.
fn compila(arm: bool, o: &str) -> Option<String> {
    let s = format!("{}/funciones{}{o}", env!("CARGO_TARGET_TMPDIR"), if arm { "_arm" } else { "" });
    let comunes = [o, "-fno-inline", "-w", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/funciones.c"), "-o", &s];
    let r = if arm {
        std::process::Command::new("clang").args(["--target=aarch64-linux-gnu", "-fuse-ld=lld", "-nostdlib", "-fPIE", "-pie", "-fno-stack-protector", "-fno-builtin", "-Wl,-e,main"]).args(comunes).status()
    } else {
        std::process::Command::new("gcc").args(["-fcf-protection=none", "-mpopcnt"]).args(comunes).status()
    };
    r.is_ok_and(|r| r.success()).then_some(s)
}
#[derive(Default, Debug)]
struct Cuenta { rechazados: usize, equivalentes: usize, invalidos: usize, iguales: usize }

/// Ningún C estropeado puede quedar demostrado si la ejecución lo distingue del original.
fn mutantes(p: &Prog, d: u64, f: &Func, c: &FuncionC, tope: usize, malos: &mut Vec<String>) -> Cuenta {
    let n = (0..).take_while(|n| mutante(c, *n).is_some()).count();
    let q = n.min(tope);
    let (mut r, texto) = (Cuenta::default(), c.escribir());
    for k in 0..q {
        let (g, que) = mutante(c, (k * n / q) as i64).unwrap();
        // El signo de `<`, `>>` o `/` sale de los tipos de los operandos: cambiar solo la anotación del árbol no
        // cambia el programa.
        if g.escribir() == texto {
            r.iguales += 1;
            continue;
        }
        match catch_unwind(AssertUnwindSafe(|| demostrar_funcion(p, f, &g, esfuerzo()))) {
            Err(_) => malos.push(format!("{}: PÁNICO con {que:.200}", p.func[&d])),
            Ok(Err(_)) => r.rechazados += 1,
            Ok(Ok(_)) => match catch_unwind(AssertUnwindSafe(|| difiere(p, d, f, &g))) {
                Err(_) => r.invalidos += 1,
                Ok(Some(x)) => malos.push(format!("{}: ESCAPA {que:.200} :: {x:.200}", p.func[&d])),
                Ok(None) => { r.equivalentes += 1; if std::env::var("LEV_LISTA").is_ok() { println!("  equivalente {}: {que:.200}", p.func[&d]) } }
            },
        }
    }
    r
}

#[test]
fn demuestra_y_rechaza() {
    let mut fallos = vec![];
    let mut hay = false;
    for (arm, o) in [(false, "-O0"), (false, "-O2"), (true, "-O0"), (true, "-O2")] {
        let Some(ruta) = compila(arm, o) else { continue };
        hay = true;
        let (p, fs) = abre(&ruta);
        let fuente = include_str!("funciones.c");
        let mias: Vec<_> = fs.iter().filter(|x| fuente.contains(&format!(" {}(", p.func[&x.0]))).collect();
        assert!(mias.len() >= 44, "solo {} funciones", mias.len());
        let r: Vec<_> = mias.par_iter().map(|(d, f, c)| {
            let n = &p.func[d];
            let r = demostrar_funcion(&p, f, c, esfuerzo());
            let mut malos = vec![];
            if r.is_ok() == n.starts_with("no_") {
                malos.push(format!("{} {o} {n}: {r:?}\n{}", if arm { "ARM64" } else { "x86-64" }, c.escribir()));
            }
            let k = if r.is_ok() { mutantes(&p, *d, f, c, 60, &mut malos) } else { Cuenta::default() };
            (malos, k)
        }).collect();
        let (a, b): (usize, usize) = r.iter().map(|x| (x.1.rechazados, x.1.equivalentes)).fold((0, 0), |s, x| (s.0 + x.0, s.1 + x.1));
        println!("{} {o}: mutantes rechazados {a}, demostrados y sin diferencia observada {b}", if arm { "ARM64" } else { "x86-64" });
        assert!(a > 150, "pocos mutantes");
        fallos.extend(r.into_iter().flat_map(|x| x.0));
    }
    assert!(hay, "hace falta gcc para esta prueba");
    assert!(fallos.is_empty(), "{}", fallos.join("\n"));
}

#[test]
#[ignore = "medida, no comprobación"]
fn medida() {
    let tope = std::env::var("LEV_MUTANTES").ok().and_then(|x| x.parse().ok()).unwrap_or(0);
    for ruta in std::env::var("LEV_PROGRAMAS").expect("LEV_PROGRAMAS").split(':') {
        let (p, fs) = abre(ruta);
        let t = Instant::now();
        let rs: Vec<(Result<Prueba, String>, f64)> = fs.par_iter().map(|(_, f, c)| {
            let t = Instant::now();
            (catch_unwind(AssertUnwindSafe(|| demostrar_funcion(&p, f, c, esfuerzo()))).unwrap_or_else(|_| Err("PÁNICO".into())), t.elapsed().as_secs_f64())
        }).collect();
        let mut m: BTreeMap<String, usize> = BTreeMap::new();
        for ((d, ..), (r, t)) in fs.iter().zip(&rs) {
            if let Err(e) = r {
                *m.entry(e.split(" en 0x").next().unwrap().into()).or_default() += 1;
                if std::env::var("LEV_LISTA").is_ok() && !e.contains("bucles") && !e.contains("llamadas") { println!("  {} ({t:.2} s): {e}", p.func[d]) }
            }
        }
        let bien = rs.iter().filter(|r| r.0.is_ok()).count();
        let fuera = m.iter().filter(|x| x.0.contains("bucles") || x.0.contains("llamadas") || x.0.contains("saltos calculados")).map(|x| x.1).sum::<usize>();
        println!("{}: {} funciones, {fuera} con bucles, llamadas o saltos calculados; demostradas {bien} de {}; {:.1?} ({:.0} s de hilo, máximo {:.1} s)", ruta.rsplit('/').next().unwrap(), fs.len(), fs.len() - fuera,
            t.elapsed(), rs.iter().map(|r| r.1).sum::<f64>(), rs.iter().map(|r| r.1).fold(0.0, f64::max));
        let mut m: Vec<_> = m.into_iter().collect();
        m.sort_by_key(|x| std::cmp::Reverse(x.1));
        m.iter().for_each(|x| println!("    {:5} {}", x.1, x.0));
        // Lo demostrado no puede tener diferencias al ejecutarlo.
        let malas: Vec<String> = fs.par_iter().zip(&rs).filter(|x| x.1.0.is_ok()).filter_map(|((d, f, c), _)| difiere(&p, *d, f, c).map(|x| format!("{}: {x:.200}", p.func[d]))).collect();
        assert!(malas.is_empty(), "{malas:?}");
        if tope > 0 {
            let r: Vec<_> = fs.par_iter().zip(&rs).filter(|x| x.1.0.is_ok()).map(|((d, f, c), _)| { let mut v = vec![]; (mutantes(&p, *d, f, c, tope, &mut v), v) }).collect();
            let s = |g: fn(&Cuenta) -> usize| r.iter().map(|x| g(&x.0)).sum::<usize>();
            println!("  mutantes: rechazados {}, equivalentes al ejecutar {}, inválidos {}, escapan {}, mismo texto {}", s(|c| c.rechazados), s(|c| c.equivalentes), s(|c| c.invalidos), r.iter().map(|x| x.1.len()).sum::<usize>(), s(|c| c.iguales));
            r.iter().flat_map(|x| &x.1).for_each(|x| println!("    {x}"));
        }
    }
}
