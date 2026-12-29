//! Mide la evidencia que reúne el verificador y la somete a mutantes del C generado.
//! LEV_PROGRAMAS: ELF separados por `:`; LEV_CASOS; LEV_MUTANTES: cuántos por función N2 (0: ninguno);
//! LEV_SOLO: funciones elegidas; LEV_LISTA=1 enumera las que no llegan a N2 y por qué.
mod comun;
use comun::{muta::mutante, Prog};
use lev_nucleo::{c::*, func::*, generar::generar, programa::*, verificar::*};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

/// LEV_SIN_INFLUENCIA=1 mide lo que cuesta exigir que cada decisión importe, y desglosa por lo que falta;
/// LEV_SIN_FRONTERA=1 mide qué se perdería sin exigir el valor límite de las comparaciones.
fn faltas(r: &Resultado) -> Vec<String> {
    let mut v = limitaciones(r, 30, 1.0);
    if var("LEV_SIN_INFLUENCIA", 0) > 0 {
        v.retain(|x| !x.contains("no se ha visto que importe"));
    }
    if var("LEV_SIN_FRONTERA", 0) > 0 {
        v.retain(|x| !x.contains("valor límite"));
    }
    v
}
/// Qué exigencia de influencia no se cumple: 1, alguna decisión; 2, alguna frontera; 3, ninguna falta.
fn clase(r: &Resultado) -> usize {
    r.sin_efecto.iter().map(|x| 1 + x.1 as usize).min().unwrap_or(3)
}
fn var(n: &str, d: u64) -> u64 {
    std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

/// Sin bucles ni llamadas: se puede intentar demostrar que un mutante equivale al original.
fn recta(f: &Func) -> bool {
    !f.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Llamar { .. })) && {
        // Con un ciclo, quitar una y otra vez los bloques sin sucesores no los quita todos.
        let mut vivo = vec![true; f.b.len()];
        while let Some(k) = (0..vivo.len()).find(|k| vivo[*k] && sucesores(&f.b[*k].fin).iter().all(|s| !vivo[*s])) { vivo[k] = false }
        !vivo.contains(&true)
    }
}
#[test]
#[ignore = "medida, no comprobación"]
fn evidencia() {
    let casos = var("LEV_CASOS", 200);
    let por_funcion = var("LEV_MUTANTES", 0) as usize;
    let solo = std::env::var("LEV_SOLO").unwrap_or_default();
    let lista = var("LEV_LISTA", 0) > 0;
    for ruta in std::env::var("LEV_PROGRAMAS").expect("LEV_PROGRAMAS").split(':') {
        let p = Prog::abrir(ruta);
        let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
        estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
        let dirs: Vec<u64> = dirs.into_iter().filter(|d| solo.is_empty() || solo.split(',').any(|s| s == p.func[d])).collect();
        let fs: Vec<_> = dirs.par_iter().filter_map(|d| {
            let f = construir_seguro(&p, *d).ok()?;
            let c = catch_unwind(AssertUnwindSafe(|| generar(&f, &p))).ok()?.ok()?;
            Some((*d, f, c))
        }).collect();
        let t = Instant::now();
        let rs: Vec<_> = fs.par_iter().map(|(d, f, c)| { let t = Instant::now(); (comparar(&p, *d, f, c, casos), t.elapsed().as_secs_f64()) }).collect();
        let total = t.elapsed();
        let mut motivos: BTreeMap<String, u32> = BTreeMap::new();
        let (mut n2, mut dif, mut sin_cob, mut pocas, mut cob) = (vec![], 0, 0, 0, 0.0);
        for ((d, f, c), (r, _)) in fs.iter().zip(&rs) {
            let l = faltas(r);
            cob += r.cobertura;
            sin_cob += (r.cobertura < 1.0) as u32;
            pocas += (r.validas < 30) as u32;
            if let Some(x) = &r.dif {
                dif += 1;
                println!("  DISTINTA {}: {x:.300}", p.func[d]);
            } else if l.is_empty() {
                n2.push((*d, f, c));
            } else if lista {
                println!("  N1 {} ({} instr., {} válidas): {} :: {:x?}", p.func[d], f.instrucciones.len(), r.validas, l.join("; "), r.sin_ver);
            }
            if !solo.is_empty() { println!("{}", c.escribir()) }
            for x in l {
                *motivos.entry(x.split(|c: char| c.is_ascii_digit()).next().unwrap().into()).or_default() += 1;
            }
        }
        let mut l: Vec<_> = fs.iter().zip(&rs).map(|(f, r)| (r.1, p.func[&f.0].clone(), r.0.trabajo, r.0.validas)).collect();
        l.sort_by(|a, b| b.0.total_cmp(&a.0));
        println!("    más lentas: {:.60?}", l.iter().take(4).collect::<Vec<_>>());
        let cpu: f64 = rs.iter().map(|r| r.1).sum();
        let max = rs.iter().map(|r| r.1).fold(0.0, f64::max);
        println!("{}: {} funciones, N2 {}, distintas {dif}, sin todas las instrucciones {sin_cob}, menos de 30 válidas {pocas}, cobertura media {:.1} %; {total:.1?} ({cpu:.0} s de hilo, la más lenta {max:.1} s)", ruta.rsplit('/').next().unwrap(), fs.len(), n2.len(), 100.0 * cob / fs.len() as f64);
        println!("    motivos de N1: {motivos:?}");
        let clases: std::collections::HashMap<u64, usize> = fs.iter().zip(&rs).map(|(f, r)| (f.0, clase(&r.0))).collect();
        let mut hay = [0; 4];
        n2.iter().for_each(|x| hay[clases[&x.0]] += 1);
        println!("    influencia, N2 por clase: {hay:?}; trabajo {} M y forzado {} M", rs.iter().map(|r| r.0.trabajo).sum::<u64>() / 1_000_000, rs.iter().map(|r| r.0.trabajo_forzado).sum::<u64>() / 1_000_000);
        if lista {
            for ((d, ..), (r, _)) in fs.iter().zip(&rs).filter(|x| faltas(&x.1.0).is_empty() && x.1.0.dif.is_none() && !x.1.0.sin_efecto.is_empty()) {
                println!("  SIN EFECTO {}: {:x?}", p.func[d], r.sin_efecto);
            }
        }
        if por_funcion == 0 {
            continue;
        }
        let ms: Vec<_> = n2.par_iter().flat_map_iter(|(d, f, c)| {
            let n = (0..).take_while(|n| mutante(c, *n).is_some()).count();
            // Repartidos por toda la función.
            let q = n.min(por_funcion);
            (0..q).map(move |k| (*d, *f, k * n / q)).map(|(d, f, k)| { let (g, q) = mutante(c, k as i64).unwrap(); (d, f, g, format!("#{k}{} {q}", if recta(f) { " recta" } else { "" })) }).collect::<Vec<_>>()
        }).collect();
        let t = Instant::now();
        let vs: Vec<_> = ms.par_iter().map(|(d, f, g, q)| {
            let r = catch_unwind(AssertUnwindSafe(|| comparar(&p, *d, f, g, casos)));
            let Ok(r) = r else { return 0u8 };
            if r.dif.is_some() { return 1 }
            if !faltas(&r).is_empty() { return 2 }
            // Segunda opinión con mucho más presupuesto y otras entradas.
            match comparar_con(&p, *d, f, g, Esfuerzo { casos: 4000, trabajo: 20_000_000, semilla: 77 }).dif {
                Some(x) => { println!("  ESCAPA {}: {q:.300} :: {x:.200}", p.func[d]); 3 }
                None => { println!("  DUDA {} {d:x} {}: {q:.300}", ruta.rsplit('/').next().unwrap(), p.func[d]); 4 }
            }
        }).collect();
        let n = |k: u8| vs.iter().filter(|v| **v == k).count();
        for k in 1..4 {
            let n = |q: u8| vs.iter().zip(&ms).filter(|(v, m)| **v == q && clases[&m.0] == k).count();
            println!("    clase {k}: detectados {}, degradados {}, escapan {}, sin distinguir {}", n(1), n(2), n(3), n(4));
        }
        println!("  mutantes {}: detectados {}, degradados a N1 {}, inválidos {}, escapan {}, sin distinguir {} ({:.1?})", vs.len(), n(1), n(2), n(0), n(3), n(4), t.elapsed());
    }
}
