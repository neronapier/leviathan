//! Saturación de funciones enteras: el C de la función ya reescrita se demuestra igual a sus instrucciones.
#[path = "../../lev-nucleo/tests/comun/mod.rs"]
mod comun;
use comun::Prog;
use lev_logica::funciones::{Esfuerzo, demostrar_funcion};
use lev_nucleo::{func::*, generar::generar, programa::*, verificar::comparar};
use lev_saturacion::funcion::{opciones, simplificar};

/// Bloques en los que cada temporal de división se define antes de usarse.
fn bien_puestas(f: &Func) -> bool {
    f.b.iter().all(|b| {
        let mut def: Vec<u32> = vec![];
        let otras: Vec<u32> = b.ef.iter().filter_map(|e| if let Ef::Dividir { q, r, .. } = e.1 { Some([q, r]) } else { None }).flatten().collect();
        b.ef.iter().all(|(_, e)| {
            let ids = match e {
                Ef::Leer { dir, .. } => vec![*dir],
                Ef::Escribir { dir, val, .. } => vec![*dir, *val],
                Ef::Dividir { hi, lo, d, .. } => vec![*hi, *lo, *d],
                _ => vec![],
            };
            let mut pila = ids;
            let mut bien = true;
            while let Some(i) = pila.pop() {
                if let lev_nucleo::ir::Nodo::Tmp(t) = f.g.n(i) {
                    bien &= !otras.contains(&t) || def.contains(&t);
                }
                pila.extend(hijos(f.g.n(i)));
            }
            if let Ef::Dividir { q, r, .. } = e {
                def.extend([*q, *r]);
            }
            bien
        })
    })
}

#[test]
fn funciones_enteras() {
    let mut usadas = 0;
    for (cc, o) in [("gcc", "-O2"), ("gcc", "-O1"), ("gcc", "-O0"), ("clang", "-O2")] {
        let s = format!("{}/funcion_{cc}{o}", env!("CARGO_TARGET_TMPDIR"));
        let r = std::process::Command::new(cc).args([o, "-w", "-fcf-protection=none", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/funcion.c"), "-o", &s]).status();
        if !r.is_ok_and(|r| r.success()) {
            continue;
        }
        usadas += 1;
        let p = Prog::abrir(&s);
        let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
        estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
        for n in ["decimas", "reloj", "ramas", "fase", "enmascara", "mba", "corriente", "copia"] {
            let d = *p.func.iter().find(|x| x.1.split('_').next() == Some(n)).expect(n).0;
            let mut f = construir_seguro(&p, d).unwrap();
            let antes = generar(&f, &p).unwrap().escribir();
            let r = simplificar(&mut f, &opciones());
            let c = generar(&f, &p).unwrap();
            let despues = c.escribir();
            let sitio = format!("{cc} {o} {n}: {r:?}\n{antes}\n{despues}");
            if ["corriente", "copia"].contains(&n) {
                assert_eq!((r.cambiadas, &antes), (0, &despues), "{sitio}");
            } else {
                assert!(r.cambiadas > 0 && r.despues.simbolos < r.antes.simbolos, "{sitio}");
                assert!(!despues.contains("0xcccc") && !despues.contains("mul_alta"), "{sitio}");
            }
            assert!(bien_puestas(&f), "{sitio}");
            let v = comparar(&p, d, &f, &c, 200);
            assert!(v.dif.is_none(), "{sitio}\n{:?}", v.dif);
            let e = demostrar_funcion(&p, &f, &c, Esfuerzo::default());
            assert!(e.is_ok(), "{sitio}\n{e:?}");
            // Repetir no cambia nada.
            assert_eq!(simplificar(&mut f, &opciones()).cambiadas, 0, "{sitio}");
        }
    }
    assert!(usadas > 0, "hace falta gcc o clang para esta prueba");
}
