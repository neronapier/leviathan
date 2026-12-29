//! El motor completo frente a la fuerza bruta, y sus garantías.
use lev_logica::aig::{Aig, Lit};
use lev_logica::sat::{Res, Sat};
use lev_logica::traducir::Hoja;
use lev_logica::*;
use lev_nucleo::emular;
use lev_nucleo::ir::*;
use std::time::{Duration, Instant};

#[derive(Clone)]
struct Azar(u64);
impl Azar {
    fn n(&mut self, m: u64) -> u64 {
        self.0 = emular::bin(B::Add, self.0, 0x9e37_79b9_7f4a_7c15, 64);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        ((z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb) >> 13) % m
    }
}
fn lim(s: u64) -> Limite {
    Limite { tiempo: Duration::from_secs(s), ..Default::default() }
}

/// Las dos incógnitas de `w` bits: temporales, registros, fusiones, indefinidos o resultados flotantes.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Fuente {
    Tmp,
    Reg,
    Phi,
    Indef,
    /// La segunda es un trozo de una operación de coma flotante sobre la primera.
    Flotante,
}
fn incognita(g: &mut Grafo, f: Fuente, k: u32, w: u8) -> Id {
    match f {
        Fuente::Phi => g.crudo(Nodo::Phi(k), w),
        Fuente::Indef => g.crudo(Nodo::Indef(k), w),
        Fuente::Reg => {
            let r = g.crudo(Nodo::Reg(Reg(k as u8)), 64);
            g.crudo(Nodo::Un(U::Trunc, r), w)
        }
        Fuente::Flotante if k == 1 => {
            let x = g.crudo(Nodo::Tmp(0), w);
            let x = g.crudo(Nodo::Un(U::Zext, x), 64);
            let y = g.crudo(Nodo::Un(U::DeInt, x), 64);
            g.crudo(Nodo::Un(U::Trunc, y), w)
        }
        _ => g.crudo(Nodo::Tmp(k), w),
    }
}
/// Expresión al azar sobre dos incógnitas. `crudo` evita que el grafo la simplifique.
fn expresion(g: &mut Grafo, r: &mut Azar, w: u8, prof: u32) -> Id {
    expresion_de(g, r, w, prof, Fuente::Tmp)
}
fn expresion_de(g: &mut Grafo, r: &mut Azar, w: u8, prof: u32, f: Fuente) -> Id {
    if prof == 0 || r.n(8) == 0 {
        return match r.n(5) {
            0 => g.k(r.n(1 << w), w),
            1 | 2 => incognita(g, f, 0, w),
            _ => incognita(g, f, 1, w),
        };
    }
    use B::*;
    const OPS: [B; 14] = [Add, Sub, Mul, MulHU, MulHS, And, Or, Xor, Shl, Shr, Sar, Eq, Ult, Slt];
    const UNS: [U; 5] = [U::Not, U::Neg, U::Popcnt, U::Clz, U::Ctz];
    let a = expresion_de(g, r, w, prof - 1, f);
    match r.n(12) {
        0 | 1 => g.crudo(Nodo::Un(UNS[r.n(5) as usize], a), w),
        2 => {
            let (c, b) = (expresion_de(g, r, w, prof - 1, f), expresion_de(g, r, w, prof - 1, f));
            g.crudo(Nodo::Si(c, a, b), w)
        }
        3 => {
            let m = 1 + r.n(2 * w as u64) as u8;
            let t = g.crudo(Nodo::Un(if m > w { U::Sext } else { U::Trunc }, a), m);
            g.crudo(Nodo::Un(if m > w { U::Trunc } else { U::Zext }, t), w)
        }
        _ => {
            let b = expresion_de(g, r, w, prof - 1, f);
            let op = OPS[r.n(14) as usize];
            if matches!(op, Eq | Ult | Slt) {
                let c = g.crudo(Nodo::Bin(op, a, b), 1);
                g.crudo(Nodo::Un(if r.n(2) == 0 { U::Zext } else { U::Sext }, c), w)
            } else {
                g.crudo(Nodo::Bin(op, a, b), w)
            }
        }
    }
}
/// Reescribe con una identidad cierta; las parejas al azar casi nunca serían iguales.
fn reescribir(g: &mut Grafo, r: &mut Azar, i: Id, prof: u32) -> Id {
    let w = g.w(i);
    let (n, f) = (g.n(i), |g: &mut Grafo, r: &mut Azar, x: Id| if prof == 0 { x } else { reescribir(g, r, x, prof - 1) });
    match n {
        Nodo::Un(op, a) => {
            let a = f(g, r, a);
            if op == U::Neg && g.w(a) == w {
                let k = g.k(1, w);
                let x = g.crudo(Nodo::Un(U::Not, a), w);
                return g.crudo(Nodo::Bin(B::Add, x, k), w);
            }
            g.crudo(Nodo::Un(op, a), w)
        }
        Nodo::Bin(op, a, b) => {
            let (a, b) = (f(g, r, a), f(g, r, b));
            let wa = g.w(a);
            let bi = |g: &mut Grafo, op, a, b| g.crudo(Nodo::Bin(op, a, b), if matches!(op, B::Eq | B::Ult | B::Slt) { 1 } else { wa });
            match op {
                // a + b = (a ^ b) + 2(a & b); a ^ b = (a | b) - (a & b); a - b = a + ~b + 1
                B::Add => {
                    let (x, y) = (bi(g, B::Xor, a, b), bi(g, B::And, a, b));
                    let y = bi(g, B::Add, y, y);
                    bi(g, B::Add, x, y)
                }
                B::Xor => {
                    let (x, y) = (bi(g, B::Or, a, b), bi(g, B::And, a, b));
                    bi(g, B::Sub, x, y)
                }
                B::Sub => {
                    let nb = g.crudo(Nodo::Un(U::Not, b), wa);
                    let k = g.k(1, wa);
                    let x = bi(g, B::Add, a, nb);
                    bi(g, B::Add, x, k)
                }
                B::Mul | B::And | B::Or | B::Eq | B::MulHU | B::MulHS => bi(g, op, b, a),
                B::Ult => {
                    let (x, y) = (bi(g, B::Ult, b, a), bi(g, B::Eq, a, b));
                    let o = g.crudo(Nodo::Bin(B::Or, x, y), 1);
                    g.crudo(Nodo::Un(U::Not, o), 1)
                }
                _ => bi(g, op, a, b),
            }
        }
        Nodo::Si(c, a, b) => {
            let (c, a, b) = (f(g, r, c), f(g, r, a), f(g, r, b));
            let z = g.k(0, g.w(c));
            let e = g.crudo(Nodo::Bin(B::Eq, c, z), 1);
            g.crudo(Nodo::Si(e, b, a), w)
        }
        _ => i,
    }
}

fn iguales_por_fuerza_bruta(g: &Grafo, a: Id, b: Id, sup: Option<Id>, w: u8) -> (bool, bool) {
    let regs = [0; Reg::TOTAL];
    let mut posible = false;
    for x in 0..1u64 << (2 * w) {
        let mut e = emular::Evaluador::nuevo(g, &regs);
        e.tmps.insert(0, x & masc(w));
        e.tmps.insert(1, x >> w);
        if sup.is_some_and(|s| e.valor(s) == 0) {
            continue;
        }
        posible = true;
        if e.valor(a) != e.valor(b) {
            return (false, true);
        }
    }
    (true, posible)
}

#[test]
fn coincide_con_la_fuerza_bruta() {
    let (mut dem, mut con, mut vacios) = (0, 0, 0);
    let hilos: Vec<_> = (0..6u64)
        .map(|h| {
            std::thread::spawn(move || {
                let mut r = Azar(77 + h);
                let mut n = [0; 3];
                for k in 0..500 {
                    let w = 2 + (k % 4) as u8;
                    let mut g = Grafo::default();
                    let a = expresion(&mut g, &mut r, w, 4);
                    let mut b = if k % 3 == 0 { expresion(&mut g, &mut r, w, 3) } else { reescribir(&mut g, &mut r, a, 3) };
                    if k % 3 == 2 {
                        // Error raro: difiere en una sola entrada.
                        let (t, u) = (g.crudo(Nodo::Tmp(0), w), g.crudo(Nodo::Tmp(1), w));
                        let (p, q) = (g.k(r.n(1 << w), w), g.k(r.n(1 << w), w));
                        let (p, q) = (g.crudo(Nodo::Bin(B::Eq, t, p), 1), g.crudo(Nodo::Bin(B::Eq, u, q), 1));
                        let c = g.crudo(Nodo::Bin(B::And, p, q), 1);
                        let nb = g.crudo(Nodo::Un(U::Not, b), w);
                        b = g.crudo(Nodo::Si(c, nb, b), w);
                    }
                    let sup = (k % 5 == 0).then(|| expresion(&mut g, &mut r, w, 2));
                    let (iguales, posible) = iguales_por_fuerza_bruta(&g, a, b, sup, w);
                    let v = equivalentes(&g, a, b, sup.as_slice(), lim(60)).unwrap();
                    match v {
                        Veredicto::Demostrado => {
                            assert!(iguales && posible);
                            n[0] += 1;
                        }
                        Veredicto::Contraejemplo(_) => {
                            assert!(!iguales);
                            n[1] += 1;
                        }
                        Veredicto::SinDecidir(Motivo::SupuestosContradictorios) => {
                            assert!(!posible);
                            n[2] += 1;
                        }
                        v => panic!("{v:?} con {w} bits"),
                    }
                }
                n
            })
        })
        .collect();
    for h in hilos {
        let n = h.join().unwrap();
        dem += n[0];
        con += n[1];
        vacios += n[2];
    }
    println!("fuerza bruta: {dem} demostradas, {con} con contraejemplo, {vacios} con supuestos imposibles");
    assert!(dem > 500 && con > 500);
}

/// Fórmulas al azar cerca del umbral difícil, contra la fuerza bruta, comprobando cada refutación.
#[test]
fn el_sat_acierta_y_sus_pruebas_se_comprueban() {
    let mut r = Azar(5);
    let (mut si, mut no, mut alteradas) = (0, 0, 0);
    for _ in 0..300 {
        let mut g = Aig::default();
        let n = 14;
        let e: Vec<Lit> = (0..n).map(|_| g.entrada()).collect();
        let cl: Vec<[Lit; 3]> = (0..60).map(|_| [0; 3].map(|_| e[r.n(n) as usize].si(r.n(2) == 0))).collect();
        let mut f = lev_logica::aig::V;
        for c in &cl {
            let o = g.o(c[0], c[1]);
            let o = g.o(o, c[2]);
            f = g.y(f, o);
        }
        if f.constante().is_some() {
            continue;
        }
        let hay = (0..1u32 << n).any(|x| cl.iter().all(|c| c.iter().any(|l| (x >> (l.var() - 1) & 1 == 1) ^ l.neg())));
        let mut s = Sat::default();
        s.cargar(&g, &[f]).unwrap();
        match s.resolver(&[f], u64::MAX, Instant::now() + Duration::from_secs(60)).unwrap() {
            Res::Sat => {
                assert!(hay);
                assert!(cl.iter().all(|c| c.iter().any(|l| s.modelo(l.var()) ^ l.neg())));
                si += 1;
            }
            Res::Insat(c) => {
                assert!(!hay);
                assert_eq!(c, [!f]);
                lrat::comprobar(&g, &s.prueba, !f).unwrap();
                // La misma prueba no sirve para afirmar lo contrario, ni sobrevive a quitarle el final.
                assert!(lrat::comprobar(&g, &s.prueba, f).is_err());
                let mut p = s.prueba.clone();
                p.datos.truncate(p.datos.len() - 1);
                assert!(lrat::comprobar(&g, &p, !f).is_err());
                // Alterar un literal de una cláusula original tiene que notarse casi siempre.
                let mut p = s.prueba.clone();
                p.datos[3] ^= 1;
                alteradas += lrat::comprobar(&g, &p, !f).is_err() as u32;
                no += 1;
            }
        }
    }
    println!("SAT: {si} con solución, {no} refutadas; {alteradas} pruebas alteradas rechazadas");
    assert!(si > 20 && no > 20 && alteradas == no);
}

#[test]
fn el_comprobador_rechaza_saltos_sin_justificar() {
    let mut g = Aig::default();
    let (a, b) = (g.entrada(), g.entrada());
    let c = g.y(a, b);
    let mut p = lrat::Prueba::default();
    p.original(1, &[(!c).0, a.0], c.var() as u32);
    p.derivada(2, &[a.0], &[1]);
    assert!(lrat::comprobar(&g, &p, a).is_err());
    let mut p = lrat::Prueba::default();
    p.original(1, &[a.0], c.var() as u32);
    assert!(lrat::comprobar(&g, &p, a).is_err());
    let mut p = lrat::Prueba::default();
    p.derivada(1, &[a.0], &[]);
    assert!(lrat::comprobar(&g, &p, a).is_err());
    // Correcta: de c se sigue a. La misma, apoyada en una cláusula borrada o que no existe, no vale.
    let (nc, v) = ((!c).0, c.var() as u32);
    for (borrar, pista, vale) in [(false, 1, true), (true, 1, false), (false, 7, false)] {
        let mut p = lrat::Prueba::default();
        p.original(1, &[nc, a.0], v);
        if borrar {
            p.borrada(1);
        }
        p.derivada(2, &[nc, a.0], &[pista]);
        p.derivada(3, &[nc, a.0], &[2]);
        // No llega a un objetivo unitario, así que el error esperado distingue ambos casos.
        let e = lrat::comprobar(&g, &p, a).unwrap_err();
        assert_eq!(e == "la prueba no llega al objetivo", vale, "{e}");
    }
    // Cláusulas «originales» atribuidas a una entrada, a una puerta inexistente o con literales extraños.
    for (lits, var) in [(vec![a.0], a.var()), (vec![a.0], 0), (vec![a.0], g.tam()), (vec![a.0], usize::MAX >> 33), (vec![1], c.var()), (vec![2 * g.tam() as u32], c.var())] {
        let mut p = lrat::Prueba::default();
        p.original(1, &lits, var as u32);
        assert!(lrat::comprobar(&g, &p, a).unwrap_err() != "la prueba no llega al objetivo", "{lits:?} {var}");
    }
}

#[test]
fn flotantes_sin_interpretar() {
    let mut g = Grafo::default();
    let x = g.reg(Reg::xmm(0, false));
    let (a, b) = (g.reg(Reg::RAX), g.reg(Reg::RCX));
    // Mismos argumentos escritos de otra forma: igualdad demostrable.
    let s1 = g.bin(B::Add, a, b);
    let (p, q) = (g.bin(B::Xor, a, b), g.bin(B::And, a, b));
    let q2 = g.bin(B::Add, q, q);
    let s2 = g.bin(B::Add, p, q2);
    let (f1, f2) = (g.bin(B::FMul, x, s1), g.bin(B::FMul, x, s2));
    assert_eq!(equivalentes(&g, f1, f2, &[], lim(20)), Ok(Veredicto::Demostrado));
    // Operaciones distintas: no se puede decidir.
    let f3 = g.bin(B::FAdd, x, s1);
    assert_eq!(equivalentes(&g, f1, f3, &[], lim(20)), Ok(Veredicto::SinDecidir(Motivo::Flotante)));
    // Operaciones distintas que casualmente coinciden (convertir 0 o 1 con y sin signo): tampoco se afirma nada.
    let bit = g.reg(Reg::ZF);
    let e = g.crudo(Nodo::Un(U::Zext, bit), 64);
    let (m1, m2) = (g.crudo(Nodo::Un(U::DeInt, e), 64), g.crudo(Nodo::Un(U::DeNat, e), 64));
    let poco = Limite { conflictos: 5000, ..lim(20) };
    assert!(matches!(equivalentes(&g, m1, m2, &[], poco), Ok(Veredicto::SinDecidir(_))));
    // La diferencia no depende del resultado flotante: el contraejemplo es válido.
    let n = g.no(f1);
    assert!(matches!(equivalentes(&g, f1, n, &[], lim(20)), Ok(Veredicto::Contraejemplo(_))));
}

#[test]
fn consultas_defectuosas() {
    let mut g = Grafo::default();
    let (a, b) = (g.reg(Reg::RAX), g.reg(Reg::ZF));
    assert_eq!(equivalentes(&g, a, b, &[], lim(1)), Ok(Veredicto::SinDecidir(Motivo::AnchosDistintos)));
    let mal = g.crudo(Nodo::Bin(B::Add, a, b), 64);
    let falta = g.crudo(Nodo::Un(U::Not, Id(9999)), 64);
    let k = g.crudo(Nodo::Const(300), 8);
    for i in [mal, falta, k, Id(77777)] {
        assert!(matches!(equivalentes(&g, i, i, &[], lim(1)), Ok(Veredicto::SinDecidir(Motivo::Malformado(_)))), "{i:?}");
    }
    // Un temporal que depende de sí mismo a través de la división.
    let (q, r) = (g.tmp(64).1, g.tmp(64).1);
    let d = Efecto::Dividir { q: 0, r: 1, w: 64, signo: false, hi: r, lo: a, d: a };
    assert!(matches!(demostrar(&g, q, a, &[], &[d], lim(1)).unwrap().0, Veredicto::SinDecidir(Motivo::Malformado(_))));
}

#[test]
fn incognitas_indefinidas_independientes() {
    let mut g = Grafo::default();
    let (a, b) = (g.indef(32), g.indef(32));
    let Ok(Veredicto::Contraejemplo(c)) = equivalentes(&g, a, b, &[], lim(5)) else { panic!() };
    assert!(c.0.iter().all(|x| matches!(x.0, Hoja::Indef(_))));
}

#[test]
fn expresiones_muy_profundas() {
    let mut g = Grafo::default();
    let (mut a, b) = (g.reg(Reg::RAX), g.reg(Reg::RCX));
    for i in 0..20_000 {
        a = g.bin(if i % 2 == 0 { B::Xor } else { B::And }, a, b);
        a = g.no(a);
    }
    assert!(equivalentes(&g, a, b, &[], lim(20)).is_ok());
}

#[test]
fn grafos_enormes_de_productos_no_agotan_la_memoria() {
    let mut g = Grafo::default();
    let (mut a, mut b) = (g.reg(Reg::RAX), g.reg(Reg::RCX));
    for i in 0..5_000 {
        let c = g.crudo(Nodo::Bin(if i % 2 == 0 { B::MulHU } else { B::Xor }, a, b), 64);
        (a, b) = (b, c);
    }
    let t = Instant::now();
    assert_eq!(equivalentes(&g, a, b, &[], lim(20)), Ok(Veredicto::SinDecidir(Motivo::Limite)));
    assert!(t.elapsed() < Duration::from_secs(25));
}

#[test]
fn es_reproducible_y_respeta_el_tiempo() {
    let mut g = Grafo::default();
    let (a, b, c) = (g.reg(Reg::RAX), g.reg(Reg::RCX), g.reg(Reg::RDX));
    // Demasiado difícil: mitad alta de un producto asociativo.
    let (x, y) = (g.bin(B::Mul, a, b), g.bin(B::Mul, b, c));
    let (x, y) = (g.bin(B::MulHU, x, c), g.bin(B::MulHU, a, y));
    let k = g.k(3, 64);
    let (p, q) = (g.bin(B::Ult, a, k), g.bin(B::Ult, c, k));
    let t = Instant::now();
    let v = equivalentes(&g, x, y, &[p, q], lim(2)).unwrap();
    assert!(t.elapsed() < Duration::from_secs(8), "{:?} {v:?}", t.elapsed());
    let l = Limite { tiempo: Duration::from_secs(60), conflictos: 3000 };
    let una = demostrar(&g, x, y, &[p, q], &[], l).unwrap();
    let otra = demostrar(&g, x, y, &[p, q], &[], l).unwrap();
    assert_eq!((una.0, una.1.conflictos), (otra.0, otra.1.conflictos));
}

/// La misma pareja con distintas incógnitas: la respuesta debe ser la de la fuerza bruta, y con coma
/// flotante solo vale un contraejemplo que lo sea dé lo que dé esa operación.
#[test]
fn todas_las_fuentes_de_incognitas() {
    let mut r = Azar(900);
    let mut n = [0; 3];
    for k in 0..1500 {
        let w = 2 + (k % 4) as u8;
        let f = [Fuente::Reg, Fuente::Phi, Fuente::Indef, Fuente::Flotante, Fuente::Flotante][k % 5];
        let pareja = |f: Fuente, r: &mut Azar| {
            let mut g = Grafo::default();
            let a = expresion_de(&mut g, r, w, 3, f);
            let b = if r.n(2) == 0 { expresion_de(&mut g, r, w, 3, f) } else { reescribir(&mut g, r, a, 3) };
            (g, a, b)
        };
        let (g, a, b) = pareja(Fuente::Tmp, &mut r.clone());
        let (iguales, _) = iguales_por_fuerza_bruta(&g, a, b, None, w);
        let (g2, a2, b2) = pareja(f, &mut r);
        match equivalentes(&g2, a2, b2, &[], lim(60)).unwrap() {
            Veredicto::Demostrado => {
                assert!(iguales, "{f:?}");
                n[0] += 1;
            }
            Veredicto::Contraejemplo(c) => {
                assert!(!iguales);
                if f == Fuente::Flotante {
                    let x = c.0.iter().find(|x| x.0 == Hoja::Tmp(0)).map_or(0, |x| x.1);
                    for y in 0..1 << w {
                        let regs = [0; Reg::TOTAL];
                        let mut e = emular::Evaluador::nuevo(&g, &regs);
                        e.tmps.insert(0, x);
                        e.tmps.insert(1, y);
                        assert_ne!(e.valor(a), e.valor(b), "x={x} y={y}");
                    }
                }
                n[1] += 1;
            }
            v => {
                assert!(f == Fuente::Flotante && v == Veredicto::SinDecidir(Motivo::Flotante) && !iguales, "{f:?} {v:?}");
                n[2] += 1;
            }
        }
    }
    println!("fuentes: {} demostradas, {} con contraejemplo, {} pendientes de la coma flotante", n[0], n[1], n[2]);
    assert!(n.iter().all(|x| *x > 50));
}

#[test]
fn congruencia_flotante_con_argumentos_iguales_solo_por_sat() {
    let mut g = Grafo::default();
    let (x, a, b, c) = (g.reg(Reg::xmm(0, false)), g.reg(Reg::RAX), g.reg(Reg::RCX), g.reg(Reg::ZF));
    let m = g.crudo(Nodo::Un(U::Sext, c), 64);
    let d = g.crudo(Nodo::Bin(B::Xor, a, b), 64);
    let d = g.crudo(Nodo::Bin(B::And, d, m), 64);
    let p = g.crudo(Nodo::Bin(B::Xor, b, d), 64);
    let q = g.crudo(Nodo::Si(c, a, b), 64);
    let (f1, f2) = (g.crudo(Nodo::Bin(B::FMul, x, p), 64), g.crudo(Nodo::Bin(B::FMul, x, q), 64));
    assert_eq!(equivalentes(&g, f1, f2, &[], lim(20)), Ok(Veredicto::Demostrado));
}

#[test]
fn divisiones_del_programa() {
    for (w, signo) in [(4u8, false), (4, true), (6, false), (6, true)] {
        let mut g = Grafo::default();
        let v = g.crudo(Nodo::Tmp(0), w);
        let (hi, d) = (g.crudo(Nodo::Tmp(1), w), g.crudo(Nodo::Tmp(2), w));
        let (q, r) = (g.crudo(Nodo::Tmp(3), w), g.crudo(Nodo::Tmp(4), w));
        let ef = [Efecto::Dividir { q: 3, r: 4, w, signo, hi, lo: v, d }];
        // Cierto solo gracias a que la división no falla: |r| < |d|.
        let z = g.k(0, w);
        let abs = |g: &mut Grafo, x: Id| {
            let (n, s) = (g.crudo(Nodo::Un(U::Neg, x), w), g.crudo(Nodo::Bin(B::Slt, x, z), 1));
            if signo { g.crudo(Nodo::Si(s, n, x), w) } else { x }
        };
        let (ar, ad) = (abs(&mut g, r), abs(&mut g, d));
        let menor = g.crudo(Nodo::Bin(B::Ult, ar, ad), 1);
        let si = g.k(1, 1);
        assert_eq!(demostrar(&g, menor, si, &[], &ef, lim(60)).unwrap().0, Veredicto::Demostrado, "w={w} signo={signo}");
        // dividendo = cociente·divisor + resto
        let m = g.crudo(Nodo::Bin(B::Mul, d, q), w);
        let m = g.crudo(Nodo::Bin(B::Add, r, m), w);
        assert_eq!(demostrar(&g, m, v, &[], &ef, lim(60)).unwrap().0, Veredicto::Demostrado);
        // Falso: el cociente no es el resto. El contraejemplo debe ser una división posible.
        let Veredicto::Contraejemplo(c) = demostrar(&g, q, r, &[], &ef, lim(60)).unwrap().0 else { panic!() };
        let x = |t| c.0.iter().find(|x| x.0 == Hoja::Tmp(t)).unwrap().1;
        let (p, s) = emular::dividir(x(1), x(0), x(2), w, signo).unwrap();
        assert_ne!(p, s);
        // Sin el efecto, los temporales son libres y ya no se cumple.
        assert!(matches!(equivalentes(&g, m, v, &[], lim(60)), Ok(Veredicto::Contraejemplo(_))));
        // Divisor nulo: ninguna entrada llega.
        let ef0 = [Efecto::Dividir { q: 3, r: 4, w, signo, hi, lo: v, d: z }];
        assert_eq!(demostrar(&g, q, v, &[], &ef0, lim(60)).unwrap().0, Veredicto::SinDecidir(Motivo::SupuestosContradictorios));
        // Defectuosos: operando de otro ancho, inexistente o temporal repetido.
        for e in [
            Efecto::Dividir { q: 3, r: 4, w, signo, hi: si, lo: v, d },
            Efecto::Dividir { q: 3, r: 4, w, signo, hi: Id(g.tam() as u32), lo: v, d },
            Efecto::Dividir { q: 3, r: 3, w, signo, hi, lo: v, d },
        ] {
            assert!(matches!(demostrar(&g, q, v, &[], &[e], lim(5)).unwrap().0, Veredicto::SinDecidir(Motivo::Malformado(_))));
        }
    }
}

#[test]
fn circuitos_al_azar_frente_a_sus_tablas() {
    // Con 6 entradas, los 64 casos caben en una palabra.
    const E: [u64; 6] = [0xaaaa_aaaa_aaaa_aaaa, 0xcccc_cccc_cccc_cccc, 0xf0f0_f0f0_f0f0_f0f0, 0xff00_ff00_ff00_ff00, 0xffff_0000_ffff_0000, 0xffff_ffff_0000_0000];
    let mut r = Azar(31);
    for _ in 0..400 {
        let mut g = Aig::default();
        let n = 2 + r.n(5) as usize;
        let mut v: Vec<(Lit, u64)> = vec![(lev_logica::aig::V, u64::MAX)];
        v.extend((0..n).map(|k| (g.entrada(), E[k])));
        for _ in 0..150 {
            let mut op = || {
                let (l, t) = v[v.len() - 1 - r.n(v.len().min(12) as u64) as usize];
                let s = r.n(2) == 0;
                (l.si(s), if s { !t } else { t })
            };
            let ((a, x), (b, y), (c, z)) = (op(), op(), op());
            v.push(match r.n(4) {
                0 | 1 => (g.y(a, b), x & y),
                2 => (g.xor(a, b), x ^ y),
                _ => (g.mux(a, b, c), x & y | !x & z),
            });
        }
        let mut w = vec![0; g.tam()];
        v[1..=n].iter().for_each(|(l, t)| w[l.var()] = *t);
        g.simular(&mut w, 1);
        for (l, t) in &v {
            assert_eq!(lev_logica::aig::leer(&w, *l), *t);
        }
    }
}

/// Comparaciones y mínimos exactos: leyes ciertas, leyes falsas y cotejo con el procesador en casos límite.
#[test]
fn comparaciones_flotantes_exactas() {
    for w in [32u8, 64] {
        let mut g = Grafo::default();
        let (a, b, c) = (g.crudo(Nodo::Tmp(0), w), g.crudo(Nodo::Tmp(1), w), g.crudo(Nodo::Tmp(2), w));
        let mut f = |op, a, b| g.crudo(Nodo::Bin(op, a, b), 1);
        let (lt, gt, eq, un) = (f(B::FLt, a, b), f(B::FLt, b, a), f(B::FEq, a, b), f(B::FDesord, a, b));
        let (bc, ac, ige) = (f(B::FLt, b, c), f(B::FLt, a, c), f(B::Eq, a, b));
        let si = g.k(1, 1);
        // Tricotomía con los no números.
        let x = [gt, eq, un].iter().fold(lt, |s, y| g.crudo(Nodo::Bin(B::Or, s, *y), 1));
        assert_eq!(equivalentes(&g, x, si, &[], lim(60)), Ok(Veredicto::Demostrado));
        // Transitividad.
        assert_eq!(equivalentes(&g, ac, si, &[lt, bc], lim(60)), Ok(Veredicto::Demostrado));
        // min(a, b) = a < b ? a : b
        let (m, s) = (g.crudo(Nodo::Bin(B::FMin, a, b), w), g.crudo(Nodo::Si(lt, a, b), w));
        assert_eq!(equivalentes(&g, m, s, &[], lim(60)), Ok(Veredicto::Demostrado));
        // Falsas: !(a < b) no es b <= a, la igualdad no es la de los bits, y min no conmuta.
        let (nlt, le) = (g.crudo(Nodo::Un(U::Not, lt), 1), g.crudo(Nodo::Bin(B::Or, gt, eq), 1));
        let m2 = g.crudo(Nodo::Bin(B::FMin, b, a), w);
        for (p, q) in [(nlt, le), (eq, ige), (m, m2)] {
            assert!(matches!(equivalentes(&g, p, q, &[], lim(60)), Ok(Veredicto::Contraejemplo(_))));
        }
    }
}

/// Todas las parejas de patrones límite, fijadas como supuestos: el circuito debe dar lo que `emular`.
#[test]
fn comparaciones_flotantes_en_todos_los_bordes() {
    use lev_logica::aig::{leer, F, V};
    for w in [32u8, 64] {
        let m = if w == 32 { 23 } else { 52 };
        let max = masc(w - 1) >> m << m;
        let mut v = vec![0, 1, 2, 1 << m, (1 << m) - 1, (1 << m) + 1, max, max - 1, max - (1 << m), max | 1, max | 1 << (m - 1), masc(w - 1)];
        let mut r = Azar(8);
        v.extend((0..40).map(|_| r.n(u64::MAX) & masc(w - 1)));
        v.extend((0..20).map(|_| max | r.n(u64::MAX) & masc(m)));
        let v: Vec<u64> = v.iter().flat_map(|x| [*x, x | 1 << (w - 1)]).collect();
        let mut g = Aig::default();
        let e: Vec<Vec<Lit>> = (0..2).map(|_| (0..w).map(|_| g.entrada()).collect()).collect();
        let (eq, lt, un) = g.f_compara(&e[0], &e[1]);
        for &x in &v {
            for y in v.chunks(64) {
                let mut s = vec![0; g.tam()];
                for k in 0..w as usize {
                    s[e[0][k].var()] = (x >> k & 1).wrapping_neg();
                    s[e[1][k].var()] = y.iter().enumerate().fold(0, |a, (j, z)| a | (z >> k & 1) << j);
                }
                g.simular(&mut s, 1);
                for (j, &z) in y.iter().enumerate() {
                    for (op, l) in [(B::FEq, eq), (B::FLt, lt), (B::FDesord, un)] {
                        assert_eq!(leer(&s, l) >> j & 1, emular::bin(op, x, z, w), "{op:?} {x:#x} {z:#x}");
                    }
                }
            }
        }
        // Y con constantes, que se pliegan al construir.
        let k = |x: u64| (0..w).map(|i| if x >> i & 1 == 1 { V } else { F }).collect::<Vec<_>>();
        for &x in &v {
            for &z in v.iter().step_by(7) {
                let c = g.f_compara(&k(x), &k(z));
                let d = [B::FEq, B::FLt, B::FDesord].map(|o| Some(emular::bin(o, x, z, w) == 1));
                assert_eq!([c.0, c.1, c.2].map(|l| l.constante()), d);
            }
        }
    }
}

#[cfg(feature = "ampliado")]
#[test]
fn fma_y_reales_de_80_bits() {
    let mut g = Grafo::default();
    let (a, b) = (g.reg(Reg::RAX), g.reg(Reg::RCX));
    let (x, z, r) = (g.reg(Reg::st(0, false)), g.reg(Reg::st(0, true)), g.reg(Reg::st(1, true)));
    // Dos formas de la misma suma, solo iguales por razonamiento: congruencia.
    let s = g.crudo(Nodo::Bin(B::Add, a, b), 64);
    let (p, q) = (g.crudo(Nodo::Bin(B::Xor, a, b), 64), g.crudo(Nodo::Bin(B::And, a, b), 64));
    let q = g.crudo(Nodo::Bin(B::Add, q, q), 64);
    let t = g.crudo(Nodo::Bin(B::Add, p, q), 64);
    let (f1, f2, f3) = (g.crudo(Nodo::Fma(s, x, a), 64), g.crudo(Nodo::Fma(t, x, a), 64), g.crudo(Nodo::Fma(x, x, a), 64));
    assert_eq!(equivalentes(&g, f1, f2, &[], lim(20)), Ok(Veredicto::Demostrado));
    assert_eq!(equivalentes(&g, f1, f3, &[], lim(20)), Ok(Veredicto::SinDecidir(Motivo::Flotante)));
    let r80 = |g: &mut Grafo, op, parte, m, w| g.crudo(Nodo::Real80(op, parte, [m, z, x, r]), w);
    let (u1, u2) = (r80(&mut g, X::Suma, 0, s, 64), r80(&mut g, X::Suma, 0, t, 64));
    assert_eq!(equivalentes(&g, u1, u2, &[], lim(20)), Ok(Veredicto::Demostrado));
    // Otra operación u otra parte del resultado no son lo mismo.
    let (v1, v2) = (r80(&mut g, X::Mul, 0, s, 64), r80(&mut g, X::Suma, 1, s, 64));
    for v in [v1, v2] {
        assert_eq!(equivalentes(&g, u1, v, &[], lim(20)), Ok(Veredicto::SinDecidir(Motivo::Flotante)));
    }
    // El contraejemplo que no depende de ellas se confirma ejecutando también estos nodos.
    let n = g.no(f1);
    assert!(matches!(equivalentes(&g, f1, n, &[], lim(20)), Ok(Veredicto::Contraejemplo(_))));
    let falta = g.crudo(Nodo::Fma(a, Id(99_999), b), 64);
    assert!(matches!(equivalentes(&g, falta, a, &[], lim(5)), Ok(Veredicto::SinDecidir(Motivo::Malformado(_)))));
}
