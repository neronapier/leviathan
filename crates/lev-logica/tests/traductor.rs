//! Audita el traductor: todas las combinaciones a anchos pequeños, frente a `emular`.
use lev_logica::aig::{leer, Lit};
use lev_logica::traducir::*;
use lev_nucleo::emular;
use lev_nucleo::ir::*;

const UN: [U; 9] = [U::Not, U::Neg, U::Zext, U::Sext, U::Trunc, U::Popcnt, U::Clz, U::Ctz, U::Bswap];
const BIN: [B; 14] = [B::Add, B::Sub, B::Mul, B::MulHU, B::MulHS, B::And, B::Or, B::Xor, B::Shl, B::Shr, B::Sar, B::Eq, B::Ult, B::Slt];

/// Compara `raices` con `esperado(i, a, b)` en todas las entradas de los temporales 0 (wa bits) y 1 (wb bits).
fn cotejar(g: &Grafo, raices: &[Id], divs: Divs, wa: u8, wb: u8, algebra: bool, esperado: &dyn Fn(usize, u64, u64) -> Option<u64>) -> u64 {
    let mut c = Comun { divs, ..Default::default() };
    let orden = alcance(g, raices, &c.divs).unwrap();
    let mut t = Traductor::nuevo(g, algebra);
    assert!(t.traducir(&mut c, &orden, None));
    let total = 1u64 << (wa + wb);
    let mut casos = 0;
    let mut w = vec![0u64; c.aig.tam()];
    for ini in (0..total).step_by(64) {
        for (h, lits) in &c.hojas {
            for (k, l) in lits.iter().enumerate() {
                w[l.var()] = (0..64).fold(0, |s, j| {
                    let x = ini + j;
                    let v = if *h == Hoja::Tmp(0) { x & masc(wa) } else { x >> wa & masc(wb) };
                    s | (v >> k & 1) << j
                });
            }
        }
        c.aig.simular(&mut w, 1);
        for (n, r) in raices.iter().enumerate() {
            let bits = &t.bits[r];
            assert_eq!(bits.len(), g.w(*r) as usize);
            for j in 0..64.min(total - ini) {
                let x = ini + j;
                let (a, b) = (x & masc(wa), x >> wa & masc(wb));
                let v = bits.iter().enumerate().fold(0, |s, (k, l): (usize, &Lit)| s | (leer(&w, *l) >> j & 1) << k);
                if let Some(e) = esperado(n, a, b) {
                    assert_eq!(v, e, "{:?} (álgebra: {algebra}) a={a:#x} b={b:#x}", g.n(*r));
                    casos += 1;
                }
            }
        }
    }
    casos
}

#[test]
fn unarias_completas_hasta_8_bits() {
    let mut casos = 0;
    for wa in 1..=8u8 {
        for algebra in [false, true] {
            let mut g = Grafo::default();
            let a = g.crudo(Nodo::Tmp(0), wa);
            let mut v = vec![];
            for op in UN {
                for w in 1..=16u8 {
                    v.push((op, w, g.crudo(Nodo::Un(op, a), w)));
                }
            }
            let ids: Vec<Id> = v.iter().map(|x| x.2).collect();
            casos += cotejar(&g, &ids, Divs::default(), wa, 0, algebra, &|n, a, _| Some(emular::un(v[n].0, a, wa, v[n].1)));
        }
    }
    println!("unarias: {casos} casos");
}

#[test]
fn binarias_completas_hasta_8_bits() {
    let mut casos = 0;
    for w in 1..=8u8 {
        for algebra in [false, true] {
            let mut g = Grafo::default();
            let (a, b) = (g.crudo(Nodo::Tmp(0), w), g.crudo(Nodo::Tmp(1), w));
            let mut ids = vec![];
            for op in BIN {
                let r = if matches!(op, B::Eq | B::Ult | B::Slt) { 1 } else { w };
                ids.push(g.crudo(Nodo::Bin(op, a, b), r));
            }
            casos += cotejar(&g, &ids, Divs::default(), w, w, algebra, &|n, a, b| Some(emular::bin(BIN[n], a, b, w)));
        }
    }
    println!("binarias: {casos} casos");
}

#[test]
fn binarias_con_constante_y_con_operando_repetido() {
    // Las constantes activan simplificaciones y reglas algebraicas propias.
    for w in [3u8, 5, 8] {
        for algebra in [false, true] {
            let mut g = Grafo::default();
            let a = g.crudo(Nodo::Tmp(0), w);
            let mut v = vec![];
            for op in BIN {
                let r = if matches!(op, B::Eq | B::Ult | B::Slt) { 1 } else { w };
                for k in 0..1u64 << w {
                    let c = g.crudo(Nodo::Const(k), w);
                    v.push((op, Some(k), false, g.crudo(Nodo::Bin(op, a, c), r)));
                    v.push((op, Some(k), true, g.crudo(Nodo::Bin(op, c, a), r)));
                }
                v.push((op, None, false, g.crudo(Nodo::Bin(op, a, a), r)));
            }
            let ids: Vec<Id> = v.iter().map(|x| x.3).collect();
            cotejar(&g, &ids, Divs::default(), w, 0, algebra, &|n, a, _| {
                let (op, k, inv, _) = v[n];
                let k = k.unwrap_or(a);
                Some(if inv { emular::bin(op, k, a, w) } else { emular::bin(op, a, k, w) })
            });
        }
    }
}

#[test]
fn eleccion_con_condicion_ancha() {
    let mut g = Grafo::default();
    let (c, a) = (g.crudo(Nodo::Tmp(0), 4), g.crudo(Nodo::Tmp(1), 6));
    let k = g.k(21, 6);
    let s = [g.crudo(Nodo::Si(c, a, k), 6), g.crudo(Nodo::Si(c, k, a), 6)];
    cotejar(&g, &s, Divs::default(), 4, 6, true, &|n, c, a| Some(if (c != 0) == (n == 0) { a } else { 21 }));
}

#[test]
fn divisiones_completas() {
    let mut casos = 0;
    for (w, signo) in (1..=6u8).chain([8]).flat_map(|w| [(w, false), (w, true)]) {
        // lo va en el temporal 0; hi y el divisor, en el 1.
        let mut g = Grafo::default();
        let lo = g.crudo(Nodo::Tmp(0), w);
        let x = g.crudo(Nodo::Tmp(1), 2 * w);
        let hi = g.crudo(Nodo::Un(U::Trunc, x), w);
        let kw = g.k(w as u64, 2 * w);
        let y = g.crudo(Nodo::Bin(B::Shr, x, kw), 2 * w);
        let d = g.crudo(Nodo::Un(U::Trunc, y), w);
        let (q, r) = (g.crudo(Nodo::Tmp(2), w), g.crudo(Nodo::Tmp(3), w));
        let divs = Divs::from_iter([(2, (hi, lo, d, signo, false)), (3, (hi, lo, d, signo, true))]);
        for algebra in [false, true] {
            casos += cotejar(&g, &[q, r], divs.clone(), w, 2 * w, algebra, &|n, lo, x| {
                emular::dividir(x & masc(w), lo, x >> w, w, signo).map(|p| if n == 0 { p.0 } else { p.1 })
            });
        }
    }
    println!("divisiones: {casos} casos válidos");
}

#[test]
fn la_validez_de_la_division_es_exacta() {
    for w in 1..=5usize {
        for signo in [false, true] {
            let mut g = lev_logica::aig::Aig::default();
            let e: Vec<Lit> = (0..3 * w).map(|_| g.entrada()).collect();
            let v = g.dividir(&e[..w], &e[w..2 * w], &e[2 * w..], signo).2;
            for x in 0..1u64 << (3 * w) {
                let mut s = vec![0; g.tam()];
                e.iter().enumerate().for_each(|(i, l)| s[l.var()] = x >> i & 1);
                g.simular(&mut s, 1);
                let m = masc(w as u8);
                let vale = emular::dividir(x & m, x >> w & m, x >> (2 * w), w as u8, signo).is_some();
                assert_eq!(leer(&s, v) & 1 == 1, vale, "w={w} signo={signo} x={x:#x}");
            }
        }
    }
}

/// Todas las formas de división por multiplicación con cualquier multiplicador y desplazamiento,
/// valgan o no como división: si la regla acepta una que no debe, el circuito difiere de `emular`.
#[test]
fn multiplicaciones_magicas_completas_a_8_bits() {
    let w = 8u8;
    let mut raices = 0;
    for m in 1..256u64 {
        let mut g = Grafo::default();
        let x = g.crudo(Nodo::Tmp(0), w);
        let km = g.k(m, w);
        let mut v = vec![];
        let k = |g: &mut Grafo, n: u64, w: u8| g.k(n, w);
        let ub = g.crudo(Nodo::Bin(B::MulHU, x, km), w);
        let sb = g.crudo(Nodo::Bin(B::MulHS, x, km), w);
        let sx = g.crudo(Nodo::Bin(B::Add, x, sb), w);
        let resta = g.crudo(Nodo::Bin(B::Sub, x, ub), w);
        let k1 = k(&mut g, 1, w);
        let medio = g.crudo(Nodo::Bin(B::Shr, resta, k1), w);
        let suma = g.crudo(Nodo::Bin(B::Add, medio, ub), w);
        // Formas de doble ancho: ampliar, multiplicar, desplazar y truncar.
        let (zx, xx) = (g.crudo(Nodo::Un(U::Zext, x), 16), g.crudo(Nodo::Un(U::Sext, x), 16));
        let (kz, ks) = (g.k(m, 16), g.k(signo(m, 8) as u64, 16));
        let (pz, ps, pn) = (g.crudo(Nodo::Bin(B::Mul, zx, kz), 16), g.crudo(Nodo::Bin(B::Mul, xx, ks), 16), g.crudo(Nodo::Bin(B::Mul, xx, kz), 16));
        let k8 = g.k(8, 16);
        let ap = g.crudo(Nodo::Bin(B::Shr, ps, k8), 16);
        let alta = g.crudo(Nodo::Un(U::Trunc, ap), w);
        let altax = g.crudo(Nodo::Bin(B::Add, x, alta), w);
        // Coeficiente negativo: alta(x·m) - x.
        let (menosx, altamenos) = (g.crudo(Nodo::Bin(B::Sub, sb, x), w), g.crudo(Nodo::Bin(B::Sub, alta, x), w));
        let (k7, cero) = (g.k(7, w), g.k(0, w));
        let (neg, bit) = (g.crudo(Nodo::Bin(B::Sar, x, k7), w), g.crudo(Nodo::Bin(B::Shr, x, k7), w));
        for s in 0..8 {
            let ks = g.k(s, w);
            for u in [ub, suma] {
                v.push(g.crudo(Nodo::Bin(B::Shr, u, ks), w));
            }
            // Desplazamiento previo del dividendo.
            let px = g.crudo(Nodo::Bin(B::Shr, x, ks), w);
            let h = g.crudo(Nodo::Bin(B::MulHU, px, km), w);
            v.push(h);
            for t in 1..4 {
                let k = g.k(t, w);
                v.push(g.crudo(Nodo::Bin(B::Shr, h, k), w));
            }
            for u in [sb, sx, alta, altax, menosx, altamenos] {
                let t = g.crudo(Nodo::Bin(B::Sar, u, ks), w);
                let tb = g.crudo(Nodo::Bin(B::Shr, t, k7), w);
                v.push(g.crudo(Nodo::Bin(B::Sub, t, neg), w));
                v.push(g.crudo(Nodo::Bin(B::Sub, neg, t), w));
                v.push(g.crudo(Nodo::Bin(B::Add, t, bit), w));
                v.push(g.crudo(Nodo::Bin(B::Add, t, tb), w));
                // El signo escrito como comparación, del dividendo y del producto.
                for y in [x, u, t] {
                    let c = g.crudo(Nodo::Bin(B::Slt, y, cero), 1);
                    let (z, e) = (g.crudo(Nodo::Un(U::Zext, c), w), g.crudo(Nodo::Un(U::Sext, c), w));
                    for (o, y) in [(B::Add, z), (B::Sub, e), (B::Add, e), (B::Sub, z)] {
                        v.push(g.crudo(Nodo::Bin(o, t, y), w));
                    }
                    v.push(g.crudo(Nodo::Bin(B::Sub, e, t), w));
                }
            }
        }
        for s in 0..16 {
            let k = g.k(s, 16);
            let d = g.crudo(Nodo::Bin(B::Shr, pz, k), 16);
            v.push(d);
            v.push(g.crudo(Nodo::Un(U::Trunc, d), w));
            for p in [pn, ps] {
                let d = g.crudo(Nodo::Bin(B::Sar, p, k), 16);
                let t = g.crudo(Nodo::Un(U::Trunc, d), w);
                v.push(g.crudo(Nodo::Bin(B::Sub, t, neg), w));
                let n16 = g.crudo(Nodo::Un(U::Sext, neg), 16);
                v.push(g.crudo(Nodo::Bin(B::Sub, d, n16), 16));
            }
        }
        raices += v.len();
        // Valor esperado: el propio `emular`, nodo a nodo.
        let orden = alcance(&g, &v, &Divs::default()).unwrap();
        let tabla: Vec<Vec<u64>> = (0..256u64)
            .map(|x| {
                let regs = [0; Reg::TOTAL];
                let mut e = emular::Evaluador::nuevo(&g, &regs);
                e.tmps.insert(0, x);
                orden.iter().for_each(|i| { e.valor(*i); });
                v.iter().map(|i| e.valor(*i)).collect()
            })
            .collect();
        cotejar(&g, &v, Divs::default(), 8, 0, true, &|n, x, _| Some(tabla[x as usize][n]));
    }
    println!("formas de multiplicación mágica: {raices}, con 256 dividendos cada una");
}

/// Valores de todos los nodos de `v` para cada valor del temporal 0, según `emular`.
fn tabla(g: &Grafo, v: &[Id], w: u8) -> Vec<Vec<u64>> {
    (0..1u64 << w)
        .map(|x| {
            let regs = [0; Reg::TOTAL];
            let mut e = emular::Evaluador::nuevo(g, &regs);
            e.tmps.insert(0, x);
            v.iter().map(|i| e.valor(*i)).collect()
        })
        .collect()
}

#[test]
fn prueba_de_divisibilidad_completa_a_8_bits() {
    for m in 0..256u64 {
        let mut g = Grafo::default();
        let x = g.crudo(Nodo::Tmp(0), 8);
        let km = g.k(m, 8);
        let p = g.crudo(Nodo::Bin(B::Mul, x, km), 8);
        let mut v = vec![];
        for k in 0..256 {
            let k = g.k(k, 8);
            v.push(g.crudo(Nodo::Bin(B::Ult, p, k), 1));
            v.push(g.crudo(Nodo::Bin(B::Ult, k, p), 1));
        }
        let t = tabla(&g, &v, 8);
        cotejar(&g, &v, Divs::default(), 8, 0, true, &|n, x, _| Some(t[x as usize][n]));
    }
}

/// Mezclas al azar de operaciones de bits y aritméticas, con todos los valores de dos variables.
#[test]
fn bits_y_aritmetica_al_azar() {
    let hilos: Vec<_> = (0..6u64)
        .map(|h| {
            std::thread::spawn(move || {
                let mut s = 0x7e57 ^ h << 40;
                let mut r = move |n: u64| {
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    (s >> 33) % n
                };
                for _ in 0..6_000 {
                    let w = 1 + r(5) as u8;
                    let mut g = Grafo::default();
                    let mut v: Vec<Id> = (0..2).map(|t| g.crudo(Nodo::Tmp(t), w)).collect();
                    v.extend([g.k(masc(w), w), g.k(r(1 << w), w)]);
                    for _ in 0..16 {
                        let mut a = || v[v.len() - 1 - r(v.len().min(9) as u64) as usize];
                        let (a, b) = (a(), a());
                        let n = match r(12) {
                            0 | 1 => Nodo::Un(U::Not, a),
                            2 => Nodo::Un(U::Neg, a),
                            3 | 4 => Nodo::Bin(B::And, a, b),
                            5 | 6 => Nodo::Bin(B::Or, a, b),
                            7 | 8 => Nodo::Bin(B::Xor, a, b),
                            9 => Nodo::Bin(B::Mul, a, b),
                            10 => Nodo::Bin(B::Sub, a, b),
                            _ => Nodo::Bin(B::Add, a, b),
                        };
                        v.push(g.crudo(n, w));
                    }
                    let (a, b) = (v[v.len() - 1], v[v.len() - 2]);
                    v.push(g.crudo(Nodo::Bin(B::Eq, a, b), 1));
                    let esperado: Vec<Vec<u64>> = (0..1u64 << (2 * w))
                        .map(|e| {
                            let regs = [0; Reg::TOTAL];
                            let mut ev = emular::Evaluador::nuevo(&g, &regs);
                            ev.tmps.extend([(0, e & masc(w)), (1, e >> w)]);
                            v.iter().map(|i| ev.valor(*i)).collect()
                        })
                        .collect();
                    cotejar(&g, &v, Divs::default(), w, w, true, &|n, a, b| Some(esperado[(a | b << w) as usize][n]));
                }
            })
        })
        .collect();
    hilos.into_iter().for_each(|h| h.join().unwrap());
}
/// Un cociente dividido otra vez: los multiplicadores que solo valen porque el dividendo ya es pequeño, y el
/// cociente sin sus bits bajos. El primero se escribe con un producto o es un temporal de división.
#[test]
fn cocientes_acotados_completos_a_8_bits() {
    for d in (3..=60u64).step_by(3) {
        for con_tmp in [false, true] {
            let mut g = Grafo::default();
            let x = g.crudo(Nodo::Tmp(0), 8);
            let mut divs = Divs::default();
            let mut bin = |g: &mut Grafo, op, a, k: u64| {
                let k = g.k(k & 0xff, 8);
                g.crudo(Nodo::Bin(op, a, k), 8)
            };
            let q = if con_tmp {
                let (cero, kd) = (g.k(0, 8), g.k(d, 8));
                divs.insert(1, (cero, x, kd, false, false));
                g.crudo(Nodo::Tmp(1), 8)
            } else {
                let h = bin(&mut g, B::MulHU, x, 256 * 4 / d + 1);
                bin(&mut g, B::Shr, h, 2)
            };
            let mut v = vec![q];
            for m in 1..256 {
                let h = bin(&mut g, B::MulHU, q, m);
                v.push(h);
                for s in 1..5 {
                    v.push(bin(&mut g, B::Shr, h, s));
                    v.push(bin(&mut g, B::And, h, 0xff << s));
                }
            }
            for s in 1..8 {
                v.push(bin(&mut g, B::And, q, 0xff << s));
            }
            let regs = [0; Reg::TOTAL];
            let t: Vec<Vec<u64>> = (0..256u64)
                .map(|x| {
                    let mut e = emular::Evaluador::nuevo(&g, &regs);
                    e.tmps.insert(0, x);
                    e.tmps.insert(1, x / d);
                    v.iter().map(|i| e.valor(*i)).collect()
                })
                .collect();
            cotejar(&g, &v, divs, 8, 0, true, &|n, x, _| Some(t[x as usize][n]));
        }
    }
}
/// Con suma y rotación: todos los multiplicadores y rotaciones, con las constantes que valen y sus vecinas.
#[test]
fn divisibilidad_con_suma_y_rotacion_a_8_bits() {
    for m in 0..256u64 {
        for s in 0..8u64 {
            let mut g = Grafo::default();
            let x = g.crudo(Nodo::Tmp(0), 8);
            let mut bin = |g: &mut Grafo, op, a, k: u64| {
                let k = g.k(k & 0xff, 8);
                g.crudo(Nodo::Bin(op, a, k), 8)
            };
            let p = bin(&mut g, B::Mul, x, m);
            let d = ((1..256u64).find(|d| d * m & 0xff == 1).unwrap_or(3)) << s;
            let a = 128 / d;
            let mut v = vec![];
            for c in [0, a << s, (a << s) + 1, a, (a + 1) << s] {
                let t = if c == 0 { p } else { bin(&mut g, B::Add, p, c) };
                let (h, l) = (bin(&mut g, B::Shr, t, s), bin(&mut g, B::Shl, t, 8 - s));
                let r = if s == 0 { t } else { g.crudo(Nodo::Bin(B::Or, h, l), 8) };
                for n in [255 / d, a + 127 / d].into_iter().flat_map(|k| [k.wrapping_sub(1), k, k + 1, k + 2]) {
                    let k = g.k(n & 0xff, 8);
                    let menor = g.crudo(Nodo::Bin(B::Ult, r, k), 1);
                    v.push(menor);
                    // La igualdad aparte, también con la suma pasada al otro lado.
                    let otro = g.k(n.wrapping_sub(c) & 0xff, 8);
                    for (x, y) in [(r, k), (p, otro)] {
                        let e = g.crudo(Nodo::Bin(B::Eq, x, y), 1);
                        v.push(g.crudo(Nodo::Bin(B::Or, menor, e), 1));
                    }
                    v.push(g.crudo(Nodo::Bin(B::Ult, k, r), 1));
                }
            }
            let t = tabla(&g, &v, 8);
            cotejar(&g, &v, Divs::default(), 8, 0, true, &|n, x, _| Some(t[x as usize][n]));
        }
    }
}
/// A 32 y 64 bits, la prueba de divisibilidad equivale a que el resto sea cero.
#[test]
fn divisibilidad_a_anchos_reales() {
    use lev_logica::*;
    for w in [16u8, 32, 64] {
        for d in [3u64, 5, 6, 7, 10, 12, 60, 100, 1000, 641] {
            for con_signo in [false, true] {
                let s = d.trailing_zeros();
                let (o, max) = (d >> s, masc(w));
                let m = (0..6).fold(o, |i, _| i.wrapping_mul(2u64.wrapping_sub(o.wrapping_mul(i)))) & max;
                let a = if con_signo { (max / 2 + 1) / d } else { 0 };
                let k = if con_signo { a + max / 2 / d + 1 } else { max / d + 1 };
                let mut g = Grafo::default();
                let x = g.tmp(w).1;
                let mut bin = |g: &mut Grafo, op, a, k: u64| {
                    let k = g.k(k & max, w);
                    g.crudo(Nodo::Bin(op, a, k), if matches!(op, B::Ult | B::Eq) { 1 } else { w })
                };
                let mut p = bin(&mut g, B::Mul, x, m);
                if con_signo {
                    p = bin(&mut g, B::Add, p, a << s);
                }
                if s > 0 {
                    let (h, l) = (bin(&mut g, B::Shr, p, s as u64), bin(&mut g, B::Shl, p, w as u64 - s as u64));
                    p = g.crudo(Nodo::Bin(B::Or, h, l), w);
                }
                let c = bin(&mut g, B::Ult, p, k);
                let (kd, cero) = (g.k(d, w), g.k(0, w));
                let k31 = g.k(w as u64 - 1, w);
                let hi = if con_signo { g.crudo(Nodo::Bin(B::Sar, x, k31), w) } else { cero };
                let ((q, _), (r, rid)) = (g.tmp(w), g.tmp(w));
                let ef = [Efecto::Dividir { q, r, w, signo: con_signo, hi, lo: x, d: kd }];
                let e = g.crudo(Nodo::Bin(B::Eq, rid, cero), 1);
                let v = demostrar(&g, c, e, &[], &ef, Limite::default()).unwrap().0;
                assert_eq!(v, Veredicto::Demostrado, "{w} {d} {con_signo}");
            }
        }
    }
}

/// A anchos reales: cada divisor con su multiplicador correcto y con los vecinos. Un error de la regla
/// aparece en los múltiplos del divisor más próximos al máximo, que son los que se comprueban.
#[test]
fn multiplicaciones_magicas_a_anchos_reales() {
    use lev_logica::*;
    let (mut buenas, mut malas) = (0, 0);
    let mut azar = 1u64;
    let mut sig = || {
        azar = azar.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        azar >> 1 ^ azar >> 33
    };
    for w in [16u8, 32, 64] {
        let mut ds: Vec<u64> = (3..40).collect();
        for _ in 0..60 {
            ds.push((sig() & masc(w - 1)) >> (sig() % (w as u64 - 3)) | 3);
        }
        ds.extend([masc(w) / 2, masc(w - 1) - 1, 641, 1000, 255]);
        for d in ds {
            for con_signo in [false, true] {
                // Exponentes en torno al mínimo que sirve, con el multiplicador exacto y sus vecinos.
                let l = 64 - d.leading_zeros();
                for e in [l.saturating_sub(2), l.saturating_sub(1), l] {
                    let n = w as u32 + e;
                    if n >= 128 {
                        continue;
                    }
                    for delta in 0..3u128 {
                        let m = (1u128 << n) / d as u128 + delta;
                        let cabe = if con_signo { m < 1u128 << w } else { m >> w <= 1 && (m >> w == 0 || e > 0) };
                        if !cabe {
                            continue;
                        }
                        let mut g = Grafo::default();
                        let x = g.crudo(Nodo::Tmp(0), w);
                        let k = g.k(m as u64 & masc(w), w);
                        let mut bin = |op, a, b| g.crudo(Nodo::Bin(op, a, b), w);
                        let r = if con_signo {
                            let mut h = bin(B::MulHS, x, k);
                            if m >> (w - 1) & 1 == 1 {
                                h = bin(B::Add, h, x);
                            }
                            let (ke, ks) = (g.k(e as u64, w), g.k(w as u64 - 1, w));
                            let q = g.crudo(Nodo::Bin(B::Sar, h, ke), w);
                            let s = g.crudo(Nodo::Bin(B::Sar, x, ks), w);
                            g.crudo(Nodo::Bin(B::Sub, q, s), w)
                        } else {
                            let mut h = bin(B::MulHU, x, k);
                            let mut e = e as u64;
                            if m >> w == 1 {
                                let t = bin(B::Sub, x, h);
                                let uno = g.k(1, w);
                                let t = g.crudo(Nodo::Bin(B::Shr, t, uno), w);
                                h = g.crudo(Nodo::Bin(B::Add, t, h), w);
                                e -= 1;
                            }
                            let ke = g.k(e, w);
                            g.crudo(Nodo::Bin(B::Shr, h, ke), w)
                        };
                        let kd = g.k(d, w);
                        let hi = if con_signo { let ks = g.k(w as u64 - 1, w); g.crudo(Nodo::Bin(B::Sar, x, ks), w) } else { g.k(0, w) };
                        let q = g.crudo(Nodo::Tmp(1), w);
                        let ef = Efecto::Dividir { q: 1, r: 2, w, signo: con_signo, hi, lo: x, d: kd };
                        let tope = if con_signo { masc(w - 1) } else { masc(w) };
                        let mut criticos = vec![0, 1, tope, tope - 1, masc(w), 1 << (w - 1)];
                        for j in 0..3 {
                            let y = (tope / d).saturating_sub(j) * d;
                            for z in [y, y.wrapping_sub(1), y.wrapping_add(1)] {
                                criticos.extend([z & masc(w), z.wrapping_neg() & masc(w)]);
                            }
                        }
                        let regs = [0; Reg::TOTAL];
                        let falla = criticos.iter().any(|&v| {
                            let mut ev = emular::Evaluador::nuevo(&g, &regs);
                            ev.tmps.insert(0, v);
                            let (h, r) = (ev.valor(hi), ev.valor(r));
                            emular::dividir(h, v, d, w, con_signo).is_some_and(|p| p.0 != r)
                        });
                        let l = Limite { conflictos: 200, ..Default::default() };
                        let v = demostrar(&g, r, q, &[], &[ef], l).unwrap().0;
                        if falla {
                            assert_ne!(v, Veredicto::Demostrado, "w={w} d={d} m={m:#x} e={e} signo={con_signo}");
                            malas += 1;
                        } else {
                            assert_eq!(v, Veredicto::Demostrado, "w={w} d={d} m={m:#x} e={e} signo={con_signo}");
                            buenas += 1;
                        }
                    }
                }
            }
        }
    }
    println!("a 16, 32 y 64 bits: {buenas} divisiones demostradas, {malas} multiplicadores malos no aceptados");
}

/// Cadenas al azar de ampliaciones, truncamientos, desplazamientos y productos por constantes, con anchos
/// mezclados: ejercitan la propagación de cocientes donde un desbordamiento la invalidaría.
#[test]
fn cadenas_de_cocientes_al_azar() {
    let hilos: Vec<_> = (0..6u64)
        .map(|h| {
            std::thread::spawn(move || {
                let mut s = 0x51ab ^ h << 40;
                let mut r = move |n: u64| {
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    (s >> 33) % n
                };
                for _ in 0..12_000 {
                    let w0 = 2 + r(7) as u8;
                    let mut g = Grafo::default();
                    let x = g.crudo(Nodo::Tmp(0), w0);
                    let mut v = vec![x];
                    for _ in 0..14 {
                        // Casi siempre se sigue del último nodo.
                        let a = v[v.len() - 1 - if r(3) > 0 { 0 } else { r(v.len().min(6) as u64) as usize }];
                        let w = g.w(a);
                        let m = |g: &mut Grafo, r: &mut dyn FnMut(u64) -> u64, w: u8| {
                            let (d, n) = (1 + r(20), w0 as u64 + r(w0 as u64 + 2));
                            let k = match r(5) {
                                0 => r(1 << w.min(12)),
                                1 => ((1u64 << n) / d + r(2)).wrapping_neg(),
                                _ => (1u64 << n) / d + r(2),
                            };
                            g.k(k & masc(w), w)
                        };
                        let n = match r(12) {
                            0 => {
                                let w2 = w + r(9) as u8;
                                g.crudo(Nodo::Un(U::Zext, a), w2)
                            }
                            1 => {
                                let w2 = w + r(9) as u8;
                                g.crudo(Nodo::Un(U::Sext, a), w2)
                            }
                            2 => {
                                let w2 = if w > w0 && r(2) == 0 { w0 } else { 1 + r(w as u64) as u8 };
                                g.crudo(Nodo::Un(U::Trunc, a), w2)
                            }
                            3 | 4 => {
                                let k = match r(3) { 0 => w as u64 - 1, 1 => (w0 as u64).min(w as u64 - 1), _ => r(w as u64 + 1) };
                                let k = g.k(k, w);
                                g.crudo(Nodo::Bin(if r(2) == 0 { B::Shr } else { B::Sar }, a, k), w)
                            }
                            5 | 6 => {
                                let k = m(&mut g, &mut r, w);
                                g.crudo(Nodo::Bin(B::Mul, a, k), w)
                            }
                            7 | 8 => {
                                let k = m(&mut g, &mut r, w);
                                g.crudo(Nodo::Bin(if r(2) == 0 { B::MulHU } else { B::MulHS }, a, k), w)
                            }
                            9 => {
                                let k = g.k(w as u64 - 1, w);
                                let y = g.crudo(Nodo::Bin(if r(2) == 0 { B::Shr } else { B::Sar }, a, k), w);
                                v.push(y);
                                let (p, q) = if r(2) == 0 { (a, y) } else { (y, a) };
                                g.crudo(Nodo::Bin(if r(2) == 0 { B::Add } else { B::Sub }, p, q), w)
                            }
                            _ => {
                                let iguales: Vec<Id> = v.iter().copied().filter(|i| g.w(*i) == w).collect();
                                let b = iguales[r(iguales.len() as u64) as usize];
                                let op = [B::Add, B::Sub, B::Add, B::Sub, B::Or, B::Xor, B::Eq, B::Ult][r(8) as usize];
                                if matches!(op, B::Eq | B::Ult) {
                                    let c = g.crudo(Nodo::Bin(op, a, b), 1);
                                    g.crudo(Nodo::Un(U::Sext, c), w)
                                } else {
                                    g.crudo(Nodo::Bin(op, a, b), w)
                                }
                            }
                        };
                        if g.w(n) <= 32 {
                            v.push(n);
                        }
                    }
                    let t = tabla(&g, &v, w0);
                    cotejar(&g, &v, Divs::default(), w0, 0, true, &|n, x, _| Some(t[x as usize][n]));
                }
            })
        })
        .collect();
    for h in hilos {
        h.join().unwrap();
    }
}
