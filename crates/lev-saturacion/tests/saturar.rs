//! Qué se consigue y qué se garantiza al saturar expresiones completas.
use lev_nucleo::emular::{self, Evaluador};
use lev_nucleo::ir::*;
use lev_saturacion::{Opciones, Resultado, escribir::Texto, saturar};

#[derive(Default)]
struct C(Grafo);
use B::*;
impl C {
    fn b(&mut self, op: B, a: Id, b: Id) -> Id {
        let w = if matches!(op, Eq | Ult | Slt) { 1 } else { self.0.w(a) };
        self.0.crudo(Nodo::Bin(op, a, b), w)
    }
    fn bk(&mut self, op: B, a: Id, k: u64) -> Id {
        let k = self.0.k(k, self.0.w(a));
        self.b(op, a, k)
    }
    fn u(&mut self, op: U, a: Id, w: u8) -> Id {
        self.0.crudo(Nodo::Un(op, a), w)
    }
    fn si(&mut self, c: Id, a: Id, b: Id) -> Id {
        self.0.crudo(Nodo::Si(c, a, b), self.0.w(a))
    }
    fn r(&mut self, n: u8, w: u8) -> Id {
        let x = self.0.reg(Reg(n));
        if w == 64 { x } else { self.u(U::Trunc, x, w) }
    }
}
/// Ejecuta una raíz, con las divisiones que la acompañan.
fn valor(g: &Grafo, ef: &[Efecto], regs: &[u64], i: Id) -> u64 {
    let mut e = Evaluador::nuevo(g, regs);
    for x in ef {
        let Efecto::Dividir { q, r, w, signo, hi, lo, d } = *x else { panic!() };
        let (a, b) = emular::dividir(e.valor(hi), e.valor(lo), e.valor(d), w, signo).expect("la división no puede fallar");
        e.tmps.insert(q, a);
        e.tmps.insert(r, b);
    }
    e.valor(i)
}
fn iguales(g: &Grafo, r: &Resultado, antes: &[Id]) {
    let mut s = 7u64;
    let mut azar = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        s ^ s >> 29
    };
    for k in 0..200 {
        let mut regs = [0u64; Reg::TOTAL];
        for x in regs.iter_mut().take(4) {
            let z = azar();
            *x = match (k + z) % 6 { 0 => z >> 56, 1 => (z >> 56).wrapping_neg(), 2 => 1 << (z >> 58), 3 => u64::MAX >> (z >> 58), _ => azar() };
        }
        for (a, b) in antes.iter().zip(&r.raices) {
            assert_eq!(g.w(*a), g.w(*b));
            assert_eq!(valor(g, &r.divisiones, &regs, *a), valor(g, &r.divisiones, &regs, *b), "{} => {}", Texto::nuevo(g, &[]).texto(*a, 9), Texto::nuevo(g, &r.divisiones).texto(*b, 9));
        }
    }
}

type Caso = (&'static str, Box<dyn Fn(&mut C) -> Id>);
fn casos() -> Vec<(&'static str, Caso)> {
    // Texto esperado, nombre y forma de partida.
    let mut v: Vec<(&'static str, Caso)> = vec![];
    let mut mas = |t: &'static str, n: &'static str, f: Box<dyn Fn(&mut C) -> Id>| v.push((t, (n, f)));
    // División y resto.
    let alta = |c: &mut C, a: Id, m: u64, s: u64, sg: bool| {
        let w = c.0.w(a);
        let p = c.u(if sg { U::Sext } else { U::Zext }, a, 2 * w);
        let p = c.bk(Mul, p, m);
        let p = c.bk(if sg { Sar } else { Shr }, p, s);
        c.u(U::Trunc, p, w)
    };
    mas("((u32)r0 / 10)", "gcc u32/10", Box::new(move |c| { let a = c.r(0, 32); alta(c, a, 0xcccc_cccd, 35, false) }));
    mas("((u32)r0 % 10)", "gcc u32%10", Box::new(move |c| { let a = c.r(0, 32); let q = alta(c, a, 0xcccc_cccd, 35, false); let q = c.bk(Mul, q, 5); let q = c.b(Add, q, q); c.b(Sub, a, q) }));
    mas("((u32)r0 / 7)", "gcc u32/7", Box::new(move |c| { let a = c.r(0, 32); let t = alta(c, a, 0x2492_4925, 32, false); let d = c.b(Sub, a, t); let d = c.bk(Shr, d, 1); let r = c.b(Add, t, d); c.bk(Shr, r, 2) }));
    mas("((u32)r0 / 28)", "gcc u32/28", Box::new(move |c| { let a = c.r(0, 32); let p = c.bk(Shr, a, 2); alta(c, p, 0x2492_4925, 32, false) }));
    mas("(r0 / 1000)", "gcc u64/1000", Box::new(|c| { let a = c.r(0, 64); let p = c.bk(Shr, a, 3); let h = c.bk(MulHU, p, 0x20c4_9ba5_e353_f7cf); c.bk(Shr, h, 4) }));
    mas("((int)(u32)r0 / 10)", "gcc s32/10", Box::new(move |c| { let a = c.r(0, 32); let (q, n) = (alta(c, a, 0x6666_6667, 34, true), c.bk(Sar, a, 31)); c.b(Sub, q, n) }));
    mas("((int)(u32)r0 / 10)", "clang s32/10", Box::new(|c| {
        let a = c.r(0, 32);
        let p = c.u(U::Sext, a, 64);
        let p = c.bk(Mul, p, 0x6666_6667);
        let (s, q) = (c.bk(Shr, p, 63), c.bk(Sar, p, 34));
        let (s, q) = (c.u(U::Trunc, s, 32), c.u(U::Trunc, q, 32));
        c.b(Add, q, s)
    }));
    let s7 = |c: &mut C, a: Id| {
        let p = c.u(U::Sext, a, 64);
        let p = c.bk(Mul, p, 0xffff_ffff_9249_2493);
        let h = c.bk(Shr, p, 32);
        let h = c.u(U::Trunc, h, 32);
        c.b(Add, h, a)
    };
    mas("((int)(u32)r0 / 7)", "clang s32/7", Box::new(move |c| { let a = c.r(0, 32); let h = s7(c, a); let (q, n) = (c.bk(Sar, h, 2), c.bk(Shr, h, 31)); c.b(Add, q, n) }));
    mas("((int)(u32)r0 / -7)", "gcc s32/-7", Box::new(move |c| { let a = c.r(0, 32); let h = s7(c, a); let (q, n) = (c.bk(Sar, h, 2), c.bk(Sar, a, 31)); c.b(Sub, n, q) }));
    mas("((int)(u32)r0 % 100)", "gcc s32%100", Box::new(move |c| { let a = c.r(0, 32); let (q, n) = (alta(c, a, 0x51eb_851f, 37, true), c.bk(Sar, a, 31)); let q = c.b(Sub, q, n); let q = c.bk(Mul, q, 100); c.b(Sub, a, q) }));
    mas("((int)r0 / 10)", "gcc s64/10", Box::new(|c| { let a = c.r(0, 64); let h = c.bk(MulHS, a, 0x6666_6666_6666_6667); let (q, n) = (c.bk(Sar, h, 2), c.bk(Sar, a, 63)); c.b(Sub, q, n) }));
    mas("((int)(u32)r0 / 8)", "gcc s32/8", Box::new(|c| { let a = c.r(0, 32); let (m, z) = (c.bk(Add, a, 7), c.0.k(0, 32)); let l = c.b(Slt, a, z); let x = c.si(l, m, a); c.bk(Sar, x, 3) }));
    mas("((int)(u32)r0 % 8)", "gcc s32%8", Box::new(|c| { let a = c.r(0, 32); let m = c.bk(Sar, a, 31); let m = c.bk(Shr, m, 29); let x = c.b(Add, a, m); let x = c.bk(And, x, 7); c.b(Sub, x, m) }));
    mas("(((u32)r0 % 3) == 0)", "gcc u32%3==0", Box::new(|c| { let a = c.r(0, 32); let p = c.bk(Mul, a, 0xaaaa_aaab); c.bk(Ult, p, 0x5555_5556) }));
    // Valor absoluto, mínimo y máximo.
    mas("(((u32)r0 <s 0) ? -(u32)r0 : (u32)r0)", "abs", Box::new(|c| { let a = c.r(0, 32); let m = c.bk(Sar, a, 31); let x = c.b(Xor, a, m); c.b(Sub, x, m) }));
    mas("((r0 <s r1) ? r0 : r1)", "min", Box::new(|c| { let (a, b) = (c.r(0, 64), c.r(1, 64)); let l = c.b(Slt, a, b); let m = c.u(U::Sext, l, 64); let d = c.b(Sub, a, b); let d = c.b(And, d, m); c.b(Add, b, d) }));
    mas("((r0 <s r1) ? r1 : r0)", "max por xor", Box::new(|c| { let (a, b) = (c.r(0, 64), c.r(1, 64)); let l = c.b(Slt, a, b); let m = c.u(U::Zext, l, 64); let m = c.u(U::Neg, m, 64); let d = c.b(Xor, a, b); let d = c.b(And, d, m); c.b(Xor, a, d) }));
    mas("(r2 ? r0 : r1)", "selección", Box::new(|c| {
        let (a, b) = (c.r(0, 64), c.r(1, 64));
        let z = c.0.crudo(Nodo::Tmp(9), 1);
        let m = c.u(U::Sext, z, 64);
        let n = c.u(U::Not, m, 64);
        let (x, y) = (c.b(And, a, m), c.b(And, b, n));
        c.b(Or, x, y)
    }));
    // Rotaciones.
    mas("(((u32)r0 << 7) | ((u32)r0 >> 25))", "rotación con +", Box::new(|c| { let a = c.r(0, 32); let (x, y) = (c.bk(Shl, a, 7), c.bk(Shr, a, 25)); c.b(Add, x, y) }));
    // Comparaciones.
    mas("(r0 <s r1)", "SF^OF", Box::new(|c| { let (a, b) = (c.r(0, 64), c.r(1, 64)); let r = c.b(Sub, a, b); let (x, y) = (c.b(Xor, a, b), c.b(Xor, a, r)); let o = c.b(And, x, y); let (o, s) = (c.bk(Slt, o, 0), c.bk(Slt, r, 0)); c.b(Xor, s, o) }));
    mas("((u32)r0 <s (u32)r1)", "sesgo", Box::new(|c| { let (a, b) = (c.r(0, 32), c.r(1, 32)); let (a, b) = (c.bk(Xor, a, 1 << 31), c.bk(Xor, b, 1 << 31)); c.b(Ult, a, b) }));
    // Aritmética mixta booleana.
    mas("(r0 + r1)", "mba suma", Box::new(|c| { let (a, b) = (c.r(0, 64), c.r(1, 64)); let (x, y) = (c.b(Xor, a, b), c.b(And, a, b)); let y = c.bk(Shl, y, 1); c.b(Add, x, y) }));
    mas("(r0 ^ r1)", "mba xor", Box::new(|c| {
        // (x | y) + (~x | ~y) + 1
        let (a, b) = (c.r(0, 64), c.r(1, 64));
        let (na, nb) = (c.u(U::Not, a, 64), c.u(U::Not, b, 64));
        let (x, y) = (c.b(Or, a, b), c.b(Or, na, nb));
        let s = c.b(Add, x, y);
        c.bk(Add, s, 1)
    }));
    mas("(r0 + r1)", "mba con coeficientes", Box::new(|c| {
        // 4(~x & y) - (x ^ y) - (x | y) + 4~(x | y) - ~(x ^ y) - ~y - (x | ~y) + 1 + ... = x + y (Zhou et al.)
        let (a, b) = (c.r(0, 64), c.r(1, 64));
        let (na, nb) = (c.u(U::Not, a, 64), c.u(U::Not, b, 64));
        // 2(x | y) - (~x & y) - (x & ~y)
        let (o, p, q) = (c.b(Or, a, b), c.b(And, na, b), c.b(And, a, nb));
        let o = c.bk(Mul, o, 2);
        let o = c.b(Sub, o, p);
        c.b(Sub, o, q)
    }));
    mas("(r2 + (r0 ^ r1))", "mba de tres variables", Box::new(|c| {
        let (a, b, d) = (c.r(0, 64), c.r(1, 64), c.r(2, 64));
        let (o, n) = (c.b(Or, a, b), c.b(And, a, b));
        let x = c.b(Sub, o, n);
        // x + z = (x | z) + (x & z)
        let (p, q) = (c.b(Or, x, d), c.b(And, x, d));
        c.b(Add, p, q)
    }));
    // Máscaras.
    mas("(u32)(u8)r0", "máscara", Box::new(|c| { let a = c.r(0, 32); let x = c.bk(Shl, a, 24); c.bk(Shr, x, 24) }));
    v
}

#[test]
fn formas_conocidas() {
    let mut mal = vec![];
    for (esperado, (nombre, f)) in casos() {
        let mut c = C::default();
        let a = f(&mut c);
        // Temporal libre del caso de selección.
        c.0.tmps = 10;
        let t = std::time::Instant::now();
        let r = saturar(&mut c.0, &[a], &Opciones::default());
        let ms = t.elapsed().as_secs_f64() * 1e3;
        let tx = Texto::nuevo(&c.0, &r.divisiones).texto(r.raices[0], 12).replace("t9", "r2");
        println!("{nombre:<24} {ms:>7.1} ms  {tx}{}", if tx == esperado { "" } else { "   <<<" });
        assert!(r.informe.errores.is_empty(), "{nombre}: {:?}", r.informe.errores);
        iguales(&c.0, &r, &[a]);
        if tx != esperado {
            mal.push(format!("{nombre}: {tx} en vez de {esperado}"));
        }
    }
    assert!(mal.is_empty(), "{}", mal.join("\n"));
}

/// Expresiones al azar con todas las operaciones: el resultado vale lo mismo, no cuesta más y no depende
/// de la ejecución.
#[test]
fn expresiones_al_azar() {
    std::thread::scope(|sc| {
        for h in 0..4u64 {
            sc.spawn(move || {
                let mut s = 0xabcd ^ h << 40;
                let mut r = move |n: u64| {
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    (s >> 33) % n
                };
                for _ in 0..150 {
                    let mut c = C::default();
                    let mut v: Vec<Id> = [8u8, 8, 32, 32, 64, 64].iter().enumerate().map(|(k, w)| c.r(k as u8 / 2, *w)).collect();
                    for _ in 0..14 {
                        let a = v[v.len() - 1 - r(6) as usize];
                        let w = c.0.w(a);
                        let mismas: Vec<Id> = v.iter().copied().filter(|x| c.0.w(*x) == w).collect();
                        let mut b = mismas[r(mismas.len() as u64) as usize];
                        if r(3) == 0 {
                            let k = [0, 1, 2, 7, 31, u64::MAX, 0xcccc_cccd, 0xff, 1 << 31][r(9) as usize];
                            b = c.0.k(k & masc(w), w);
                        }
                        let n = match r(20) {
                            0 => c.u(U::Not, a, w),
                            1 => c.u(U::Neg, a, w),
                            2 if w < 64 => c.u(U::Sext, a, 64),
                            3 if w < 64 => c.u(U::Zext, a, 64),
                            4 | 5 if w > 8 => c.u(U::Trunc, a, 8),
                            6 => {
                                let k = c.b(Slt, a, b);
                                c.si(k, b, a)
                            }
                            7 => {
                                let k = c.b([Eq, Ult, Slt][r(3) as usize], a, b);
                                if w > 1 { c.u([U::Zext, U::Sext][r(2) as usize], k, w) } else { k }
                            }
                            // Las cantidades mayores que el ancho también cuentan.
                            8 | 9 => {
                                let k = r(w as u64 + 2);
                                c.bk([Shl, Shr, Sar][r(3) as usize], a, k)
                            }
                            k => c.b([Add, Sub, Mul, MulHU, MulHS, And, Or, Xor, Add, Shl][k as usize % 10], a, b),
                        };
                        v.push(n);
                    }
                    let raices = [v[v.len() - 1], v[v.len() - 2], v[v.len() - 5]];
                    let mut otra = C(c.0.clone());
                    let sin = Opciones { comprobar: false, ..Default::default() };
                    let (x, y) = (saturar(&mut c.0, &raices, &Opciones::default()), saturar(&mut otra.0, &raices, &sin));
                    // Sin la comprobación final también debe ser correcto: cada regla está demostrada.
                    assert!(x.informe.errores.is_empty() && y.informe.errores.is_empty(), "{:?} {:?}", x.informe.errores, y.informe.errores);
                    iguales(&c.0, &x, &raices);
                    iguales(&otra.0, &y, &raices);
                }
            });
        }
    });
}
#[test]
fn siempre_da_lo_mismo() {
    let hacer = || {
        let mut c = C::default();
        let v: Vec<Id> = casos().iter().map(|k| k.1.1(&mut c)).collect();
        c.0.tmps = 10;
        let r = saturar(&mut c.0, &v, &Opciones::default());
        let t = Texto::nuevo(&c.0, &r.divisiones);
        (r.raices.iter().map(|i| t.texto(*i, 20)).collect::<Vec<_>>(), r.divisiones)
    };
    assert_eq!(hacer(), hacer());
}
/// Cien mil operaciones encadenadas, y un grafo cuyo árbol tendría 2^200 nodos.
#[test]
fn grafos_profundos_y_muy_compartidos() {
    let mut c = C::default();
    let (a, b) = (c.r(0, 64), c.r(1, 64));
    let mut x = a;
    for k in 0..100_000u64 {
        x = c.b([Xor, Add, Mul][k as usize % 3], x, if k % 2 == 0 { b } else { a });
    }
    let mut y = a;
    for _ in 0..200 {
        let z = c.b(Mul, y, y);
        y = c.b(Xor, z, y);
    }
    let op = Opciones { iteraciones: 2, nodos: 300, ..Default::default() };
    let r = saturar(&mut c.0, &[x, y], &op);
    assert!(r.informe.errores.is_empty());
    iguales(&c.0, &r, &[x, y]);
}
#[test]
fn opciones_extremas() {
    for (iteraciones, nodos, trozo) in [(0, 0, 0), (1, 1, 1), (50, 200, 3)] {
        let mut c = C::default();
        let v: Vec<Id> = casos().iter().map(|k| k.1.1(&mut c)).collect();
        c.0.tmps = 10;
        let r = saturar(&mut c.0, &v, &Opciones { iteraciones, nodos, trozo, ..Default::default() });
        assert!(r.informe.errores.is_empty());
        iguales(&c.0, &r, &v);
    }
}
#[cfg(feature = "ampliado")]
#[test]
fn lo_desconocido_se_conserva() {
    let mut c = C::default();
    let (a, b) = (c.r(0, 64), c.r(1, 64));
    let f = c.0.fma(a, b, a);
    // (f ^ b) + 2(f & b) = f + b
    let (x, y) = (c.b(Xor, f, b), c.b(And, f, b));
    let y = c.bk(Shl, y, 1);
    let s = c.b(Add, x, y);
    let r = saturar(&mut c.0, &[s, f], &Opciones::default());
    assert_eq!(r.raices[1], f);
    assert!(matches!(c.0.n(r.raices[0]), Nodo::Bin(Add, p, q) if (p, q) == (f, b) || (p, q) == (b, f)));
}
