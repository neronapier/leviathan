//! Tiempos con igualdades típicas de decompilación. Uso: medir [segundos por caso] [filtro]
//! Las secuencias de división son las que emiten GCC y Clang con -O2.
use lev_logica::*;
use lev_nucleo::ir::*;
use std::time::Duration;

/// Constructor sin simplificar: se mide el motor, no las reescrituras del grafo.
#[derive(Default)]
struct C {
    g: Grafo,
    ef: Vec<Efecto>,
    sup: Vec<Id>,
}
use B::*;
impl C {
    fn b(&mut self, op: B, a: Id, b: Id) -> Id {
        let w = if matches!(op, Eq | Ult | Slt) { 1 } else { self.g.w(a) };
        self.g.crudo(Nodo::Bin(op, a, b), w)
    }
    fn bk(&mut self, op: B, a: Id, k: u64) -> Id {
        let k = self.g.k(k, self.g.w(a));
        self.b(op, a, k)
    }
    fn u(&mut self, op: U, a: Id, w: u8) -> Id {
        self.g.crudo(Nodo::Un(op, a), w)
    }
    fn no(&mut self, a: Id) -> Id {
        self.u(U::Not, a, self.g.w(a))
    }
    fn si(&mut self, c: Id, a: Id, b: Id) -> Id {
        self.g.crudo(Nodo::Si(c, a, b), self.g.w(a))
    }
    fn r(&mut self, r: Reg, w: u8) -> Id {
        let x = self.g.reg(r);
        if w == 64 { x } else { self.u(U::Trunc, x, w) }
    }
    fn signo(&mut self, a: Id) -> Id {
        let w = self.g.w(a);
        let s = self.bk(Shr, a, w as u64 - 1);
        self.u(U::Trunc, s, 1)
    }
    /// Banderas SF y OF de a - b, con las fórmulas de `x86.rs`.
    fn sf_of(&mut self, a: Id, b: Id) -> (Id, Id) {
        let r = self.b(Sub, a, b);
        let (x, y) = (self.b(Xor, a, b), self.b(Xor, a, r));
        let o = self.b(And, x, y);
        (self.signo(r), self.signo(o))
    }
    /// Cociente y resto exactos, como los de la instrucción de división.
    fn div(&mut self, a: Id, d: u64, signo: bool) -> (Id, Id) {
        let w = self.g.w(a);
        let hi = if signo { self.bk(Sar, a, w as u64 - 1) } else { self.g.k(0, w) };
        let d = self.g.k(d, w);
        let ((q, vq), (r, vr)) = (self.g.tmp(w), self.g.tmp(w));
        self.ef.push(Efecto::Dividir { q, r, w, signo, hi, lo: a, d });
        (vq, vr)
    }
    /// Trunc((ampliado(a) * m) >> s)
    fn alta(&mut self, a: Id, m: u64, s: u64, signo: bool) -> Id {
        let w = self.g.w(a);
        let p = self.u(if signo { U::Sext } else { U::Zext }, a, 2 * w);
        let p = self.bk(Mul, p, m);
        let p = self.bk(if signo { Sar } else { Shr }, p, s);
        self.u(U::Trunc, p, w)
    }
}
type Caso = (String, Box<dyn Fn(&mut C) -> (Id, Id)>);

fn casos() -> Vec<Caso> {
    let mut v: Vec<Caso> = vec![];
    let mut mas = |n: String, f: Box<dyn Fn(&mut C) -> (Id, Id)>| v.push((n, f));
    const A: Reg = Reg::RAX;
    const X: Reg = Reg::RCX;
    const Y: Reg = Reg::RDX;
    for w in [8u8, 16, 32, 64] {
        let s = w as u64 - 1;
        mas(format!("SF≠OF = (a <s b), {w}"), Box::new(move |c| {
            let (a, b) = (c.r(A, w), c.r(X, w));
            let (s, o) = c.sf_of(a, b);
            (c.b(Xor, s, o), c.b(Slt, a, b))
        }));
        mas(format!("ZF|SF≠OF = !(b <s a), {w}"), Box::new(move |c| {
            let (a, b) = (c.r(A, w), c.r(X, w));
            let (s, o) = c.sf_of(a, b);
            let r = c.b(Sub, a, b);
            let z = c.bk(Eq, r, 0);
            let l = c.b(Xor, s, o);
            let m = c.b(Slt, b, a);
            (c.b(Or, z, l), c.no(m))
        }));
        mas(format!("rotación: x<<n|x>>(-n&{s}) = sin saltos, {w}"), Box::new(move |c| {
            let (a, n) = (c.r(A, w), c.r(X, w));
            let n = c.bk(And, n, s);
            let m = c.u(U::Neg, n, w);
            let m = c.bk(And, m, s);
            let (i, d) = (c.b(Shl, a, n), c.b(Shr, a, m));
            let x = c.b(Or, i, d);
            // La definición: desplazar w - n, con el caso n = 0 aparte.
            let k = c.g.k(w as u64, w);
            let m = c.b(Sub, k, n);
            let d = c.b(Shr, a, m);
            let y = c.b(Add, i, d);
            let z = c.bk(Eq, n, 0);
            (x, c.si(z, a, y))
        }));
        mas(format!("|x| = (x^s)-s, {w}"), Box::new(move |c| {
            let a = c.r(A, w);
            let m = c.bk(Sar, a, s);
            let x = c.b(Xor, a, m);
            let r = c.b(Sub, x, m);
            let (n, z) = (c.u(U::Neg, a, w), c.g.k(0, w));
            let l = c.b(Slt, a, z);
            (r, c.si(l, n, a))
        }));
        mas(format!("c?a:b = b^((a^b)&-c), {w}"), Box::new(move |c| {
            let (a, b, x) = (c.r(A, w), c.r(X, w), c.r(Y, w));
            let l = c.b(Ult, x, a);
            let m = c.u(U::Sext, l, w);
            let d = c.b(Xor, a, b);
            let d = c.b(And, d, m);
            (c.b(Xor, b, d), c.si(l, a, b))
        }));
        mas(format!("mín = b+((a-b)&-(a<b)), {w}"), Box::new(move |c| {
            let (a, b) = (c.r(A, w), c.r(X, w));
            let l = c.b(Slt, a, b);
            let m = c.u(U::Sext, l, w);
            let d = c.b(Sub, a, b);
            let d = c.b(And, d, m);
            (c.b(Add, b, d), c.si(l, a, b))
        }));
        mas(format!("a+b = (a^b)+2(a&b), {w}"), Box::new(move |c| {
            let (a, b) = (c.r(A, w), c.r(X, w));
            let (x, y) = (c.b(Xor, a, b), c.b(And, a, b));
            let y = c.bk(Shl, y, 1);
            (c.b(Add, x, y), c.b(Add, a, b))
        }));
        mas(format!("popcnt por máscaras, {w}"), Box::new(move |c| {
            let a = c.r(A, w);
            let m = masc(w);
            let h = c.bk(Shr, a, 1);
            let h = c.bk(And, h, 0x5555_5555_5555_5555 & m);
            let x = c.b(Sub, a, h);
            let (p, q) = (c.bk(And, x, 0x3333_3333_3333_3333 & m), c.bk(Shr, x, 2));
            let q = c.bk(And, q, 0x3333_3333_3333_3333 & m);
            let x = c.b(Add, p, q);
            let y = c.bk(Shr, x, 4);
            let x = c.b(Add, x, y);
            let x = c.bk(And, x, 0x0f0f_0f0f_0f0f_0f0f & m);
            let x = c.bk(Mul, x, 0x0101_0101_0101_0101 & m);
            (c.bk(Shr, x, w as u64 - 8), c.u(U::Popcnt, a, w))
        }));
        mas(format!("(a+b)² = a²+2ab+b², {w}"), Box::new(move |c| {
            let (a, b) = (c.r(A, w), c.r(X, w));
            let s = c.b(Add, a, b);
            let (p, q, r) = (c.b(Mul, a, a), c.b(Mul, a, b), c.b(Mul, b, b));
            let q = c.bk(Shl, q, 1);
            let t = c.b(Add, p, q);
            (c.b(Mul, s, s), c.b(Add, t, r))
        }));
        mas(format!("a·(b|c) = a·b+a·c si b&c=0, {w}"), Box::new(move |c| {
            let (a, b, d) = (c.r(A, w), c.r(X, w), c.r(Y, w));
            let x = c.b(And, b, d);
            let s = c.bk(Eq, x, 0);
            c.sup.push(s);
            let o = c.b(Or, b, d);
            let (p, q) = (c.b(Mul, a, b), c.b(Mul, a, d));
            (c.b(Mul, a, o), c.b(Add, p, q))
        }));
        mas(format!("a·b = a·(b^c^c'), c'=c por máscaras, {w}"), Box::new(move |c| {
            let (a, b, d) = (c.r(A, w), c.r(X, w), c.r(Y, w));
            let (x, y) = (c.b(Or, b, d), c.b(And, b, d));
            let x = c.b(Sub, x, y);
            let x = c.b(Xor, x, d);
            (c.b(Mul, a, x), c.b(Mul, a, b))
        }));
        if w <= 32 {
            mas(format!("mulh = (ampliado a·b)>>{w}, {w}"), Box::new(move |c| {
                let (a, b) = (c.r(A, w), c.r(X, w));
                let (x, y) = (c.u(U::Sext, a, 2 * w), c.u(U::Sext, b, 2 * w));
                let p = c.b(Mul, x, y);
                let p = c.bk(Shr, p, w as u64);
                (c.u(U::Trunc, p, w), c.b(MulHS, a, b))
            }));
        } else {
            mas("mulhu 64 por mitades de 32".into(), Box::new(move |c| {
                let (a, b) = (c.r(A, 64), c.r(X, 64));
                let bajo = |c: &mut C, x| c.bk(And, x, 0xffff_ffff);
                let (a0, a1) = (bajo(c, a), c.bk(Shr, a, 32));
                let (b0, b1) = (bajo(c, b), c.bk(Shr, b, 32));
                let (p, q, r, s) = (c.b(Mul, a0, b0), c.b(Mul, a1, b0), c.b(Mul, a0, b1), c.b(Mul, a1, b1));
                let p = c.bk(Shr, p, 32);
                let t = c.b(Add, q, p);
                let t0 = bajo(c, t);
                let u = c.b(Add, r, t0);
                let (t1, u1) = (c.bk(Shr, t, 32), c.bk(Shr, u, 32));
                let x = c.b(Add, s, t1);
                (c.b(Add, x, u1), c.b(MulHU, a, b))
            }));
        }
        mas(format!("x%3==0 = x·inv(3) <= máx/3, {w}"), Box::new(move |c| {
            let a = c.r(A, w);
            let m = c.bk(Mul, a, 0xaaaa_aaaa_aaaa_aaab & masc(w));
            let l = c.bk(Ult, m, masc(w) / 3 + 1);
            let r = c.div(a, 3, false).1;
            (l, c.bk(Eq, r, 0))
        }));
        mas(format!("x%8 con signo sin saltos, {w}"), Box::new(move |c| {
            let a = c.r(A, w);
            let m = c.bk(Sar, a, s);
            let m = c.bk(Shr, m, s - 2);
            let x = c.b(Add, a, m);
            let x = c.bk(And, x, 7);
            (c.b(Sub, x, m), c.div(a, 8, true).1)
        }));
    }
    // Divisiones por constante.
    mas("gcc u32/10".into(), Box::new(|c| { let a = c.r(A, 32); (c.alta(a, 0xcccc_cccd, 35, false), c.div(a, 10, false).0) }));
    let suma = |c: &mut C, a: Id, t: Id, s: u64| {
        let d = c.b(Sub, a, t);
        let d = c.bk(Shr, d, 1);
        let r = c.b(Add, t, d);
        c.bk(Shr, r, s)
    };
    mas("gcc u32/7 (con suma)".into(), Box::new(move |c| { let a = c.r(A, 32); let t = c.alta(a, 0x2492_4925, 32, false); (suma(c, a, t, 2), c.div(a, 7, false).0) }));
    mas("clang u32/7 (mulhu 64)".into(), Box::new(|c| {
        let a = c.r(A, 32);
        let z = c.u(U::Zext, a, 64);
        let h = c.bk(MulHU, z, 0x2492_4924_a000_0000);
        (c.u(U::Trunc, h, 32), c.div(a, 7, false).0)
    }));
    mas("gcc u32/28 (desplaza antes)".into(), Box::new(|c| { let a = c.r(A, 32); let p = c.bk(Shr, a, 2); (c.alta(p, 0x2492_4925, 32, false), c.div(a, 28, false).0) }));
    mas("gcc u64/7 (con suma)".into(), Box::new(move |c| { let a = c.r(A, 64); let t = c.bk(MulHU, a, 0x2492_4924_9249_2493); (suma(c, a, t, 2), c.div(a, 7, false).0) }));
    mas("gcc u64/1000".into(), Box::new(|c| {
        let a = c.r(A, 64);
        let p = c.bk(Shr, a, 3);
        let h = c.bk(MulHU, p, 0x20c4_9ba5_e353_f7cf);
        (c.bk(Shr, h, 4), c.div(a, 1000, false).0)
    }));
    mas("gcc s32/10".into(), Box::new(|c| { let a = c.r(A, 32); let (q, n) = (c.alta(a, 0x6666_6667, 34, true), c.bk(Sar, a, 31)); (c.b(Sub, q, n), c.div(a, 10, true).0) }));
    mas("clang s32/10 (bit de signo del producto)".into(), Box::new(|c| {
        let a = c.r(A, 32);
        let p = c.u(U::Sext, a, 64);
        let p = c.bk(Mul, p, 0x6666_6667);
        let (s, q) = (c.bk(Shr, p, 63), c.bk(Sar, p, 34));
        let (s, q) = (c.u(U::Trunc, s, 32), c.u(U::Trunc, q, 32));
        (c.b(Add, q, s), c.div(a, 10, true).0)
    }));
    mas("gcc s32/3".into(), Box::new(|c| { let a = c.r(A, 32); let (q, n) = (c.alta(a, 0x5555_5556, 32, true), c.bk(Sar, a, 31)); (c.b(Sub, q, n), c.div(a, 3, true).0) }));
    let s7 = |c: &mut C, a: Id| {
        let p = c.u(U::Sext, a, 64);
        let p = c.bk(Mul, p, 0xffff_ffff_9249_2493);
        let h = c.bk(Shr, p, 32);
        let h = c.u(U::Trunc, h, 32);
        c.b(Add, h, a)
    };
    mas("gcc s32/7".into(), Box::new(move |c| { let a = c.r(A, 32); let h = s7(c, a); let (q, n) = (c.bk(Sar, h, 2), c.bk(Sar, a, 31)); (c.b(Sub, q, n), c.div(a, 7, true).0) }));
    mas("clang s32/7".into(), Box::new(move |c| { let a = c.r(A, 32); let h = s7(c, a); let (q, n) = (c.bk(Sar, h, 2), c.bk(Shr, h, 31)); (c.b(Add, q, n), c.div(a, 7, true).0) }));
    mas("gcc s32/-7".into(), Box::new(move |c| { let a = c.r(A, 32); let h = s7(c, a); let (q, n) = (c.bk(Sar, h, 2), c.bk(Sar, a, 31)); (c.b(Sub, n, q), c.div(a, -7i64 as u64 & masc(32), true).0) }));
    mas("clang s32/-7".into(), Box::new(move |c| {
        let a = c.r(A, 32);
        let p = c.u(U::Sext, a, 64);
        let p = c.bk(Mul, p, 0x6db6_db6d);
        let h = c.bk(Shr, p, 32);
        let h = c.u(U::Trunc, h, 32);
        let h = c.b(Sub, h, a);
        let (n, q) = (c.bk(Shr, h, 31), c.bk(Sar, h, 2));
        (c.b(Add, q, n), c.div(a, -7i64 as u64 & masc(32), true).0)
    }));
    mas("gcc s64/10".into(), Box::new(|c| { let a = c.r(A, 64); let h = c.bk(MulHS, a, 0x6666_6666_6666_6667); let (q, n) = (c.bk(Sar, h, 2), c.bk(Sar, a, 63)); (c.b(Sub, q, n), c.div(a, 10, true).0) }));
    mas("clang s64/7".into(), Box::new(|c| { let a = c.r(A, 64); let h = c.bk(MulHS, a, 0x4924_9249_2492_4925); let (q, n) = (c.bk(Sar, h, 1), c.bk(Shr, h, 63)); (c.b(Add, q, n), c.div(a, 7, true).0) }));
    mas("gcc s32/8".into(), Box::new(|c| {
        let a = c.r(A, 32);
        let (m, z) = (c.bk(Add, a, 7), c.g.k(0, 32));
        let l = c.b(Slt, a, z);
        let x = c.si(l, m, a);
        (c.bk(Sar, x, 3), c.div(a, 8, true).0)
    }));
    mas("gcc u32%10".into(), Box::new(|c| { let a = c.r(A, 32); let q = c.alta(a, 0xcccc_cccd, 35, false); let q = c.bk(Mul, q, 5); let q = c.b(Add, q, q); (c.b(Sub, a, q), c.div(a, 10, false).1) }));
    mas("gcc s32%100".into(), Box::new(|c| {
        let a = c.r(A, 32);
        let (q, n) = (c.alta(a, 0x51eb_851f, 37, true), c.bk(Sar, a, 31));
        let q = c.b(Sub, q, n);
        let q = c.bk(Mul, q, 100);
        (c.b(Sub, a, q), c.div(a, 100, true).1)
    }));
    mas("clang u8/10 (en 32 bits)".into(), Box::new(|c| {
        let a = c.r(A, 8);
        let z = c.u(U::Zext, a, 32);
        let p = c.bk(Mul, z, 0xcd);
        let q = c.bk(Shr, p, 11);
        (c.u(U::Trunc, q, 8), c.div(a, 10, false).0)
    }));
    mas("gcc s16/10 (en 32 bits)".into(), Box::new(|c| {
        let a = c.r(A, 16);
        let z = c.u(U::Sext, a, 32);
        let p = c.bk(Mul, z, 0x6667);
        let (q, n) = (c.bk(Sar, p, 18), c.bk(Sar, a, 15));
        let q = c.u(U::Trunc, q, 16);
        (c.b(Sub, q, n), c.div(a, 10, true).0)
    }));
    // Igualdades falsas: tienen que dar contraejemplo.
    mas("FALSA u32/7 sin la suma".into(), Box::new(|c| { let a = c.r(A, 32); (c.alta(a, 0x2492_4925, 32, false), c.div(a, 7, false).0) }));
    mas("FALSA u64/7, multiplicador-1".into(), Box::new(move |c| { let a = c.r(A, 64); let t = c.bk(MulHU, a, 0x2492_4924_9249_2492); (suma(c, a, t, 2), c.div(a, 7, false).0) }));
    mas("FALSA SF = (a <s b), 64".into(), Box::new(|c| { let (a, b) = (c.r(A, 64), c.r(X, 64)); let s = c.sf_of(a, b).0; (s, c.b(Slt, a, b)) }));
    mas("FALSA difiere solo si a·b = 0x123456789abcdef1, 64".into(), Box::new(|c| {
        let (a, b) = (c.r(A, 64), c.r(X, 64));
        let p = c.b(Mul, a, b);
        let e = c.bk(Eq, p, 0x1234_5678_9abc_def1);
        let n = c.no(a);
        (c.si(e, n, a), a)
    }));
    v
}

fn main() {
    let mut args = std::env::args().skip(1);
    let s = args.next().and_then(|a| a.parse().ok()).unwrap_or(10);
    let filtro = args.next().unwrap_or_default();
    println!("{:<52} {:<16} {:<12} {:>9} {:>9} {:>10} {:>9}", "caso", "veredicto", "etapa", "ms", "puertas", "conflictos", "pasos");
    let mut n = [0; 4];
    for (nombre, f) in casos().into_iter().filter(|c| c.0.contains(&filtro)) {
        let mut c = C::default();
        let (a, b) = f(&mut c);
        let r = demostrar(&c.g, a, b, &c.sup, &c.ef, Limite { tiempo: Duration::from_secs(s), ..Default::default() });
        let (v, m, k) = match r {
            Ok((Veredicto::Demostrado, m)) => ("demostrado".into(), m, 0),
            Ok((Veredicto::Contraejemplo(_), m)) => ("contraejemplo".into(), m, 1),
            Ok((Veredicto::SinDecidir(x), m)) => (format!("sin decidir: {x:?}"), m, 2),
            Err(e) => (format!("ERROR {e:?}"), Medidas::default(), 3),
        };
        n[k] += 1;
        println!("{nombre:<52} {v:<16} {:<12} {:>9.1} {:>9} {:>10} {:>9}", m.etapa, m.tiempo.as_secs_f64() * 1e3, m.puertas, m.conflictos, m.pasos);
    }
    println!("{} demostradas, {} con contraejemplo, {} sin decidir, {} errores", n[0], n[1], n[2], n[3]);
}
