//! Demuestra las reglas de `lev-nucleo/src/simple.rs`: para cada forma de operandos y cada ancho, lo que
//! devuelven `un`, `bin` y `si` equivale a la operación original con cualquier valor de los registros.
use lev_logica::*;
use lev_nucleo::ir::*;
use lev_nucleo::simple;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Duration;

const ANCHOS: [u8; 5] = [1, 8, 16, 32, 64];
const OPS: [B; 14] = [B::Add, B::Sub, B::Mul, B::MulHU, B::MulHS, B::And, B::Or, B::Xor, B::Shl, B::Shr, B::Sar, B::Eq, B::Ult, B::Slt];
const UNS: [U; 9] = [U::Not, U::Neg, U::Zext, U::Sext, U::Trunc, U::Popcnt, U::Clz, U::Ctz, U::Bswap];

fn compara(op: B) -> bool {
    matches!(op, B::Eq | B::Ult | B::Slt)
}
/// Operación sin simplificar.
fn b(g: &mut Grafo, op: B, x: Id, y: Id) -> Id {
    let w = if compara(op) { 1 } else { g.w(x) };
    g.crudo(Nodo::Bin(op, x, y), w)
}
fn bk(g: &mut Grafo, op: B, x: Id, k: u64) -> Id {
    let k = g.k(k, g.w(x));
    b(g, op, x, k)
}
fn u(g: &mut Grafo, op: U, x: Id, w: u8) -> Id {
    g.crudo(Nodo::Un(op, x), w)
}
/// Registro libre truncado al ancho.
fn r(g: &mut Grafo, n: u8, w: u8) -> Id {
    let x = g.reg(Reg(n));
    if w == 64 { x } else { u(g, U::Trunc, x, w) }
}
fn constantes(w: u8) -> Vec<u64> {
    let mut v = vec![0, 1, 2, 3, w as u64 / 2, w as u64 - 1, w as u64, w as u64 + 1, 0xff, 0xffff, 0xffff_ffff, u64::MAX, 1 << (w - 1), masc(w) / 2, !0xff, !0xffff, 0xff00];
    v.extend([u64::MAX - 1, 0x100, 0x5555_5555_5555_5555, 7]);
    v.iter_mut().for_each(|k| *k &= masc(w));
    v.sort_unstable();
    v.dedup();
    v
}
/// Operandos que ponen en juego las reglas: todas las formas que `simple.rs` examina, y sus vecinas.
fn formas(g: &mut Grafo, w: u8) -> Vec<Id> {
    let (x, y) = (r(g, 0, w), r(g, 1, w));
    let c = g.reg(Reg::ZF);
    let mut v = vec![x, y];
    for k in constantes(w) {
        v.push(g.k(k, w));
    }
    for n in [x, y] {
        v.push(u(g, U::Not, n, w));
        v.push(u(g, U::Neg, n, w));
    }
    // Una negación dentro de otra operación, que al negar el conjunto desaparece.
    let n = u(g, U::Not, x, w);
    v.push(b(g, B::Xor, n, y));
    for wc in ANCHOS.into_iter().filter(|c| *c < w) {
        for n in 0..2 {
            let z = r(g, n, wc);
            let z = u(g, U::Zext, z, w);
            v.push(z);
            if n == 0 {
                // Trozos: extendido y desplazado, enmascarado o negado.
                v.push(bk(g, B::Shl, z, wc as u64));
                v.push(bk(g, B::And, z, masc(wc) / 2));
                v.push(u(g, U::Neg, z, w));
                let o = b(g, B::Or, z, y);
                v.push(o);
            }
        }
        let z = r(g, 0, wc);
        v.push(u(g, U::Sext, z, w));
    }
    for (op, ks) in [
        (B::Add, vec![1, u64::MAX, 0x80]),
        (B::Mul, vec![3, u64::MAX, 1 << (w - 1)]),
        (B::And, vec![1, 0xff, !0xff, masc(w) / 2]),
        (B::Or, vec![1, 0xff]),
        (B::Xor, vec![1, u64::MAX]),
        (B::Shl, vec![1, w as u64 / 2, w as u64 - 1]),
        (B::Shr, vec![1, w as u64 / 2, w as u64 - 1]),
        (B::Sar, vec![1, w as u64 - 1]),
    ] {
        for k in ks {
            v.push(bk(g, op, x, k));
        }
    }
    for op in [B::Add, B::Sub, B::Mul, B::And, B::Or, B::Xor, B::Shl, B::Shr] {
        v.push(b(g, op, x, y));
    }
    v.push(b(g, B::Sub, y, x));
    v.push(b(g, B::Mul, y, x));
    // Mezclas de trozos sobre los que se reparten máscaras y desplazamientos.
    let (p, q) = (bk(g, B::And, x, 0xff), bk(g, B::Shl, y, w as u64 / 2));
    for op in [B::And, B::Or, B::Xor] {
        v.push(b(g, op, p, q));
        v.push(b(g, op, y, p));
    }
    v.push(g.crudo(Nodo::Si(c, x, y), w));
    if w == 1 {
        for wc in [1, 8, 32, 64] {
            let (x, y) = (r(g, 0, wc), r(g, 1, wc));
            for op in [B::Eq, B::Ult, B::Slt] {
                v.push(b(g, op, x, y));
                v.push(b(g, op, y, x));
                for k in [0, 1, 2] {
                    v.push(bk(g, op, x, k));
                }
            }
        }
    }
    v.sort_unstable();
    v.dedup();
    v
}

/// Demuestra parejas y resume lo que no salga.
#[derive(Default)]
struct Libro {
    distintas: AtomicUsize,
    intactas: AtomicUsize,
    mal: Mutex<BTreeMap<String, String>>,
}
impl Libro {
    fn prueba(&self, g: &Grafo, antes: Id, despues: Id, que: &str) {
        if antes == despues {
            self.intactas.fetch_add(1, Relaxed);
            return;
        }
        self.distintas.fetch_add(1, Relaxed);
        if self.mal.lock().unwrap().len() > 30 {
            return; // Ya hay bastante que mirar; la prueba fallará igual.
        }
        let r = if g.w(antes) != g.w(despues) {
            Err(ErrorInterno(format!("cambia el ancho de {} a {}", g.w(antes), g.w(despues))))
        } else {
            equivalentes(g, antes, despues, &[], Limite { tiempo: Duration::from_secs(20), ..Default::default() })
        };
        if r != Ok(Veredicto::Demostrado) {
            self.mal.lock().unwrap().insert(que.into(), format!("{r:x?}\n    antes   {}\n    después {}", ver(g, antes), ver(g, despues)));
        }
    }
    fn cierra(self, nombre: &str) {
        let mal = self.mal.into_inner().unwrap();
        println!("{nombre}: {} igualdades distintas demostradas o examinadas, {} sin cambio, {} fallos", self.distintas.into_inner(), self.intactas.into_inner(), mal.len());
        for (q, m) in mal.iter().take(25) {
            println!("  {q}: {m}");
        }
        assert!(mal.is_empty(), "{} fallos en {nombre}", mal.len());
    }
}
fn ver(g: &Grafo, i: Id) -> String {
    match g.n(i) {
        Nodo::Const(c) => format!("{c:#x}:{}", g.w(i)),
        Nodo::Reg(r) => format!("r{}", r.0),
        Nodo::Un(o, a) => format!("{o:?}:{}({})", g.w(i), ver(g, a)),
        Nodo::Bin(o, a, b) => format!("{o:?}({}, {})", ver(g, a), ver(g, b)),
        Nodo::Si(c, a, b) => format!("Si({}, {}, {})", ver(g, c), ver(g, a), ver(g, b)),
        n => format!("{n:?}"),
    }
}
/// Reparte `n` tareas entre hilos.
fn paralelo(n: usize, f: impl Fn(usize) + Sync) {
    let sig = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..12 {
            s.spawn(|| {
                loop {
                    let k = sig.fetch_add(1, Relaxed);
                    if k >= n {
                        break;
                    }
                    f(k);
                }
            });
        }
    });
}

#[test]
fn binarias_por_formas() {
    let l = Libro::default();
    let tareas: Vec<(u8, usize)> = ANCHOS.iter().flat_map(|w| (0..formas(&mut Grafo::default(), *w).len()).map(|i| (*w, i))).collect();
    paralelo(tareas.len(), |k| {
        let (w, i) = tareas[k];
        let mut g = Grafo::default();
        let f = formas(&mut g, w);
        for &y in &f {
            for op in OPS {
                let antes = b(&mut g, op, f[i], y);
                let despues = simple::bin(&mut g, op, f[i], y);
                l.prueba(&g, antes, despues, &format!("{op:?} {w} {i:03} {}", y.0));
            }
        }
    });
    l.cierra("binarias");
}

#[test]
fn unarias_por_formas() {
    let l = Libro::default();
    paralelo(5, |k| {
        let w = ANCHOS[k];
        let mut g = Grafo::default();
        let f = formas(&mut g, w);
        for &x in &f {
            for op in UNS {
                for wd in ANCHOS {
                    let vale = match op {
                        U::Zext | U::Sext => wd > w,
                        U::Trunc => wd < w,
                        U::Bswap => wd == w && w > 8,
                        _ => wd == w,
                    };
                    if vale {
                        let antes = u(&mut g, op, x, wd);
                        let despues = simple::un(&mut g, op, x, wd);
                        l.prueba(&g, antes, despues, &format!("{op:?} {w}->{wd} {}", x.0));
                    }
                }
            }
        }
    });
    l.cierra("unarias");
}

#[test]
fn elecciones_por_formas() {
    let l = Libro::default();
    let n1 = formas(&mut Grafo::default(), 1).len();
    paralelo(5 * n1, |k| {
        let (w, i) = (ANCHOS[k % 5], k / 5);
        let mut g = Grafo::default();
        let c = formas(&mut g, 1)[i];
        // Condiciones sobre los propios valores elegidos, además de las generales.
        let (x, y) = (r(&mut g, 0, w), r(&mut g, 1, w));
        let (nx, z, uno) = (u(&mut g, U::Neg, x, w), g.k(0, w), g.k(1, w));
        let mut cs = vec![c];
        for p in [x, nx, y] {
            for q in [z, uno] {
                cs.push(b(&mut g, B::Slt, p, q));
                cs.push(b(&mut g, B::Slt, q, p));
            }
        }
        for c in cs.clone() {
            cs.push(u(&mut g, U::Not, c, 1));
        }
        let ny = u(&mut g, U::Neg, y, w);
        let ramas = [x, nx, y, ny, z, uno, g.k(u64::MAX, w)];
        for c in cs {
            for a in ramas {
                for b in ramas {
                    let antes = g.crudo(Nodo::Si(c, a, b), w);
                    let despues = simple::si(&mut g, c, a, b);
                    l.prueba(&g, antes, despues, &format!("si {w} {} {} {}", c.0, a.0, b.0));
                }
            }
        }
    });
    l.cierra("elecciones");
}

/// Reglas de comparación tras una resta: SF≠OF, ZF|SF≠OF y las que toman los operandos de otra forma.
#[test]
fn banderas() {
    let l = Libro::default();
    paralelo(4, |k| {
        let w = ANCHOS[1 + k];
        let mut g = Grafo::default();
        let (x, y) = (r(&mut g, 0, w), r(&mut g, 1, w));
        let z = g.k(0, w);
        let mut ops = vec![x, y];
        ops.extend(constantes(w).into_iter().map(|k| g.k(k, w)));
        for &p in &ops {
            for &q in &ops {
                // Con las propias reglas, como las construye el traductor de x86.
                let d = simple::bin(&mut g, B::Sub, p, q);
                let (e, f) = (simple::bin(&mut g, B::Xor, p, q), simple::bin(&mut g, B::Xor, p, d));
                let o = simple::bin(&mut g, B::And, e, f);
                let (o, s) = (simple::bin(&mut g, B::Slt, o, z), simple::bin(&mut g, B::Slt, d, z));
                let zf = simple::bin(&mut g, B::Eq, d, z);
                let menor = simple::bin(&mut g, B::Xor, s, o);
                let menor2 = simple::bin(&mut g, B::Xor, o, s);
                // Lo mismo sin simplificar.
                let d1 = b(&mut g, B::Sub, p, q);
                let (e1, f1) = (b(&mut g, B::Xor, p, q), b(&mut g, B::Xor, p, d1));
                let o1 = b(&mut g, B::And, e1, f1);
                let (o1, s1) = (b(&mut g, B::Slt, o1, z), b(&mut g, B::Slt, d1, z));
                let z1 = b(&mut g, B::Eq, d1, z);
                let m1 = b(&mut g, B::Xor, s1, o1);
                let que = format!("{w} {} {}", p.0, q.0);
                l.prueba(&g, m1, menor, &format!("SF^OF {que}"));
                l.prueba(&g, m1, menor2, &format!("OF^SF {que}"));
                let (h, h1) = (simple::bin(&mut g, B::Or, zf, menor), b(&mut g, B::Or, z1, m1));
                l.prueba(&g, h1, h, &format!("ZF|SF^OF {que}"));
                let (n, n1) = (simple::un(&mut g, U::Not, menor, 1), u(&mut g, U::Not, m1, 1));
                l.prueba(&g, n1, n, &format!("!(SF^OF) {que}"));
                // Sin simplificar los trozos, la regla puede no aplicarse, pero debe ser igual de cierta.
                let suelto = simple::bin(&mut g, B::Xor, s1, o1);
                l.prueba(&g, m1, suelto, &format!("crudo {que}"));
                // Igualdad o menor, con los operandos en los dos órdenes, y con otros que no casan.
                for (t, v) in [(p, q), (q, p), (p, z)] {
                    for op in [B::Ult, B::Slt] {
                        let e = b(&mut g, B::Eq, p, q);
                        let m = b(&mut g, op, t, v);
                        let a = b(&mut g, B::Or, e, m);
                        let r = simple::bin(&mut g, B::Or, m, e);
                        l.prueba(&g, a, r, &format!("= o {op:?} {que} {}", v.0));
                    }
                }
            }
        }
    });
    l.cierra("banderas");
}

/// Parejas de constantes cuya suma se desborda en 64 bits: `simple.rs` llegó a fallar con ellas.
fn desborda(j: u64, k: u64) -> bool {
    j.checked_add(k).is_none()
}
/// Reglas con dos constantes: a 8 bits, todas las parejas; a los demás anchos, las representativas.
#[test]
fn parejas_de_constantes() {
    let l = Libro::default();
    parejas(&l, false);
    l.cierra("parejas de constantes");
}
#[test]
fn parejas_de_constantes_que_desbordan() {
    let l = Libro::default();
    parejas(&l, true);
    l.cierra("parejas que desbordan");
}
fn parejas(l: &Libro, malas: bool) {
    paralelo(256 + 3, |n| {
        let (w, js, ks) = if n < 256 { (8, vec![n as u64], (0..256).collect()) } else { let w = ANCHOS[n - 254]; (w, constantes(w), constantes(w)) };
        let mut g = Grafo::default();
        let x = r(&mut g, 0, w);
        for &j in &js {
            // Los operandos se crean como en el programa: con los constructores del grafo.
            let kj = g.k(j, w);
            let dentro: Vec<Id> = [B::Shr, B::Shl, B::And, B::Add, B::Mul].iter().map(|o| g.bin(*o, x, kj)).collect();
            let ej = g.bin(B::Eq, x, kj);
            for &k in &ks {
                if desborda(j, k) != malas {
                    continue;
                }
                let kk = g.k(k, w);
                for d in &dentro {
                    // Las tres primeras combinan constantes; las demás bastan con las representativas.
                    let todas = [B::Shr, B::And, B::Eq, B::Shl, B::Ult, B::Slt, B::Add, B::Or, B::Xor];
                    for op in &todas[..if n < 256 && !(j % 51 == 0 || k % 51 == 0) { 3 } else { 9 }] {
                        let op = *op;
                        let (p, q) = (b(&mut g, op, *d, kk), simple::bin(&mut g, op, *d, kk));
                        l.prueba(&g, p, q, &format!("{w} {op:?} sobre {} {k:#x}", ver(&g, *d)));
                    }
                }
                let otro = g.bin(B::Mul, x, kk);
                let (p, q) = (b(&mut g, B::Add, dentro[4], otro), simple::bin(&mut g, B::Add, dentro[4], otro));
                l.prueba(&g, p, q, &format!("{w} mul+mul {j:#x} {k:#x}"));
                let ek = g.bin(B::Eq, x, kk);
                let (p, q) = (b(&mut g, B::Or, ej, ek), simple::bin(&mut g, B::Or, ej, ek));
                l.prueba(&g, p, q, &format!("{w} x=={j:#x} o x=={k:#x}"));
            }
        }
    });
}

/// Con nodos que los constructores nunca crean, pero que el tipo `Grafo` admite.
#[test]
fn desplazamientos_crudos_excesivos() {
    let l = Libro::default();
    for w in [8, 16, 32, 64] {
        let mut g = Grafo::default();
        let x = r(&mut g, 0, w);
        for k in constantes(w).into_iter().filter(|k| *k >= w as u64) {
            let (d, kk) = (bk(&mut g, B::Shl, x, k), g.k(k, w));
            let (p, q) = (b(&mut g, B::Shr, d, kk), simple::bin(&mut g, B::Shr, d, kk));
            l.prueba(&g, p, q, &format!("{w} {k:#x}"));
        }
    }
    l.cierra("desplazamientos crudos");
}
#[test]
fn condiciones_de_mas_de_un_bit() {
    let l = Libro::default();
    let mut g = Grafo::default();
    let (c, x, y) = (r(&mut g, 2, 8), r(&mut g, 0, 8), r(&mut g, 1, 8));
    let n = u(&mut g, U::Not, c, 8);
    let (v, f) = (g.k(1, 1), g.k(0, 1));
    for (c, a, b) in [(n, x, y), (c, v, f)] {
        let (p, q) = (g.crudo(Nodo::Si(c, a, b), g.w(a)), simple::si(&mut g, c, a, b));
        l.prueba(&g, p, q, &format!("si {} {}", a.0, b.0));
    }
    l.cierra("condiciones anchas");
}
