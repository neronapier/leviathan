//! El texto de cada operación, compilado con su preludio, debe dar lo mismo que el intérprete de `c.rs`.
//! gcc solo hace de juez: Leviathan no lo usa.
#![cfg(all(target_arch = "x86_64", unix))]
use lev_nucleo::{c::*, emular::Memoria, f80::X, ir::*};

struct Nada;
impl Memoria for Nada {
    fn leer(&mut self, _: u64, _: u8) -> Option<u64> { None }
    fn escribir(&mut self, _: u64, _: u8, _: u64) -> Option<()> { None }
}
impl Mundo for Nada {
    fn base_marco(&self) -> u64 { 0 }
    fn llamar(&mut self, _: &Dest, _: bool, _: u64, _: &[(u64, Ty)]) -> Option<Option<(u64, u64, u64)>> { None }
}
struct Azar(u64);
impl Azar {
    fn n(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn de(&mut self, t: Ty) -> u64 {
        const F: [f64; 18] = [0.0, -0.0, 1.0, -1.5, 3e9, f64::INFINITY, f64::NEG_INFINITY, 1e300, 0.5, 2.5, -0.5, 0.49999999999999994, 2147483647.5, -2147483648.5, 9223372036854775807.0, 1e-310, f64::NAN, 127.9];
        let k = self.n();
        let v = match t {
            Ty::F(w) => {
                let x = match k % 4 { 0 | 1 => F[(k >> 8) as usize % F.len()], 2 => ((self.n() as i64) >> (k >> 8 & 63)) as f64 / 8.0, _ => f64::from_bits(self.n()) };
                if w == 32 { (x as f32).to_bits() as u64 } else { x.to_bits() }
            }
            _ => match k % 4 { 0 => k >> 8 & 3, 1 => (k as i64 >> 62) as u64, 2 => 1 << (k >> 8 & 63), _ => self.n() >> (k >> 8 & 63) },
        };
        v & masc(t.bits())
    }
}

fn casos() -> Vec<(Vec<Ty>, E)> {
    let v = |k: usize, t: Ty| Box::new(E::Var(format!("p{k}"), t));
    let mut r = vec![];
    for w in [8, 16, 32, 64] {
        let (n, i) = (Ty::N(w), Ty::I(w));
        for op in [U::Popcnt, U::Clz, U::Ctz, U::Bswap] {
            if op != U::Bswap || w > 8 {
                r.push((vec![n], E::Un(op, n, v(0, n))));
            }
        }
        r.push((vec![n, n], E::Rotl(n, v(0, n), v(1, n))));
        for (op, t) in [(B::MulHU, n), (B::MulHS, i)] {
            r.push((vec![t, t], E::Bin(op, t, v(0, t), v(1, t))));
        }
        for resto in [false, true] {
            for t in [n, i] {
                r.push((vec![t, t], E::Div { resto, t, a: v(0, t), b: v(1, t) }));
                r.push((vec![t, n, t], E::DivLarga { resto, t, hi: v(0, t), lo: v(1, n), b: v(2, t) }));
            }
        }
        for f in [Ty::F(32), Ty::F(64)] {
            for op in [U::AInt, U::AIntRedondeo] {
                r.push((vec![f], E::Un(op, i, v(0, f))));
            }
            r.push((vec![n], E::Cast(f, v(0, n))));
            r.push((vec![i], E::Cast(f, v(0, i))));
        }
    }
    for f in [Ty::F(32), Ty::F(64)] {
        for op in [U::FSqrt, U::FSuelo, U::FTecho, U::FTrunca, U::FLejos, U::FPar] {
            r.push((vec![f], E::Un(op, f, v(0, f))));
        }
        for op in [B::FAdd, B::FSub, B::FMul, B::FDiv, B::FMin, B::FMax, B::FEq, B::FLt, B::FDesord] {
            r.push((vec![f, f], E::Bin(op, f, v(0, f), v(1, f))));
        }
        r.push((vec![f, f, f], E::Fma(f, Box::new([*v(0, f), *v(1, f), *v(2, f)]))));
    }
    // Los operandos de 80 bits se forman desde double, sumando para que usen todo el significando.
    let d = Ty::F(64);
    let cero = || E::Num(0, Ty::N(16));
    let x87 = |op, parte, t, a: &E, b: &E, c: &E, e: &E| E::X87(op, parte, t, Box::new([a.clone(), b.clone(), c.clone(), e.clone()]));
    let par = |op, a: &(E, E), b: &(E, E)| (x87(op, 0, Ty::N(64), &a.0, &a.1, &b.0, &b.1), x87(op, 1, Ty::N(16), &a.0, &a.1, &b.0, &b.1));
    let de = |op, k: usize, t: Ty| { let z = (*v(k, t), cero()); par(op, &z, &(cero(), cero())) };
    let (a, b) = (par(X::Div, &de(X::DeF64, 0, d), &de(X::DeF32, 1, Ty::F(32))), de(X::DeF64, 2, d));
    let ps = vec![d, Ty::F(32), d];
    for op in [X::Suma, X::Resta, X::Mul, X::Div, X::Raiz, X::Escala, X::Resto, X::Redondeo(0), X::Redondeo(1), X::Redondeo(2), X::Redondeo(3)] {
        let (m, s) = par(op, &a, &b);
        r.push((ps.clone(), m));
        r.push((ps.clone(), s));
    }
    let (m, s) = de(X::DeEntero, 0, Ty::I(64));
    r.push((vec![Ty::I(64)], m));
    r.push((vec![Ty::I(64)], s));
    for t in [Ty::F(32), d] {
        r.push((ps.clone(), x87(if t == d { X::AF64 } else { X::AF32 }, 0, t, &a.0, &a.1, &cero(), &cero())));
    }
    for (w, m) in [16, 32, 64].into_iter().flat_map(|w| (0..4).map(move |m| (w, m))) {
        r.push((ps.clone(), x87(X::AEntero(m), 0, Ty::I(w), &a.0, &a.1, &cero(), &cero())));
    }
    for op in [X::Igual, X::Menor, X::Desord] {
        r.push((ps.clone(), x87(op, 0, Ty::Bool, &a.0, &a.1, &b.0, &b.1)));
        r.push((ps.clone(), x87(op, 0, Ty::Bool, &b.0, &b.1, &b.0, &b.1)));
    }
    // Partes sueltas, sin una operación común de la que salgan.
    r.push((vec![Ty::N(64), Ty::N(16)], x87(X::AF64, 0, d, &E::Bin(B::Or, Ty::N(64), v(0, Ty::N(64)), Box::new(E::Num(1 << 63, Ty::N(64)))), &v(1, Ty::N(16)), &cero(), &cero())));
    r
}

#[test]
fn el_preludio_calcula_lo_mismo_que_el_interprete() {
    const N: usize = 400;
    let mut z = Azar(1);
    let mut t = format!("{PRELUDIO}\nint printf(const char *, ...);\n");
    let (mut principal, mut espera) = (String::new(), vec![]);
    for (k, (ps, e)) in casos().into_iter().enumerate() {
        let ret = tipo(&e);
        let texto = esc(&e, 0);
        let params = ps.iter().enumerate().map(|(i, t)| (format!("p{i}"), *t)).collect();
        let f = FuncionC { nombre: format!("f{k}"), ret: Some(ret), par: false, par_doble: false, varios: None, base_hilo: None, ptr32: false, largo: false, variadica: false, params, vars: vec![], marco: None, registros: vec![], punteros: vec![], cuerpo: vec![S::Retorna(Some(e))] };
        t += &format!("__attribute__((noipa)) {}", f.escribir());
        for _ in 0..N {
            let a: Vec<u64> = ps.iter().map(|t| z.de(*t)).collect();
            // Una división que el procesador rechaza no tiene valor que comparar.
            let FinC::Retorna(Some(r)) = ejecutar(&f, &a, &|_| 0, &mut Nada, 1000) else { continue };
            let args: Vec<_> = a.iter().zip(&ps).map(|(v, t)| match t {
                Ty::F(32) => format!("bits_float(0x{v:x}u)"),
                Ty::F(_) => format!("bits_double(0x{v:x}ull)"),
                t => format!("({})0x{v:x}ull", t.nombre()),
            }).collect();
            let c = format!("f{k}({})", args.join(", "));
            let c = match ret { Ty::F(32) => format!("float_bits({c})"), Ty::F(_) => format!("double_bits({c})"), Ty::Bool => c, t => format!("(uint{}_t){c}", t.bits()) };
            principal += &format!("    printf(\"%llx\\n\", (unsigned long long){c});\n");
            espera.push((r, ret, texto.clone(), a));
        }
    }
    // Una sola función con decenas de miles de llamadas tarda mucho en compilar: se reparte.
    let lineas: Vec<&str> = principal.lines().collect();
    for (i, l) in lineas.chunks(500).enumerate() {
        t += &format!("static void g{i}(void)\n{{\n{}\n}}\n", l.join("\n"));
    }
    t += &format!("int main(void)\n{{\n{}    return 0;\n}}\n", (0..lineas.chunks(500).len()).map(|i| format!("    g{i}();\n")).collect::<String>());
    let d = std::env::temp_dir().join(format!("lev_preludio_{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    std::fs::write(d.join("p.c"), t).unwrap();
    for (opt, otras) in [("-O0", &[][..]), ("-O2", &[]), ("-O2 -m32", &["-m32", "-O2", "-msse2", "-mfpmath=sse"])] {
        let o = std::process::Command::new("gcc").args(if otras.is_empty() { vec![opt] } else { otras.to_vec() }).args(["-std=gnu17", "-fwrapv", "-fno-strict-aliasing", "-w", "-o"]).arg(d.join("p")).arg(d.join("p.c")).arg("-lm").output().expect("hace falta gcc");
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr).lines().take(12).collect::<Vec<_>>().join("\n"));
        let s = std::process::Command::new(d.join("p")).output().unwrap();
        let s = String::from_utf8(s.stdout).unwrap();
        assert_eq!(s.lines().count(), espera.len());
        let mut malas = std::collections::BTreeMap::<&str, (u32, String)>::new();
        for (l, (r, t, texto, a)) in s.lines().zip(&espera) {
            let v = u64::from_str_radix(l, 16).unwrap();
            let nan = |x: u64| match t { Ty::F(32) => f32::from_bits(x as u32).is_nan(), Ty::F(_) => f64::from_bits(x).is_nan(), _ => false };
            // El intérprete da siempre el mismo valor no numérico; el procesador conserva el signo del operando.
            let nan80 = texto.starts_with("real80_se") && *r == 0xffff && v & 0x7fff == 0x7fff;
            if v != *r && !(nan(v) && nan(*r)) && !nan80 {
                malas.entry(texto).or_insert((0, format!("{a:x?}: gcc {v:x}, intérprete {r:x}"))).0 += 1;
            }
        }
        malas.iter().for_each(|(t, (n, e))| println!("{opt} {n} × {t}: {e}"));
        assert!(malas.is_empty(), "{} operaciones distintas", malas.len());
        println!("{opt}: {} evaluaciones iguales", espera.len());
    }
    std::fs::remove_file(d.join("p")).ok();
}
