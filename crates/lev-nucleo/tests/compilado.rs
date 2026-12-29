//! La máquina de C de `maquina.rs`, contra lo que hace de verdad el texto una vez compilado.
//! gcc y Unicorn solo hacen de juez: Leviathan no los usa.
//! 1. Árboles al azar que mezclan tipos sin conversiones escritas, compilados y ejecutados.
//! 2. C recuperado de programas, compilado y ejecutado en un emulador con la misma memoria y las mismas respuestas a
//!    las llamadas. LEV_PROGRAMAS: programas separados por `:`, además de la muestra propia; LEV_SOLO.
#![cfg(all(target_arch = "x86_64", unix))]
mod comun;
use comun::Prog;
use lev_nucleo::{c::*, convenio::Arq, emular::Memoria, func::*, generar::{generar, Nombres}, ir::*, programa::*, verificar::Imagen};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::process::Command;
// Unicorn necesita libatomic para la comparación de 16 bytes.
#[link(name = "atomic")]
unsafe extern "C" {}
use unicorn_engine::{Arch, HookType, Mode, Prot, RegisterX86 as X, Unicorn};

fn mez(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
fn carpeta(n: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{n}_{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

// ---- 1. Árboles al azar ----

struct Nada;
impl Memoria for Nada {
    fn leer(&mut self, _: u64, _: u8) -> Option<u64> { None }
    fn escribir(&mut self, _: u64, _: u8, _: u64) -> Option<()> { None }
}
impl Mundo for Nada {
    fn base_marco(&self) -> u64 { 0 }
    fn llamar(&mut self, _: &Dest, _: u64, _: &[(u64, Ty)]) -> Option<Option<(u64, u64, u64)>> { None }
}
const TIPOS: [Ty; 11] = [Ty::Bool, Ty::I(8), Ty::I(16), Ty::I(32), Ty::I(64), Ty::N(8), Ty::N(16), Ty::N(32), Ty::N(64), Ty::F(32), Ty::F(64)];
fn es_f(t: Ty) -> bool { matches!(t, Ty::F(_)) }
struct Gen { z: u64, vars: Vec<(String, Ty)> }
impl Gen {
    fn n(&mut self, m: u64) -> u64 { self.z = self.z.wrapping_add(1); mez(self.z) % m }
    fn ty(&mut self) -> Ty { TIPOS[self.n(11) as usize] }
    fn c(&self, e: &E) -> Ty { tipo_de(e, &|n| self.vars.iter().find(|v| v.0 == n).map(|v| v.1)) }
    fn num(&mut self, t: Ty) -> E {
        let z = self.n(u64::MAX);
        match t {
            Ty::F(w) => { let x = (z as i16 as f64) / 8.0; E::Num(if w == 32 { (x as f32).to_bits() as u64 } else { x.to_bits() }, t) }
            Ty::Bool => E::Num(z & 1, t),
            _ => E::Num(masc(t.bits()) & [z & 7, z >> 8, (z >> 8 & 15).wrapping_neg(), 1 << (z >> 8 & 63), 0x9e, 0xffff_ffff][(z % 6) as usize], t),
        }
    }
    /// Una expresión cualquiera que compile: los operandos tienen el tipo que salga, y C hará lo suyo.
    fn exp(&mut self, p: u32) -> E {
        if p == 0 || self.n(6) == 0 {
            if self.n(4) == 0 { let t = self.ty(); return self.num(t) }
            let k = self.n(self.vars.len() as u64) as usize;
            let (n, t) = self.vars[k].clone();
            return E::Var(n, t);
        }
        let b = Box::new;
        let (x, y) = (self.exp(p - 1), self.exp(p - 1));
        let (tx, ty) = (self.c(&x), self.c(&y));
        let fl = es_f(tx) || es_f(ty);
        // Tipo que quien escribe el árbol cree tener: solo cambia cómo se anota.
        let t = comun(tx, ty);
        match self.n(14) {
            0 | 1 => { let t = self.ty(); E::Cast(t, b(x)) }
            2 if es_f(tx) => E::Bits(Ty::N(tx.bits()), b(x)),
            2 => E::Cast(Ty::I(tx.bits().max(8)), b(x)),
            3 if !es_f(tx) => E::Un([U::Not, U::Neg][self.n(2) as usize], promueve(tx), b(x)),
            3 => E::Un(U::Neg, tx, b(x)),
            4 => E::Un(U::Not, Ty::Bool, b(x)),
            5 => E::Bin([B::And, B::Or, B::Xor][self.n(3) as usize], Ty::Bool, b(E::Un(U::Not, Ty::Bool, b(x))), b(E::Un(U::Not, Ty::Bool, b(y)))),
            6 => { let c = self.exp(p - 1); E::Si(b(c), b(x), b(y)) }
            7 | 8 if fl => E::Bin([B::FAdd, B::FSub, B::FMul][self.n(3) as usize], t, b(x), b(y)),
            7 | 8 => E::Bin([B::Add, B::Sub, B::Mul, B::And, B::Or, B::Xor][self.n(6) as usize], t, b(x), b(y)),
            9 => E::Bin(if fl { B::FLt } else if matches!(t, Ty::I(_)) { B::Slt } else { B::Ult }, t, b(x), b(y)),
            10 => E::Bin(if fl { B::FEq } else { B::Eq }, t, b(x), b(y)),
            11 if !fl => { let k = self.n(promueve(tx).bits() as u64); E::Bin([B::Shl, B::Shr, B::Sar][self.n(3) as usize], promueve(tx), b(x), b(E::Num(k, Ty::N(8)))) }
            12 if !fl => E::Div { resto: self.n(2) == 0, t, a: b(x), b: b(y) },
            _ => { let t = [8, 16, 32, 64][self.n(4) as usize]; match self.n(5) {
                0 => E::Un(U::AInt, Ty::I(t), b(x)),
                1 => E::Un(U::Popcnt, Ty::N(t), b(x)),
                2 => E::Bin(B::MulHS, Ty::I(t), b(x), b(y)),
                3 => E::Bin(B::MulHU, Ty::N(t), b(x), b(y)),
                _ => E::Rotl(Ty::N(t), b(x), b(y)),
            } }
        }
    }
    fn asigna(&mut self, p: u32) -> S {
        let k = self.n(self.vars.len() as u64) as usize;
        let (n, t) = self.vars[k].clone();
        S::Asigna(n, t, self.exp(p), 0)
    }
    fn lista(&mut self, p: u32, bucle: bool) -> Vec<S> {
        let n = 1 + self.n(3);
        let mut v: Vec<S> = vec![];
        for _ in 0..n {
            let s = match self.n(6) {
                0 if p > 0 => S::Si(self.exp(2), self.lista(p - 1, bucle), if self.n(2) == 0 { vec![] } else { self.lista(p - 1, bucle) }),
                1 if p > 0 => {
                    let e = loop { let e = self.exp(1); if !es_f(self.c(&e)) && self.c(&e) == promueve(tipo(&e)) || matches!(e, E::Var(_, t) if !es_f(t) && t != Ty::Bool) { break e } };
                    let m = masc(tipo(&e).bits());
                    let mut ks: Vec<u64> = [0, 1, 3, 0x9e, 0xfe, 0x8001, 0xffff_fffe].into_iter().map(|k| k & m).collect();
                    ks.sort_unstable();
                    ks.dedup();
                    S::Conmuta(e, ks.chunks(2).map(|k| { let mut b = self.lista(p - 1, false); if self.n(3) > 0 { b.push(S::Rompe) } (k.to_vec(), b) }).collect(), self.lista(p - 1, false))
                }
                2 if bucle => { v.push(S::Si(self.exp(1), vec![if self.n(2) == 0 { S::Rompe } else { S::Continua }], vec![])); continue }
                _ => self.asigna(3),
            };
            v.push(s);
        }
        v
    }
}
fn al_azar(k: u64) -> FuncionC {
    let mut g = Gen { z: mez(k) << 20, vars: vec![] };
    let params: Vec<_> = (0..4).map(|i| (format!("p{i}"), g.ty())).collect();
    g.vars = params.clone();
    let (mut vars, mut cuerpo) = (vec![], vec![]);
    for i in 0..3 {
        let v = (format!("v{i}"), g.ty());
        let e = g.exp(3);
        cuerpo.push(S::Asigna(v.0.clone(), v.1, e, 0));
        g.vars.push(v.clone());
        vars.push(v);
    }
    cuerpo.extend(g.lista(2, false));
    let i = ("i".to_string(), Ty::I(32));
    let iv = || Box::new(E::Var("i".into(), Ty::I(32)));
    let mas = S::Asigna("i".into(), Ty::I(32), E::Bin(B::Add, Ty::I(32), iv(), Box::new(E::Num(1, Ty::I(32)))), 0);
    let b = g.lista(1, true);
    vars.push(i);
    cuerpo.push(S::Para(Box::new(S::Asigna("i".into(), Ty::I(32), E::Num(0, Ty::I(32)), 0)), E::Bin(B::Slt, Ty::I(32), iv(), Box::new(E::Num(3, Ty::I(32)))), Box::new(mas), b));
    let ret = g.ty();
    let e = g.exp(3);
    cuerpo.push(S::Retorna(Some(e)));
    FuncionC { nombre: format!("f{k}"), ret: Some(ret), par: false, largo: false, variadica: false, params, vars, marco: None, registros: vec![], punteros: vec![], cuerpo }
}
#[test]
fn las_conversiones_son_las_del_compilador() {
    const FUNCIONES: u64 = 4000;
    let mut fs = vec![];
    let (mut indefinidas, mut parejas) = (0, 0);
    for k in 0..FUNCIONES {
        let f = al_azar(k);
        let mut g = Gen { z: mez(k ^ 77) << 20, vars: vec![] };
        let mut casos = vec![];
        for _ in 0..60 {
            let a: Vec<u64> = f.params.iter().map(|p| if let E::Num(v, _) = g.num(p.1) { v } else { 0 }).collect();
            match ejecutar(&f, &a, &|_| 0, &mut Nada, 10_000) {
                FinC::Retorna(Some(r)) => casos.push((a, r)),
                FinC::Indefinido => indefinidas += 1,
                x => panic!("{x:?}\n{}", f.escribir()),
            }
        }
        parejas += casos.len();
        fs.push((f, casos));
    }
    let d = carpeta("arboles");
    let mal: Vec<String> = fs.par_chunks(100).enumerate().flat_map_iter(|(i, fs)| {
        let mut t = format!("{PRELUDIO}\nint printf(const char *, ...);\n");
        let mut m = String::new();
        for (f, casos) in fs {
            t += &format!("__attribute__((noipa)) {}", f.escribir());
            m += &format!("static void g{}(void)\n{{\n", f.nombre);
            for (a, _) in casos {
                let a: Vec<_> = a.iter().zip(&f.params).map(|(v, p)| match p.1 { Ty::F(32) => format!("bits_float(0x{v:x}u)"), Ty::F(_) => format!("bits_double(0x{v:x}ull)"), t => format!("({})0x{v:x}ull", t.nombre()) }).collect();
                let c = format!("{}({})", f.nombre, a.join(", "));
                let c = match f.ret.unwrap() { Ty::F(32) => format!("float_bits({c})"), Ty::F(_) => format!("double_bits({c})"), Ty::Bool => c, t => format!("(uint{}_t){c}", t.bits()) };
                m += &format!("    printf(\"%llx\\n\", (unsigned long long){c});\n");
            }
            m += "}\n";
        }
        t += &m;
        t += &format!("int main(void)\n{{\n{}    return 0;\n}}\n", fs.iter().map(|f| format!("    g{}();\n", f.0.nombre)).collect::<String>());
        let c = d.join(format!("{i}.c"));
        std::fs::write(&c, t).unwrap();
        let mut mal = vec![];
        for opt in ["-O0", "-O2"] {
            let x = d.join(format!("{i}{opt}"));
            let o = Command::new("gcc").args(["-std=gnu17", "-fwrapv", "-fno-strict-aliasing", "-ffp-contract=off", "-w", opt, "-o"]).arg(&x).arg(&c).arg("-lm").output().expect("hace falta gcc");
            assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr).lines().take(12).collect::<Vec<_>>().join("\n"));
            let s = String::from_utf8(Command::new(&x).output().unwrap().stdout).unwrap();
            let mut l = s.lines().map(|l| u64::from_str_radix(l, 16).unwrap());
            for (f, casos) in fs {
                let mut dice = false;
                for (a, r) in casos {
                    let v = l.next().expect("el programa se detuvo antes de tiempo");
                    let nan = |x: u64| match f.ret { Some(Ty::F(32)) => f32::from_bits(x as u32).is_nan(), Some(Ty::F(_)) => f64::from_bits(x).is_nan(), _ => false };
                    if v != *r && !(nan(v) && nan(*r)) && !dice {
                        dice = true;
                        mal.push(format!("{opt} {a:x?}: gcc {v:x}, máquina {r:x}\n{}", f.escribir()));
                    }
                }
            }
        }
        mal
    }).collect();
    println!("{parejas} ejecuciones con valor y {indefinidas} sin definir, en {FUNCIONES} funciones");
    assert!(parejas > 40_000, "casi todo es indefinido: {parejas}");
    assert!(mal.is_empty(), "{} funciones distintas; las primeras:\n{}", mal.len(), mal.iter().take(3).cloned().collect::<Vec<_>>().join("\n"));
    std::fs::remove_dir_all(&d).ok();
}

// ---- 2. C recuperado de programas ----

const VUELTA: u64 = 0x6f00_0000_0000;
const PILA: u64 = 0x7000_0000_0000;
const DATOS: u64 = 0x2000_0000_0000;
const TEXTO: u64 = 0x6a00_0000_0000;
fn valor(z: u64) -> u64 {
    match z % 10 {
        0..=3 => DATOS + (z >> 8 & 0xf_fff8),
        4 | 5 => z >> 20 & 15,
        6 => 0,
        7 => [u64::MAX, 1 << 31, 1 << 63, 0x7fff_ffff, 0xffff_ffff, 1.5f64.to_bits(), 2.0f32.to_bits() as u64, 0x80][(z >> 20 & 7) as usize],
        8 => z >> 32,
        _ => mez(z),
    }
}
fn doble(z: u64) -> u64 { match z % 4 { 0 => 0, 1 => ((z >> 8) as i32 as f64 / 256.0).to_bits(), 2 => ((z >> 8) as i16 as f32 / 8.0).to_bits() as u64, _ => ((z >> 8) as i16 as f64).to_bits() } }
fn inicial(p: &Prog, s: u64, d: u64) -> u8 {
    p.byte(d).unwrap_or_else(|| (valor(mez(s ^ d >> 3)) >> (8 * (d & 7))) as u8)
}
/// Lo que la máquina de C dice que hace la función con una entrada.
struct Llamada { d: u64, args: Vec<(u64, Ty)>, puntero: bool, resp: (u64, u64, u64) }
struct Modelo<'a> { p: &'a Prog, s: u64, mem: BTreeMap<u64, u8>, ll: Vec<Llamada>, imposible: bool }
impl Memoria for Modelo<'_> {
    fn leer(&mut self, d: u64, n: u8) -> Option<u64> {
        if !(0x1000..(1 << 47) - 64).contains(&d) || (TEXTO - (1 << 24)..PILA + 0x10000).contains(&d) { self.imposible = true; return None }
        Some((0..n as u64).fold(0, |a, k| a | (self.mem.get(&(d + k)).copied().unwrap_or_else(|| inicial(self.p, self.s, d + k)) as u64) << (8 * k)))
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        self.leer(d, n)?;
        (0..n as u64).for_each(|k| { self.mem.insert(d + k, (v >> (8 * k)) as u8); });
        Some(())
    }
}
impl Mundo for Modelo<'_> {
    fn base_marco(&self) -> u64 { 0 }
    fn llamar(&mut self, a: &Dest, d: u64, args: &[(u64, Ty)]) -> Option<Option<(u64, u64, u64)>> {
        let z = mez(self.s ^ (self.ll.len() as u64) << 32 ^ 5);
        let resp = (valor(z), doble(mez(z)), valor(mez(z ^ 9)));
        if !(0x1000..(1 << 47) - 64).contains(&d) || self.ll.len() > 60 { self.imposible = true; return None }
        self.ll.push(Llamada { d, args: args.to_vec(), puntero: matches!(a, Dest::Puntero(_)), resp });
        Some(Some(resp))
    }
}
fn en_e(e: &mut E, f: &mut dyn FnMut(&mut E)) {
    f(e);
    match e {
        E::Cast(_, a) | E::Bits(_, a) | E::Un(_, _, a) | E::Mem(_, a) | E::Campo { base: a, .. } | E::Apunta(a, _) => en_e(a, f),
        E::Bin(_, _, a, b) | E::Div { a, b, .. } | E::Rotl(_, a, b) | E::Indice { base: a, i: b, .. } => { en_e(a, f); en_e(b, f) }
        E::DivLarga { hi, lo, b, .. } => { en_e(hi, f); en_e(lo, f); en_e(b, f) }
        E::Si(a, b, c) => { en_e(a, f); en_e(b, f); en_e(c, f) }
        E::Fma(_, v) => v.iter_mut().for_each(|x| en_e(x, f)),
        E::X87(_, _, _, v) => v.iter_mut().for_each(|x| en_e(x, f)),
        E::Var(..) | E::Num(..) | E::Marco(_) | E::Entrada(_) | E::Dato(..) => {}
    }
}
fn en_s(v: &mut [S], f: &mut dyn FnMut(&mut E), g: &mut dyn FnMut(&Dest)) {
    for s in v {
        match s {
            S::Asigna(_, _, e, _) | S::Retorna(Some(e)) => en_e(e, f),
            S::Guarda(_, a, b, _) | S::RetornaPar(a, b) => { en_e(a, f); en_e(b, f) }
            S::Llama { a, args, .. } => { g(a); if let Dest::Puntero(e) = a { en_e(e, f) } args.iter_mut().for_each(|e| en_e(e, f)) }
            S::Si(c, a, b) => { en_e(c, f); en_s(a, f, g); en_s(b, f, g) }
            S::Mientras(c, b) | S::Hasta(b, c) => { en_e(c, f); en_s(b, f, g) }
            S::Bucle(b) => en_s(b, f, g),
            S::Para(i, c, p, b) => { en_s(std::slice::from_mut(i), f, g); en_e(c, f); en_s(std::slice::from_mut(p), f, g); en_s(b, f, g) }
            S::Conmuta(e, cs, d) => { en_e(e, f); cs.iter_mut().for_each(|c| en_s(&mut c.1, f, g)); en_s(d, f, g) }
            _ => {}
        }
    }
}
type Tipos = Option<Vec<Ty>>;
struct Compilada { secc: Vec<(u64, Vec<u8>)>, entrada: u64, protos: BTreeMap<u64, Tipos> }
/// Compila la función sola; lo que llama son direcciones con el prototipo que se escribiría en el programa.
fn compila(p: &Prog, c: &FuncionC, todas: &BTreeMap<u64, (String, Tipos)>, d: &Path, k: usize) -> Option<Compilada> {
    let mut destinos: BTreeMap<String, (u64, bool)> = BTreeMap::new();
    en_s(&mut c.clone().cuerpo, &mut |_| {}, &mut |a| match a { Dest::Func(d, n) => { destinos.insert(n.clone(), (*d, false)); } Dest::Ranura(d, n) => { destinos.insert(n.clone(), (*d, true)); } _ => {} });
    let mut t = format!("{PRELUDIO}\n");
    let mut protos = BTreeMap::new();
    for (n, (d, ranura)) in destinos {
        let firma = || if ranura { Entorno::importada(p, d) } else { p.firma(d) };
        let (texto, tipos) = match todas.get(&d).filter(|_| !ranura) {
            Some(x) => x.clone(),
            None => {
                let f = firma().unwrap_or(Firma { nombre: n.clone(), params: vec![], ret: Ret::Desconocido, variadica: true, no_vuelve: false, modifica: None, limpia: 0 });
                let tipos = f.params.iter().map(|(l, w)| if matches!(l, Lugar::Flotante(_)) { Ty::F(*w) } else { Ty::N((*w).max(8)) }).collect();
                (f.declaracion() + ";", (!f.variadica).then_some(tipos))
            }
        };
        // `tipo nombre(lista);` pasa a ser un puntero constante a esa dirección.
        let (r, l) = texto.trim_end_matches(';').split_once('(')?;
        let r = r.rsplit_once([' ', '*'])?.0;
        // En una ranura, la dirección está en memoria.
        let v = if ranura { format!("(*(void **)0x{d:x}ull)") } else { format!("((void *)0x{d:x}ull)") };
        t += &format!("typedef {r} tipo_{n}({l};\n#define {n} ((tipo_{n} *){v})\n");
        if !ranura { protos.insert(d, tipos); } else { protos.insert((0..8).fold(0, |a, k| a | (inicial(p, 0, d + k) as u64) << (8 * k)), tipos); }
    }
    // Con otro nombre: si se llama a sí misma, lo hace a través de su dirección, como a las demás.
    let c = FuncionC { nombre: "propia".into(), ..c.clone() };
    t += &c.escribir();
    let (fc, x) = (d.join(format!("{k}.c")), d.join(format!("{k}.elf")));
    std::fs::write(&fc, t).unwrap();
    let o = Command::new("gcc").args(["-std=gnu17", "-fwrapv", "-fno-strict-aliasing", "-Wno-int-conversion", "-w", "-O1", "-msse4.1", "-mpopcnt", "-ffp-contract=off", "-mcmodel=large", "-fno-pic", "-no-pie", "-static", "-nostdlib", "-fno-builtin", "-fno-stack-protector", "-fcf-protection=none", "-fno-asynchronous-unwind-tables"])
        .arg(format!("-Wl,-Ttext-segment=0x{TEXTO:x},--build-id=none,-e,{}", c.nombre)).arg("-o").arg(&x).arg(&fc).output().expect("hace falta gcc");
    if !o.status.success() {
        println!("    no compila {}: {}", c.nombre, String::from_utf8_lossy(&o.stderr).lines().find(|l| l.contains("error") || l.contains("undefined")).unwrap_or("?"));
        return None;
    }
    use object::{Object, ObjectSection};
    let b = std::fs::read(&x).unwrap();
    let o = object::File::parse(&*b).unwrap();
    (std::fs::remove_file(&x).ok(), std::fs::remove_file(&fc).ok());
    Some(Compilada { secc: o.sections().filter(|s| s.address() != 0).map(|s| (s.address(), s.data().unwrap().to_vec())).collect(), entrada: o.entry(), protos })
}
const ENTEROS: [X; 6] = [X::RDI, X::RSI, X::RDX, X::RCX, X::R8, X::R9];
fn xmm(u: &Unicorn<()>, k: usize) -> u64 { u64::from_le_bytes(u.reg_read_long(X::XMM0 as i32 + k as i32).unwrap()[..8].try_into().unwrap()) }
fn pon_xmm(u: &mut Unicorn<()>, k: usize, v: u64) { u.reg_write_long(X::XMM0 as i32 + k as i32, &(v as u128).to_le_bytes()).unwrap() }
/// `Ok(false)`: la entrada no sirve. `Err`: el C compilado hace otra cosa que la máquina.
fn contrasta(p: &Prog, c: &FuncionC, k: &Compilada, s: u64, trabajo: &mut u64) -> Result<bool, String> {
    let args: Vec<u64> = c.params.iter().enumerate().map(|(i, q)| { let z = mez(s ^ (i as u64) << 8); (if es_f(q.1) { doble(z) } else { valor(z) }) & masc(q.1.bits()) }).collect();
    let mut m = Modelo { p, s, mem: BTreeMap::new(), ll: vec![], imposible: false };
    let fin = ejecutar(c, &args, &|_| 0, &mut m, 4_000);
    if m.imposible || matches!(fin, FinC::Limite | FinC::Indefinido) { return Ok(false) }
    let mut u = Unicorn::new_with_data(Arch::X86, Mode::MODE_64, ()).unwrap();
    for (d, v) in &k.secc {
        let (a, b) = (d & !0xfff, (d + v.len() as u64 + 0xfff) & !0xfff);
        (a..b).step_by(0x1000).for_each(|q| { u.mem_map(q, 0x1000, Prot::ALL).ok(); });
        u.mem_write(*d, v).unwrap();
    }
    u.mem_map(PILA - 0x10000, 0x20000, Prot::READ | Prot::WRITE).unwrap();
    // `Prog` no cambia ni se mueve mientras vive el emulador; se copia lo que hace falta de cada página.
    let paginas = std::rc::Rc::new(std::cell::RefCell::new(vec![]));
    let pide = paginas.clone();
    u.add_mem_hook(HookType::MEM_READ_UNMAPPED | HookType::MEM_WRITE_UNMAPPED, 1, 0, move |_, _, d, n, _| { pide.borrow_mut().extend([d >> 12, (d + n as u64 - 1) >> 12]); false }).unwrap();
    let mut z = s;
    for r in [X::RAX, X::RCX, X::RDX, X::RBX, X::RBP, X::RSI, X::RDI, X::R8, X::R9, X::R10, X::R11, X::R12, X::R13, X::R14, X::R15] { z = mez(z); u.reg_write(r, z).unwrap() }
    let (mut i, mut j) = (0, 0);
    // La parte alta de un argumento estrecho no significa nada.
    for (v, q) in args.iter().zip(&c.params) {
        if es_f(q.1) { pon_xmm(&mut u, j, *v); j += 1 } else { z = mez(z); u.reg_write(ENTEROS[i], if q.1 == Ty::Bool { *v } else { v | z & !masc(q.1.bits().max(32)) }).unwrap(); i += 1 }
    }
    u.reg_write(X::RSP, PILA - 8).unwrap();
    u.mem_write(PILA - 8, &VUELTA.to_le_bytes()).unwrap();
    let (mut pc, mut n) = (k.entrada, 0);
    let mut tocadas: Vec<u64> = vec![];
    for _ in 0..20_000 {
        *trabajo += 1;
        let r = u.emu_start(pc, VUELTA, 0, 200_000);
        pc = u.pc_read().unwrap();
        if pc == VUELTA { break }
        let nuevas: Vec<u64> = paginas.borrow_mut().drain(..).collect();
        if !nuevas.is_empty() {
            for q in nuevas {
                let b = q << 12;
                if u.mem_map(b, 0x1000, Prot::READ | Prot::WRITE).is_ok() {
                    u.mem_write(b, &(0..0x1000).map(|i| inicial(p, s, b + i)).collect::<Vec<_>>()).unwrap();
                    tocadas.push(b);
                }
            }
            continue;
        }
        let dentro = k.secc.iter().any(|x| pc >= x.0 && pc < x.0 + x.1.len() as u64);
        if dentro {
            // La trampa del C.
            return if fin == FinC::Trampa && r.is_err() { Ok(true) } else { Err(format!("el compilado se detiene en {pc:x} ({r:?}) y la máquina termina con {fin:x?}")) };
        }
        let l = m.ll.get(n).ok_or_else(|| format!("llamada de más a {pc:x}"))?;
        if l.d != pc { return Err(format!("llamada {n}: a {pc:x} y la máquina dice {:x}", l.d)) }
        let tipos = if l.puntero { None } else { k.protos.get(&pc).cloned().flatten() };
        let sp = u.reg_read(X::RSP).unwrap();
        let lee = |u: &Unicorn<()>, d: u64| { let mut b = [0; 8]; u.mem_read(d, &mut b).unwrap(); u64::from_le_bytes(b) };
        let (mut i, mut j, mut q) = (0, 0, 0);
        // Por puntero, con algún flotante se escriben todos los tipos; si no, solo hay promociones.
        let exacto = l.puntero && l.args.iter().any(|a| es_f(a.1));
        for (a, (v, t)) in l.args.iter().enumerate() {
            let t2 = match &tipos { Some(x) => x[a], None if exacto => *t, None => match *t { Ty::F(_) => Ty::F(64), t => promueve(t) } };
            if !definida(*v, *t, t2) { return Ok(false) }
            let real = if es_f(t2) && j < 8 { j += 1; xmm(&u, j - 1) } else if !es_f(t2) && i < 6 { i += 1; u.reg_read(ENTEROS[i - 1]).unwrap() } else { q += 1; lee(&u, sp + 8 * q) };
            let (real, dice) = (real & masc(t2.bits()), convierte(*v, *t, t2) & masc(t2.bits()));
            if real != dice && !(es_f(t2) && f64::from_bits(convierte(real, t2, Ty::F(64))).is_nan() && f64::from_bits(convierte(dice, t2, Ty::F(64))).is_nan()) {
                return Err(format!("llamada {n} a {pc:x}: el argumento {a} es {real:x} y la máquina dice {dice:x} ({t:?} a {t2:?})"));
            }
        }
        for r in [X::RCX, X::RSI, X::RDI, X::R8, X::R9, X::R10, X::R11] { z = mez(z); u.reg_write(r, z).unwrap() }
        (0..16).for_each(|k| { z = mez(z); pon_xmm(&mut u, k, z) });
        u.reg_write(X::RAX, l.resp.0).unwrap();
        u.reg_write(X::RDX, l.resp.2).unwrap();
        pon_xmm(&mut u, 0, l.resp.1);
        n += 1;
        pc = lee(&u, sp);
        u.reg_write(X::RSP, sp + 8).unwrap();
    }
    if pc != VUELTA { return Ok(false) }
    if n != m.ll.len() { return Err(format!("{n} llamadas y la máquina dice {}", m.ll.len())) }
    let rax = u.reg_read(X::RAX).unwrap();
    match fin {
        FinC::Retorna(Some(v)) => {
            let t = c.ret.unwrap();
            let r = if es_f(t) { xmm(&u, 0) } else { rax } & masc(if t == Ty::Bool { 8 } else { t.bits() });
            let nan = |x: u64| es_f(t) && f64::from_bits(convierte(x, t, Ty::F(64))).is_nan();
            if r != v && !(nan(r) && nan(v)) { return Err(format!("devuelve {r:x} y la máquina dice {v:x}")) }
        }
        FinC::RetornaPar(a, b) if (a, b) != (rax, u.reg_read(X::RDX).unwrap()) => return Err("devuelve otro par".into()),
        FinC::Trampa => return Err("la máquina se detiene y el compilado vuelve".into()),
        _ => {}
    }
    for b in tocadas {
        let mut v = vec![0; 0x1000];
        u.mem_read(b, &mut v).unwrap();
        for (i, x) in v.iter().enumerate() {
            let d = b + i as u64;
            let y = m.mem.get(&d).copied().unwrap_or_else(|| inicial(p, s, d));
            if *x != y { return Err(format!("en {d:x} queda {x:02x} y la máquina dice {y:02x}")) }
        }
    }
    Ok(true)
}
fn programa(ruta: &str) -> (usize, usize, Vec<String>) {
    let p = Prog::abrir(ruta);
    assert!(p.convenio().arq == Arq::X64, "{ruta}: solo x86-64");
    let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
    estabilizar(&p, &dirs, |d| Nombres::funcion(&p, d), &p.firmas, &p.exigidos);
    let fs: Vec<(u64, FuncionC)> = dirs.par_iter().filter_map(|d| {
        let f = construir_seguro(&p, *d).ok()?;
        Some((*d, catch_unwind(AssertUnwindSafe(|| generar(&f, &p))).ok()?.ok()?))
    }).collect();
    let todas = fs.iter().map(|(d, c)| (*d, (c.prototipo(), (!c.variadica).then(|| c.params.iter().map(|p| p.1).collect())))).collect();
    let solo = std::env::var("LEV_SOLO").unwrap_or_default();
    let dir = carpeta(ruta.rsplit('/').next().unwrap());
    let r: Vec<_> = fs.par_iter().enumerate().filter_map(|(k, (d, c))| {
        if !solo.is_empty() && !solo.split(',').any(|s| s == p.func[d]) { return None }
        // Las direcciones del marco y los registros sin definir no son los mismos en uno y en otro.
        let enteros = c.params.iter().filter(|p| !es_f(p.1)).count();
        if c.marco.is_some() || !c.registros.is_empty() || c.variadica || c.largo || enteros > 6 || c.params.len() - enteros > 8 { return None }
        let mut c = c.clone();
        let mut pila = false;
        en_s(&mut c.cuerpo, &mut |e| match e { E::Entrada(_) => pila = true, E::Dato(d, _) => *e = E::Cast(Ty::N(64), Box::new(E::Num(*d, Ty::N(64)))), _ => {} }, &mut |_| {});
        if pila || c.vars.iter().any(|v| v.0.starts_with("indefinido")) { return None }
        let k = compila(&p, &c, &todas, &dir, k)?;
        let (mut buenas, mut trabajo) = (0, 0);
        for s in 0..60u64 {
            match contrasta(&p, &c, &k, mez(d ^ s << 48), &mut trabajo) {
                Ok(b) => buenas += b as usize,
                Err(e) => return Some((buenas, Some(format!("{} (entrada {s}): {e}\n{}", p.func[d], c.escribir())))),
            }
        }
        Some((buenas, None))
    }).collect();
    std::fs::remove_dir_all(&dir).ok();
    (r.iter().filter(|x| x.0 > 0).count(), r.iter().map(|x| x.0).sum(), r.into_iter().filter_map(|x| x.1).collect())
}
#[test]
fn el_c_recuperado_hace_lo_que_dice_la_maquina() {
    let d = carpeta("muestra");
    let mut mal = vec![];
    for o in ["-O0", "-O2"] {
        let x = d.join(format!("mezcla{o}"));
        assert!(Command::new("gcc").args([o, "-fno-inline", "-w", "-fcf-protection=none", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/compilado.c"), "-o"]).arg(&x).status().expect("hace falta gcc").success());
        let (f, n, m) = programa(x.to_str().unwrap());
        println!("muestra {o}: {f} funciones, {n} ejecuciones iguales, {} distintas", m.len());
        assert!(f >= 8 && n > 200, "casi nada se compara");
        mal.extend(m);
    }
    for r in std::env::var("LEV_PROGRAMAS").iter().flat_map(|x| x.split(':')).filter(|x| !x.is_empty()) {
        let (f, n, m) = programa(r);
        println!("{}: {f} funciones, {n} ejecuciones iguales, {} distintas", r.rsplit('/').next().unwrap(), m.len());
        mal.extend(m);
    }
    assert!(mal.is_empty(), "{} funciones distintas:\n{}", mal.len(), mal.iter().take(4).cloned().collect::<Vec<_>>().join("\n"));
}
