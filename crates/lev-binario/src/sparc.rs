//! SPARC (V8 de 32 bits y V9 de 64): recorrido del código y desensamblado. Un salto se recorre con su ranura de retardo, como
//! una sola instrucción de 8 bytes.

use crate::analisis::{Contexto, Flujo, Paso, Pila, Tabla};
use crate::modelo::Binario;
use crate::valores::{Registros, Texto, Valor};

struct Campos {
    op: u32,
    rd: usize,
    op3: u32,
    rs1: usize,
    /// El segundo operando es `i`, no `rs2`.
    inm: bool,
    rs2: usize,
    /// Inmediato de 13 bits con signo.
    i: i64,
}
fn campos(p: u32) -> Campos {
    let c = |b: u32| (p >> b & 31) as usize;
    Campos { op: p >> 30, rd: c(25), op3: p >> 19 & 63, rs1: c(14), inm: p >> 13 & 1 == 1, rs2: c(0), i: (i64::from(p & 0x1fff) << 51) >> 51 }
}
fn cerca(dir: u64, p: u32, bits: u32) -> u64 {
    dir.wrapping_add_signed(i64::from(p) << (64 - bits) >> (62 - bits))
}

fn salta(p: u32) -> bool {
    match p >> 30 {
        0 => matches!(p >> 22 & 7, 1 | 2 | 3 | 5 | 6),
        1 => true,
        2 => matches!(p >> 19 & 63, 0x38 | 0x39),
        _ => false,
    }
}
/// ¿Es un salto incondicional que no ejecuta su ranura?
fn sin_ranura(p: u32) -> bool {
    p >> 30 == 0 && matches!(p >> 22 & 7, 1 | 2 | 5 | 6) && p >> 29 & 1 == 1 && p >> 25 & 7 == 0
}

const SP: usize = 14;
const O7: usize = 15;
/// Puntero de marco.
const FP: usize = 30;
/// Registros que conserva una llamada: g0, g6, g7, sp, los locales y los de entrada.
const FIJOS: u32 = 0xffff_40c1;

/// Registro al que suma la dirección de la llamada `retl; add %o7, %r, %r`.
fn suma_pc(bin: &Binario, d: u64) -> Option<usize> {
    let c = campos(bin.u32(d.wrapping_add(4))?);
    let suma = c.op == 2 && c.op3 == 0 && !c.inm && (c.rs1 == O7 && c.rs2 == c.rd || c.rs1 == c.rd && c.rs2 == O7);
    (bin.u32(d) == Some(0x81c3_e008) && suma && !matches!(c.rd, 0 | SP | O7)).then_some(c.rd)
}

/// Efecto de una instrucción que no salta.
fn corriente(cx: &Contexto, dir: u64, w: u32, x: &mut Paso, r: &mut Registros) {
    let puntero = cx.bin.arquitectura.bytes_puntero() as u8;
    let masc = if puntero == 8 { u64::MAX } else { 0xffff_ffff };
    let c = campos(w);
    let val = |r: &Registros, n: usize| if n == 0 { Some(Valor::Const(0)) } else { r.val(n) };
    let (a, b) = (val(r, c.rs1), if c.inm { Some(Valor::Const(c.i as u64 & masc)) } else { val(r, c.rs2) });
    let entero = |v: Option<Valor>| if let Some(Valor::Const(v)) = v { Some(v) } else { None };
    let (mut nuevo, mut destino) = (None, Some(c.rd));
    // Lo que se suma a `sp`, si es una constante.
    let mut suma_sp = None;
    let mut alto = false;
    match c.op {
        0 if w >> 22 & 7 == 4 => { nuevo = Some(Valor::Const(u64::from(w << 10))); alto = true }
        0 => { x.flujo = if w >> 22 & 7 == 0 && w != 0 { Flujo::Fin } else { Flujo::Invalida }; return }
        2 => match c.op3 {
            0x00 | 0x02 if c.op3 == 0 || c.rs1 == 0 || c.inm && c.i == 0 => {
                nuevo = r.suma(a, b);
                // El primer paso de una dirección no se toma por ella si se le suma otra cosa.
                if c.rs1 == SP { suma_sp = b }
            }
            0x02 => nuevo = entero(a).zip(entero(b)).map(|(a, b)| Valor::Const(a | b)),
            0x03 => nuevo = entero(a).zip(entero(b)).map(|(a, b)| Valor::Const((a ^ b) & masc)),
            // El código de V9 independiente de la posición llega a sus tablas restando de la GOT.
            0x04 => {
                let menos = entero(b).map(|k| Valor::Const(k.wrapping_neg() & masc));
                if menos.is_some() { nuevo = r.suma(a, menos) }
                if c.rs1 == SP { suma_sp = menos }
            }
            // `subcc indice, n, %g0`: la comprobación de límites de una tabla.
            0x14 => { if c.rd == 0 && c.inm { r.cota = u32::try_from(c.i).ok().map(|k| k + 1) } }
            0x25 if c.inm && w >> 12 & 1 == 0 => nuevo = match a {
                Some(Valor::Carga { tabla, ancho, signo }) => Some(Valor::Destino { tabla, ancho, signo, desp: c.rs2 as u8, base: 0 }),
                Some(Valor::Const(v)) => Some(Valor::Const(v << c.rs2 & masc)),
                _ => None,
            },
            // `sra` por 0 extiende el signo de lo leído.
            0x27 if c.inm && c.rs2 == 0 => nuevo = a,
            0x00..=0x1f | 0x20..=0x27 | 0x2c | 0x2d | 0x2e | 0x2f => {}
            0x28 if c.rs1 == 15 => destino = None,
            // Dirección actual.
            0x28 => if c.rs1 == 5 { nuevo = Some(Valor::Const(dir)) },
            0x29 | 0x2a | 0x31..=0x33 | 0x3e => { x.rara = true; destino = None }
            0x2b | 0x30 | 0x3b => destino = None,
            0x34..=0x37 => destino = None,
            0x3a => { destino = None; if w >> 25 & 15 == 8 { x.flujo = if c.inm && matches!(c.i & 0x7f, 1 | 5) { Flujo::Fin } else { Flujo::Sigue } } }
            0x3c => {
                // Ventana nueva: los de salida pasan a ser los de entrada.
                let s = r.suma(a, b);
                let salen: Vec<_> = (8..16).map(|n| r.val(n)).collect();
                (8..32).for_each(|n| r.pon(n, if n < 24 { None } else { salen[n - 24] }));
                x.pila = match entero(b) {
                    Some(k) if c.rd == SP && c.rs1 == SP => Pila::Mueve(-(if puntero == 8 { k as i64 } else { (k as i32).into() })),
                    _ => Pila::Desconocida,
                };
                if c.rd != SP && c.rd != 0 { r.pon(c.rd, s) }
                return;
            }
            0x3d => {
                let s = r.suma(a, b);
                let entran: Vec<_> = (24..32).map(|n| r.val(n)).collect();
                (8..32).for_each(|n| r.pon(n, if n < 16 { entran[n - 8] } else { None }));
                if c.rd != 0 { r.pon(c.rd, s) }
                x.pila = Pila::Cierra;
                return;
            }
            _ => { x.flujo = Flujo::Invalida; return }
        },
        _ => match c.op3 {
            0x00..=0x03 | 0x08..=0x0b => {
                let ancho = match c.op3 { 0 | 8 => 4, 1 | 9 => 1, 2 | 10 => 2, 0x0b => 8, _ => 0 };
                if ancho != 0 { nuevo = r.lee(cx, r.suma(a, b), 0, ancho, c.op3 >= 8) }
                if ancho == puntero && c.rs1 == FP && c.inm { nuevo = r.guardado(c.i) }
                if c.op3 == 3 { r.pon(c.rd | 1, None) }
            }
            // Lo que se guarda en el marco: la dirección de la GOT se repone de ahí.
            0x04 | 0x0e if (c.op3 == 0x0e) == (puntero == 8) && c.rs1 == FP && c.inm => { r.guarda(c.i, c.rd); destino = None }
            0x10..=0x13 | 0x18..=0x1b | 0x0d | 0x0f | 0x1d | 0x1f | 0x3c | 0x3e => {}
            0x04..=0x07 | 0x0e | 0x14..=0x17 | 0x1e | 0x20..=0x27 | 0x2d | 0x30..=0x37 | 0x3d => destino = None,
            _ => { x.flujo = Flujo::Invalida; return }
        },
    }
    if let Some(d) = destino.filter(|d| *d != 0) {
        if d == SP {
            x.pila = match entero(suma_sp) { Some(k) => Pila::Mueve(-(if puntero == 8 { k as i64 } else { (k as i32).into() })), _ => Pila::Desconocida };
        }
        // Mientras solo está la mitad alta, no se cita nada.
        r.altos = r.altos & !(1 << d) | u32::from(alto) << d;
        if let (Some(Valor::Const(v)), false) = (nuevo, alto) {
            x.cita = Some(v);
        }
        r.pon(d, nuevo);
    }
}

pub(crate) fn paso(cx: &Contexto, dir: u64, r: &mut Registros, tablas: &mut Vec<Tabla>) -> Paso {
    let mut x = Paso { largo: 4, ..Default::default() };
    let x64 = cx.bin.arquitectura.bytes_puntero() == 8;
    let masc = if x64 { u64::MAX } else { 0xffff_ffff };
    let Some(w) = cx.bin.u32(dir).filter(|w| *w != 0 && dir.is_multiple_of(4)) else { x.flujo = Flujo::Invalida; return x };
    let c = campos(w);
    if !salta(w) {
        corriente(cx, dir, w, &mut x, r);
        return x;
    }
    let destino = match (c.op, w >> 22 & 7) {
        (0, 1 | 5) => cerca(dir, w & 0x7_ffff, 19),
        (0, 3) => cerca(dir, w >> 6 & 0xc000 | w & 0x3fff, 16),
        (0, _) => cerca(dir, w & 0x3f_ffff, 22),
        _ => cerca(dir, w & 0x3fff_ffff, 30),
    } & masc;
    let nunca = c.op == 0 && w >> 22 & 7 != 3 && w >> 25 & 15 == 0;
    if sin_ranura(w) {
        x.flujo = Flujo::Salto(if nunca { dir.wrapping_add(8) } else { destino });
        return x;
    }
    x.largo = 8;
    let Some(ranura) = cx.bin.u32(dir.wrapping_add(4)).filter(|s| *s != 0 && !salta(*s)) else { x.flujo = Flujo::Invalida; return x };
    let val = |r: &Registros, n: usize| if n == 0 { Some(Valor::Const(0)) } else { r.val(n) };
    let registro = if c.op == 2 { r.suma(val(r, c.rs1), if c.inm { Some(Valor::Const(c.i as u64 & masc)) } else { val(r, c.rs2) }) } else { None };
    // Un salto a la suma de una constante y algo desconocido no lleva a una tabla.
    let mut llama = false;
    let flujo = match c.op {
        0 if nunca => Flujo::Sigue,
        0 if w >> 22 & 7 != 3 && w >> 25 & 15 == 8 => Flujo::Salto(destino),
        0 => Flujo::Condicional(destino),
        1 => { llama = true; Flujo::Llamada(destino) }
        _ if c.rd == O7 && c.op3 == 0x38 => { llama = true; r.llama(cx, registro) }
        _ if matches!(c.rs1, O7 | 31) && c.inm && matches!(c.i, 8 | 12) => Flujo::Retorno,
        _ => r.salta(cx, registro, tablas),
    };
    if llama { r.pon(O7, None) }
    corriente(cx, dir.wrapping_add(4), ranura, &mut x, r);
    if x.flujo == Flujo::Invalida { return x }
    x.flujo = flujo;
    if !llama { return x }
    let s = campos(ranura);
    if s.op == 2 && (s.op3 == 0x3d || s.rd == O7 && !matches!(s.op3, 0x34..=0x37)) {
        // La ranura repone la dirección de vuelta: no se vuelve aquí.
        x.flujo = match x.flujo {
            Flujo::Llamada(d) => { x.cola = true; Flujo::Salto(d) }
            Flujo::LlamadaRanura(d) => Flujo::SaltoRanura(d),
            _ => { x.retorna = true; Flujo::Fin }
        };
        return x;
    }
    if x.flujo == Flujo::Llamada(dir.wrapping_add(8)) {
        // Llamar a lo que sigue solo sirve para conocer la dirección.
        x.flujo = Flujo::Sigue;
        r.pon(O7, Some(Valor::Const(dir)));
        return x;
    }
    if let (Flujo::Llamada(d), Some(n)) = (x.flujo, if c.op == 1 { suma_pc(cx.bin, destino) } else { None }) {
        debug_assert_eq!(d, destino);
        let v = r.suma(r.val(n), Some(Valor::Const(dir)));
        r.llamada(1 << O7);
        if let (None, Some(Valor::Const(v))) = (r.got, v) { r.got = Some(v) }
        r.pon(n, v);
        return x;
    }
    // Tras una llamada que devuelve una estructura va su tamaño, y se vuelve detrás de él.
    if !x64 && cx.bin.u32(dir.wrapping_add(8)).is_some_and(|p| p >> 22 == 0 && p != 0) { x.largo = 12 }
    r.llamada(!FIJOS);
    x
}

/// Bytes de relleno entre funciones que empiezan en `b`: `nop`, ceros y el salto con el que el ensamblador pasa por encima.
pub(crate) fn relleno(b: &[u8]) -> usize {
    let w = |k: usize| b.get(4 * k..4 * k + 4).map(|x| u32::from_be_bytes([x[0], x[1], x[2], x[3]]));
    match w(0) {
        Some(0 | 0x0100_0000) => 4,
        Some(p) if sin_ranura(p) && p >> 25 & 15 == 8 && matches!(p >> 22 & 7, 1 | 2) => {
            let n = (p & 0x7_ffff) as usize;
            if (2..=16).contains(&n) && (1..n).all(|k| w(k) == Some(0x0100_0000)) { 4 * n } else { 0 }
        }
        _ => 0,
    }
}

const X: [&str; 32] = [
    "%g0", "%g1", "%g2", "%g3", "%g4", "%g5", "%g6", "%g7", "%o0", "%o1", "%o2", "%o3", "%o4", "%o5", "%sp", "%o7", "%l0", "%l1", "%l2", "%l3", "%l4", "%l5", "%l6", "%l7", "%i0", "%i1", "%i2", "%i3", "%i4", "%i5", "%fp", "%i7",
];
const ICC: [&str; 16] = ["n", "e", "le", "l", "leu", "cs", "neg", "vs", "a", "ne", "g", "ge", "gu", "cc", "pos", "vc"];
const FCC: [&str; 16] = ["n", "ne", "lg", "ul", "l", "ug", "g", "u", "a", "e", "ue", "ge", "uge", "le", "ule", "o"];
const RCC: [&str; 8] = ["", "z", "lez", "lz", "", "nz", "gz", "gez"];

/// Desensambla una instrucción; lo que no se reconoce queda como `.word`.
pub fn texto(dir: u64, p: u32, x64: bool) -> Texto {
    let suelta = || Texto { nemonico: ".WORD".into(), operandos: format!("0x{p:08x}"), ..Default::default() };
    nombre(dir, p, x64).map_or_else(suelta, |(n, operandos, destino)| {
        let c = campos(p);
        Texto { nemonico: n.to_uppercase(), operandos, destino, termina_bloque: salta(p) && c.op != 1 && !(c.op == 2 && c.op3 == 0x38 && c.rd == O7) }
    })
}
fn hexa(v: i64) -> String {
    if v < 0 { format!("-0x{:x}", v.unsigned_abs()) } else if v < 10 { v.to_string() } else { format!("0x{v:x}") }
}
type Nombre = Option<(String, String, Option<u64>)>;
fn nombre(dir: u64, p: u32, x64: bool) -> Nombre {
    let c = campos(p);
    let t = |n: &str, o: String| Some((n.to_string(), o, None));
    let (rd, rs1) = (X[c.rd], X[c.rs1]);
    let op2 = || if c.inm { hexa(c.i) } else { X[c.rs2].to_string() };
    let masc = if x64 { u64::MAX } else { 0xffff_ffff };
    let suma = || match (c.inm, c.rs1, c.rs2, c.i) {
        (true, 0, ..) => hexa(c.i),
        (true, _, _, 0) | (false, _, 0, _) => rs1.to_string(),
        (true, _, _, i) if i < 0 => format!("{rs1}-{}", hexa(-i)),
        _ => format!("{rs1}+{}", op2()),
    };
    match c.op {
        0 => {
            let cual = p >> 22 & 7;
            let cond = (p >> 25 & 15) as usize;
            let anula = if p >> 29 & 1 == 1 { ",a" } else { "" };
            let rama = |n: String, o: &str, d: u64| {
                let d = d & masc;
                Some((n, format!("{o}{}0x{d:x}", if o.is_empty() { "" } else { ", " }), Some(d)))
            };
            match cual {
                0 => t("unimp", format!("0x{:x}", p & 0x3f_ffff)),
                1 => rama(format!("b{}{anula}", ICC[cond]), if p >> 20 & 3 == 2 { "%xcc" } else { "%icc" }, cerca(dir, p & 0x7_ffff, 19)),
                2 => rama(format!("b{}{anula}", ICC[cond]), "", cerca(dir, p & 0x3f_ffff, 22)),
                3 if cond & 3 != 0 && cond < 8 => rama(format!("br{}{anula}", RCC[cond]), rs1, cerca(dir, p >> 6 & 0xc000 | p & 0x3fff, 16)),
                4 if p == 0x0100_0000 => t("nop", String::new()),
                4 => t("sethi", format!("%hi(0x{:x}), {rd}", p << 10)),
                5 => rama(format!("fb{}{anula}", FCC[cond]), &format!("%fcc{}", p >> 20 & 3), cerca(dir, p & 0x7_ffff, 19)),
                6 => rama(format!("fb{}{anula}", FCC[cond]), "", cerca(dir, p & 0x3f_ffff, 22)),
                _ => None,
            }
        }
        1 => { let d = cerca(dir, p & 0x3fff_ffff, 30) & masc; Some(("call".into(), format!("0x{d:x}"), Some(d))) }
        2 => {
            let tres = |n: &str| t(n, format!("{rs1}, {}, {rd}", op2()));
            match c.op3 {
                0x02 if c.rs1 == 0 => t("mov", format!("{}, {rd}", op2())),
                0x14 if c.rd == 0 => t("cmp", format!("{rs1}, {}", op2())),
                0x25..=0x27 => {
                    let (n, k) = (["sll", "srl", "sra"][c.op3 as usize - 0x25], p & 0x3f);
                    let (n, k) = if p >> 12 & 1 == 1 { (format!("{n}x"), k) } else { (n.into(), k & 31) };
                    t(&n, format!("{rs1}, {}, {rd}", if c.inm { k.to_string() } else { X[c.rs2].into() }))
                }
                0x00..=0x1f if !matches!(c.op3, 0x19 | 0x1d) => {
                    let n = ["add", "and", "or", "xor", "sub", "andn", "orn", "xnor", "addx", "mulx", "umul", "smul", "subx", "udivx", "udiv", "sdiv"][c.op3 as usize & 15];
                    tres(&if c.op3 & 16 != 0 { format!("{n}cc") } else { n.into() })
                }
                0x20..=0x24 => tres(["taddcc", "tsubcc", "taddcctv", "tsubcctv", "mulscc"][c.op3 as usize - 0x20]),
                0x28 if c.rs1 == 15 => t("membar", format!("0x{:x}", p & 0x7f)),
                0x28 => t("rd", format!("{}, {rd}", estado(c.rs1))),
                0x2b => t("flushw", String::new()),
                0x2c => {
                    let (cc, k) = (p >> 11 & 3, (p >> 14 & 15) as usize);
                    let v = if c.inm { hexa((i64::from(p & 0x7ff) << 53) >> 53) } else { X[c.rs2].into() };
                    if p >> 18 & 1 == 1 { t(&format!("mov{}", ICC[k]), format!("{}, {v}, {rd}", if cc == 2 { "%xcc" } else { "%icc" })) } else { t(&format!("mov{}", FCC[k]), format!("%fcc{cc}, {v}, {rd}")) }
                }
                0x2d => tres("sdivx"),
                0x2e => t("popc", format!("{}, {rd}", op2())),
                0x2f => {
                    let k = (p >> 10 & 7) as usize;
                    let v = if c.inm { hexa((i64::from(p & 0x3ff) << 54) >> 54) } else { X[c.rs2].into() };
                    if RCC[k].is_empty() { None } else { t(&format!("movr{}", RCC[k]), format!("{rs1}, {v}, {rd}")) }
                }
                0x30 => t("wr", format!("{rs1}, {}, {}", op2(), estado(c.rd))),
                0x34 | 0x35 => real(p, &c, x64),
                0x36 => vis(p, &c),
                0x38 if c.rd == 0 && c.inm && c.i == 8 && c.rs1 == 31 => t("ret", String::new()),
                0x38 if c.rd == 0 && c.inm && c.i == 8 && c.rs1 == O7 => t("retl", String::new()),
                0x38 if c.rd == 0 => t("jmp", suma()),
                0x38 if c.rd == O7 => t("call", suma()),
                0x38 => t("jmpl", format!("{}, {rd}", suma())),
                0x39 => t("return", suma()),
                0x3a => t(&format!("t{}", ICC[(p >> 25 & 15) as usize]), if c.inm { hexa(c.i & 0x7f) } else { suma() }),
                0x3b => t("flush", suma()),
                0x3c => tres("save"),
                0x3d if c.rs1 == 0 && c.rs2 == 0 && !c.inm && c.rd == 0 => t("restore", String::new()),
                0x3d => tres("restore"),
                _ => None,
            }
        }
        _ => {
            let real = |doble: bool| format!("%f{}", if doble { c.rd & 30 | (c.rd & 1) << 5 } else { c.rd });
            let (n, r, guarda) = match c.op3 {
                0x00..=0x0b | 0x0d..=0x0f => {
                    let n = ["ld", "ldub", "lduh", "ldd", "st", "stb", "sth", "std", "ldsw", "ldsb", "ldsh", "ldx", "", "ldstub", "stx", "swap"][c.op3 as usize];
                    (n, rd.to_string(), matches!(c.op3, 4..=7 | 14))
                }
                0x20 => ("ld", real(false), false),
                0x23 => ("ldd", real(true), false),
                0x24 => ("st", real(false), true),
                0x27 => ("std", real(true), true),
                0x21 | 0x25 => (if c.rd == 1 { ["ldx", "stx"] } else { ["ld", "st"] }[(c.op3 >> 2 & 1) as usize], "%fsr".into(), c.op3 == 0x25),
                0x2d => return t("prefetch", format!("[{}], {}", suma(), c.rd)),
                0x3c | 0x3e => return t(if c.op3 == 0x3c { "casa" } else { "casxa" }, format!("[{rs1}] 0x{:x}, {}, {rd}", p >> 5 & 0xff, X[c.rs2])),
                _ => return None,
            };
            t(n, if guarda { format!("{r}, [{}]", suma()) } else { format!("[{}], {r}", suma()) })
        }
    }
}
fn estado(n: usize) -> String {
    match n { 0 => "%y".into(), 2 => "%ccr".into(), 3 => "%asi".into(), 4 => "%tick".into(), 5 => "%pc".into(), 6 => "%fprs".into(), n => format!("%asr{n}") }
}
fn real(p: u32, c: &Campos, x64: bool) -> Nombre {
    let o = p >> 5 & 0x1ff;
    let f = |n: usize, letra: char| match letra { 's' | 'i' => format!("%f{n}"), _ => format!("%f{}", if x64 { n & 30 | (n & 1) << 5 } else { n }) };
    let t = |n: String, o: String| Some((n, o, None));
    let letra = [' ', 's', 'd', 'q'][o as usize & 3];
    if c.op3 == 0x34 {
        return match o {
            0x01..=0x0b if o & 3 != 0 => t(format!("{}{letra}", ["fmov", "fneg", "fabs"][o as usize >> 2]), format!("{}, {}", f(c.rs2, letra), f(c.rd, letra))),
            0x29..=0x2b => t(format!("fsqrt{letra}"), format!("{}, {}", f(c.rs2, letra), f(c.rd, letra))),
            0x41..=0x4f if o & 3 != 0 => t(format!("{}{letra}", ["fadd", "fsub", "fmul", "fdiv"][o as usize >> 2 & 3]), format!("{}, {}, {}", f(c.rs1, letra), f(c.rs2, letra), f(c.rd, letra))),
            0x69 => t("fsmuld".into(), format!("{}, {}, {}", f(c.rs1, 's'), f(c.rs2, 's'), f(c.rd, 'd'))),
            0x6e => t("fdmulq".into(), format!("{}, {}, {}", f(c.rs1, 'd'), f(c.rs2, 'd'), f(c.rd, 'q'))),
            _ => {
                let (a, b) = match o {
                    0x81 => ('s', 'x'), 0x82 => ('d', 'x'), 0x83 => ('q', 'x'), 0x84 => ('x', 's'), 0x88 => ('x', 'd'), 0x8c => ('x', 'q'),
                    0xc4 => ('i', 's'), 0xc6 => ('d', 's'), 0xc7 => ('q', 's'), 0xc8 => ('i', 'd'), 0xc9 => ('s', 'd'), 0xcb => ('q', 'd'),
                    0xcc => ('i', 'q'), 0xcd => ('s', 'q'), 0xce => ('d', 'q'), 0xd1 => ('s', 'i'), 0xd2 => ('d', 'i'), 0xd3 => ('q', 'i'),
                    _ => return None,
                };
                t(format!("f{a}to{b}"), format!("{}, {}", f(c.rs2, a), f(c.rd, b)))
            }
        };
    }
    match o {
        0x51..=0x53 | 0x55..=0x57 => {
            let cc = if c.rd & 3 == 0 { String::new() } else { format!("%fcc{}, ", c.rd & 3) };
            t(format!("fcmp{}{letra}", if o > 0x54 { "e" } else { "" }), format!("{cc}{}, {}", f(c.rs1, letra), f(c.rs2, letra)))
        }
        _ if o & 3 != 0 && o & 0x3f < 4 && p >> 18 & 1 == 0 => {
            let (k, cc) = ((p >> 14 & 15) as usize, p >> 11 & 7);
            let (n, cc) = match cc { 0..=3 => (FCC[k], format!("%fcc{cc}")), 4 => (ICC[k], "%icc".into()), 6 => (ICC[k], "%xcc".into()), _ => return None };
            t(format!("fmov{letra}{n}"), format!("{cc}, {}, {}", f(c.rs2, letra), f(c.rd, letra)))
        }
        _ if o & 3 != 0 && o & 0x1c == 4 && !c.inm && !RCC[(p >> 10 & 7) as usize].is_empty() => {
            t(format!("fmovr{letra}{}", RCC[(p >> 10 & 7) as usize]), format!("{}, {}, {}", X[c.rs1], f(c.rs2, letra), f(c.rd, letra)))
        }
        _ => None,
    }
}

/// Operaciones lógicas de VIS.
fn vis(p: u32, c: &Campos) -> Nombre {
    let o = p >> 5 & 0x1ff;
    if o >> 5 != 3 { return None }
    let k = o as usize >> 1 & 15;
    let n = ["fzero", "fnor", "fandnot2", "fnot2", "fandnot1", "fnot1", "fxor", "fnand", "fand", "fxnor", "fsrc1", "fornot2", "fsrc2", "fornot1", "for", "fone"][k];
    let simple = o & 1 == 1;
    let f = |n: usize| format!("%f{}", if simple { n } else { n & 30 | (n & 1) << 5 });
    let mut v = vec![];
    if !matches!(k, 0 | 3 | 12 | 15) { v.push(f(c.rs1)) }
    if !matches!(k, 0 | 5 | 10 | 15) { v.push(f(c.rs2)) }
    v.push(f(c.rd));
    Some((format!("{n}{}", if simple { "s" } else { "" }), v.join(", "), None))
}

#[cfg(test)]
mod pruebas {
    use super::*;

    /// La dirección de la GOT se guarda en el marco, y de ahí se saca después la de una tabla.
    #[test]
    fn tabla_desde_la_got_guardada() {
        // save; %l7 = 0x4000 + 0x1008; stx %l7, [%fp + 2007]; ldx [%fp + 2007], %g1; %l2 = %g1 - 8; ldsw [%l2 + %g2], %g2; jmp %l2 + %g2
        let mut cod = vec![0x9de3_bf50u32, 0x2f00_0010, 0x4000_003e, 0xae05_e000, 0xee77_a7d7, 0xc25f_a7d7, 0xa420_6008, 0xc444_8002, 0x81c4_8002, 0x0100_0000];
        cod.resize(0x40, 0);
        cod.extend([0x81c3_e008, 0xae03_c017]);
        let datos: Vec<u8> = cod.iter().flat_map(|p| p.to_be_bytes()).collect();
        let region = crate::modelo::Region { nombre: ".text".into(), dir: 0x1000, tam: datos.len() as u64, datos, r: true, w: false, x: true };
        let bin = Binario { arquitectura: crate::modelo::Arquitectura::Sparc64, mayor: true, regiones: vec![region], ..Default::default() };
        let cx = Contexto { bin: &bin, got: None, ranuras: &Default::default(), no_retornan: &Default::default(), datos_citados: &[] };
        let (mut r, mut tablas, mut d) = (Registros::nuevo(64), vec![], 0x1000);
        while d < 0x1028 { d += u64::from(paso(&cx, d, &mut r, &mut tablas).largo) }
        assert!(matches!(tablas[..], [Tabla::Relativa { dir: 0x5000, ancho: 4, signo: true, base: 0x5000, .. }]), "{tablas:x?}");
    }

    /// Lo que se guarda en el marco es la dirección de la propia tabla.
    #[test]
    fn tabla_guardada_en_el_marco() {
        // save; %l7 = 0x404000 + 0x1008; %l2 = %l7 - 8; stx %l2, [%fp + 1999]; ldx [%fp + 1999], %g3; ldsw [%g3 + %g2], %g2; jmp %g3 + %g2
        let mut cod = vec![0x9de3_bf50u32, 0x2f00_1010, 0x4000_003e, 0xae05_e000, 0xa405_fff8, 0xe477_a7cf, 0xc65f_a7cf, 0xc440_c002, 0x81c0_c002, 0x0100_0000];
        cod.resize(0x40, 0);
        cod.extend([0x81c3_e008, 0xae03_c017]);
        let datos: Vec<u8> = cod.iter().flat_map(|p| p.to_be_bytes()).collect();
        let region = crate::modelo::Region { nombre: ".text".into(), dir: 0x1000, tam: datos.len() as u64, datos, r: true, w: false, x: true };
        let bin = Binario { arquitectura: crate::modelo::Arquitectura::Sparc64, mayor: true, regiones: vec![region], ..Default::default() };
        let cx = Contexto { bin: &bin, got: None, ranuras: &Default::default(), no_retornan: &Default::default(), datos_citados: &[] };
        let (mut r, mut tablas, mut d) = (Registros::nuevo(64), vec![], 0x1000);
        while d < 0x1028 { d += u64::from(paso(&cx, d, &mut r, &mut tablas).largo) }
        assert!(matches!(tablas[..], [Tabla::Relativa { dir: 0x40_5000, ancho: 4, signo: true, base: 0x40_5000, .. }]), "{tablas:x?}");
    }

    /// La tabla está en los datos, detrás de otras funciones: lo que hay entre medias no es de esta.
    #[test]
    fn el_repaso_no_pasa_del_final() {
        // Lo mismo, con dos casos (ret; restore) y, tras el final, una llamada de otra función.
        let mut cod = vec![0x9de3_bf50u32, 0x2f00_0010, 0x4000_003e, 0xae05_e000, 0xee77_a7d7, 0xc25f_a7d7, 0xa420_6008, 0xc444_8002, 0x81c4_8002, 0x0100_0000];
        cod.extend([0x81c7_e008, 0x81e8_0000, 0x81c7_e008, 0x81e8_0000, 0, 0, 0x4000_0030, 0x0100_0000]);
        cod.resize(0x40, 0);
        cod.extend([0x81c3_e008, 0xae03_c017]);
        let region = |nombre: &str, dir, v: &[u32], x| {
            let datos: Vec<u8> = v.iter().flat_map(|p| p.to_be_bytes()).collect();
            crate::modelo::Region { nombre: nombre.into(), dir, tam: datos.len() as u64, datos, r: true, w: false, x }
        };
        let regiones = vec![region(".text", 0x1000, &cod, true), region(".rodata", 0x5000, &[-0x3fd8i32 as u32, -0x3fd0i32 as u32, 0, 0], false)];
        let bin = Binario { arquitectura: crate::modelo::Arquitectura::Sparc64, mayor: true, regiones, ..Default::default() };
        let cx = Contexto { bin: &bin, got: None, ranuras: &Default::default(), no_retornan: &Default::default(), datos_citados: &[] };
        let a = crate::analisis::analizar(&cx, 0x1000, 0x1038, true, &[], u32::MAX);
        assert_eq!((&a.tablas[..], &a.bloques[..], &a.dudosas[..]), (&[(0x5000, 0x5008)][..], &[(0x1000, 0x1038)][..], &[][..]));
    }

    #[test]
    fn textos() {
        for (p, x64, n, o) in [
            (0x9de3_bfa0, false, "SAVE", "%sp, -0x60, %sp"),
            (0x81c7_e008, false, "RET", ""),
            (0x81c3_e008, false, "RETL", ""),
            (0x81e8_0000, false, "RESTORE", ""),
            (0x0100_0000, false, "NOP", ""),
            (0x4000_0002, false, "CALL", "0x1008"),
            (0x7fff_ffff, false, "CALL", "0xffc"),
            (0x1080_0003, false, "BA", "0x100c"),
            (0x3280_0002, false, "BNE,A", "0x1008"),
            (0xd002_2004, false, "LD", "[%o0+4], %o0"),
            (0xd022_2004, false, "ST", "%o0, [%o0+4]"),
            (0x9002_2001, false, "ADD", "%o0, 1, %o0"),
            (0x8538_6004, false, "SRA", "%g1, 4, %g2"),
            (0x8528_7020, true, "SLLX", "%g1, 32, %g2"),
            (0x81a0_0844, false, "FADDD", "%f0, %f4, %f0"),
        ] {
            let t = texto(0x1000, p, x64);
            assert_eq!((t.nemonico.as_str(), t.operandos.as_str()), (n, o), "{p:08x}");
        }
        assert!(texto(0, 0x81c3_e008, false).termina_bloque && !texto(0, 0x4000_0002, false).termina_bloque);
        for i in 0..2_000_000u32 {
            texto(u64::MAX - 7, i.wrapping_mul(0x9e37_79b1), i & 1 == 0);
        }
    }
}
