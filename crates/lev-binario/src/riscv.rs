//! RISC-V: recorrido del código y desensamblado.

use crate::analisis::{Contexto, Flujo, Paso, Pila, Tabla};
use crate::valores::{Registros, Texto, Valor};

/// Bytes que ocupa la instrucción que empieza por esta palabra.
pub fn largo(palabra: u32) -> u32 {
    if palabra & 3 == 3 { 4 } else { 2 }
}

/// Instrucción de 32 bits equivalente a una comprimida; `None` si no está definida.
pub fn expande(c: u32, x64: bool) -> Option<u32> {
    let b = |hi: u32, lo: u32| c >> lo & ((1 << (hi - lo + 1)) - 1);
    let sig = |v: u32, n: u32| ((v << (32 - n)) as i32 >> (32 - n)) as u32;
    let (rd, rs2, rdc, rsc) = (b(11, 7), b(6, 2), b(4, 2) + 8, b(9, 7) + 8);
    let tipo_i = |imm: u32, rs1: u32, f3: u32, rd: u32, op: u32| (imm & 0xfff) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | op;
    let tipo_s = |imm: u32, rs2: u32, rs1: u32, f3: u32, op: u32| (imm >> 5 & 0x7f) << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | (imm & 31) << 7 | op;
    let tipo_r = |f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32, op: u32| f7 << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | op;
    let salto = |i: u32, rd: u32| (i >> 20 & 1) << 31 | (i >> 1 & 0x3ff) << 21 | (i >> 11 & 1) << 20 | (i >> 12 & 0xff) << 12 | rd << 7 | 0x6f;
    let i6 = sig(b(12, 12) << 5 | b(6, 2), 6);
    let (u4, u8_) = (b(12, 10) << 3 | b(6, 6) << 2 | b(5, 5) << 6, b(12, 10) << 3 | b(6, 5) << 6);
    let despl = b(12, 12) << 5 | b(6, 2);
    Some(match (c & 3, b(15, 13)) {
        (0, 0) => {
            let i = b(12, 11) << 4 | b(10, 7) << 6 | b(6, 6) << 2 | b(5, 5) << 3;
            if i == 0 {
                return None;
            }
            tipo_i(i, 2, 0, rdc, 0x13)
        }
        (0, 1) => tipo_i(u8_, rsc, 3, rdc, 7),
        (0, 2) => tipo_i(u4, rsc, 2, rdc, 3),
        (0, 3) if x64 => tipo_i(u8_, rsc, 3, rdc, 3),
        (0, 3) => tipo_i(u4, rsc, 2, rdc, 7),
        (0, 5) => tipo_s(u8_, rdc, rsc, 3, 0x27),
        (0, 6) => tipo_s(u4, rdc, rsc, 2, 0x23),
        (0, 7) if x64 => tipo_s(u8_, rdc, rsc, 3, 0x23),
        (0, 7) => tipo_s(u4, rdc, rsc, 2, 0x27),
        (1, 0) => tipo_i(i6, rd, 0, rd, 0x13),
        (1, 1) if x64 => {
            if rd == 0 {
                return None;
            }
            tipo_i(i6, rd, 0, rd, 0x1b)
        }
        (1, 1 | 5) => {
            let i = b(12, 12) << 11 | b(11, 11) << 4 | b(10, 9) << 8 | b(8, 8) << 10 | b(7, 7) << 6 | b(6, 6) << 7 | b(5, 3) << 1 | b(2, 2) << 5;
            salto(sig(i, 12), (b(15, 13) == 1) as u32)
        }
        (1, 2) => tipo_i(i6, 0, 0, rd, 0x13),
        (1, 3) if rd == 2 => {
            let i = sig(b(12, 12) << 9 | b(6, 6) << 4 | b(5, 5) << 6 | b(4, 3) << 7 | b(2, 2) << 5, 10);
            if i == 0 {
                return None;
            }
            tipo_i(i, 2, 0, 2, 0x13)
        }
        (1, 3) => {
            if i6 == 0 {
                return None;
            }
            i6 << 12 | rd << 7 | 0x37
        }
        (1, 4) => match b(11, 10) {
            0 | 1 => {
                if !x64 && despl >= 32 {
                    return None;
                }
                tipo_i(despl | b(10, 10) << 10, rsc, 5, rsc, 0x13)
            }
            2 => tipo_i(i6, rsc, 7, rsc, 0x13),
            _ => match (b(12, 12), b(6, 5)) {
                (0, 0) => tipo_r(0x20, rdc, rsc, 0, rsc, 0x33),
                (0, 1) => tipo_r(0, rdc, rsc, 4, rsc, 0x33),
                (0, 2) => tipo_r(0, rdc, rsc, 6, rsc, 0x33),
                (0, _) => tipo_r(0, rdc, rsc, 7, rsc, 0x33),
                (_, 0) if x64 => tipo_r(0x20, rdc, rsc, 0, rsc, 0x3b),
                (_, 1) if x64 => tipo_r(0, rdc, rsc, 0, rsc, 0x3b),
                _ => return None,
            },
        },
        (1, _) => {
            let i = sig(b(12, 12) << 8 | b(11, 10) << 3 | b(6, 5) << 6 | b(4, 3) << 1 | b(2, 2) << 5, 9);
            (i >> 12 & 1) << 31 | (i >> 5 & 0x3f) << 25 | rsc << 15 | (b(15, 13) - 6) << 12 | (i >> 1 & 15) << 8 | (i >> 11 & 1) << 7 | 0x63
        }
        (2, 0) => {
            if !x64 && despl >= 32 {
                return None;
            }
            tipo_i(despl, rd, 1, rd, 0x13)
        }
        (2, f @ 1..=3) => {
            let doble = f == 1 || f == 3 && x64;
            if (f == 2 || f == 3 && x64) && rd == 0 {
                return None;
            }
            let i = if doble { b(12, 12) << 5 | b(6, 5) << 3 | b(4, 2) << 6 } else { b(12, 12) << 5 | b(6, 4) << 2 | b(3, 2) << 6 };
            tipo_i(i, 2, if doble { 3 } else { 2 }, rd, if f == 2 || f == 3 && x64 { 3 } else { 7 })
        }
        (2, 4) => match (b(12, 12), rd, rs2) {
            (0, 0, 0) => return None,
            (0, _, 0) => tipo_i(0, rd, 0, 0, 0x67),
            (1, 0, 0) => 0x0010_0073,
            (1, _, 0) => tipo_i(0, rd, 0, 1, 0x67),
            (0, ..) => tipo_r(0, rs2, 0, 0, rd, 0x33),
            _ => tipo_r(0, rs2, rd, 0, rd, 0x33),
        },
        (2, f) => {
            let doble = f == 5 || f == 7 && x64;
            let i = if doble { b(12, 10) << 3 | b(9, 7) << 6 } else { b(12, 9) << 2 | b(8, 7) << 6 };
            tipo_s(i, rs2, 2, if doble { 3 } else { 2 }, if f == 6 || f == 7 && x64 { 0x23 } else { 0x27 })
        }
        _ => return None,
    })
}

struct Campos {
    op: u32,
    rd: u32,
    f3: u32,
    rs1: u32,
    rs2: u32,
    f7: u32,
    /// Inmediatos de cada formato, con signo.
    i: i64,
    s: i64,
    b: i64,
    u: i64,
    j: i64,
}
fn campos(p: u32) -> Campos {
    let c = |a: u32, b: u32| p >> b & ((1 << (a - b + 1)) - 1);
    let alto = i64::from(p as i32 >> 31);
    Campos {
        op: p & 0x7f,
        rd: c(11, 7),
        f3: c(14, 12),
        rs1: c(19, 15),
        rs2: c(24, 20),
        f7: c(31, 25),
        i: i64::from(p as i32 >> 20),
        s: i64::from(p as i32 >> 25) << 5 | i64::from(c(11, 7)),
        b: alto << 12 | i64::from(c(7, 7) << 11 | c(30, 25) << 5 | c(11, 8) << 1),
        u: i64::from((p & 0xffff_f000) as i32),
        j: alto << 20 | i64::from(c(19, 12) << 12 | c(20, 20) << 11 | c(30, 21) << 1),
    }
}

/// Registros que una llamada puede cambiar: ra, t0-t6 y a0-a7.
const VOLATILES: u32 = 0xf003_fce2;

pub(crate) fn paso(cx: &Contexto, b: &[u8], dir: u64, x64: bool, r: &mut Registros, tablas: &mut Vec<Tabla>) -> Paso {
    let invalida = Paso { largo: 2, flujo: Flujo::Invalida, cita: None, pila: Pila::Igual, rara: false, ..Default::default() };
    let Some(bajo) = crate::lectura::u16(b, 0) else { return invalida };
    let n = largo(bajo.into());
    let w = if n == 4 {
        match crate::lectura::u32(b, 0) {
            Some(w) if w & 0x1f != 0x1f => w,
            _ => return invalida,
        }
    } else {
        // La palabra nula es ilegal por definición, y la usa `unimp`.
        match expande(bajo.into(), x64) {
            Some(w) if bajo != 0 => w,
            _ => return invalida,
        }
    };
    let mut x = Paso { largo: n, flujo: Flujo::Sigue, cita: None, pila: Pila::Igual, rara: false, ..Default::default() };
    let masc = if x64 { u64::MAX } else { 0xffff_ffff };
    let c = campos(w);
    let (rd, rs1, rs2) = (c.rd as usize, c.rs1 as usize, c.rs2 as usize);
    let val = |r: &Registros, n: usize| if n == 0 { Some(Valor::Const(0)) } else { r.val(n) };
    let lejos = |k: i64| dir.wrapping_add_signed(k) & masc;
    let mut nuevo = None;
    let mut escribe = true;
    match c.op {
        0x37 => nuevo = Some(Valor::Const(c.u as u64 & masc)),
        0x17 => nuevo = Some(Valor::Const(lejos(c.u))),
        0x13 if c.f3 == 0 => {
            nuevo = r.suma_k(val(r, rs1), c.i);
            if rd == 2 {
                x.pila = if rs1 == 2 { Pila::Mueve(-c.i) } else { Pila::Desconocida };
            }
        }
        // `sext.w` de una entrada ya leída con signo no la cambia.
        0x1b if c.f3 == 0 && c.i == 0 && x64 => nuevo = val(r, rs1).filter(|v| matches!(v, Valor::Carga { signo: true, .. })),
        0x33 if w >> 25 == 0 && c.f3 == 0 => nuevo = r.suma(val(r, rs1), val(r, rs2)),
        // sh1add, sh2add y sh3add: base más índice desplazado.
        0x33 if c.f7 == 0x10 && matches!(c.f3, 2 | 4 | 6) => nuevo = r.suma(None, val(r, rs2)),
        0x03 => match c.f3 {
            7 => x.flujo = Flujo::Invalida,
            f => nuevo = r.lee(cx, val(r, rs1), c.i, 1 << (f & 3), f & 4 == 0),
        },
        0x6f => {
            let d = lejos(c.j);
            // `t0` sirve de enlace a las rutinas que guardan y restauran registros.
            x.flujo = if matches!(rd, 1 | 5) { Flujo::Llamada(d) } else { Flujo::Salto(d) };
        }
        0x67 => {
            let v = r.suma_k(val(r, rs1), c.i);
            x.flujo = match rd {
                1 | 5 => r.llama(cx, v),
                0 if matches!(rs1, 1 | 5) && c.i == 0 => Flujo::Retorno,
                _ => r.salta(cx, v, tablas),
            };
            if matches!(rd, 1 | 5) {
                r.llamada(VOLATILES);
            }
        }
        0x63 => {
            escribe = false;
            x.flujo = Flujo::Condicional(lejos(c.b));
            if c.f3 >= 6 {
                let k = |n: usize| if n == 0 { None } else { r.constante(n).filter(|k| *k < 1 << 16) };
                r.cota = match (k(rs1), k(rs2)) {
                    (Some(k), None) => Some(k as u32 + 1),
                    (None, Some(k)) => Some(k as u32),
                    _ => r.cota,
                };
            } else if !matches!(c.f3, 0 | 1 | 4 | 5) {
                x.flujo = Flujo::Invalida;
            }
        }
        0x23 | 0x27 | 0x0f => escribe = false,
        0x07 | 0x43 | 0x47 | 0x4b | 0x4f | 0x57 => escribe = false,
        // Las comparaciones y conversiones de coma flotante escriben en un registro entero.
        0x53 => escribe = matches!(c.f7 >> 2, 0x14 | 0x18 | 0x1c),
        0x73 => match w {
            0x0010_0073 | 0xc000_1073 => x.flujo = Flujo::Fin,
            0x73 => {}
            _ if c.f3 == 0 => x.rara = true,
            _ => {}
        },
        0x13 | 0x1b | 0x33 | 0x3b | 0x2f => {}
        // Instrucciones que el fabricante puede añadir: no se conocen, pero existen.
        0x0b | 0x2b | 0x5b | 0x7b => x.rara = true,
        _ => x.flujo = Flujo::Invalida,
    }
    if escribe && rd == 2 && x.pila == Pila::Igual {
        x.pila = Pila::Desconocida;
    }
    if escribe && rd != 0 && !matches!(x.flujo, Flujo::Llamada(_) | Flujo::LlamadaRanura(_)) {
        // El primer paso de una dirección (AUIPC, LUI) aún no cita nada.
        if let (Some(Valor::Const(v)), true) = (nuevo, !matches!(c.op, 0x17 | 0x37)) {
            x.cita = Some(v);
        }
        r.pon(rd, nuevo);
    }
    if let Flujo::Llamada(_) = x.flujo {
        r.llamada(VOLATILES);
    }
    x
}

/// `auipc t3; l[wd] t3, n(t3); jalr t1, t3`: nadie más deja la dirección de retorno en t1.
pub(crate) fn es_plt(bin: &crate::modelo::Binario, dir: u64) -> bool {
    let w = |k: u64| bin.leer(dir + 4 * k).map_or(0, u32::from_le_bytes);
    w(0) & 0xfff == 0xe17 && matches!(w(1) & 0xf_ffff, 0xe_2e03 | 0xe_3e03) && w(2) == 0x000e_0367
}

/// Valor de `gp`: lo fija el arranque con `auipc gp` y `addi gp, gp`.
pub(crate) fn gp(bin: &crate::modelo::Binario) -> Option<u64> {
    if let Some(s) = bin.simbolos.iter().find(|s| s.original == "__global_pointer$") {
        return Some(s.dir);
    }
    let mut hallado = None;
    for r in bin.regiones.iter().filter(|r| r.x) {
        for (k, t) in r.datos.windows(8).enumerate().step_by(2) {
            let (a, b) = (crate::lectura::u32(t, 0)?, crate::lectura::u32(t, 4)?);
            if a & 0xfff == 0x197 && b & 0xf_ffff == 0x18193 {
                let v = (r.dir + k as u64).wrapping_add_signed(campos(a).u + campos(b).i);
                // Dos valores distintos: uno de los dos sería casual, y no se sabe cuál.
                if hallado.is_some_and(|h| h != v) {
                    return None;
                }
                hallado = Some(v);
            }
        }
    }
    hallado
}

const X: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6",
];
const F: [&str; 32] = [
    "ft0", "ft1", "ft2", "ft3", "ft4", "ft5", "ft6", "ft7", "fs0", "fs1", "fa0", "fa1", "fa2", "fa3", "fa4", "fa5", "fa6", "fa7", "fs2", "fs3", "fs4", "fs5", "fs6", "fs7", "fs8", "fs9", "fs10", "fs11", "ft8", "ft9", "ft10", "ft11",
];

/// Desensambla una instrucción; lo que no se reconoce queda como `.word`.
pub fn texto(dir: u64, palabra: u32, x64: bool) -> Texto {
    let n = largo(palabra);
    let p = if n == 4 { Some(palabra) } else { expande(palabra & 0xffff, x64).filter(|_| palabra & 0xffff != 0) };
    let suelta = || Texto { nemonico: if n == 4 { ".WORD" } else { ".HALF" }.into(), operandos: if n == 4 { format!("0x{palabra:08x}") } else { format!("0x{:04x}", palabra & 0xffff) }, ..Default::default() };
    p.and_then(|p| nombre(dir, p, x64)).map_or_else(suelta, |(nem, operandos, destino, termina_bloque)| Texto { nemonico: nem.to_uppercase(), operandos, destino, termina_bloque })
}
fn nombre(dir: u64, p: u32, x64: bool) -> Option<(String, String, Option<u64>, bool)> {
    let c = campos(p);
    let (rd, a, b) = (X[c.rd as usize], X[c.rs1 as usize], X[c.rs2 as usize]);
    let (fd, fa, fb) = (F[c.rd as usize], F[c.rs1 as usize], F[c.rs2 as usize]);
    let masc = if x64 { u64::MAX } else { 0xffff_ffff };
    let hexa = |v: i64| if v < 0 { format!("-0x{:x}", -v) } else if v < 10 { v.to_string() } else { format!("0x{v:x}") };
    let t = |n: &str, o: String| Some((n.to_string(), o, None, false));
    let entera = |alt: bool| ["add", "sll", "slt", "sltu", "xor", if alt { "sra" } else { "srl" }, "or", "and"][c.f3 as usize];
    let orden = |f5: u32| if f5 & 3 == 0 { "" } else { [".rl", ".aq", ".aqrl"][(f5 & 3) as usize - 1] };
    match c.op {
        0x37 => t("lui", format!("{rd}, 0x{:x}", p >> 12)),
        0x17 => t("auipc", format!("{rd}, 0x{:x}", p >> 12)),
        0x6f => {
            let d = dir.wrapping_add_signed(c.j) & masc;
            let (n, o) = match c.rd { 0 => ("j", format!("0x{d:x}")), 1 => ("jal", format!("0x{d:x}")), _ => ("jal", format!("{rd}, 0x{d:x}")) };
            Some((n.into(), o, Some(d), c.rd == 0))
        }
        0x67 if c.f3 == 0 => {
            let o = if c.i == 0 { a.to_string() } else { format!("{}({a})", hexa(c.i)) };
            Some(match (c.rd, c.rs1) {
                (0, 1) if c.i == 0 => ("ret".into(), String::new(), None, true),
                (0, _) => ("jr".into(), o, None, true),
                (1, _) => ("jalr".into(), o, None, false),
                _ => ("jalr".into(), format!("{rd}, {o}"), None, !matches!(c.rd, 1 | 5)),
            })
        }
        0x63 => {
            let n = ["beq", "bne", "", "", "blt", "bge", "bltu", "bgeu"][c.f3 as usize];
            let d = dir.wrapping_add_signed(c.b) & masc;
            if n.is_empty() {
                return None;
            }
            let (n, o) = if c.rs2 == 0 && c.f3 < 2 { (format!("{n}z"), format!("{a}, 0x{d:x}")) } else { (n.to_string(), format!("{a}, {b}, 0x{d:x}")) };
            Some((n, o, Some(d), true))
        }
        0x03 => {
            let n = ["lb", "lh", "lw", "ld", "lbu", "lhu", "lwu", ""][c.f3 as usize];
            if n.is_empty() || !x64 && matches!(c.f3, 3 | 6) { None } else { t(n, format!("{rd}, {}({a})", hexa(c.i))) }
        }
        0x23 if c.f3 < if x64 { 4 } else { 3 } => t(["sb", "sh", "sw", "sd"][c.f3 as usize], format!("{b}, {}({a})", hexa(c.s))),
        0x07 if matches!(c.f3, 2 | 3) => t(["flw", "fld"][c.f3 as usize - 2], format!("{fd}, {}({a})", hexa(c.i))),
        0x27 if matches!(c.f3, 2 | 3) => t(["fsw", "fsd"][c.f3 as usize - 2], format!("{fb}, {}({a})", hexa(c.s))),
        0x13 | 0x1b => {
            let corta = c.op == 0x1b;
            let s = if corta { "w" } else { "" };
            if corta && (!x64 || !matches!(c.f3, 0 | 1 | 5)) {
                return None;
            }
            match (c.f3, p) {
                (_, 0x13) => t("nop", String::new()),
                (0, _) if c.rs1 == 0 && !corta => t("li", format!("{rd}, {}", hexa(c.i))),
                (0, _) if c.i == 0 => t(if corta { "sext.w" } else { "mv" }, format!("{rd}, {a}")),
                (3, _) if c.i == 1 => t("seqz", format!("{rd}, {a}")),
                (4, _) if c.i == -1 => t("not", format!("{rd}, {a}")),
                (1 | 5, _) => {
                    let largo = if corta || !x64 { 5 } else { 6 };
                    match p >> (20 + largo) {
                        0 => t(&format!("{}i{s}", entera(false)), format!("{rd}, {a}, {}", c.i & 63)),
                        v if c.f3 == 5 && v == 0x400 >> largo => t(&format!("srai{s}"), format!("{rd}, {a}, {}", c.i & 63)),
                        _ => None,
                    }
                }
                (3, _) => t("sltiu", format!("{rd}, {a}, {}", hexa(c.i))),
                _ => t(&format!("{}i{s}", entera(false)), format!("{rd}, {a}, {}", hexa(c.i))),
            }
        }
        0x33 | 0x3b => {
            let corta = c.op == 0x3b;
            let s = if corta { "w" } else { "" };
            if corta && !x64 {
                return None;
            }
            let n = match (c.f7, c.f3) {
                (0, 0) if !corta && c.rs1 == 0 => return t("mv", format!("{rd}, {b}")),
                (0x20, 0) if c.rs1 == 0 => return t(&format!("neg{s}"), format!("{rd}, {b}")),
                (0, 3) if !corta && c.rs1 == 0 => return t("snez", format!("{rd}, {b}")),
                (0, 0 | 1 | 5) => entera(false),
                (0, _) if !corta => entera(false),
                (0x20, 0) => "sub",
                (0x20, 5) => "sra",
                (1, 0) => "mul",
                (1, 4..) => ["div", "divu", "rem", "remu"][c.f3 as usize - 4],
                (1, _) if !corta => ["mul", "mulh", "mulhsu", "mulhu"][c.f3 as usize],
                _ => return None,
            };
            t(&format!("{n}{s}"), format!("{rd}, {a}, {b}"))
        }
        0x0f => t(if c.f3 == 0 { "fence" } else { "fence.i" }, String::new()),
        0x73 => match (p, c.f3) {
            (0x73, _) => t("ecall", String::new()),
            (0x0010_0073, _) => Some(("ebreak".into(), String::new(), None, true)),
            (0xc000_1073, _) => Some(("unimp".into(), String::new(), None, true)),
            (_, 1..=3) => t(["csrrw", "csrrs", "csrrc"][c.f3 as usize - 1], format!("{rd}, 0x{:x}, {a}", p >> 20)),
            (_, 5..) => t(["csrrwi", "csrrsi", "csrrci"][c.f3 as usize - 5], format!("{rd}, 0x{:x}, {}", p >> 20, c.rs1)),
            _ => None,
        },
        0x2f if matches!(c.f3, 2 | 3) => {
            let (n, s) = (match c.f7 >> 2 { 2 => "lr", 3 => "sc", 0 => "amoadd", 1 => "amoswap", 4 => "amoxor", 8 => "amoor", 12 => "amoand", 16 => "amomin", 20 => "amomax", 24 => "amominu", 28 => "amomaxu", _ => return None }, if c.f3 == 2 { ".w" } else { ".d" });
            t(&format!("{n}{s}{}", orden(c.f7)), if n == "lr" { format!("{rd}, ({a})") } else { format!("{rd}, {b}, ({a})") })
        }
        0x43 | 0x47 | 0x4b | 0x4f if c.f7 & 3 < 2 => {
            let n = ["fmadd", "fmsub", "fnmsub", "fnmadd"][(c.op as usize - 0x43) / 4];
            t(&format!("{n}{}", if c.f7 & 3 == 0 { ".s" } else { ".d" }), format!("{fd}, {fa}, {fb}, {}", F[(p >> 27) as usize]))
        }
        0x53 if c.f7 & 3 < 2 => {
            let s = if c.f7 & 3 == 0 { "s" } else { "d" };
            let ent = ["w", "wu", "l", "lu"][(c.rs2 & 3) as usize];
            match (c.f7 >> 2, c.f3) {
                (n @ 0..=3, _) => t(&format!("{}.{s}", ["fadd", "fsub", "fmul", "fdiv"][n as usize]), format!("{fd}, {fa}, {fb}")),
                (0xb, _) => t(&format!("fsqrt.{s}"), format!("{fd}, {fa}")),
                (4, 0..3) if c.rs1 == c.rs2 => t(&format!("{}.{s}", ["fmv", "fneg", "fabs"][c.f3 as usize]), format!("{fd}, {fa}")),
                (4, 0..3) => t(&format!("{}.{s}", ["fsgnj", "fsgnjn", "fsgnjx"][c.f3 as usize]), format!("{fd}, {fa}, {fb}")),
                (5, 0..2) => t(&format!("{}.{s}", ["fmin", "fmax"][c.f3 as usize]), format!("{fd}, {fa}, {fb}")),
                (8, _) if c.rs2 < 2 => t(if s == "s" { "fcvt.s.d" } else { "fcvt.d.s" }, format!("{fd}, {fa}")),
                (0x14, 0..3) => t(&format!("{}.{s}", ["fle", "flt", "feq"][c.f3 as usize]), format!("{rd}, {fa}, {fb}")),
                (0x18, _) if c.rs2 < 4 => t(&format!("fcvt.{ent}.{s}"), format!("{rd}, {fa}{}", if c.f3 == 7 { "" } else { [", rne", ", rtz", ", rdn", ", rup", ", rmm", "", ""][c.f3 as usize] })),
                (0x1a, _) if c.rs2 < 4 => t(&format!("fcvt.{s}.{ent}"), format!("{fd}, {a}")),
                (0x1c, 0) => t(if s == "s" { "fmv.x.w" } else { "fmv.x.d" }, format!("{rd}, {fa}")),
                (0x1c, 1) => t(&format!("fclass.{s}"), format!("{rd}, {fa}")),
                (0x1e, 0) => t(if s == "s" { "fmv.w.x" } else { "fmv.d.x" }, format!("{fd}, {a}")),
                _ => None,
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod pruebas {
    #[test]
    fn textos() {
        let t = |p| { let t = super::texto(0x1010, p, true); (format!("{} {}", t.nemonico, t.operandos), t.destino, t.termina_bloque) };
        assert_eq!(t(0x0040_00ef), ("JAL 0x1014".into(), Some(0x1014), false));
        assert_eq!(t(0x8082), ("RET ".into(), None, true));
        assert_eq!(t(0x9002).0, "EBREAK ");
        assert_eq!(t(0x439c).0, "LW a5, 0(a5)");
        assert_eq!(t(0xfe05_0ee3), ("BEQZ a0, 0x100c".into(), Some(0x100c), true));
        assert_eq!(t(0x0ff7_f793).0, "ANDI a5, a5, 0xff");
        assert_eq!(t(0x4035_d793).0, "SRAI a5, a1, 3");
        assert_eq!(t(0x02b5_7553).0, "FADD.D fa0, fa0, fa1");
        assert_eq!(t(0xffff_ffff).0, ".WORD 0xffffffff");
        // Ninguna palabra hace fallar al desensamblador.
        let mut x = 1u32;
        for _ in 0..200_000 {
            x = x.wrapping_mul(0x9e37_79b1).wrapping_add(0x7f4a_7c15);
            super::texto(x.into(), x, x >> 7 & 1 == 0);
        }
    }
}
