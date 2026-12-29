//! MIPS (o32 y n64, versiones 1 a 5): recorrido del código y desensamblado. Un salto se recorre con su ranura de retardo,
//! como una sola instrucción de 8 bytes.

use crate::analisis::{Contexto, Flujo, Paso, Pila, Tabla};
use crate::modelo::Binario;
use crate::valores::{Registros, Texto, Valor};

struct Campos {
    op: u32,
    rs: usize,
    rt: usize,
    rd: usize,
    sa: u32,
    fun: u32,
    /// Inmediato de 16 bits con signo.
    i: i64,
}
fn campos(p: u32) -> Campos {
    let c = |b: u32| (p >> b & 31) as usize;
    Campos { op: p >> 26, rs: c(21), rt: c(16), rd: c(11), sa: p >> 6 & 31, fun: p & 63, i: (p as i16).into() }
}

/// ¿Lleva ranura de retardo?
pub fn salta(p: u32) -> bool {
    let c = campos(p);
    match c.op {
        0 => matches!(c.fun, 8 | 9),
        1 => matches!(c.rt, 0..=3 | 16..=19),
        2..=7 | 0x14..=0x17 => true,
        0x11 => c.rs == 8,
        _ => false,
    }
}

/// Registros que conserva una llamada: s0-s7, gp, sp y s8. En o32 `gp` no se conserva, pero quien la hace lo repone.
const FIJOS: u32 = 0x70ff_0001;

/// Efecto de una instrucción que no salta.
fn corriente(cx: &Contexto, dir: u64, w: u32, x: &mut Paso, r: &mut Registros) {
    let x64 = cx.bin.arquitectura.bytes_puntero() == 8;
    let masc = if x64 { u64::MAX } else { 0xffff_ffff };
    let c = campos(w);
    let val = |r: &Registros, n: usize| if n == 0 { Some(Valor::Const(0)) } else { r.val(n) };
    r.gp = cx.got.map(|g| g.wrapping_add(0x7ff0));
    let marco = |r: &Registros| c.rs == 29 || c.rs == 30 && r.fp;
    let (mut nuevo, mut destino) = (None, Some(c.rt));
    // Lo que se suma a `sp`, si es una constante.
    let mut suma_sp = None;
    match c.op {
        0 => {
            destino = Some(c.rd);
            r.fp |= c.rd == 30 && c.rs + c.rt == 29 && matches!(c.fun, 0x21 | 0x25 | 0x2d);
            match c.fun {
                0 | 2 | 3 | 4 | 6 | 7 | 0x0a | 0x0b | 0x10 | 0x12 | 0x14 | 0x16 | 0x17 | 0x20 | 0x22 | 0x24 | 0x26 | 0x27 | 0x2a | 0x2b | 0x2c | 0x2e | 0x38 | 0x3a | 0x3b | 0x3c | 0x3e | 0x3f => {}
                0x21 | 0x2d => {
                    nuevo = r.suma(val(r, c.rs), val(r, c.rt));
                    if c.rd == 29 { suma_sp = val(r, c.rt).filter(|_| c.rs == 29) }
                }
                0x25 if c.rt == 0 || c.rs == 0 => nuevo = val(r, c.rs + c.rt),
                0x25 => {}
                // subu sp, sp, constante
                0x23 | 0x2f => {
                    if let (29, 29, Some(Valor::Const(k))) = (c.rd, c.rs, val(r, c.rt)) { suma_sp = Some(Valor::Const(k.wrapping_neg() & masc)) }
                }
                0x01 => destino = None,
                0x0c | 0x0f | 0x11 | 0x13 | 0x18..=0x1f | 0x30..=0x34 | 0x36 => destino = None,
                0x0d => { x.flujo = Flujo::Fin; destino = None }
                _ => { x.flujo = Flujo::Invalida; return }
            }
        }
        1 => { destino = None; if !matches!(c.rt, 8..=12 | 14 | 31) { x.flujo = Flujo::Invalida; return } }
        8 | 9 | 0x18 | 0x19 => {
            nuevo = r.suma_k(val(r, c.rs), c.i);
            if c.rt == 29 && c.rs == 29 { suma_sp = Some(Valor::Const(c.i as u64)) }
        }
        0x0a | 0x0b => {
            // `sltiu v0, indice, n`: la comprobación de límites de una tabla, si después se salta según ella.
            if c.op == 0x0b { r.cota = u32::try_from(c.i).ok().filter(|k| *k > 0) }
        }
        0x0d => if let Some(Valor::Const(v)) = val(r, c.rs) { nuevo = Some(Valor::Const(v | c.i as u64 & 0xffff)) },
        0x0c | 0x0e => {}
        0x0f if c.rs == 0 => nuevo = Some(Valor::Const(((w << 16) as i32) as u64 & masc)),
        0x10 | 0x12 | 0x1e => { x.rara = true; destino = None }
        // MFC1, DMFC1, CFC1 y MFHC1 escriben en un registro general.
        0x11 => destino = (c.rs < 4).then_some(c.rt),
        0x13 | 0x33 | 0x2f => destino = None,
        0x1c => { destino = (c.fun == 2 || c.fun >= 0x20 && c.fun < 0x26).then_some(c.rd); if c.fun == 0x3f { x.flujo = Flujo::Fin } }
        0x1f => destino = Some(if c.fun >= 8 { if c.fun == 0x3b { c.rt } else { c.rd } } else { c.rt }),
        0x1a | 0x1b | 0x20..=0x27 | 0x30 | 0x34 | 0x37 => {
            // `gp` se repone desde donde se guardó: vale lo mismo en toda la función.
            if c.rt == 28 && matches!(c.rs, 29 | 30) { destino = None }
            let ancho = match c.op { 0x20 | 0x24 => 1, 0x21 | 0x25 => 2, 0x23 | 0x27 => 4, 0x37 => 8, _ => 0 };
            if marco(r) && c.rt != 28 && u64::from(ancho) == cx.bin.arquitectura.bytes_puntero() as u64 { nuevo = r.guardado(c.i); }
            if ancho != 0 && nuevo.is_none() { nuevo = r.lee(cx, val(r, c.rs), c.i, ancho, !matches!(c.op, 0x24 | 0x25 | 0x27)) }
        }
        0x2b | 0x3f if marco(r) => { r.guarda(c.i, c.rt); destino = None }
        0x28..=0x2e | 0x3f | 0x31 | 0x35 | 0x39 | 0x3d => destino = None,
        0x38 | 0x3c => {}
        _ => { x.flujo = Flujo::Invalida; return }
    }
    let _ = dir;
    if let Some(d) = destino.filter(|d| *d != 0) {
        if d == 29 {
            x.pila = match suma_sp { Some(Valor::Const(k)) => Pila::Mueve(-(if x64 { k as i64 } else { (k as i32).into() })), _ => Pila::Desconocida };
        }
        // El primer paso de una dirección (LUI) aún no cita nada, ni el valor de `gp`.
        // En código independiente de la posición, LUI y ADDIU solo forman la distancia hasta `gp`.
        let alto = c.op == 0x0f || matches!(c.op, 9 | 0x19) && r.altos >> c.rs & 1 != 0;
        r.altos = r.altos & !(1 << d) | u32::from(alto && cx.bin.gp.is_none() && cx.got.is_some()) << d;
        if let (Some(Valor::Const(v)), false, true) = (nuevo, alto, d != 28) {
            x.cita = Some(v);
        }
        r.pon(d, nuevo);
    }
}

pub(crate) fn paso(cx: &Contexto, dir: u64, r: &mut Registros, tablas: &mut Vec<Tabla>) -> Paso {
    let mut x = Paso { largo: 4, ..Default::default() };
    let masc = if cx.bin.arquitectura.bytes_puntero() == 8 { u64::MAX } else { 0xffff_ffff };
    let Some(w) = cx.bin.u32(dir).filter(|_| dir.is_multiple_of(4)) else { x.flujo = Flujo::Invalida; return x };
    if !salta(w) {
        corriente(cx, dir, w, &mut x, r);
        return x;
    }
    x.largo = 8;
    let Some(ranura) = cx.bin.u32(dir + 4).filter(|s| !salta(*s)) else { x.flujo = Flujo::Invalida; return x };
    let c = campos(w);
    let cerca = dir.wrapping_add(4).wrapping_add_signed(c.i << 2) & masc;
    let lejos = dir.wrapping_add(4) & !0xfff_ffff | u64::from(w & 0x3ff_ffff) << 2;
    let registro = if c.rs == 0 { None } else { r.val(c.rs) };
    let mut llama = false;
    let flujo = match c.op {
        0 if c.fun == 9 => { llama = true; r.llama(cx, registro) }
        0 if c.rs == 31 => Flujo::Retorno,
        0 => r.salta(cx, registro, tablas),
        2 => Flujo::Salto(lejos),
        3 => { llama = true; Flujo::Llamada(lejos) }
        // BGEZAL con r0 es BAL.
        1 if c.rt >= 16 => { llama = true; if c.rs == 0 && c.rt & 1 == 1 { Flujo::Llamada(cerca) } else { x.quiza = true; Flujo::Llamada(cerca) } }
        4 | 0x14 if c.rs == c.rt => Flujo::Salto(cerca),
        _ => Flujo::Condicional(cerca),
    };
    corriente(cx, dir + 4, ranura, &mut x, r);
    x.cola = matches!(flujo, Flujo::Salto(d) if r.constante(25) == Some(d));
    if x.flujo != Flujo::Invalida {
        x.flujo = flujo;
    }
    if llama {
        // `bal` a lo que sigue solo sirve para conocer la dirección.
        if x.flujo == Flujo::Llamada(dir + 8) { x.flujo = Flujo::Sigue } else { r.llamada(!FIJOS) }
    }
    x
}

/// Direcciones de datos que forma el código a partir de una página leída de la GOT, hasta donde acaba una tabla.
pub(crate) fn datos_citados(bin: &Binario, got: u64) -> Vec<u64> {
    let ancho = bin.arquitectura.bytes_puntero() as u64;
    let gp = got.wrapping_add(0x7ff0);
    let ajenas: rustc_hash::FxHashSet<u64> = bin.importaciones.iter().filter_map(|i| i.ranura).collect();
    let pagina = |c: &Campos| bin.puntero(gp.wrapping_add_signed(c.i)).filter(|v| v & 0xffff == 0 && !ajenas.contains(&gp.wrapping_add_signed(c.i)) && bin.region(gp.wrapping_add_signed(c.i)).is_some_and(|r| r.nombre.starts_with(".got")));
    let mut v = vec![];
    for r in bin.regiones.iter().filter(|r| r.x) {
        let mut pag = [None; 32];
        // Tras la ranura de un salto que no vuelve se empieza de nuevo; tras la de una llamada quedan los fijos.
        let mut quedan = u32::MAX;
        for d in (r.dir..r.dir.saturating_add(r.datos.len() as u64)).step_by(4) {
            let Some(w) = bin.u32(d) else { break };
            let c = campos(w);
            let ahora = std::mem::replace(&mut quedan, match c.op {
                0 if c.fun == 8 => 0,
                2 => 0,
                4 if c.rs == c.rt => 0,
                0 if c.fun == 9 => FIJOS,
                1 if c.rt >= 16 => FIJOS,
                3 => FIJOS,
                _ => u32::MAX,
            });
            let lee = u64::from(c.op) == if ancho == 8 { 0x37 } else { 0x23 };
            let (destino, nuevo) = match c.op {
                0 => (c.rd, if matches!(c.fun, 0x21 | 0x2d) { pag[c.rs].or(pag[c.rt]) } else { None }),
                _ if lee && pag[c.rs].is_none() => (c.rt, pagina(&c)),
                9 | 0x19 | 0x20..=0x27 | 0x37 => {
                    v.extend(pag[c.rs].map(|p: u64| p.wrapping_add_signed(c.i)));
                    (c.rt, None)
                }
                _ if salta(w) || c.op >= 0x28 || c.op == 0x11 => (0, None),
                _ => (c.rt, None),
            };
            pag[destino] = nuevo.filter(|_| destino != 0);
            (0..32).filter(|n| ahora >> n & 1 == 0).for_each(|n| pag[n] = None);
        }
    }
    v.retain(|d| d.is_multiple_of(4) && bin.region(*d).is_some_and(|r| !r.x));
    v.sort_unstable();
    v.dedup();
    v
}

/// Entrada de la PLT: `lui t7; l[wd] t9, n(t7)` y, en un orden u otro, `jr t9` y `addiu t8, t7, n`.
pub(crate) fn es_plt(bin: &Binario, dir: u64) -> bool {
    let w = |k: u64| bin.u32(dir + 4 * k).unwrap_or(0);
    w(0) >> 16 == 0x3c0f && matches!(w(1) >> 16, 0x8df9 | 0xddf9) && [w(2), w(3)].contains(&0x0320_0008)
}

const X: [&str; 32] = [
    "zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp", "ra",
];
/// En n64, r8-r11 son argumentos.
fn registro(n: usize, x64: bool) -> &'static str {
    match n { 8..=11 if x64 => ["a4", "a5", "a6", "a7"][n - 8], 12..=15 if x64 => ["t0", "t1", "t2", "t3"][n - 12], n => X[n] }
}

/// Desensambla una instrucción; lo que no se reconoce queda como `.word`.
pub fn texto(dir: u64, p: u32, x64: bool) -> Texto {
    let suelta = || Texto { nemonico: ".WORD".into(), operandos: format!("0x{p:08x}"), ..Default::default() };
    nombre(dir, p, x64).map_or_else(suelta, |(n, operandos, destino)| {
        let c = campos(p);
        Texto { nemonico: n.to_uppercase(), operandos, destino, termina_bloque: salta(p) && !(c.op == 0 && c.fun == 9 || c.op == 3 || c.op == 1 && c.rt >= 16) }
    })
}
fn nombre(dir: u64, p: u32, x64: bool) -> Option<(String, String, Option<u64>)> {
    let c = campos(p);
    let g = |n: usize| registro(n, x64);
    let (rs, rt, rd) = (g(c.rs), g(c.rt), g(c.rd));
    let hexa = |v: i64| if v < 0 { format!("-0x{:x}", -v) } else if v < 10 { v.to_string() } else { format!("0x{v:x}") };
    let t = |n: &str, o: String| Some((n.to_string(), o, None));
    let cerca = dir.wrapping_add(4).wrapping_add_signed(c.i << 2) & if x64 { u64::MAX } else { 0xffff_ffff };
    let rama = |n: &str, o: &str| Some((n.to_string(), format!("{o}{}0x{cerca:x}", if o.is_empty() { "" } else { ", " }), Some(cerca)));
    let mem = |r: String| format!("{r}, {}({rs})", hexa(c.i));
    match c.op {
        0 => match c.fun {
            0 if p == 0 => t("nop", String::new()),
            0 if p == 0x0000_0040 => t("ssnop", String::new()),
            0 if p == 0x0000_00c0 => t("ehb", String::new()),
            0 | 3 | 0x38 | 0x3b | 0x3c | 0x3f => t(match c.fun { 0 => "sll", 3 => "sra", 0x38 => "dsll", 0x3b => "dsra", 0x3c => "dsll32", _ => "dsra32" }, format!("{rd}, {rt}, {}", c.sa)),
            2 | 0x3a | 0x3e => t(match (c.fun, c.rs) { (2, 0) => "srl", (2, 1) => "rotr", (0x3a, 0) => "dsrl", (0x3a, 1) => "drotr", (0x3e, 0) => "dsrl32", (0x3e, 1) => "drotr32", _ => return None }, format!("{rd}, {rt}, {}", c.sa)),
            1 => t(if c.rt & 1 == 1 { "movt" } else { "movf" }, format!("{rd}, {rs}, $fcc{}", c.rt >> 2)),
            4 | 6 | 7 | 0x14 | 0x16 | 0x17 => t(match (c.fun, c.sa) { (4, _) => "sllv", (6, 0) => "srlv", (6, _) => "rotrv", (7, _) => "srav", (0x14, _) => "dsllv", (0x16, 0) => "dsrlv", (0x16, _) => "drotrv", _ => "dsrav" }, format!("{rd}, {rt}, {rs}")),
            8 => t("jr", rs.into()),
            9 => t("jalr", if c.rd == 31 { rs.into() } else { format!("{rd}, {rs}") }),
            0x0a | 0x0b => t(if c.fun == 0x0a { "movz" } else { "movn" }, format!("{rd}, {rs}, {rt}")),
            0x0c => t("syscall", String::new()),
            0x0d => t("break", format!("{}", p >> 16 & 0x3ff)),
            0x0f => t("sync", String::new()),
            0x10 | 0x12 => t(if c.fun == 0x10 { "mfhi" } else { "mflo" }, rd.into()),
            0x11 | 0x13 => t(if c.fun == 0x11 { "mthi" } else { "mtlo" }, rs.into()),
            0x18..=0x1f => t(["mult", "multu", "div", "divu", "dmult", "dmultu", "ddiv", "ddivu"][c.fun as usize - 0x18], format!("{rs}, {rt}")),
            0x21 | 0x25 | 0x2d if c.rt == 0 => t("move", format!("{rd}, {rs}")),
            0x23 | 0x2f if c.rs == 0 => t(if c.fun == 0x23 { "negu" } else { "dnegu" }, format!("{rd}, {rt}")),
            0x27 if c.rt == 0 => t("not", format!("{rd}, {rs}")),
            0x20..=0x2f if !matches!(c.fun, 0x28 | 0x29) => t(["add", "addu", "sub", "subu", "and", "or", "xor", "nor", "", "", "slt", "sltu", "dadd", "daddu", "dsub", "dsubu"][c.fun as usize - 0x20], format!("{rd}, {rs}, {rt}")),
            0x30..=0x34 | 0x36 => t(["tge", "tgeu", "tlt", "tltu", "teq", "", "tne"][c.fun as usize - 0x30], format!("{rs}, {rt}")),
            _ => None,
        },
        1 => match c.rt {
            0..=3 | 16..=19 => {
                if c.rs == 0 && c.rt == 17 { return rama("bal", "") }
                rama([["bltz", "bgez", "bltzl", "bgezl"], ["bltzal", "bgezal", "bltzall", "bgezall"]][c.rt >> 4][c.rt & 3], rs)
            }
            8..=12 | 14 => t(["tgei", "tgeiu", "tlti", "tltiu", "teqi", "", "tnei"][c.rt - 8], format!("{rs}, {}", hexa(c.i))),
            31 => t("synci", format!("{}({rs})", hexa(c.i))),
            _ => None,
        },
        2 | 3 => {
            let d = dir.wrapping_add(4) & !0xfff_ffff | u64::from(p & 0x3ff_ffff) << 2;
            Some((if c.op == 2 { "j" } else { "jal" }.into(), format!("0x{d:x}"), Some(d)))
        }
        4 if c.rs == 0 && c.rt == 0 => rama("b", ""),
        4 | 5 | 0x14 | 0x15 => {
            let n = match c.op { 4 => "beq", 5 => "bne", 0x14 => "beql", _ => "bnel" };
            if c.rt == 0 { rama(&n.replace("beq", "beqz").replace("bne", "bnez"), rs) } else { rama(n, &format!("{rs}, {rt}")) }
        }
        6 | 7 | 0x16 | 0x17 if c.rt == 0 => rama(match c.op { 6 => "blez", 7 => "bgtz", 0x16 => "blezl", _ => "bgtzl" }, rs),
        9 | 0x19 if c.rs == 0 => t("li", format!("{rt}, {}", hexa(c.i))),
        8..=0x0b | 0x18 | 0x19 => t(match c.op { 8 => "addi", 9 => "addiu", 0x0a => "slti", 0x0b => "sltiu", 0x18 => "daddi", _ => "daddiu" }, format!("{rt}, {rs}, {}", hexa(c.i))),
        0x0c..=0x0e => t(["andi", "ori", "xori"][c.op as usize - 0x0c], format!("{rt}, {rs}, 0x{:x}", p & 0xffff)),
        0x0f if c.rs == 0 => t("lui", format!("{rt}, 0x{:x}", p & 0xffff)),
        0x11 => cop1(p, &c, rt, rama),
        0x13 => {
            let (fr, ft, fs, fd) = (c.rs, c.rt, c.rd, c.sa);
            match c.fun {
                0 | 1 | 5 => t(["lwxc1", "ldxc1", "", "", "", "luxc1"][c.fun as usize], format!("f{fd}, {rt}({rs})")),
                8 | 9 | 13 => t(["swxc1", "sdxc1", "", "", "", "suxc1"][c.fun as usize - 8], format!("f{fs}, {rt}({rs})")),
                15 => t("prefx", format!("{rt}({rs})")),
                32..=63 if c.fun & 7 < 2 => t(&format!("{}.{}", ["madd", "msub", "nmadd", "nmsub"][(c.fun >> 3 & 3) as usize], ["s", "d"][c.fun as usize & 1]), format!("f{fd}, f{fr}, f{fs}, f{ft}")),
                _ => None,
            }
        }
        0x1c => match c.fun {
            0 | 1 | 4 | 5 => t(["madd", "maddu", "", "", "msub", "msubu"][c.fun as usize], format!("{rs}, {rt}")),
            2 => t("mul", format!("{rd}, {rs}, {rt}")),
            0x20 | 0x21 | 0x24 | 0x25 => t(["clz", "clo", "", "", "dclz", "dclo"][c.fun as usize - 0x20], format!("{rd}, {rs}")),
            0x3f => t("sdbbp", String::new()),
            _ => None,
        },
        0x1f => match (c.fun, c.sa) {
            (0..=3, a) => t(["ext", "dextm", "dextu", "dext"][c.fun as usize], format!("{rt}, {rs}, {}, {}", a + if c.fun == 2 { 32 } else { 0 }, c.rd + if c.fun == 1 { 33 } else { 1 })),
            (4..=7, a) => {
                let (pos, msb) = (a as i64 + if c.fun == 6 { 32 } else { 0 }, c.rd as i64 + if c.fun == 5 || c.fun == 6 { 32 } else { 0 });
                t(["ins", "dinsm", "dinsu", "dins"][c.fun as usize - 4], format!("{rt}, {rs}, {pos}, {}", msb - pos + 1))
            }
            (0x20, 2 | 16 | 24) => t(match c.sa { 2 => "wsbh", 16 => "seb", _ => "seh" }, format!("{rd}, {rt}")),
            (0x24, 2 | 5) => t(if c.sa == 2 { "dsbh" } else { "dshd" }, format!("{rd}, {rt}")),
            (0x3b, _) => t("rdhwr", format!("{rt}, ${}", c.rd)),
            _ => None,
        },
        0x1a | 0x1b | 0x20..=0x28 | 0x29..=0x2e | 0x30 | 0x34 | 0x37 | 0x38 | 0x3c | 0x3f => {
            let n = match c.op {
                0x1a => "ldl", 0x1b => "ldr", 0x20 => "lb", 0x21 => "lh", 0x22 => "lwl", 0x23 => "lw", 0x24 => "lbu", 0x25 => "lhu", 0x26 => "lwr", 0x27 => "lwu",
                0x28 => "sb", 0x29 => "sh", 0x2a => "swl", 0x2b => "sw", 0x2c => "sdl", 0x2d => "sdr", 0x2e => "swr", 0x30 => "ll", 0x34 => "lld", 0x37 => "ld", 0x38 => "sc", 0x3c => "scd", _ => "sd",
            };
            t(n, mem(rt.into()))
        }
        0x31 | 0x35 | 0x39 | 0x3d => t(match c.op { 0x31 => "lwc1", 0x35 => "ldc1", 0x39 => "swc1", _ => "sdc1" }, mem(format!("f{}", c.rt))),
        0x33 => t("pref", format!("{}, {}({rs})", c.rt, hexa(c.i))),
        _ => None,
    }
}
type Nombre = Option<(String, String, Option<u64>)>;
fn cop1(p: u32, c: &Campos, rt: &str, rama: impl Fn(&str, &str) -> Nombre) -> Nombre {
    let t = |n: &str, o: String| Some((n.to_string(), o, None));
    let (ft, fs, fd) = (c.rt, c.rd, c.sa);
    match c.rs {
        0..=7 => t(["mfc1", "dmfc1", "cfc1", "mfhc1", "mtc1", "dmtc1", "ctc1", "mthc1"][c.rs], if matches!(c.rs, 2 | 6) { format!("{rt}, ${fs}") } else { format!("{rt}, f{fs}") }),
        8 => rama(["bc1f", "bc1t", "bc1fl", "bc1tl"][ft & 3], &if ft >> 2 == 0 { String::new() } else { format!("$fcc{}", ft >> 2) }),
        16 | 17 | 20 | 21 => {
            let s = match c.rs { 16 => "s", 17 => "d", 20 => "w", _ => "l" };
            let n = match c.fun {
                0..=3 => return t(&format!("{}.{s}", ["add", "sub", "mul", "div"][c.fun as usize]), format!("f{fd}, f{fs}, f{ft}")),
                4..=7 => ["sqrt", "abs", "mov", "neg"][c.fun as usize - 4],
                8..=15 => return t(&format!("{}.{}.{s}", ["round", "trunc", "ceil", "floor"][c.fun as usize & 3], if c.fun < 12 { "l" } else { "w" }), format!("f{fd}, f{fs}")),
                17 => return t(&format!("{}.{s}", if ft & 1 == 1 { "movt" } else { "movf" }), format!("f{fd}, f{fs}, $fcc{}", ft >> 2)),
                18 | 19 => return t(&format!("{}.{s}", if c.fun == 18 { "movz" } else { "movn" }), format!("f{fd}, f{fs}, {rt}")),
                21 => "recip",
                22 => "rsqrt",
                32 => "cvt.s",
                33 => "cvt.d",
                36 => "cvt.w",
                37 => "cvt.l",
                48..=63 => {
                    let n = ["f", "un", "eq", "ueq", "olt", "ult", "ole", "ule", "sf", "ngle", "seq", "ngl", "lt", "nge", "le", "ngt"][c.fun as usize - 48];
                    let cc = if fd >> 2 == 0 { String::new() } else { format!("$fcc{}, ", fd >> 2) };
                    return t(&format!("c.{n}.{s}"), format!("{cc}f{fs}, f{ft}"));
                }
                _ => return None,
            };
            t(&format!("{n}.{s}"), format!("f{fd}, f{fs}"))
        }
        _ => { let _ = p; None }
    }
}

#[cfg(test)]
mod pruebas {
    use super::*;

    #[test]
    fn textos() {
        for (p, x64, n, o) in [
            (0x27bd_ffe0, false, "ADDIU", "sp, sp, -0x20"),
            (0x3c1c_0002, false, "LUI", "gp, 0x2"),
            (0x0320_f809, false, "JALR", "t9"),
            (0x03e0_0008, false, "JR", "ra"),
            (0, false, "NOP", ""),
            (0x8f99_8018, false, "LW", "t9, -0x7fe8(gp)"),
            (0xffbf_0018, true, "SD", "ra, 0x18(sp)"),
            (0x1000_0003, false, "B", "0x1010"),
            (0x1440_ffff, false, "BNEZ", "v0, 0x1000"),
            (0x4622_1082, false, "MUL.D", "f2, f2, f2"),
            (0x7c04_2420, false, "SEB", "a0, a0"),
            (0x0002_103c, true, "DSLL32", "v0, v0, 0"),
        ] {
            let t = texto(0x1000, p, x64);
            assert_eq!((t.nemonico.as_str(), t.operandos.as_str()), (n, o), "{p:08x}");
        }
        assert!(texto(0, 0x03e0_0008, false).termina_bloque && !texto(0, 0x0320_f809, false).termina_bloque);
        for i in 0..2_000_000u32 {
            texto(u64::MAX - 7, i.wrapping_mul(0x9e37_79b1), i & 1 == 0);
        }
    }
}
