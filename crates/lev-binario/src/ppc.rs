//! PowerPC (System V de 32 bits y ELFv2 de 64, en los dos órdenes): recorrido del código y desensamblado.

use crate::analisis::{Contexto, Flujo, Paso, Pila, Tabla};
use crate::modelo::Binario;
use crate::valores::{Registros, Texto, Valor};

struct Campos {
    op: u32,
    /// Registro de resultado, u origen en las operaciones lógicas y las escrituras.
    rt: usize,
    ra: usize,
    rb: usize,
    /// Código ampliado de 10 bits.
    xo: u32,
    /// Inmediato de 16 bits con signo.
    i: i64,
}
fn campos(p: u32) -> Campos {
    let c = |b: u32| (p >> b & 31) as usize;
    Campos { op: p >> 26, rt: c(21), ra: c(16), rb: c(11), xo: p >> 1 & 0x3ff, i: (p as i16).into() }
}

/// Registros que una llamada puede cambiar: r0 y r3-r12. r2 se repone al volver.
const VOLATILES: u32 = 0x1ff9;

/// Entrada de una función por detrás del cálculo de la TOC: dirección de la función.
pub(crate) fn global(bin: &Binario, d: u64) -> u64 {
    let w = |x: u64| bin.u32(x).unwrap_or(0) >> 16;
    // `addis r2, r12, n` (o `lis r2, n` en un programa de direcciones fijas); `addi r2, r2, n`
    if bin.arquitectura.bytes_puntero() == 8 && matches!(w(d.wrapping_sub(8)), 0x3c4c | 0x3c40) && w(d.wrapping_sub(4)) == 0x3842 { d.wrapping_sub(8) } else { d }
}
/// Base de la TOC: la que calculan las funciones al empezar, si es siempre la misma.
pub(crate) fn toc(bin: &Binario) -> Option<u64> {
    if let Some(s) = bin.simbolos.iter().find(|s| s.original == ".TOC.") {
        return Some(s.dir);
    }
    let mut cuenta: std::collections::BTreeMap<u64, u32> = std::collections::BTreeMap::new();
    for r in bin.regiones.iter().filter(|r| r.x) {
        let o = bin.orden();
        for p in (0..r.datos.len().saturating_sub(7)).step_by(4) {
            let (Some(a), Some(b)) = (o.u32(&r.datos, p), o.u32(&r.datos, p + 4)) else { break };
            let base = match a >> 16 { 0x3c4c => r.dir + p as u64, 0x3c40 => 0, _ => continue };
            if b >> 16 == 0x3842 {
                let v = base.wrapping_add_signed(i64::from((a << 16) as i32) + i64::from(b as i16));
                *cuenta.entry(v).or_default() += 1;
            }
        }
    }
    // Una pareja casual de datos no decide; dos bases de verdad, sí impiden saberla.
    let total: u32 = cuenta.values().sum();
    cuenta.into_iter().max_by_key(|x| x.1).filter(|x| x.1 * 20 >= total * 19).map(|x| x.0)
}

/// Registro base y desplazamiento de la ranura que lee un trozo de la PLT.
fn plt(bin: &Binario, d: u64) -> Option<(usize, i64)> {
    let w = |k: u64| bin.u32(d.wrapping_add(4 * k)).unwrap_or(0);
    let bajo = |p: u32| i64::from(p as i16);
    if bin.arquitectura.bytes_puntero() == 8 {
        // [std r2, 24(r1)]; [addis r12, r2, n]; ld r12, n(r12); mtctr r12; bctr
        let k = u64::from(w(0) == 0xf841_0018);
        let (alto, k, base) = if w(k) >> 16 == 0x3d82 { (bajo(w(k)) << 16, k + 1, 0xe98c) } else { (0, k, 0xe982) };
        return (w(k) >> 16 == base && w(k) & 3 == 0 && w(k + 1) == 0x7d89_03a6 && w(k + 2) == 0x4e80_0420).then(|| (2, alto + bajo(w(k))));
    }
    // [addis r11, r30, n | lis r11, n]; lwz r11, n(r11); mtctr r11; bctr
    let (r, alto, k) = match w(0) >> 16 { 0x3d7e => (30, bajo(w(0)) << 16, 1), 0x3d60 => (0, bajo(w(0)) << 16, 1), _ => (30, 0, 0) };
    (w(k) >> 16 == if k == 1 { 0x816b } else { 0x817e } && w(k + 1) == 0x7d69_03a6 && w(k + 2) == 0x4e80_0420).then(|| (r, alto + bajo(w(k))))
}
/// Lo que vale r30 en los trozos de PLT de código independiente de la posición de 32 bits: la única base con la que todos
/// leen una ranura de importación.
pub(crate) fn base_plt(bin: &Binario) -> Option<u64> {
    let ranuras: std::collections::BTreeSet<u64> = bin.importaciones.iter().filter_map(|i| i.ranura).collect();
    let mut ks: Vec<i64> = vec![];
    for r in bin.regiones.iter().filter(|r| r.x) {
        let mut d = r.dir.next_multiple_of(4);
        while d.saturating_add(16) <= r.dir.saturating_add(r.datos.len() as u64) {
            if let Some((30, k)) = plt(bin, d) {
                ks.push(k);
                d += 12;
            }
            d += 4;
        }
    }
    ks.sort_unstable();
    ks.dedup();
    let (k0, kz) = (*ks.first()?, *ks.last()?);
    // Una función propia que se puede sustituir también pasa por aquí: su ranura ya apunta a código.
    let sirve = |b: u64, k: i64| {
        let d = b.wrapping_add_signed(k) & 0xffff_ffff;
        ranuras.contains(&d) || bin.puntero(d).is_some_and(|p| bin.es_codigo(p))
    };
    let mut bases = std::collections::BTreeSet::new();
    for (r, k) in ranuras.iter().flat_map(|r| ks.iter().map(move |k| (r, *k))).take(1 << 20) {
        let b = r.wrapping_add_signed(-k) & 0xffff_ffff;
        if sirve(b, k0) && sirve(b, kz) && !bases.contains(&b) && ks.iter().all(|k| sirve(b, *k)) {
            bases.insert(b);
        }
    }
    bases.first().copied().filter(|_| bases.len() == 1)
}
/// ¿Es un trozo de PLT que cuenta con r30?
pub(crate) fn plt_con_base(bin: &Binario, d: u64) -> bool {
    matches!(plt(bin, d), Some((30, _)))
}
pub(crate) fn es_plt(bin: &Binario, d: u64) -> bool {
    plt(bin, d).is_some()
}

/// Destino de un salto: el de la ranura si es un trozo de la PLT, y si no, el inicio de la función.
fn destino(cx: &Contexto, d: u64, r: &Registros) -> Result<Valor, u64> {
    let Some((b, k)) = plt(cx.bin, d) else { return Err(d) };
    let v = r.suma_k(if b == 0 { Some(Valor::Const(0)) } else { r.val(b) }, k);
    r.lee(cx, v, 0, cx.bin.arquitectura.bytes_puntero() as u8, false).ok_or(d)
}

pub(crate) fn paso(cx: &Contexto, dir: u64, r: &mut Registros, tablas: &mut Vec<Tabla>) -> Paso {
    let mut x = Paso { largo: 4, ..Default::default() };
    let x64 = cx.bin.arquitectura.bytes_puntero() == 8;
    let masc = if x64 { u64::MAX } else { 0xffff_ffff };
    let Some(w) = cx.bin.u32(dir).filter(|w| *w != 0 && dir.is_multiple_of(4)) else { x.flujo = Flujo::Invalida; return x };
    let c = campos(w);
    let base = if w & 2 != 0 { 0 } else { dir };
    let enlaza = w & 1 != 0;
    let cero = |r: &Registros, n: usize| if n == 0 { Some(Valor::Const(0)) } else { r.val(n) };
    // `li r0, k` y similares hacen que r0 valga algo; como base de una dirección es siempre cero.
    let (mut nuevo, mut escribe, mut otro) = (None, None, None);
    match c.op {
        16 | 18 => {
            let k = if c.op == 18 { i64::from((w & 0x3ff_fffc) << 6) << 32 >> 38 } else { c.i & !3 };
            let d = base.wrapping_add_signed(k) & masc;
            // BO = 20: siempre.
            let siempre = c.op == 18 || c.rt & 20 == 20;
            if enlaza && d == dir.wrapping_add(4) {
                // Solo sirve para conocer la dirección.
                r.enlace = Some(Valor::Const(d));
                return x;
            }
            x.flujo = match (enlaza, siempre) {
                (true, _) => {
                    x.quiza = !siempre;
                    match destino(cx, d, r) { Ok(v) => r.llama(cx, Some(v)), Err(d) => Flujo::Llamada(global(cx.bin, d)) }
                }
                (false, true) => match destino(cx, d, r) {
                    Ok(v) => r.salta(cx, Some(v), tablas),
                    // Volver al principio de la propia función no es llamarla.
                    Err(d) if d > dir => Flujo::Salto(global(cx.bin, d)),
                    Err(d) => Flujo::Salto(d),
                },
                _ => Flujo::Condicional(d),
            };
            if enlaza { r.llamada(VOLATILES); r.enlace = None }
            return x;
        }
        19 if matches!(c.xo, 16 | 528) => {
            let siempre = c.rt & 20 == 20;
            if enlaza {
                x.quiza = !siempre;
                x.flujo = if c.xo == 528 { r.llama(cx, r.cuenta) } else { Flujo::Sigue };
                r.llamada(VOLATILES);
                r.enlace = None;
                return x;
            }
            x.flujo = if c.xo == 16 { Flujo::Retorno } else { r.salta(cx, r.cuenta, tablas) };
            // Un retorno condicional sigue por la siguiente.
            if !siempre {
                x.flujo = if c.xo == 16 { x.retorna = true; Flujo::Sigue } else { Flujo::Invalida };
            }
            return x;
        }
        19 => {}
        17 => {}
        // Comparación sin signo con una constante: la de límites de una tabla, si después se salta según ella.
        10 => r.cota = Some((w & 0xffff) + 1),
        11 => {}
        3 => if c.rt == 31 { x.flujo = Flujo::Fin },
        2 => {}
        7 | 8 | 12 | 13 => escribe = Some(c.rt),
        14 => { nuevo = r.suma_k(cero(r, c.ra), c.i); escribe = Some(c.rt) }
        15 => { nuevo = r.suma_k(cero(r, c.ra), c.i << 16); escribe = Some(c.rt) }
        24 => { if let Some(v) = r.constante(c.rt) { nuevo = Some(Valor::Const(v | u64::from(w & 0xffff))) } escribe = Some(c.ra) }
        20 | 21 | 23 | 25..=30 => escribe = Some(c.ra),
        31 => match c.xo {
            // MFLR, MFCTR, MTLR y MTCTR.
            339 => { nuevo = match c.ra { 8 => r.enlace, 9 => r.cuenta, _ => None }; escribe = Some(c.rt) }
            467 => match c.ra { 8 => r.enlace = r.val(c.rt), 9 => r.cuenta = r.val(c.rt), _ => {} },
            266 | 778 => { nuevo = r.suma(r.val(c.ra), r.val(c.rb)); escribe = Some(c.rt) }
            // SUBF de una constante: `mr` por OR; extensión de una entrada ya leída con signo.
            444 if c.rt == c.rb => { nuevo = r.val(c.rt); escribe = Some(c.ra) }
            986 => { nuevo = r.val(c.rt).filter(|v| matches!(v, Valor::Carga { signo: true, .. })); escribe = Some(c.ra) }
            // Lecturas con índice.
            23 | 87 | 279 | 343 | 341 | 21 => {
                let (n, s) = match c.xo { 23 => (4, false), 87 => (1, false), 279 => (2, false), 343 => (2, true), 341 => (4, true), _ => (8, false) };
                nuevo = r.lee(cx, r.suma(cero(r, c.ra), r.val(c.rb)), 0, n, s);
                // En 32 bits no hay diferencia entre leer con signo o sin él.
                if let (Some(Valor::Carga { signo, .. }), 4, false) = (&mut nuevo, n, x64) { *signo = true }
                escribe = Some(c.rt);
            }
            55 | 119 | 311 | 375 | 373 | 53 => { escribe = Some(c.rt); otro = Some(c.ra) }
            20 | 52 | 84 | 116 | 276 | 534 | 790 | 532 | 597 | 533 | 19 | 371 | 595 | 659 | 755 | 128 => escribe = Some(c.rt),
            0 | 32 if c.xo == 32 && w >> 21 & 1 == 0 => {}
            // Escrituras, comparaciones, caché, sincronización, trampas y coma flotante.
            0 | 32 | 4 | 68 => if c.xo == 4 && c.rt == 31 { x.flujo = Flujo::Fin },
            151 | 215 | 407 | 149 | 150 | 214 | 694 | 726 | 662 | 918 | 660 | 661 | 725 | 144 | 512 | 576 | 598 | 854 | 54 | 86 | 246 | 278 | 470 | 758 | 982 | 1014 | 30 | 306 | 566 | 192 | 224 => {}
            183 | 247 | 439 | 181 => escribe = Some(c.ra),
            // MFVSRD, MFVSRWZ y MFVSRLD escriben en un registro general.
            51 | 115 | 307 => escribe = Some(c.ra),
            535 | 567 | 599 | 631 | 663 | 695 | 727 | 759 | 983 | 855 | 887 | 179 | 211 | 243 | 403 | 435 => if matches!(c.xo, 567 | 631 | 695 | 759) { escribe = Some(c.ra) },
            7 | 39 | 71 | 103 | 359 | 6 | 38 | 135 | 167 | 199 | 231 | 487 => {}
            12 | 76 | 140 | 268 | 332 | 364 | 396 | 524 | 588 | 652 | 716 | 780 | 812 | 844 | 876 | 908 | 940 | 972 | 1004 | 269 | 301 | 397 | 429 | 781 | 813 | 845 | 877 | 909 | 941 | 973 | 1005 => {}
            146 | 178 | 210 | 242 | 274 | 498 | 434 | 402 | 370 | 83 => x.rara = true,
            _ => {
                let xo = c.xo & 0x1ff;
                if c.xo & 31 == 15 {
                    // ISEL
                    escribe = Some(c.rt);
                } else if matches!(xo, 8 | 9 | 10 | 11 | 40 | 73 | 75 | 104 | 136 | 138 | 200 | 202 | 232 | 233 | 234 | 235 | 266 | 457 | 459 | 489 | 491 | 393 | 395 | 425 | 427) || matches!(c.xo, 265 | 267 | 777 | 779 | 755) {
                    escribe = Some(c.rt);
                } else if matches!(c.xo, 24 | 26 | 27 | 28 | 58 | 60 | 122 | 124 | 284 | 316 | 378 | 412 | 444 | 476 | 506 | 508 | 536 | 538 | 539 | 570 | 792 | 794 | 824 | 826 | 827 | 922 | 954 | 986 | 890 | 891 | 445 | 252 | 155 | 187 | 219 | 154 | 186) {
                    escribe = Some(c.ra);
                } else {
                    x.flujo = Flujo::Invalida;
                    return x;
                }
            }
        },
        32..=35 | 40..=43 => {
            let (n, s) = match c.op & !1 { 32 => (4, !x64), 34 => (1, false), 40 => (2, false), _ => (2, true) };
            nuevo = r.lee(cx, cero(r, c.ra), c.i, n, s);
            escribe = Some(c.rt);
            if c.op & 1 == 1 { otro = Some(c.ra) }
        }
        37 | 39 | 45 => {
            // `stwu r1, -n(r1)` reserva el marco.
            if c.op == 37 && c.ra == 1 && c.rt == 1 { x.pila = Pila::Mueve(-c.i) } else { escribe = Some(c.ra); nuevo = r.suma_k(r.val(c.ra), c.i) }
        }
        36 | 38 | 44 | 47 | 48 | 50 | 52 | 54 => {}
        49 | 51 | 53 | 55 => escribe = Some(c.ra),
        // LMW: del registro en adelante.
        46 => { (c.rt..32).for_each(|n| r.pon(n, None)); return x }
        58 if x64 => {
            // LD, LDU y LWA.
            let k = c.i & !3;
            let toc = w == 0xe841_0018;
            if !toc {
                nuevo = r.lee(cx, cero(r, c.ra), k, if w & 3 == 2 { 4 } else { 8 }, w & 3 == 2);
                escribe = Some(c.rt);
                if w & 3 == 1 { otro = Some(c.ra) }
            }
        }
        62 if x64 => if w & 3 == 1 {
            if c.ra == 1 && c.rt == 1 { x.pila = Pila::Mueve(-(c.i & !3)) } else { escribe = Some(c.ra) }
        },
        4 | 57 | 59 | 60 | 61 | 63 => {}
        56 if x64 => {}
        _ => { x.flujo = Flujo::Invalida; return x }
    }
    if let Some(d) = otro {
        if d == 1 { x.pila = Pila::Desconocida }
        r.pon(d, None);
    }
    if let Some(d) = escribe {
        if d == 1 {
            x.pila = match (c.op, c.ra) {
                (14, 1) => Pila::Mueve(-c.i),
                _ => Pila::Desconocida,
            };
        }
        // ADDIS solo forma la mitad alta, y r2 es la base de los datos: aún no citan nada.
        if let (Some(Valor::Const(v)), true) = (nuevo, c.op != 15 && d != 2 && d != 0) { x.cita = Some(v) }
        r.altos = r.altos & !(1 << d) | u32::from(c.op == 15) << d;
        r.pon(d, nuevo);
    }
    x
}

fn gpr(n: usize) -> String { format!("r{n}") }
/// Desensambla una instrucción; lo que no se reconoce queda como `.word`.
pub fn texto(dir: u64, p: u32, x64: bool) -> Texto {
    nombre(dir, p, x64).unwrap_or_else(|| Texto { nemonico: ".WORD".into(), operandos: format!("0x{p:08x}"), ..Default::default() })
}
fn nombre(dir: u64, p: u32, x64: bool) -> Option<Texto> {
    let c = campos(p);
    let hexa = |v: i64| if v < 0 { format!("-0x{:x}", -v) } else if v < 10 { v.to_string() } else { format!("0x{v:x}") };
    let (rt, ra, rb) = (gpr(c.rt), gpr(c.ra), gpr(c.rb));
    let cero = if c.ra == 0 { "0".to_string() } else { ra.clone() };
    let t = |n: &str, o: String| Some(Texto { nemonico: n.to_uppercase(), operandos: o, ..Default::default() });
    let punto = |n: &str| if p & 1 == 1 { format!("{n}.") } else { n.to_string() };
    let (sh, mb, me) = (c.rb, p >> 6 & 31, p >> 1 & 31);
    // Condición de un salto.
    let cond = |sufijo: &str| {
        let (cr, bit) = (c.ra >> 2, c.ra & 3);
        let campo = if cr == 0 { String::new() } else { format!("cr{cr}") };
        let n = match c.rt & 0x1e {
            x if x & 20 == 20 => return Some((format!("b{sufijo}"), String::new())),
            x if x & 4 == 4 => format!("b{}{sufijo}", if x & 8 == 8 { ["lt", "gt", "eq", "so"][bit] } else { ["ge", "le", "ne", "ns"][bit] }),
            x if x & 16 == 16 => return Some((format!("bd{}{sufijo}", if x & 2 == 2 { "z" } else { "nz" }), String::new())),
            _ => return None,
        };
        Some((n, campo))
    };
    let junta = |a: String, b: String| if a.is_empty() || b.is_empty() { a + &b } else { format!("{a}, {b}") };
    match c.op {
        3 | 2 => t(if c.op == 3 { "twi" } else { "tdi" }, format!("{}, {ra}, {}", c.rt, hexa(c.i))),
        7 => t("mulli", format!("{rt}, {ra}, {}", hexa(c.i))),
        8 => t("subfic", format!("{rt}, {ra}, {}", hexa(c.i))),
        10 | 11 => {
            let n = match (c.op, c.rt & 1) { (10, 0) => "cmplwi", (10, _) => "cmpldi", (_, 0) => "cmpwi", _ => "cmpdi" };
            t(n, junta(if c.rt >> 2 == 0 { String::new() } else { format!("cr{}", c.rt >> 2) }, format!("{ra}, {}", if c.op == 10 { hexa(i64::from(p & 0xffff)) } else { hexa(c.i) })))
        }
        12 | 13 => t(if c.op == 12 { "addic" } else { "addic." }, format!("{rt}, {ra}, {}", hexa(c.i))),
        14 if c.ra == 0 => t("li", format!("{rt}, {}", hexa(c.i))),
        15 if c.ra == 0 => t("lis", format!("{rt}, {}", hexa(c.i))),
        14 | 15 => t(if c.op == 14 { "addi" } else { "addis" }, format!("{rt}, {ra}, {}", hexa(c.i))),
        16 | 18 => {
            let k = if c.op == 18 { i64::from((p & 0x3ff_fffc) << 6) << 32 >> 38 } else { c.i & !3 };
            let d = if p & 2 != 0 { 0 } else { dir }.wrapping_add_signed(k) & if x64 { u64::MAX } else { 0xffff_ffff };
            let l = p & 1 == 1;
            let (n, o) = if c.op == 18 { (if l { "bl".into() } else { "b".into() }, String::new()) } else { cond(if l { "l" } else { "" })? };
            Some(Texto { nemonico: n.to_uppercase(), operandos: junta(o, format!("0x{d:x}")), destino: Some(d), termina_bloque: !l })
        }
        17 => t("sc", String::new()),
        19 => match c.xo {
            16 | 528 => {
                let l = p & 1 == 1;
                let (n, o) = cond(match (c.xo, l) { (16, false) => "lr", (16, true) => "lrl", (_, false) => "ctr", _ => "ctrl" })?;
                Some(Texto { nemonico: n.to_uppercase(), operandos: o, destino: None, termina_bloque: !l })
            }
            0 => t("mcrf", format!("cr{}, cr{}", c.rt >> 2, c.ra >> 2)),
            150 => t("isync", String::new()),
            33 | 129 | 193 | 225 | 257 | 289 | 417 | 449 => {
                let n = match c.xo { 33 => "crnor", 129 => "crandc", 193 => "crxor", 225 => "crnand", 257 => "crand", 289 => "creqv", 417 => "crorc", _ => "cror" };
                t(n, format!("{}, {}, {}", c.rt, c.ra, c.rb))
            }
            _ => None,
        },
        20 | 21 | 23 => t(&punto(match c.op { 20 => "rlwimi", 21 => "rlwinm", _ => "rlwnm" }), if c.op == 23 { format!("{ra}, {rt}, {rb}, {mb}, {me}") } else { format!("{ra}, {rt}, {sh}, {mb}, {me}") }),
        24 if p == 0x6000_0000 => t("nop", String::new()),
        24..=29 => t(["ori", "oris", "xori", "xoris", "andi.", "andis."][c.op as usize - 24], format!("{ra}, {rt}, 0x{:x}", p & 0xffff)),
        30 => {
            let (sh, m) = (sh as u32 | (p >> 1 & 1) << 5, (p >> 6 & 31) | (p >> 5 & 1) << 5);
            match p >> 2 & 7 {
                x @ 0..=3 => t(&punto(["rldicl", "rldicr", "rldic", "rldimi"][x as usize]), format!("{ra}, {rt}, {sh}, {m}")),
                4 => t(&punto(if p >> 1 & 1 == 0 { "rldcl" } else { "rldcr" }), format!("{ra}, {rt}, {rb}, {m}")),
                _ => None,
            }
        }
        31 => op31(p, &c, &cero),
        32..=55 => {
            let n = ["lwz", "lwzu", "lbz", "lbzu", "stw", "stwu", "stb", "stbu", "lhz", "lhzu", "lha", "lhau", "sth", "sthu", "lmw", "stmw", "lfs", "lfsu", "lfd", "lfdu", "stfs", "stfsu", "stfd", "stfdu"][c.op as usize - 32];
            t(n, format!("{}{}, {}({cero})", if c.op >= 48 { "f" } else { "r" }, c.rt, hexa(c.i)))
        }
        58 | 62 => {
            let n = match (c.op, p & 3) { (58, 0) => "ld", (58, 1) => "ldu", (58, 2) => "lwa", (62, 0) => "std", (62, 1) => "stdu", (62, 2) => "stq", _ => return None };
            t(n, format!("{rt}, {}({cero})", hexa(c.i & !3)))
        }
        57 | 61 => {
            let (n, k, v) = match (c.op, p & 7) {
                (57, x) if x & 3 == 2 => ("lxsd", c.i & !3, format!("v{}", c.rt)),
                (57, x) if x & 3 == 3 => ("lxssp", c.i & !3, format!("v{}", c.rt)),
                (61, 1) => ("lxv", c.i & !15, format!("vs{}", c.rt as u32 | (p >> 3 & 1) << 5)),
                (61, 5) => ("stxv", c.i & !15, format!("vs{}", c.rt as u32 | (p >> 3 & 1) << 5)),
                (61, x) if x & 3 == 2 => ("stxsd", c.i & !3, format!("v{}", c.rt)),
                (61, x) if x & 3 == 3 => ("stxssp", c.i & !3, format!("v{}", c.rt)),
                _ => return None,
            };
            t(n, format!("{v}, {}({cero})", hexa(k)))
        }
        59 | 63 => reales(p, &c),
        _ => None,
    }
}
fn op31(p: u32, c: &Campos, cero: &str) -> Option<Texto> {
    let (rt, ra, rb) = (gpr(c.rt), gpr(c.ra), gpr(c.rb));
    let t = |n: &str, o: String| Some(Texto { nemonico: n.to_uppercase(), operandos: o, ..Default::default() });
    let punto = |n: &str| if p & 1 == 1 { format!("{n}.") } else { n.to_string() };
    let campo = if c.rt >> 2 == 0 { String::new() } else { format!("cr{}, ", c.rt >> 2) };
    if c.xo & 31 == 15 {
        return t("isel", format!("{rt}, {cero}, {rb}, {}", p >> 6 & 31));
    }
    let n = match c.xo {
        0 => return t(if c.rt & 1 == 0 { "cmpw" } else { "cmpd" }, format!("{campo}{ra}, {rb}")),
        32 => return t(if c.rt & 1 == 0 { "cmplw" } else { "cmpld" }, format!("{campo}{ra}, {rb}")),
        4 if c.rt == 31 => return t("trap", String::new()),
        4 | 68 => return t(if c.xo == 4 { "tw" } else { "td" }, format!("{}, {ra}, {rb}", c.rt)),
        19 => return if p >> 20 & 1 == 1 { t("mfocrf", format!("{rt}, 0x{:x}", p >> 12 & 0xff)) } else { t("mfcr", rt) },
        144 => return t(if p >> 20 & 1 == 1 { "mtocrf" } else { "mtcrf" }, format!("0x{:x}, {rt}", p >> 12 & 0xff)),
        339 | 467 => {
            let s = match c.ra | c.rb << 5 { 1 => "xer", 8 => "lr", 9 => "ctr", 256 => "vrsave", n => return t(if c.xo == 339 { "mfspr" } else { "mtspr" }, if c.xo == 339 { format!("{rt}, {n}") } else { format!("{n}, {rt}") }) };
            return t(&format!("{}{s}", if c.xo == 339 { "mf" } else { "mt" }), rt);
        }
        371 => return t("mftb", rt),
        598 => return t(match c.rt & 3 { 1 => "lwsync", 2 => "ptesync", _ => "sync" }, String::new()),
        854 => return t("eieio", String::new()),
        444 if c.rt == c.rb => return t(&punto("mr"), format!("{ra}, {rt}")),
        124 if c.rt == c.rb => return t(&punto("not"), format!("{ra}, {rt}")),
        // Lógicas y desplazamientos: destino, origen y segundo operando.
        28 | 60 | 124 | 284 | 316 | 412 | 444 | 476 | 24 | 27 | 536 | 539 | 792 | 794 | 508 | 252 => {
            let n = match c.xo { 28 => "and", 60 => "andc", 124 => "nor", 284 => "eqv", 316 => "xor", 412 => "orc", 444 => "or", 476 => "nand", 24 => "slw", 27 => "sld", 536 => "srw", 539 => "srd", 792 => "sraw", 794 => "srad", 508 => "cmpb", _ => "bpermd" };
            return t(&punto(n), format!("{ra}, {rt}, {rb}"));
        }
        26 | 58 | 538 | 570 | 122 | 378 | 506 | 922 | 954 | 986 | 154 | 186 => {
            let n = match c.xo { 26 => "cntlzw", 58 => "cntlzd", 538 => "cnttzw", 570 => "cnttzd", 122 => "popcntb", 378 => "popcntw", 506 => "popcntd", 922 => "extsh", 954 => "extsb", 154 => "prtyw", 186 => "prtyd", _ => "extsw" };
            return t(&punto(n), format!("{ra}, {rt}"));
        }
        824 => return t(&punto("srawi"), format!("{ra}, {rt}, {}", c.rb)),
        826 | 827 => return t(&punto("sradi"), format!("{ra}, {rt}, {}", c.rb as u32 | (p >> 1 & 1) << 5)),
        20 => "lwarx", 84 => "ldarx", 52 => "lbarx", 116 => "lharx", 150 => "stwcx.", 214 => "stdcx.", 694 => "stbcx.", 726 => "sthcx.",
        21 => "ldx", 23 => "lwzx", 53 => "ldux", 55 => "lwzux", 87 => "lbzx", 119 => "lbzux", 149 => "stdx", 151 => "stwx", 181 => "stdux", 183 => "stwux", 215 => "stbx", 247 => "stbux",
        279 => "lhzx", 311 => "lhzux", 341 => "lwax", 343 => "lhax", 373 => "lwaux", 375 => "lhaux", 407 => "sthx", 439 => "sthux", 534 => "lwbrx", 532 => "ldbrx", 790 => "lhbrx", 662 => "stwbrx", 660 => "stdbrx", 918 => "sthbrx",
        535 | 567 | 599 | 631 | 663 | 695 | 727 | 759 | 855 | 887 | 983 => {
            let n = match c.xo { 535 => "lfsx", 567 => "lfsux", 599 => "lfdx", 631 => "lfdux", 663 => "stfsx", 695 => "stfsux", 727 => "stfdx", 759 => "stfdux", 855 => "lfiwax", 887 => "lfiwzx", _ => "stfiwx" };
            return t(n, format!("f{}, {cero}, {rb}", c.rt));
        }
        86 | 54 | 278 | 246 | 1014 | 982 | 470 => return t(match c.xo { 86 => "dcbf", 54 => "dcbst", 278 => "dcbt", 246 => "dcbtst", 1014 => "dcbz", 982 => "icbi", _ => "dcbi" }, format!("{cero}, {rb}")),
        51 | 115 | 307 => return t(match c.xo { 51 => "mfvsrd", 115 => "mfvsrwz", _ => "mfvsrld" }, format!("{ra}, vs{}", c.rt as u32 | (p & 1) << 5)),
        179 | 211 | 243 => return t(match c.xo { 179 => "mtvsrd", 211 => "mtvsrwa", _ => "mtvsrwz" }, format!("vs{}, {ra}", c.rt as u32 | (p & 1) << 5)),
        435 => return t("mtvsrdd", format!("vs{}, {cero}, {rb}", c.rt as u32 | (p & 1) << 5)),
        103 | 359 | 231 | 487 | 7 | 39 | 71 | 135 | 167 | 199 | 6 | 38 => {
            let n = match c.xo { 103 => "lvx", 359 => "lvxl", 231 => "stvx", 487 => "stvxl", 7 => "lvebx", 39 => "lvehx", 71 => "lvewx", 135 => "stvebx", 167 => "stvehx", 199 => "stvewx", 6 => "lvsl", _ => "lvsr" };
            return t(n, format!("v{}, {cero}, {rb}", c.rt));
        }
        844 | 972 | 780 | 908 | 588 | 716 | 876 | 1004 | 268 | 396 | 332 | 364 | 524 | 652 | 12 | 140 | 76 | 812 | 940 => {
            let n = match c.xo { 844 => "lxvd2x", 972 => "stxvd2x", 780 => "lxvw4x", 908 => "stxvw4x", 588 => "lxsdx", 716 => "stxsdx", 876 => "lxvb16x", 1004 => "stxvb16x", 268 => "lxvx", 396 => "stxvx", 332 => "lxvdsx", 364 => "lxvwsx", 524 => "lxsspx", 652 => "stxsspx", 12 => "lxsiwzx", 140 => "stxsiwx", 76 => "lxsiwax", 812 => "lxvh8x", _ => "stxvh8x" };
            return t(n, format!("vs{}, {cero}, {rb}", c.rt as u32 | (p & 1) << 5));
        }
        _ => {
            let (o, xo) = (if c.xo >> 9 == 1 { "o" } else { "" }, c.xo & 0x1ff);
            let n = match xo {
                8 => "subfc", 9 => "mulhdu", 10 => "addc", 11 => "mulhwu", 40 => "subf", 73 => "mulhd", 75 => "mulhw", 104 => "neg", 136 => "subfe", 138 => "adde", 200 => "subfze", 202 => "addze", 232 => "subfme", 233 => "mulld", 234 => "addme", 235 => "mullw", 266 => "add",
                457 => "divdu", 459 => "divwu", 489 => "divd", 491 => "divw", 393 => "divdeu", 395 => "divweu", 425 => "divde", 427 => "divwe", 265 if c.xo < 512 => "modud", 267 if c.xo < 512 => "moduw", 265 => "modsd", 267 => "modsw", _ => return None,
            };
            let o = if n.starts_with("mod") { "" } else { o };
            return t(&punto(&format!("{n}{o}")), if matches!(xo, 104 | 200 | 202 | 232 | 234) { format!("{rt}, {ra}") } else { format!("{rt}, {ra}, {rb}") });
        }
    };
    t(n, format!("{rt}, {cero}, {rb}"))
}
fn reales(p: u32, c: &Campos) -> Option<Texto> {
    let (ft, fa, fb, fc) = (format!("f{}", c.rt), format!("f{}", c.ra), format!("f{}", c.rb), format!("f{}", p >> 6 & 31));
    let punto = |n: &str| if p & 1 == 1 { format!("{n}.") } else { n.to_string() };
    let t = |n: &str, o: String| Some(Texto { nemonico: punto(n).to_uppercase(), operandos: o, ..Default::default() });
    let s = if c.op == 59 { "s" } else { "" };
    match c.xo & 31 {
        18 => return t(&format!("fdiv{s}"), format!("{ft}, {fa}, {fb}")),
        20 => return t(&format!("fsub{s}"), format!("{ft}, {fa}, {fb}")),
        21 => return t(&format!("fadd{s}"), format!("{ft}, {fa}, {fb}")),
        22 => return t(&format!("fsqrt{s}"), format!("{ft}, {fb}")),
        23 if c.op == 63 => return t("fsel", format!("{ft}, {fa}, {fc}, {fb}")),
        24 => return t(&format!("fre{s}"), format!("{ft}, {fb}")),
        25 => return t(&format!("fmul{s}"), format!("{ft}, {fa}, {fc}")),
        26 => return t(&format!("frsqrte{s}"), format!("{ft}, {fb}")),
        x @ 28..=31 => return t(&format!("{}{s}", ["fmsub", "fmadd", "fnmsub", "fnmadd"][x as usize - 28]), format!("{ft}, {fa}, {fc}, {fb}")),
        _ => {}
    }
    let n = match (c.op, c.xo) {
        (59, 846) => "fcfids", (59, 974) => "fcfidus",
        (63, 0) => return t("fcmpu", format!("cr{}, {fa}, {fb}", c.rt >> 2)),
        (63, 32) => return t("fcmpo", format!("cr{}, {fa}, {fb}", c.rt >> 2)),
        (63, 8) => return t("fcpsgn", format!("{ft}, {fa}, {fb}")),
        (63, 583) => return t("mffs", ft),
        (63, 711) => return t("mtfsf", format!("0x{:x}, {fb}", p >> 17 & 0xff)),
        (63, 12) => "frsp", (63, 14) => "fctiw", (63, 15) => "fctiwz", (63, 142) => "fctiwu", (63, 143) => "fctiwuz", (63, 40) => "fneg", (63, 72) => "fmr", (63, 136) => "fnabs", (63, 264) => "fabs", (63, 392) => "frin", (63, 424) => "friz", (63, 456) => "frip", (63, 488) => "frim",
        (63, 814) => "fctid", (63, 815) => "fctidz", (63, 846) => "fcfid", (63, 942) => "fctidu", (63, 943) => "fctiduz", (63, 974) => "fcfidu",
        _ => return None,
    };
    t(n, format!("{ft}, {fb}"))
}

#[cfg(test)]
mod pruebas {
    use super::*;

    #[test]
    fn textos() {
        for (p, n, o) in [
            (0x9421_ffe0, "STWU", "r1, -0x20(r1)"),
            (0x7c08_02a6, "MFLR", "r0"),
            (0x4e80_0020, "BLR", ""),
            (0x4e80_0421, "BCTRL", ""),
            (0x4bff_ffff, "BLA", "0xfffffffffffffffc"),
            (0x4bff_fffd, "BL", "0xffc"),
            (0x4182_0008, "BEQ", "0x1008"),
            (0x409e_fffc, "BNE", "cr7, 0xffc"),
            (0x6000_0000, "NOP", ""),
            (0x7c83_2378, "MR", "r3, r4"),
            (0x7c64_2a14, "ADD", "r3, r4, r5"),
            (0x5463_103a, "RLWINM", "r3, r3, 2, 0, 29"),
            (0xe841_0018, "LD", "r2, 0x18(r1)"),
            (0x2b83_0007, "CMPLWI", "cr7, r3, 7"),
            (0xfc21_0072, "FMUL", "f1, f1, f1"),
            (0x7c69_03a6, "MTCTR", "r3"),
        ] {
            let t = texto(0x1000, p, true);
            // `bla` se muestra con su destino absoluto.
            let n = if n == "BLA" { "BL" } else { n };
            assert_eq!((t.nemonico.as_str(), t.operandos.as_str()), (n, o), "{p:08x}");
        }
        assert!(texto(0, 0x4e80_0020, false).termina_bloque && !texto(0, 0x4e80_0421, false).termina_bloque);
        for i in 0..2_000_000u32 {
            texto(u64::MAX - 7, i.wrapping_mul(0x9e37_79b1), i & 1 == 0);
        }
    }
}
