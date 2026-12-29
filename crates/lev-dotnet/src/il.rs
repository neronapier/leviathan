//! Decodificación de cuerpos IL y sus regiones de excepción.

use crate::pe::{Pe, u16_en, u32_en, u64_en, u8_en};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Oper {
    Nada,
    /// Entero inmediato (también índices de variable).
    Int(i64),
    R4(f32),
    R8(f64),
    /// Destino de salto, como desplazamiento absoluto.
    Salto(u32),
    Token(u32),
    /// Índice en `Cuerpo::tablas`.
    Tabla(u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Instr {
    pub pos: u32,
    pub sig: u32,
    /// Código de operación; los de dos bytes son 0xFExx.
    pub op: u16,
    pub arg: Oper,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ClaseManejador {
    Captura(u32),
    Filtro(u32),
    Finally,
    Fallo,
}

#[derive(Clone, Copy, Debug)]
pub struct Manejador {
    pub clase: ClaseManejador,
    pub ini: u32,
    pub fin: u32,
    pub man_ini: u32,
    pub man_fin: u32,
}

#[derive(Default, Debug)]
pub struct Cuerpo {
    pub instrs: Vec<Instr>,
    pub tablas: Vec<Vec<u32>>,
    pub manejadores: Vec<Manejador>,
    pub firma_locales: u32,
    pub tam: u32,
    /// Lo que no se pudo decodificar, si algo.
    pub error: Option<String>,
}

/// Forma del operando de cada código.
#[derive(Clone, Copy, PartialEq)]
enum F {
    N,
    I1,
    U1,
    U2,
    I4,
    I8,
    R4,
    R8,
    B1,
    B4,
    T,
    S,
    X,
}

fn forma(op: u16) -> F {
    match op {
        0x0E..=0x13 => F::U1,
        0x1F => F::I1,
        0x20 => F::I4,
        0x21 => F::I8,
        0x22 => F::R4,
        0x23 => F::R8,
        0x27..=0x29 => F::T,
        0x2B..=0x37 | 0xDE => F::B1,
        0x38..=0x44 | 0xDD => F::B4,
        0x45 => F::S,
        0x6F..=0x75 | 0x79 | 0x7B..=0x81 | 0x8C | 0x8D | 0x8F | 0xA3..=0xA5 | 0xC2 | 0xC6 | 0xD0 => F::T,
        0x00..=0x0D | 0x14..=0x1E | 0x25 | 0x26 | 0x2A | 0x46..=0x6E | 0x76 | 0x7A | 0x82..=0x8B | 0x8E
        | 0x90..=0xA2 | 0xB3..=0xBA | 0xC3 | 0xD1..=0xDC | 0xDF | 0xE0 => F::N,
        0xFE06 | 0xFE07 | 0xFE15 | 0xFE16 | 0xFE1C => F::T,
        0xFE09..=0xFE0E => F::U2,
        0xFE12 | 0xFE19 => F::U1,
        0xFE00..=0xFE05 | 0xFE0F | 0xFE11 | 0xFE13 | 0xFE14 | 0xFE17 | 0xFE18 | 0xFE1A | 0xFE1D | 0xFE1E => F::N,
        _ => F::X,
    }
}

/// Bytes de IL que declara un cuerpo, sin leerlo.
pub fn ocupa(pe: &Pe, rva: u32) -> usize {
    let Some(p) = pe.posicion(rva).filter(|_| rva != 0) else { return 0 };
    let n = match u8_en(pe.datos, p).unwrap_or(0) {
        b if b & 3 == 2 => (b >> 2) as usize,
        b if b & 3 == 3 => u32_en(pe.datos, p + 4).unwrap_or(0) as usize,
        _ => 0,
    };
    if n > pe.datos.len() - p { 0 } else { n }
}

pub fn leer(pe: &Pe, rva: u32) -> Result<Cuerpo, String> {
    let d = pe.datos;
    let p = pe.posicion(rva).ok_or("el cuerpo IL está fuera del archivo")?;
    let mal = || "cuerpo IL truncado".to_string();
    let b = u8_en(d, p).ok_or_else(mal)?;
    let mut c = Cuerpo::default();
    let (ini, tam, mas) = if b & 3 == 2 {
        (p + 1, (b >> 2) as usize, false)
    } else if b & 3 == 3 {
        let f = u16_en(d, p).ok_or_else(mal)?;
        let cab = (f >> 12) as usize * 4;
        c.firma_locales = u32_en(d, p + 8).ok_or_else(mal)?;
        (p + cab, u32_en(d, p + 4).ok_or_else(mal)? as usize, f & 8 != 0)
    } else {
        return Err("cabecera de método desconocida".into());
    };
    let il = d.get(ini..ini.saturating_add(tam)).ok_or_else(mal)?;
    c.tam = tam as u32;
    decodificar(il, &mut c);
    if mas {
        let mut q = (ini + tam).next_multiple_of(4);
        loop {
            let k = u8_en(d, q).ok_or_else(mal)?;
            let gordo = k & 0x40 != 0;
            let largo = if gordo {
                (u32_en(d, q).ok_or_else(mal)? >> 8) as usize
            } else {
                u8_en(d, q + 1).ok_or_else(mal)? as usize
            };
            if k & 1 != 0 {
                let paso = if gordo { 24 } else { 12 };
                for i in 0..largo.saturating_sub(4) / paso {
                    let r = q + 4 + i * paso;
                    let (f, a, n, ha, hn, x);
                    if gordo {
                        f = u32_en(d, r).ok_or_else(mal)?;
                        a = u32_en(d, r + 4).ok_or_else(mal)?;
                        n = u32_en(d, r + 8).ok_or_else(mal)?;
                        ha = u32_en(d, r + 12).ok_or_else(mal)?;
                        hn = u32_en(d, r + 16).ok_or_else(mal)?;
                        x = u32_en(d, r + 20).ok_or_else(mal)?;
                    } else {
                        f = u16_en(d, r).ok_or_else(mal)? as u32;
                        a = u16_en(d, r + 2).ok_or_else(mal)? as u32;
                        n = u8_en(d, r + 4).ok_or_else(mal)? as u32;
                        ha = u16_en(d, r + 5).ok_or_else(mal)? as u32;
                        hn = u8_en(d, r + 7).ok_or_else(mal)? as u32;
                        x = u32_en(d, r + 8).ok_or_else(mal)?;
                    }
                    let clase = match f & 7 {
                        0 => ClaseManejador::Captura(x),
                        1 => ClaseManejador::Filtro(x),
                        2 => ClaseManejador::Finally,
                        4 => ClaseManejador::Fallo,
                        _ => return Err("cláusula de excepción desconocida".into()),
                    };
                    c.manejadores.push(Manejador {
                        clase,
                        ini: a,
                        fin: a.saturating_add(n),
                        man_ini: ha,
                        man_fin: ha.saturating_add(hn),
                    });
                }
            }
            if k & 0x80 == 0 || largo < 4 {
                break;
            }
            q = (q + largo).next_multiple_of(4);
        }
    }
    Ok(c)
}

fn decodificar(il: &[u8], c: &mut Cuerpo) {
    let mut p = 0usize;
    while p < il.len() {
        let pos = p;
        let mut op = il[p] as u16;
        p += 1;
        if op == 0xFE {
            let Some(b) = u8_en(il, p) else {
                c.error = Some(format!("código truncado en IL_{pos:04x}"));
                return;
            };
            op = 0xFE00 | b as u16;
            p += 1;
        }
        let leido = (|| -> Option<Oper> {
            Some(match forma(op) {
                F::N => Oper::Nada,
                F::I1 => {
                    p += 1;
                    Oper::Int(u8_en(il, p - 1)? as i8 as i64)
                }
                F::U1 => {
                    p += 1;
                    Oper::Int(u8_en(il, p - 1)? as i64)
                }
                F::U2 => {
                    p += 2;
                    Oper::Int(u16_en(il, p - 2)? as i64)
                }
                F::I4 => {
                    p += 4;
                    Oper::Int(u32_en(il, p - 4)? as i32 as i64)
                }
                F::I8 => {
                    p += 8;
                    Oper::Int(u64_en(il, p - 8)? as i64)
                }
                F::R4 => {
                    p += 4;
                    Oper::R4(f32::from_bits(u32_en(il, p - 4)?))
                }
                F::R8 => {
                    p += 8;
                    Oper::R8(f64::from_bits(u64_en(il, p - 8)?))
                }
                F::B1 => {
                    p += 1;
                    Oper::Salto((p as i64 + u8_en(il, p - 1)? as i8 as i64) as u32)
                }
                F::B4 => {
                    p += 4;
                    Oper::Salto((p as i64 + u32_en(il, p - 4)? as i32 as i64) as u32)
                }
                F::T => {
                    p += 4;
                    Oper::Token(u32_en(il, p - 4)?)
                }
                F::S => {
                    let n = u32_en(il, p)? as usize;
                    p += 4;
                    if n > (il.len() - p) / 4 {
                        return None;
                    }
                    let base = (p + n * 4) as i64;
                    let v = (0..n).map(|i| Some((base + u32_en(il, p + i * 4)? as i32 as i64) as u32)).collect::<Option<Vec<_>>>()?;
                    p += n * 4;
                    c.tablas.push(v);
                    Oper::Tabla(c.tablas.len() as u32 - 1)
                }
                F::X => return None,
            })
        })();
        let Some(arg) = leido else {
            c.error = Some(format!("código IL inválido 0x{op:x} en IL_{pos:04x}"));
            return;
        };
        c.instrs.push(Instr { pos: pos as u32, sig: p as u32, op, arg });
    }
}

pub fn mnemonico(op: u16) -> &'static str {
    const A: [&str; 0x46] = [
        "nop", "break", "ldarg.0", "ldarg.1", "ldarg.2", "ldarg.3", "ldloc.0", "ldloc.1", "ldloc.2", "ldloc.3",
        "stloc.0", "stloc.1", "stloc.2", "stloc.3", "ldarg.s", "ldarga.s", "starg.s", "ldloc.s", "ldloca.s", "stloc.s",
        "ldnull", "ldc.i4.m1", "ldc.i4.0", "ldc.i4.1", "ldc.i4.2", "ldc.i4.3", "ldc.i4.4", "ldc.i4.5", "ldc.i4.6",
        "ldc.i4.7", "ldc.i4.8", "ldc.i4.s", "ldc.i4", "ldc.i8", "ldc.r4", "ldc.r8", "?", "dup", "pop", "jmp", "call",
        "calli", "ret", "br.s", "brfalse.s", "brtrue.s", "beq.s", "bge.s", "bgt.s", "ble.s", "blt.s", "bne.un.s",
        "bge.un.s", "bgt.un.s", "ble.un.s", "blt.un.s", "br", "brfalse", "brtrue", "beq", "bge", "bgt", "ble", "blt",
        "bne.un", "bge.un", "bgt.un", "ble.un", "blt.un", "switch",
    ];
    const B: [&str; 0x9B] = [
        "ldind.i1", "ldind.u1", "ldind.i2", "ldind.u2", "ldind.i4", "ldind.u4", "ldind.i8", "ldind.i", "ldind.r4",
        "ldind.r8", "ldind.ref", "stind.ref", "stind.i1", "stind.i2", "stind.i4", "stind.i8", "stind.r4", "stind.r8",
        "add", "sub", "mul", "div", "div.un", "rem", "rem.un", "and", "or", "xor", "shl", "shr", "shr.un", "neg",
        "not", "conv.i1", "conv.i2", "conv.i4", "conv.i8", "conv.r4", "conv.r8", "conv.u4", "conv.u8", "callvirt",
        "cpobj", "ldobj", "ldstr", "newobj", "castclass", "isinst", "conv.r.un", "?", "?", "unbox", "throw", "ldfld",
        "ldflda", "stfld", "ldsfld", "ldsflda", "stsfld", "stobj", "conv.ovf.i1.un", "conv.ovf.i2.un",
        "conv.ovf.i4.un", "conv.ovf.i8.un", "conv.ovf.u1.un", "conv.ovf.u2.un", "conv.ovf.u4.un", "conv.ovf.u8.un",
        "conv.ovf.i.un", "conv.ovf.u.un", "box", "newarr", "ldlen", "ldelema", "ldelem.i1", "ldelem.u1", "ldelem.i2",
        "ldelem.u2", "ldelem.i4", "ldelem.u4", "ldelem.i8", "ldelem.i", "ldelem.r4", "ldelem.r8", "ldelem.ref",
        "stelem.i", "stelem.i1", "stelem.i2", "stelem.i4", "stelem.i8", "stelem.r4", "stelem.r8", "stelem.ref",
        "ldelem", "stelem", "unbox.any", "?", "?", "?", "?", "?", "?", "?", "?", "?", "?", "?", "?", "?",
        "conv.ovf.i1", "conv.ovf.u1", "conv.ovf.i2", "conv.ovf.u2", "conv.ovf.i4", "conv.ovf.u4", "conv.ovf.i8",
        "conv.ovf.u8", "?", "?", "?", "?", "?", "?", "?", "refanyval", "ckfinite", "?", "?", "mkrefany", "?", "?",
        "?", "?", "?", "?", "?", "?", "?", "ldtoken", "conv.u2", "conv.u1", "conv.i", "conv.ovf.i", "conv.ovf.u",
        "add.ovf", "add.ovf.un", "mul.ovf", "mul.ovf.un", "sub.ovf", "sub.ovf.un", "endfinally", "leave", "leave.s",
        "stind.i", "conv.u",
    ];
    const C: [&str; 0x1F] = [
        "arglist", "ceq", "cgt", "cgt.un", "clt", "clt.un", "ldftn", "ldvirtftn", "?", "ldarg", "ldarga", "starg",
        "ldloc", "ldloca", "stloc", "localloc", "?", "endfilter", "unaligned.", "volatile.", "tail.", "initobj",
        "constrained.", "cpblk", "initblk", "no.", "rethrow", "?", "sizeof", "refanytype", "readonly.",
    ];
    let i = op as usize;
    match op {
        0..=0x45 => A[i],
        0x46..=0xE0 => B[i - 0x46],
        0xFE00..=0xFE1E => C[i - 0xFE00],
        _ => "?",
    }
}
