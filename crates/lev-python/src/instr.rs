//! Descodificación del bytecode de cada versión a un juego de instrucciones común.

use crate::ast::*;
use crate::marshal::{Codigo, Valor};
use crate::tablas;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Amb {
    Local,
    Deref,
    Global,
    Nombre,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Nop,
    Const(E),
    Null,
    Carga(Amb, N),
    CargaDict(N),
    CargaLimpia(N),
    Guarda(Amb, N),
    Borra(Amb, N),
    Attr(N, bool),
    GuardaAttr(N),
    BorraAttr(N),
    /// nombre, método, forma de dos argumentos
    Super(N, bool, bool),
    Pop,
    Dup(u32),
    DupDos,
    Swap(u32),
    Rot(u32),
    Un(OpUn),
    Bin(OpBin, bool),
    Cmp(OpCmp),
    EsNone(bool),
    Subscr,
    GuardaSub,
    BorraSub,
    Rebanada(u32),
    SubRebanada,
    GuardaRebanada,
    Tupla(u32),
    Lista(u32),
    Conj(u32),
    Mapa(u32),
    MapaClaves(u32),
    Texto(u32),
    ListaExt(u32),
    ConjExt(u32),
    MapaExt(u32),
    Agrega(u32),
    MapaAgrega(u32),
    ListaATupla,
    /// 3.8: une n secuencias desempaquetadas en tupla, lista o conjunto.
    UneSec(TipoComp, bool, u32),
    UneMapa(u32),
    Desempaca(u32),
    DesempacaEx(u32, u32),
    /// Llamada con la función justo bajo los argumentos (≤3.10).
    LlamaSimple(u32),
    /// Llamada con dos huecos bajo los argumentos: función y NULL/self.
    Llama(u32),
    LlamaKw(u32, bool),
    /// con **kwargs, con hueco NULL
    LlamaEx(bool, bool),
    HazFunc(u32, bool),
    PonFunc(u32),
    Formato(Option<char>, bool),
    Convierte(Option<char>),
    Interpol(Option<char>, bool),
    Plantilla,
    Importa(N),
    ImportaDe(N),
    ImportaTodo,
    GetIter,
    GetAiter,
    Yield,
    GetAwait,
    GetYieldIter,
    YieldFrom,
    ExcCoincide,
    ABool,
    EgCoincide,
    EgPrepara,
    Ret,
    Raise(u32),
    Reraise,
    PopBlock,
    PopExcept,
    AntesWith(bool),
    WithExcept,
    PushExc,
    ConstruyeClase,
    ErrAsercion,
    SetupAnot,
    CargaLocales,
    GetLen,
    MatchMapa,
    MatchSec,
    MatchClaves,
    MatchClase(u32),
    CopiaDictSin,
    Intr1(u32),
    Intr2(u32),
    // Saltos (destino = índice de instrucción).
    Salta(u32),
    SiSalta(bool, u32),
    /// Salta conservando el valor si es `bool`; si no, lo retira.
    SaltaConserva(bool, u32),
    ParaIter(bool, u32),
    SetupFin(u32),
    SetupWith(u32),
    // Transitorias.
    Send(u32),
    GetAnext,
    FinSend,
    CleanupThrow,
    FinAsyncFor,
    FinFor,
    PopIter,
    CargaEspecial(u32),
    BeginFinally,
    EndFinally,
    CallFinally(u32),
    /// Retira la salida de un `with` y salta (3.8).
    PopSalta(u32),
    PopFinally(u32),
    WithCleanupStart,
    WithCleanupFinish,
    // Pseudoinstrucciones de la reducción de expresiones.
    ConBool(bool, E, bool),
    /// Valores si es verdadero y falso; `true` si el salto se da con la condición cierta.
    Ternario(E, E, bool),
    CadenaIni(OpCmp),
    Comp(E),
    Valor(E),
    /// `x['nombre'] = tipo` dentro de `__annotate__`.
    Anota,
    Raro(N),
}

impl Op {
    pub fn destino(&self) -> Option<u32> {
        match self {
            Op::Salta(t) | Op::SiSalta(_, t) | Op::SaltaConserva(_, t) | Op::ParaIter(_, t) | Op::SetupFin(t) | Op::SetupWith(t) | Op::Send(t) | Op::CallFinally(t) | Op::PopSalta(t) => Some(*t),
            _ => None,
        }
    }
    fn destino_mut(&mut self) -> Option<&mut u32> {
        match self {
            Op::Salta(t) | Op::SiSalta(_, t) | Op::SaltaConserva(_, t) | Op::ParaIter(_, t) | Op::SetupFin(t) | Op::SetupWith(t) | Op::Send(t) | Op::CallFinally(t) | Op::PopSalta(t) => Some(t),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Ins {
    /// Instrucción NOP del propio bytecode.
    pub vacia: bool,
    pub op: Op,
    /// Línea << 16 | columna; 0 si se desconoce.
    pub pos: u64,
    pub desp: u32,
    /// Índice del rango de excepciones que la cubre, más uno.
    pub h: u32,
}

impl Ins {
    pub fn linea(&self) -> u32 {
        (self.pos >> 16) as u32
    }
}

/// Manejador de excepciones: instrucción de entrada, profundidad de pila y si guarda `lasti`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Manej {
    pub destino: u32,
    pub prof: u32,
    pub lasti: bool,
}

/// Instrucción en bruto, para el desensamblado.
pub struct Cruda {
    pub desp: u32,
    pub nombre: &'static str,
    pub cod: u8,
    pub arg: u32,
    pub destino: Option<u32>,
}

pub fn tabla(ver: u8) -> &'static tablas::Tabla {
    match ver {
        8 => &tablas::V38,
        9 => &tablas::V39,
        10 => &tablas::V310,
        11 => &tablas::V311,
        12 => &tablas::V312,
        13 => &tablas::V313,
        _ => &tablas::V314,
    }
}

const RELATIVOS: [&str; 24] = [
    "FOR_ITER",
    "JUMP_FORWARD",
    "SETUP_FINALLY",
    "SETUP_WITH",
    "SETUP_ASYNC_WITH",
    "CALL_FINALLY",
    "SEND",
    "POP_JUMP_IF_TRUE",
    "POP_JUMP_IF_FALSE",
    "POP_JUMP_IF_NONE",
    "POP_JUMP_IF_NOT_NONE",
    "POP_JUMP_FORWARD_IF_TRUE",
    "POP_JUMP_FORWARD_IF_FALSE",
    "POP_JUMP_FORWARD_IF_NONE",
    "POP_JUMP_FORWARD_IF_NOT_NONE",
    "JUMP_IF_TRUE_OR_POP",
    "JUMP_IF_FALSE_OR_POP",
    "JUMP_BACKWARD",
    "JUMP_BACKWARD_NO_INTERRUPT",
    "POP_JUMP_BACKWARD_IF_TRUE",
    "POP_JUMP_BACKWARD_IF_FALSE",
    "POP_JUMP_BACKWARD_IF_NONE",
    "POP_JUMP_BACKWARD_IF_NOT_NONE",
    "JUMP_BACKWARD_QUICK",
];

/// Separa el flujo de bytes en instrucciones con su argumento completo.
pub fn crudas(ver: u8, code: &[u8]) -> Vec<Cruda> {
    let tab = tabla(ver);
    // Clasificación de saltos por código de operación, calculada una vez por función.
    let clase: Vec<u8> = tab
        .iter()
        .map(|(n, _)| {
            if n.contains("BACKWARD") {
                2
            } else if RELATIVOS.contains(n) && (ver >= 11 || matches!(*n, "FOR_ITER" | "JUMP_FORWARD" | "SETUP_FINALLY" | "SETUP_WITH" | "SETUP_ASYNC_WITH" | "CALL_FINALLY")) {
                1
            } else if ver <= 10 && (n.contains("JUMP")) {
                3
            } else {
                0
            }
        })
        .collect();
    let mut r = Vec::with_capacity(code.len() / 2);
    let mut i = 0usize;
    let mut ext = 0u32;
    let mut ini = 0usize;
    while i + 1 < code.len() {
        let cod = code[i];
        let (nombre, cache) = tab[cod as usize];
        let arg = ext << 8 | code[i + 1] as u32;
        i += 2;
        if nombre == "EXTENDED_ARG" {
            ext = arg;
            continue;
        }
        i += cache as usize * 2;
        let esc = if ver >= 10 { 2 } else { 1 };
        let destino = match clase[cod as usize] {
            1 => (i as u64).checked_add(arg as u64 * esc),
            2 => (i as u64).checked_sub(arg as u64 * esc),
            3 => Some(arg as u64 * esc),
            _ => None,
        }
        .map(|d| d.min(u32::MAX as u64) as u32);
        let destino = if clase[cod as usize] != 0 { Some(destino.unwrap_or(u32::MAX)) } else { None };
        r.push(Cruda { desp: ini as u32, nombre, cod, arg, destino });
        ext = 0;
        ini = i;
    }
    r
}

/// Posición (línea << 16 | columna) de cada unidad de código.
pub fn posiciones(ver: u8, c: &Codigo) -> Vec<u64> {
    let n = c.code.len() / 2;
    let mut v = vec![0u64; n];
    let t = &c.lineas;
    let mut linea = c.linea as i64;
    let val = |l: i64, col: u32| if l > 0 && l < 1 << 31 { (l as u64) << 16 | (col.min(0xfffe) as u64 + 1) } else { 0 };
    if ver <= 9 {
        let mut dir = 0usize;
        for p in t.chunks_exact(2) {
            let fin = dir + p[0] as usize / 2;
            if fin > dir {
                v.iter_mut().take(fin.min(n)).skip(dir).for_each(|x| *x = val(linea, 0));
            }
            dir = fin;
            linea += p[1] as i8 as i64;
        }
        v.iter_mut().skip(dir).for_each(|x| *x = val(linea, 0));
    } else if ver == 10 {
        let mut dir = 0usize;
        for p in t.chunks_exact(2) {
            let fin = dir + p[0] as usize / 2;
            let d = p[1] as i8;
            let sin = d == -128;
            if !sin {
                linea += d as i64;
            }
            if !sin {
                v.iter_mut().take(fin.min(n)).skip(dir).for_each(|x| *x = val(linea, 0));
            }
            dir = fin;
        }
    } else {
        let mut i = 0;
        let mut dir = 0usize;
        let varint = |i: &mut usize| -> u32 {
            let mut r = 0u32;
            let mut s = 0;
            while let Some(&b) = t.get(*i) {
                *i += 1;
                if s < 32 {
                    r |= ((b & 63) as u32) << s;
                }
                s += 6;
                if b & 64 == 0 {
                    break;
                }
            }
            r
        };
        while i < t.len() {
            let b = t[i];
            i += 1;
            let largo = (b & 7) as usize + 1;
            let cod = b >> 3 & 15;
            let conv = |u: u32| if u & 1 != 0 { -((u >> 1) as i64) } else { (u >> 1) as i64 };
            let col = match cod {
                15 => None,
                14 => {
                    linea += conv(varint(&mut i));
                    varint(&mut i);
                    let c = varint(&mut i);
                    varint(&mut i);
                    // La forma larga guarda la columna más uno.
                    c.checked_sub(1)
                }
                13 => {
                    linea += conv(varint(&mut i));
                    Some(0)
                }
                10..=12 => {
                    linea += (cod - 10) as i64;
                    let c = t.get(i).copied().unwrap_or(0) as u32;
                    i += 2;
                    Some(c)
                }
                _ => {
                    let c = t.get(i).copied().unwrap_or(0) as u32;
                    i += 1;
                    Some((cod as u32) << 3 | c >> 4)
                }
            };
            if let Some(c) = col {
                v.iter_mut().take((dir + largo).min(n)).skip(dir).for_each(|x| *x = val(linea, c));
            }
            dir += largo;
        }
    }
    v
}

fn excepciones(t: &[u8]) -> Vec<(u32, u32, Manej)> {
    let mut i = 0;
    let mut lee = || -> Option<u32> {
        let mut r = 0u32;
        loop {
            let b = *t.get(i)?;
            i += 1;
            r = r.wrapping_shl(6) | (b & 63) as u32;
            if b & 64 == 0 {
                return Some(r);
            }
        }
    };
    let mut v = vec![];
    while let (Some(a), Some(l), Some(d), Some(p)) = (lee(), lee(), lee(), lee()) {
        v.push((a.saturating_mul(2), a.saturating_add(l).saturating_mul(2), Manej { destino: d.saturating_mul(2), prof: p >> 1, lasti: p & 1 != 0 }));
    }
    v
}

pub struct Prog {
    pub ins: Vec<Ins>,
    pub manej: Vec<Manej>,
}

fn conv(n: u32) -> Option<char> {
    match n {
        1 => Some('s'),
        2 => Some('r'),
        3 => Some('a'),
        _ => None,
    }
}

/// Operadores binarios con instrucción propia (≤3.10).
fn binaria(n: &str) -> Option<Op> {
    let (n, sitio) = match n.strip_prefix("BINARY_") {
        Some(n) => (n, false),
        None => (n.strip_prefix("INPLACE_")?, true),
    };
    let o = match n {
        "ADD" => OpBin::Mas,
        "AND" => OpBin::Y,
        "FLOOR_DIVIDE" => OpBin::DivEnt,
        "LSHIFT" => OpBin::Izq,
        "MATRIX_MULTIPLY" => OpBin::MatMul,
        "MULTIPLY" => OpBin::Por,
        "MODULO" => OpBin::Mod,
        "OR" => OpBin::O,
        "POWER" => OpBin::Pot,
        "RSHIFT" => OpBin::Der,
        "SUBTRACT" => OpBin::Menos,
        "TRUE_DIVIDE" => OpBin::Div,
        "XOR" => OpBin::Xor,
        _ => return None,
    };
    Some(Op::Bin(o, sitio))
}

/// Reescribe un manejador `except*` con la forma de un `except` corriente, dejando `EgCoincide`
/// como comparación. Si algo no encaja no toca nada y el manejador queda como no reconocido.
fn grupos(p: &mut Prog, ini: usize) {
    let n = p.ins.len();
    let sig = |mut i: usize| {
        while i < n && p.ins[i].op == Op::Nop {
            i += 1;
        }
        i
    };
    let op = |i: usize| p.ins.get(i).map_or(&Op::Nop, |x| &x.op);
    // Destino real de un salto, a través de vacías y otros saltos.
    let llega = |t: usize| {
        let mut t = sig(t);
        for _ in 0..8 {
            let Op::Salta(d) = op(t) else { break };
            t = sig(*d as usize);
        }
        t
    };
    let mut nops = vec![];
    let mut i = sig(ini + 1);
    if *op(i) == Op::Dup(1) {
        let (b, c) = (sig(i + 1), sig(sig(i + 1) + 1));
        if *op(b) != Op::Lista(0) || *op(c) != Op::Swap(2) {
            return;
        }
        nops.extend([i, b, c]);
        i = c + 1;
    } else {
        let b = sig(i + 1);
        if *op(i) != Op::Lista(0) || *op(b) != Op::Dup(2) {
            return;
        }
        nops.extend([i, b]);
        i = b + 1;
    }
    let mut cambios: Vec<(usize, Op)> = vec![];
    let mut saltos = vec![];
    let mut regiones: Vec<(u32, u32)> = vec![];
    let fin = loop {
        let Some(g) = (i..n).take(4000).find(|&k| matches!(op(k), Op::EgCoincide | Op::EgPrepara | Op::PushExc)) else { return };
        if *op(g) != Op::EgCoincide {
            return;
        }
        let (d, e) = (sig(g + 1), sig(sig(g + 1) + 1));
        let s = sig(e + 1);
        let (Op::Dup(1), Op::EsNone(false), &Op::SiSalta(true, no)) = (op(d), op(e), op(s)) else { return };
        nops.extend([d, e]);
        cambios.push((s, Op::SiSalta(false, no)));
        let brazo = sig(s + 1);
        let nombre = match op(brazo) {
            Op::Pop => None,
            Op::Guarda(_, x) => Some(x.clone()),
            _ => return,
        };
        // Región que protege el cuerpo de la cláusula.
        let fuera = p.ins[g].h;
        if let Some(x) = p.ins.get(sig(brazo + 1)) {
            if x.h != fuera && x.h > 0 {
                let h = p.manej[x.h as usize - 1].destino as usize;
                let mut k = sig(h);
                if matches!(op(k), Op::Const(_)) {
                    k = sig(sig(sig(k + 1) + 1) + 1);
                }
                if *op(k) == Op::Agrega(3) {
                    regiones.push((h as u32, fuera));
                }
            }
        }
        let no = sig(no as usize);
        if *op(no) != Op::Pop {
            return;
        }
        let mut sigue = llega(no + 1);
        let ultimo = *op(sigue) == Op::Agrega(1);
        if ultimo {
            sigue = llega(sigue + 1);
            if *op(sigue) != Op::EgPrepara {
                return;
            }
        }
        for j in brazo..n {
            let Op::Salta(t) = *op(j) else { continue };
            let mut t = llega(t as usize);
            if ultimo && *op(t) == Op::Agrega(1) {
                t = llega(t + 1);
            }
            if t != sigue {
                continue;
            }
            saltos.push(j);
            // Limpieza del nombre antes de salir.
            let mut v = (brazo..j).rev().filter(|&k| *op(k) != Op::Nop).take(4).peekable();
            if let Some(&k) = v.peek() {
                if ultimo && *op(k) == Op::Agrega(1) {
                    nops.push(k);
                    v.next();
                }
            }
            if let (Some(x), Some(a), Some(b), Some(c)) = (&nombre, v.next(), v.next(), v.next()) {
                if let (Op::Borra(_, y), Op::Guarda(_, z), Op::Const(_)) = (op(a), op(b), op(c)) {
                    if y == x && z == x {
                        nops.extend([a, b, c]);
                    }
                }
            }
        }
        if ultimo {
            cambios.push((no, Op::Reraise));
            break sigue;
        }
        i = sigue;
    };
    let mut k = fin;
    for esperada in [Op::EgPrepara, Op::Dup(1), Op::EsNone(true), Op::SiSalta(true, 0), Op::Pop] {
        if std::mem::discriminant(op(k)) != std::mem::discriminant(&esperada) {
            return;
        }
        nops.push(k);
        k = sig(k + 1);
    }
    if *op(k) != Op::PopExcept {
        return;
    }
    nops.into_iter().for_each(|k| p.ins[k].op = Op::Nop);
    cambios.into_iter().for_each(|(k, o)| p.ins[k].op = o);
    saltos.into_iter().for_each(|k| p.ins[k].op = Op::Salta(fin as u32));
    let quita: Vec<Option<u32>> = p.manej.iter().map(|m| regiones.iter().find(|r| r.0 == m.destino).map(|r| r.1)).collect();
    for x in &mut p.ins {
        if let Some(Some(f)) = x.h.checked_sub(1).map(|k| quita[k as usize]) {
            x.h = f;
        }
    }
}

pub fn descodifica(ver: u8, c: &Codigo) -> Result<Prog, String> {
    let crudas = crudas(ver, &c.code);
    if crudas.len() > 2_000_000 {
        return Err("función demasiado grande".into());
    }
    let pos = posiciones(ver, c);
    let mut ins: Vec<Ins> = Vec::with_capacity(crudas.len() + 8);
    // Desplazamiento → primera instrucción común.
    let mut mapa: Vec<u32> = vec![u32::MAX; c.code.len() / 2 + 1];
    let nom = |i: u32| c.names.get(i as usize).cloned().ok_or("índice de nombre fuera de rango");
    let loc = |i: u32| c.locales.get(i as usize).cloned().ok_or("índice de local fuera de rango");
    let der = |i: u32| {
        if ver >= 11 {
            c.locales.get(i as usize).cloned()
        } else {
            let i = i as usize;
            if i < c.celdas.len() { c.celdas.get(i).cloned() } else { c.libres.get(i - c.celdas.len()).cloned() }
        }
        .ok_or("índice de celda fuera de rango")
    };
    let cte = |i: u32| c.consts.get(i as usize).cloned().map(constante).ok_or("índice de constante fuera de rango");
    let mut kw = false;
    for k in &crudas {
        let a = k.arg;
        let t = k.destino.unwrap_or(0);
        mapa[k.desp as usize / 2] = ins.len() as u32;
        let p = pos.get(k.desp as usize / 2).copied().unwrap_or(0);
        let mut pon = |op: Op| ins.push(Ins { op, pos: p, desp: k.desp, h: 0, vacia: k.nombre == "NOP" });
        use Amb::*;
        match k.nombre {
            "CACHE" | "NOP" | "RESUME" | "PRECALL" | "NOT_TAKEN" | "GEN_START" | "MAKE_CELL" | "COPY_FREE_VARS" | "ASYNC_GEN_WRAP" | "RETURN_GENERATOR" | "END_SEND_" => pon(Op::Nop),
            "LOAD_CONST" => pon(Op::Const(cte(a)?)),
            "KW_NAMES" => {
                kw = true;
                pon(Op::Const(cte(a)?));
            }
            "LOAD_SMALL_INT" => pon(Op::Const(constante(Valor::Ent(a as i64)))),
            "LOAD_COMMON_CONSTANT" => pon(match a {
                0 => Op::ErrAsercion,
                1 => Op::Valor(e(Expr::Interno("NotImplementedError", vec![]))),
                2 => Op::Valor(e(Expr::Interno("tuple", vec![]))),
                3 => Op::Valor(e(Expr::Interno("all", vec![]))),
                4 => Op::Valor(e(Expr::Interno("any", vec![]))),
                _ => return Err(format!("constante común {a} desconocida")),
            }),
            "PUSH_NULL" => pon(Op::Null),
            "LOAD_FAST" | "LOAD_FAST_BORROW" | "LOAD_FAST_CHECK" => pon(Op::Carga(Local, loc(a)?)),
            "LOAD_FAST_LOAD_FAST" | "LOAD_FAST_BORROW_LOAD_FAST_BORROW" => {
                pon(Op::Carga(Local, loc(a >> 4)?));
                pon(Op::Carga(Local, loc(a & 15)?));
            }
            "STORE_FAST_LOAD_FAST" => {
                pon(Op::Guarda(Local, loc(a >> 4)?));
                pon(Op::Carga(Local, loc(a & 15)?));
            }
            "STORE_FAST_STORE_FAST" => {
                pon(Op::Guarda(Local, loc(a >> 4)?));
                pon(Op::Guarda(Local, loc(a & 15)?));
            }
            "LOAD_FAST_AND_CLEAR" => pon(Op::CargaLimpia(loc(a)?)),
            "STORE_FAST" => pon(Op::Guarda(Local, loc(a)?)),
            "DELETE_FAST" => pon(Op::Borra(Local, loc(a)?)),
            "LOAD_DEREF" | "LOAD_CLASSDEREF" | "LOAD_CLOSURE" => pon(Op::Carga(Deref, der(a)?)),
            "LOAD_FROM_DICT_OR_DEREF" => pon(Op::CargaDict(der(a)?)),
            "LOAD_FROM_DICT_OR_GLOBALS" => pon(Op::CargaDict(nom(a)?)),
            "STORE_DEREF" => pon(Op::Guarda(Deref, der(a)?)),
            "DELETE_DEREF" => pon(Op::Borra(Deref, der(a)?)),
            "LOAD_GLOBAL" if ver >= 11 => {
                // Hasta 3.12 el hueco va antes de la función; después, detrás.
                if a & 1 != 0 && ver <= 12 {
                    pon(Op::Null);
                }
                pon(Op::Carga(Global, nom(a >> 1)?));
                if a & 1 != 0 && ver >= 13 {
                    pon(Op::Null);
                }
            }
            "LOAD_GLOBAL" => pon(Op::Carga(Global, nom(a)?)),
            "STORE_GLOBAL" => pon(Op::Guarda(Global, nom(a)?)),
            "DELETE_GLOBAL" => pon(Op::Borra(Global, nom(a)?)),
            "LOAD_NAME" => pon(Op::Carga(Nombre, nom(a)?)),
            "STORE_NAME" => pon(Op::Guarda(Nombre, nom(a)?)),
            "DELETE_NAME" => pon(Op::Borra(Nombre, nom(a)?)),
            "LOAD_LOCALS" => pon(Op::CargaLocales),
            "LOAD_ATTR" if ver >= 12 => pon(Op::Attr(nom(a >> 1)?, a & 1 != 0)),
            "LOAD_ATTR" => pon(Op::Attr(nom(a)?, false)),
            "LOAD_METHOD" => pon(Op::Attr(nom(a)?, true)),
            "STORE_ATTR" => pon(Op::GuardaAttr(nom(a)?)),
            "DELETE_ATTR" => pon(Op::BorraAttr(nom(a)?)),
            "LOAD_SUPER_ATTR" => pon(Op::Super(nom(a >> 2)?, a & 1 != 0, a & 2 != 0)),
            "POP_TOP" => pon(Op::Pop),
            "DUP_TOP" => pon(Op::Dup(1)),
            "COPY" => pon(Op::Dup(a)),
            "DUP_TOP_TWO" => pon(Op::DupDos),
            "SWAP" => pon(Op::Swap(a)),
            "ROT_TWO" => pon(Op::Swap(2)),
            "ROT_THREE" => pon(Op::Rot(3)),
            "ROT_FOUR" => pon(Op::Rot(4)),
            "ROT_N" => pon(Op::Rot(a)),
            "UNARY_POSITIVE" => pon(Op::Un(OpUn::Mas)),
            "UNARY_NEGATIVE" => pon(Op::Un(OpUn::Menos)),
            "UNARY_NOT" => pon(Op::Un(OpUn::No)),
            // Suelta procede de `not not x`; ante un salto o un `not` la quita `simplifica`.
            "TO_BOOL" => pon(Op::ABool),
            "UNARY_INVERT" => pon(Op::Un(OpUn::Inv)),
            "BINARY_OP" if a == 26 => pon(Op::Subscr),
            "BINARY_OP" => pon(Op::Bin(*OpBin::TODOS.get(a as usize % 13).filter(|_| a < 26).ok_or("operador desconocido")?, a >= 13)),
            "BINARY_SUBSCR" => pon(Op::Subscr),
            "STORE_SUBSCR" => pon(Op::GuardaSub),
            "DELETE_SUBSCR" => pon(Op::BorraSub),
            "BINARY_SLICE" => pon(Op::SubRebanada),
            "STORE_SLICE" => pon(Op::GuardaRebanada),
            "BUILD_SLICE" => pon(Op::Rebanada(a)),
            "COMPARE_OP" => {
                let i = match ver {
                    12 => a >> 4,
                    13.. => a >> 5,
                    _ => a,
                };
                if ver == 8 && i == 10 {
                    pon(Op::ExcCoincide)
                } else {
                    // En 3.8 el orden es: in, not in, is, is not.
                    pon(Op::Cmp(*OpCmp::TODOS.get(i as usize).ok_or("comparación desconocida")?))
                }
            }
            "IS_OP" => pon(Op::Cmp(if a & 1 != 0 { OpCmp::NoEs } else { OpCmp::Es })),
            "CONTAINS_OP" => pon(Op::Cmp(if a & 1 != 0 { OpCmp::NoEn } else { OpCmp::En })),
            "BUILD_TUPLE" => pon(Op::Tupla(a)),
            "BUILD_LIST" => pon(Op::Lista(a)),
            "BUILD_SET" => pon(Op::Conj(a)),
            "BUILD_MAP" => pon(Op::Mapa(a)),
            "BUILD_CONST_KEY_MAP" => pon(Op::MapaClaves(a)),
            "BUILD_STRING" => pon(Op::Texto(a)),
            "LIST_EXTEND" => pon(Op::ListaExt(a)),
            "SET_UPDATE" => pon(Op::ConjExt(a)),
            "DICT_UPDATE" | "DICT_MERGE" => pon(Op::MapaExt(a)),
            "LIST_APPEND" | "SET_ADD" => pon(Op::Agrega(a)),
            "MAP_ADD" => pon(Op::MapaAgrega(a)),
            "LIST_TO_TUPLE" => pon(Op::ListaATupla),
            "BUILD_TUPLE_UNPACK" => pon(Op::UneSec(TipoComp::Gen, false, a)),
            "BUILD_TUPLE_UNPACK_WITH_CALL" => pon(Op::UneSec(TipoComp::Gen, true, a)),
            "BUILD_LIST_UNPACK" => pon(Op::UneSec(TipoComp::Lista, false, a)),
            "BUILD_SET_UNPACK" => pon(Op::UneSec(TipoComp::Conjunto, false, a)),
            "BUILD_MAP_UNPACK" | "BUILD_MAP_UNPACK_WITH_CALL" => pon(Op::UneMapa(a)),
            "UNPACK_SEQUENCE" => pon(Op::Desempaca(a)),
            "UNPACK_EX" => pon(Op::DesempacaEx(a & 255, a >> 8)),
            "CALL_FUNCTION" => pon(Op::LlamaSimple(a)),
            "CALL" if std::mem::take(&mut kw) => pon(Op::LlamaKw(a, false)),
            "CALL_METHOD" | "CALL" => pon(Op::Llama(a)),
            "CALL_FUNCTION_KW" => pon(Op::LlamaKw(a, true)),
            "CALL_KW" => pon(Op::LlamaKw(a, false)),
            "CALL_FUNCTION_EX" => pon(Op::LlamaEx(ver >= 14 || a & 1 != 0, ver >= 11)),
            "MAKE_FUNCTION" => pon(Op::HazFunc(if ver >= 13 { 0 } else { a }, ver <= 10)),
            "SET_FUNCTION_ATTRIBUTE" => pon(Op::PonFunc(a)),
            "FORMAT_VALUE" => pon(Op::Formato(conv(a & 3), a & 4 != 0)),
            "FORMAT_SIMPLE" => pon(Op::Formato(None, false)),
            "FORMAT_WITH_SPEC" => pon(Op::Formato(None, true)),
            "CONVERT_VALUE" => pon(Op::Convierte(conv(a))),
            "BUILD_INTERPOLATION" => pon(Op::Interpol(conv(a >> 2), a & 1 != 0)),
            "BUILD_TEMPLATE" => pon(Op::Plantilla),
            "IMPORT_NAME" => pon(Op::Importa(nom(a)?)),
            "IMPORT_FROM" => pon(Op::ImportaDe(nom(a)?)),
            "IMPORT_STAR" => pon(Op::ImportaTodo),
            "GET_ITER" => pon(Op::GetIter),
            "GET_AITER" => pon(Op::GetAiter),
            "GET_ANEXT" => pon(Op::GetAnext),
            "FOR_ITER" => pon(Op::ParaIter(false, t)),
            "END_FOR" => pon(Op::FinFor),
            "POP_ITER" => pon(Op::PopIter),
            "YIELD_VALUE" => pon(Op::Yield),
            "GET_AWAITABLE" => pon(Op::GetAwait),
            "GET_YIELD_FROM_ITER" => pon(Op::GetYieldIter),
            "YIELD_FROM" => pon(Op::YieldFrom),
            "SEND" => pon(Op::Send(t)),
            "END_SEND" => pon(Op::FinSend),
            "CLEANUP_THROW" => pon(Op::CleanupThrow),
            "END_ASYNC_FOR" => pon(Op::FinAsyncFor),
            "CHECK_EXC_MATCH" => pon(Op::ExcCoincide),
            "JUMP_IF_NOT_EXC_MATCH" => {
                pon(Op::ExcCoincide);
                pon(Op::SiSalta(false, t));
            }
            "CHECK_EG_MATCH" => pon(Op::EgCoincide),
            "PREP_RERAISE_STAR" => pon(Op::EgPrepara),
            "RETURN_VALUE" => pon(Op::Ret),
            "RETURN_CONST" => {
                pon(Op::Const(cte(a)?));
                pon(Op::Ret);
            }
            "RAISE_VARARGS" => pon(Op::Raise(a)),
            "RERAISE" => pon(Op::Reraise),
            "SETUP_FINALLY" => pon(Op::SetupFin(t)),
            "SETUP_ASYNC_WITH" => pon(Op::SetupWith(t)),
            "SETUP_WITH" => {
                pon(Op::AntesWith(false));
                pon(Op::SetupWith(t));
            }
            "POP_BLOCK" => pon(Op::PopBlock),
            "POP_EXCEPT" => pon(Op::PopExcept),
            "BEGIN_FINALLY" => pon(Op::BeginFinally),
            "END_FINALLY" => pon(Op::EndFinally),
            "CALL_FINALLY" => pon(Op::CallFinally(t)),
            "POP_FINALLY" => pon(Op::PopFinally(a)),
            "WITH_CLEANUP_START" => pon(Op::WithCleanupStart),
            "WITH_CLEANUP_FINISH" => pon(Op::WithCleanupFinish),
            "WITH_EXCEPT_START" => pon(Op::WithExcept),
            "BEFORE_WITH" => pon(Op::AntesWith(false)),
            "BEFORE_ASYNC_WITH" => pon(Op::AntesWith(true)),
            "LOAD_SPECIAL" => pon(Op::CargaEspecial(a)),
            "PUSH_EXC_INFO" => pon(Op::PushExc),
            "LOAD_BUILD_CLASS" => pon(Op::ConstruyeClase),
            "LOAD_ASSERTION_ERROR" => pon(Op::ErrAsercion),
            "SETUP_ANNOTATIONS" => pon(Op::SetupAnot),
            "GET_LEN" => pon(Op::GetLen),
            "MATCH_MAPPING" => pon(Op::MatchMapa),
            "MATCH_SEQUENCE" => pon(Op::MatchSec),
            "MATCH_KEYS" => pon(Op::MatchClaves),
            "MATCH_CLASS" => pon(Op::MatchClase(a)),
            "COPY_DICT_WITHOUT_KEYS" => pon(Op::CopiaDictSin),
            "CALL_INTRINSIC_1" => pon(match a {
                2 => Op::ImportaTodo,
                4 => Op::Nop,
                5 => Op::Un(OpUn::Mas),
                6 => Op::ListaATupla,
                _ => Op::Intr1(a),
            }),
            "CALL_INTRINSIC_2" => pon(if a == 1 { Op::EgPrepara } else { Op::Intr2(a) }),
            "JUMP_FORWARD" | "JUMP_ABSOLUTE" | "JUMP_BACKWARD" | "JUMP_BACKWARD_NO_INTERRUPT" => pon(Op::Salta(t)),
            "POP_JUMP_IF_TRUE" | "POP_JUMP_FORWARD_IF_TRUE" | "POP_JUMP_BACKWARD_IF_TRUE" => pon(Op::SiSalta(true, t)),
            "POP_JUMP_IF_FALSE" | "POP_JUMP_FORWARD_IF_FALSE" | "POP_JUMP_BACKWARD_IF_FALSE" => pon(Op::SiSalta(false, t)),
            "POP_JUMP_IF_NONE" | "POP_JUMP_FORWARD_IF_NONE" | "POP_JUMP_BACKWARD_IF_NONE" => {
                pon(Op::EsNone(false));
                pon(Op::SiSalta(true, t));
            }
            "POP_JUMP_IF_NOT_NONE" | "POP_JUMP_FORWARD_IF_NOT_NONE" | "POP_JUMP_BACKWARD_IF_NOT_NONE" => {
                pon(Op::EsNone(true));
                pon(Op::SiSalta(true, t));
            }
            "JUMP_IF_TRUE_OR_POP" => pon(Op::SaltaConserva(true, t)),
            "JUMP_IF_FALSE_OR_POP" => pon(Op::SaltaConserva(false, t)),
            n if binaria(n).is_some() => pon(binaria(n).unwrap_or(Op::Nop)),
            n => pon(Op::Raro(if n.is_empty() { format!("<{}>", k.cod).into() } else { n.into() })),
        }
    }
    if ins.is_empty() {
        return Err("función sin instrucciones".into());
    }
    let total = ins.len() as u32;
    // Un destino que cae dentro de EXTENDED_ARG apunta a la instrucción que lo contiene.
    let busca = |d: u32| -> Result<u32, String> {
        let i = d as usize / 2;
        match mapa.get(i) {
            Some(&x) if x != u32::MAX && d % 2 == 0 => Ok(x),
            _ => Err(format!("salto a una dirección inválida ({d})")),
        }
    };
    for x in &mut ins {
        if let Some(d) = x.op.destino_mut() {
            *d = busca(*d)?;
        }
    }
    let mut manej: Vec<Manej> = vec![];
    if ver >= 11 {
        for (a, b, m) in excepciones(&c.excepciones) {
            let m = Manej { destino: busca(m.destino)?, ..m };
            let k = match manej.iter().position(|x| *x == m) {
                Some(k) => k,
                None => {
                    manej.push(m);
                    manej.len() - 1
                }
            };
            let i = ins.partition_point(|x| x.desp < a);
            for x in ins[i..].iter_mut().take_while(|x| x.desp < b) {
                x.h = k as u32 + 1;
            }
        }
    }
    let mut p = Prog { ins, manej };
    if ver == 8 {
        finally_38(&mut p)?;
    }
    simplifica(&mut p, ver, c.flags);
    if p.ins.len() as u32 != total {
        return Err("error interno de descodificación".into());
    }
    Ok(p)
}

/// Lleva los bloques `finally` de 3.8 (una sola copia con END_FINALLY) a la forma de saltos explícitos.
fn finally_38(p: &mut Prog) -> Result<(), String> {
    let n = p.ins.len();
    // Para cada entrada de manejador, su END_FINALLY (contando los anidados).
    let fin = |ini: usize, ins: &[Ins]| -> Option<usize> {
        let mut prof = 0;
        for (i, x) in ins.iter().enumerate().skip(ini) {
            match x.op {
                Op::SetupFin(_) | Op::SetupWith(_) => prof += 1,
                Op::EndFinally if prof == 0 => return Some(i),
                Op::EndFinally => prof -= 1,
                _ => {}
            }
        }
        None
    };
    let copia = p.ins.clone();
    let entradas: std::collections::HashSet<u32> = copia
        .iter()
        .filter_map(|x| match x.op {
            Op::SetupFin(t) | Op::SetupWith(t) => Some(t),
            _ => None,
        })
        .collect();
    for i in 0..n {
        if copia[i].op != Op::BeginFinally {
            continue;
        }
        if entradas.contains(&(i as u32 + 1)) {
            // Camino normal hacia el bloque: seguir tras su END_FINALLY.
            let f = fin(i + 1, &copia).filter(|f| f + 1 < n).ok_or("END_FINALLY sin pareja")? as u32 + 1;
            let con = matches!(copia[i + 1].op, Op::WithCleanupStart);
            p.ins[i].op = if con { Op::PopSalta(f) } else { Op::Salta(f) };
        } else {
            // Salida anticipada de un `with`: BEGIN_FINALLY … POP_FINALLY en línea.
            let Some(k) = copia[i..].iter().take(8).position(|x| matches!(x.op, Op::PopFinally(_))) else {
                return Err("limpieza de with desconocida".into());
            };
            for x in &mut p.ins[i..=i + k] {
                x.op = Op::Nop;
            }
            p.ins[i].op = Op::Pop;
        }
    }
    for x in &mut p.ins {
        match x.op {
            Op::EndFinally => x.op = Op::Reraise,
            Op::CallFinally(_) => x.op = Op::Nop,
            Op::WithCleanupStart => x.op = Op::WithExcept,
            _ => {}
        }
    }
    // WITH_CLEANUP_FINISH; END_FINALLY equivale a: si se suprime la excepción, seguir detrás.
    for i in 0..n {
        if p.ins[i].op == Op::WithCleanupFinish {
            if i + 2 < n && p.ins[i + 1].op == Op::Reraise {
                p.ins[i].op = Op::SiSalta(true, i as u32 + 2);
            } else {
                return Err("limpieza de with desconocida".into());
            }
        }
    }
    Ok(())
}

/// Reconoce las secuencias fijas que emite el compilador: await, async for, with (3.14) y prólogos.
fn simplifica(p: &mut Prog, ver: u8, flags: u32) {
    let n = p.ins.len();
    let mut sigue = &Op::Nop;
    let mut sobra = vec![];
    for (i, x) in p.ins.iter().enumerate().rev() {
        if x.op == Op::ABool && matches!(sigue, Op::SiSalta(..) | Op::SaltaConserva(..) | Op::Un(OpUn::No)) {
            sobra.push(i);
        }
        if x.op != Op::Nop {
            sigue = &x.op;
        }
    }
    sobra.into_iter().for_each(|i| p.ins[i].op = Op::Nop);
    for i in 1..n {
        // 3.13 vuelve a pedir el iterador al empezar una comprensión incrustada.
        if ver == 13 && i >= 2 && p.ins[i].op == Op::GetIter && p.ins[i - 1].op == Op::Swap(2) && matches!(p.ins[i - 2].op, Op::Lista(0) | Op::Conj(0) | Op::Mapa(0)) {
            p.ins[i].op = Op::Nop;
        }
        // En 3.8 `assert` carga la excepción por su nombre.
        if ver == 8 && matches!(p.ins[i - 1].op, Op::SiSalta(..)) && matches!(&p.ins[i].op, Op::Carga(Amb::Global, x) if &**x == "AssertionError") {
            p.ins[i].op = Op::ErrAsercion;
        }
    }
    // El siguiente índice que no es Nop.
    let sig = |ins: &[Ins], mut i: usize| {
        while i < ins.len() && ins[i].op == Op::Nop {
            i += 1;
        }
        i
    };
    // Prólogo de generador: RETURN_GENERATOR; POP_TOP.
    if ver >= 11 && flags & 0x2a0 != 0 {
        if let Some(i) = p.ins.iter().take(8).position(|x| x.op == Op::Pop) {
            if p.ins[..i].iter().all(|x| x.op == Op::Nop) {
                p.ins[i].op = Op::Nop;
            }
        }
    }
    // SEND; YIELD_VALUE; RESUME; JUMP_BACKWARD → YieldFrom
    for i in 0..n {
        if let Op::Send(t) = p.ins[i].op {
            let y = sig(&p.ins, i + 1);
            let j = sig(&p.ins, y + 1);
            if j < n && p.ins[y].op == Op::Yield && matches!(p.ins[j].op, Op::Salta(d) if d as usize <= i && sig(&p.ins, d as usize) == i) {
                let h = p.ins[i].h;
                p.ins[i].op = Op::YieldFrom;
                p.ins[y].op = Op::Nop;
                p.ins[y].h = h;
                p.ins[j].op = Op::Nop;
                p.ins[j].h = h;
                for k in j + 1..(t as usize).min(n) {
                    if p.ins[k].op == Op::CleanupThrow {
                        p.ins[k].op = Op::Nop;
                        p.ins[k].h = h;
                    }
                }
                let f = t as usize;
                if f < n && p.ins[f].op == Op::FinSend {
                    p.ins[f].op = Op::Nop;
                }
                // Lo que haya entre medias debe quedar vacío; si no, se conserva el salto.
                if p.ins[i + 1..f.max(i + 1)].iter().any(|x| x.op != Op::Nop) {
                    p.ins[j].op = Op::Salta(t);
                }
            }
        }
    }
    // async for
    for i in 0..n {
        if p.ins[i].op != Op::GetAnext {
            continue;
        }
        let c = sig(&p.ins, i + 1);
        let y = sig(&p.ins, c + 1);
        if y >= n || !matches!(p.ins[c].op, Op::Const(_)) || p.ins[y].op != Op::YieldFrom {
            continue;
        }
        let mut fuera = p.ins[i].h;
        let (cab, h) = if ver >= 11 {
            let Some(m) = p.ins[i].h.checked_sub(1).map(|k| p.manej[k as usize]) else { continue };
            fuera = p.ins[m.destino as usize].h.min(p.manej.len() as u32);
            (i, m.destino as usize)
        } else {
            match i.checked_sub(1).map(|k| &p.ins[k].op) {
                Some(Op::SetupFin(t)) => (i - 1, *t as usize),
                _ => continue,
            }
        };
        if ver <= 10 {
            let b = sig(&p.ins, y + 1);
            if b >= n || p.ins[b].op != Op::PopBlock {
                continue;
            }
            p.ins[b].op = Op::Nop;
        }
        let hh = sig(&p.ins, h);
        if hh + 1 >= n || !(p.ins[hh].op == Op::FinAsyncFor) {
            continue;
        }
        for k in cab..=y {
            p.ins[k].op = Op::Nop;
            p.ins[k].h = fuera;
        }
        p.ins[cab].op = Op::ParaIter(true, hh as u32 + 1);
    }
    for i in 0..n {
        // END_FOR y la retirada del iterador forman parte de la salida del bucle.
        if p.ins[i].op == Op::FinFor {
            p.ins[i].op = Op::Nop;
            if ver == 13 && i + 1 < n && p.ins[i + 1].op == Op::Pop {
                p.ins[i + 1].op = Op::Nop;
            }
            if ver >= 14 && i + 1 < n && p.ins[i + 1].op == Op::PopIter {
                p.ins[i + 1].op = Op::Nop;
            }
        } else if p.ins[i].op == Op::PopIter {
            p.ins[i].op = Op::Pop;
        }
        // with en 3.14
        if i + 5 < n && p.ins[i].op == Op::Dup(1) {
            if let Op::CargaEspecial(k @ (1 | 3)) = p.ins[i + 1].op {
                if p.ins[i + 2].op == Op::Swap(2) && p.ins[i + 3].op == Op::Swap(3) && p.ins[i + 4].op == Op::CargaEspecial(k - 1) && p.ins[i + 5].op == Op::Llama(0) {
                    for x in &mut p.ins[i..i + 5] {
                        x.op = Op::Nop;
                    }
                    p.ins[i + 5].op = Op::AntesWith(k == 3);
                }
            }
        }
    }
    if ver >= 11 {
        for i in 0..n {
            if p.ins[i].op == Op::PushExc {
                grupos(p, i);
            }
        }
    }
    // Los saltos no lanzan excepciones y el compilador los deja fuera de las tablas: heredan la
    // región de la instrucción anterior.
    if ver >= 11 {
        let mut previa = None;
        for x in &mut p.ins {
            match x.op {
                Op::Nop => continue,
                Op::SiSalta(..) | Op::SaltaConserva(..) | Op::EsNone(_) => {
                    if let Some(h) = previa {
                        x.h = h;
                    }
                }
                _ => {}
            }
            previa = if matches!(x.op, Op::Salta(_) | Op::Ret | Op::Raise(_) | Op::Reraise) { None } else { Some(x.h) };
        }
    }
    // Manejadores que solo existen por el modo de compilar: se atribuyen al manejador exterior.
    if ver >= 11 {
        let ops = |i: usize, k: usize| p.ins.get(i + k).map(|x| &x.op);
        let falso: Vec<bool> = p
            .manej
            .iter()
            .map(|m| {
                let i = m.destino as usize;
                match ops(i, 0) {
                    Some(Op::CleanupThrow) | Some(Op::FinAsyncFor) => true,
                    Some(Op::Intr1(3)) => true,
                    Some(Op::Swap(_)) => true,
                    Some(Op::Dup(3)) => matches!((ops(i, 1), ops(i, 2)), (Some(Op::PopExcept), Some(Op::Reraise))),
                    _ => false,
                }
            })
            .collect();
        for i in 0..n {
            let mut h = p.ins[i].h;
            let mut pasos = 0;
            while h > 0 && falso[h as usize - 1] && pasos <= p.manej.len() {
                h = p.ins[p.manej[h as usize - 1].destino as usize].h;
                pasos += 1;
            }
            p.ins[i].h = if pasos > p.manej.len() { 0 } else { h };
        }
    }
}
