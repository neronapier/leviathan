//! De instrucciones de Hermes a la representación intermedia común.
use super::formato::{Archivo, Funcion, u32e};
use super::instr::{Instr, Tabla};
use crate::nucleo::ast::*;
use crate::nucleo::ir::*;
use rustc_hash::FxHashMap;

/// Registro ficticio con el valor que entrega `yield`.
const CEDE: Var = 1 << 28;

pub struct Bajada {
    pub cuerpo: Cuerpo,
}

fn invierte(o: Bin) -> Bin { match o { Bin::Ig => Bin::NoIg, Bin::IgE => Bin::NoIgE, o => o } }

pub fn bajar(ar: &Archivo, t: &Tabla, f: &Funcion, ins: &[Instr]) -> Result<Bajada, String> {
    let cod = &ar.b[f.ini..];
    // Principios de bloque.
    let mut ini = vec![0u32];
    let mut tablas: FxHashMap<u32, Vec<(Ex, u32)>> = FxHashMap::default();
    let pos: Vec<u32> = ins.iter().map(|i| i.pos).collect();
    let valida = |p: i64| u32::try_from(p).ok().filter(|p| pos.binary_search(p).is_ok()).ok_or_else(|| format!("salto a {p}, fuera de las instrucciones"));
    for i in ins {
        if let Some(d) = i.salto() { ini.push(valida(d)?); if !i.op.starts_with("SaveGenerator") { ini.push(i.fin) } }
        if i.op == "ResumeGenerator" { ini.push(i.fin) }
        if matches!(i.op, "Ret" | "Throw" | "Unreachable") { ini.push(i.fin) }
        if i.op == "SwitchImm" || i.op == "UIntSwitchImm" {
            let (min, max) = (i.a[3], i.a[4]);
            if max < min || max - min >= cod.len() as u64 / 4 { return Err("tabla de saltos dañada".into()) }
            let b = f.ini as u64 + i.pos as u64 + i.a[1];
            let b = (b.next_multiple_of(4) - f.ini as u64) as usize;
            let mut v = vec![];
            for k in 0..=(max - min) {
                let d = u32e(cod, b.saturating_add(k as usize * 4)).ok_or("tabla de saltos cortada")? as i32;
                let d = valida(i.pos as i64 + d as i64)?;
                ini.push(d);
                v.push((Ex::num((min + k) as f64), d));
            }
            tablas.insert(i.pos, v);
        }
        if i.op == "StringSwitchImm" {
            let b = f.ini as u64 + i.pos as u64 + i.a[2];
            let b = (b.next_multiple_of(4) - f.ini as u64) as usize;
            if i.a[4] > cod.len() as u64 / 8 { return Err("tabla de saltos dañada".into()) }
            let mut v = vec![];
            for k in 0..i.a[4] as usize {
                let p = b.saturating_add(k * 8);
                let (s, d) = (u32e(cod, p).ok_or("tabla de saltos cortada")?, u32e(cod, p.saturating_add(4)).ok_or("tabla de saltos cortada")? as i32);
                let d = valida(i.pos as i64 + d as i64)?;
                ini.push(d);
                v.push((Ex::Str(ar.cadena(s)?), d));
            }
            tablas.insert(i.pos, v);
        }
    }
    let fin = ins.last().map_or(0, |i| i.fin);
    let borde = |p: u32| match pos.binary_search(&p) { Ok(_) => p, Err(k) => pos.get(k).copied().unwrap_or(fin) };
    let mut man = vec![];
    for &(a, b, h) in &f.manejadores {
        let h = valida(h as i64)?;
        let (a, b) = (borde(a), borde(b));
        ini.extend([a, b, h]);
        if a < b { man.push((a, b, h)) }
    }
    ini.retain(|&p| p < fin);
    ini.sort_unstable(); ini.dedup();
    let blo: FxHashMap<u32, u32> = ini.iter().enumerate().map(|(i, &p)| (p, i as u32)).collect();
    let b_de = |p: u32| blo.get(&p).copied().ok_or("salto fuera de los bloques");
    let mut cede_en: Vec<u32> = vec![];
    for i in ins { if i.op == "SaveGenerator" || i.op == "SaveGeneratorLong" { cede_en.push(b_de(valida(i.salto().unwrap_or(-1))?)?) } }

    let mut ambitos: Vec<Ex> = vec![];
    let mut bloques: Vec<Bloque> = Vec::with_capacity(ini.len());
    // `yield` de cada bloque: (bloque, registro que dice si se pidió `return()`).
    let mut finales: Vec<(u32, u32)> = vec![];
    let mut deleg: Vec<u32> = vec![];
    let mut protos: Vec<Var> = vec![];
    let mut k = 0;
    let marco = f.marco;
    // Registros que la máquina virtual reserva por encima de los argumentos.
    let reserva = if ar.version >= 97 { 8 } else { 7 };
    if man.len().saturating_mul(ini.len()) > 200_000_000 { return Err("demasiados manejadores de excepciones".into()) }
    for (bi, &p) in ini.iter().enumerate() {
        let hasta = ini.get(bi + 1).copied().unwrap_or(fin);
        let mut ops: Vec<Op> = vec![];
        let mut fi = if hasta < fin { Fin::Salta(bi as u32 + 1) } else { Fin::Nada };
        let mut cede: Option<u32> = None;
        let mut delegado = false;
        while k < ins.len() && ins[k].pos < hasta {
            let i = &ins[k];
            k += 1;
            let sig = || if hasta < fin { Ok(bi as u32 + 1) } else { Err("el código termina en un salto condicional") };
            let v = |n: usize| Ex::Var(i.r(n));
            let num = |n: usize| Ex::num(i.a[n] as f64);
            let s = |n: usize| ar.cadena(i.r(n)).map(Ex::Str);
            let arg = |n: u64| marco.checked_sub(reserva + n as u32).map(Ex::Var).ok_or("argumentos fuera del marco");
            let args = |n: u64| -> Result<Vec<Ex>, String> {
                if n > marco as u64 { return Err("más argumentos que registros".into()) }
                (0..n).map(|n| arg(n).map_err(String::from)).collect()
            };
            let bin = |o: Bin| Ex::Bin(o, v(1).b(), v(2).b());
            let ay = |a: Ay, x: Vec<Ex>| Ex::Ayuda(a, x);
            let d = i.r(0);
            // Las variantes «Long» solo cambian el tamaño de los operandos.
            let mut op = i.op;
            for q in ["LongIndex", "Long"] { if let Some(c) = op.strip_suffix(q) { op = c } }
            let mut pon = |e: Ex| ops.push(Op::Pon(d, e));
            let bajar_llamada = |f: Ex, mut a: Vec<Ex>| -> Ex {
                if a.is_empty() { return Ex::Llama(f.b(), vec![]) }
                let t = a.remove(0);
                Ex::LlamaCon(f.b(), t.b(), a)
            };
            match op {
                "Mov" => pon(v(1)),
                "NewObject" => pon(Ex::Objeto(vec![])),
                "NewObjectWithParent" => pon(ay(Ay::CreaCon, vec![v(1)])),
                "NewObjectWithBuffer" if ar.version < 97 => {
                    let n = i.a[2] as usize;
                    let c = ar.literales(ar.claves, i.a[3] as usize, n, true)?;
                    let w = ar.literales(ar.valores, i.a[4] as usize, n, false)?;
                    pon(Ex::Objeto(c.into_iter().zip(w).map(|(c, w)| Miembro::Valor(c, w)).collect()));
                }
                "NewObjectWithBuffer" | "NewObjectWithBufferAndParent" => {
                    let q = if op.ends_with("Parent") { 2 } else { 1 };
                    let &(pc, n) = ar.formas.get(i.a[q] as usize).ok_or("forma de objeto inexistente")?;
                    let c = ar.literales(ar.claves, pc as usize, n as usize, true)?;
                    let w = ar.literales(ar.valores, i.a[q + 1] as usize, n as usize, false)?;
                    let o = Ex::Objeto(c.into_iter().zip(w).map(|(c, w)| Miembro::Valor(c, w)).collect());
                    pon(if q == 2 { ay(Ay::CreaCon, vec![v(1), o]) } else { o });
                }
                "NewArray" => pon(Ex::Matriz(vec![Ex::Vacio; i.a[1] as usize])),
                "NewArrayWithBuffer" => {
                    let mut a = ar.literales(ar.arrays, i.a[3] as usize, i.a[2] as usize, false)?;
                    while (a.len() as u64) < i.a[1] { a.push(Ex::Vacio) }
                    pon(Ex::Matriz(a));
                }
                "Negate" => pon(Ex::Un(Uni::Neg, v(1).b())),
                "Not" => pon(Ex::Un(Uni::No, v(1).b())),
                "BitNot" => pon(Ex::Un(Uni::NoBit, v(1).b())),
                "TypeOf" => pon(Ex::Un(Uni::Typeof, v(1).b())),
                "Eq" => pon(bin(Bin::Ig)), "StrictEq" => pon(bin(Bin::IgE)), "Neq" => pon(bin(Bin::NoIg)), "StrictNeq" => pon(bin(Bin::NoIgE)),
                "Less" => pon(bin(Bin::Men)), "LessEq" => pon(bin(Bin::MenIg)), "Greater" => pon(bin(Bin::May)), "GreaterEq" => pon(bin(Bin::MayIg)),
                "Add" | "AddN" | "AddS" => pon(bin(Bin::Suma)), "Mul" | "MulN" => pon(bin(Bin::Mul)), "Div" | "DivN" => pon(bin(Bin::Div)),
                "Mod" => pon(bin(Bin::Mod)), "Sub" | "SubN" => pon(bin(Bin::Resta)),
                "LShift" => pon(bin(Bin::Izq)), "RShift" => pon(bin(Bin::Der)), "URshift" => pon(bin(Bin::DerU)),
                "BitAnd" => pon(bin(Bin::Y)), "BitXor" => pon(bin(Bin::Xor)), "BitOr" => pon(bin(Bin::O)),
                "Inc" => pon(ay(Ay::Mas1, vec![v(1)])),
                "Dec" => pon(ay(Ay::Menos1, vec![v(1)])),
                "InstanceOf" => pon(bin(Bin::InstanceOf)), "IsIn" => pon(bin(Bin::En)),
                "TypeOfIs" => pon(tipo_en(v(1), i.a[2])),
                "GetEnvironment" if ar.version < 97 => pon(Ex::Entorno(Ambito::Padre(i.r(1)))),
                "GetParentEnvironment" => pon(Ex::Entorno(Ambito::Padre(i.r(1)))),
                "GetEnvironment" => pon(Ex::AmbitoDe(v(1).b(), i.r(2))),
                "CreateEnvironment" | "CreateFunctionEnvironment" | "CreateInnerEnvironment" | "CreateTopLevelEnvironment" => {
                    let n = ambitos.len() as u32;
                    let padre = match op {
                        "CreateTopLevelEnvironment" => Ex::Entorno(Ambito::Ninguno),
                        "CreateInnerEnvironment" => v(1),
                        "CreateEnvironment" if ar.version >= 97 => v(1),
                        _ => Ex::Entorno(Ambito::Padre(0)),
                    };
                    ambitos.push(Ex::Indef);
                    ops.push(Op::Ambito(n, padre));
                    ops.push(Op::Pon(d, Ex::Entorno(Ambito::Local(n))));
                }
                "StoreToEnvironment" | "StoreToEnvironmentL" | "StoreNPToEnvironment" | "StoreNPToEnvironmentL" => ops.push(Op::Haz(Ex::Asigna(Ex::CasillaDe(v(0).b(), i.r(1)).b(), v(2).b()))),
                "LoadFromEnvironment" | "LoadFromEnvironmentL" => pon(Ex::CasillaDe(v(1).b(), i.r(2))),
                "GetGlobalObject" => pon(Ex::ObjGlobal),
                "GetNewTarget" => pon(Ex::NewTarget),
                "LoadParentNoTraps" | "TypedLoadParent" => pon(ay(Ay::Padre, vec![v(1)])),
                "DeclareGlobalVar" => ops.push(Op::Haz(Ex::Ayuda(Ay::SinIniciar, vec![s(0)?]))),
                "ThrowIfHasRestrictedGlobalProperty" | "AsyncBreakCheck" | "ProfilePoint" | "CacheNewObject" => {}
                "GetByIdShort" | "GetById" => pon(v(1).prop(s(3)?)),
                "GetByIdWithReceiver" => pon(ay(Ay::LeeCon, vec![v(1), s(4)?, v(3)])),
                "TryGetById" => { let Ex::Str(n) = s(3)? else { unreachable!() }; pon(Ex::Global(n)) }
                "PutById" | "PutByIdLoose" | "PutByIdStrict" => ops.push(Op::Haz(Ex::Asigna(v(0).prop(s(3)?).b(), v(1).b()))),
                "TryPutById" | "TryPutByIdLoose" | "TryPutByIdStrict" => { let Ex::Str(n) = s(3)? else { unreachable!() }; ops.push(Op::Haz(Ex::Asigna(Ex::Global(n).b(), v(1).b()))) }
                "PutNewOwnByIdShort" | "PutNewOwnById" => ops.push(Op::Haz(ay(Ay::Define, vec![v(0), s(2)?, v(1)]))),
                "PutNewOwnNEById" => ops.push(Op::Haz(ay(Ay::DefineOculto, vec![v(0), s(2)?, v(1)]))),
                "DefineOwnById" => ops.push(Op::Haz(ay(Ay::Define, vec![v(0), s(3)?, v(1)]))),
                "PutOwnByIndex" | "PutOwnByIndexL" | "DefineOwnByIndex" | "DefineOwnByIndexL" | "DefineOwnInDenseArray" | "DefineOwnInDenseArrayL" => ops.push(Op::Haz(ay(Ay::Define, vec![v(0), num(2), v(1)]))),
                "PutOwnBySlotIdx" => ops.push(Op::Haz(ay(Ay::PonRanura, vec![v(0), num(2), v(1)]))),
                "GetOwnBySlotIdx" => pon(ay(Ay::LeeRanura, vec![v(1), num(2)])),
                "PutOwnByVal" | "DefineOwnByVal" => ops.push(Op::Haz(ay(if i.a[3] != 0 { Ay::Define } else { Ay::DefineOculto }, vec![v(0), v(2), v(1)]))),
                "DelById" => pon(Ex::Un(Uni::Delete, v(1).prop(s(2)?).b())),
                "DelByVal" => pon(Ex::Un(Uni::Delete, v(1).prop(v(2)).b())),
                "GetByVal" => pon(v(1).prop(v(2))),
                "GetByIndex" => pon(v(1).prop(num(2))),
                "GetByValWithReceiver" => pon(ay(Ay::LeeCon, vec![v(1), v(2), v(3)])),
                "PutByVal" | "PutByValLoose" | "PutByValStrict" => ops.push(Op::Haz(Ex::Asigna(v(0).prop(v(1)).b(), v(2).b()))),
                "PutByValWithReceiver" => ops.push(Op::Haz(ay(Ay::PonCon, vec![v(0), v(1), v(2), v(3)]))),
                "PutOwnGetterSetterByVal" | "DefineOwnGetterSetterByVal" => ops.push(Op::Haz(ay(if i.a[4] != 0 { Ay::Accesor } else { Ay::AccesorOculto }, vec![v(0), v(1), v(2), v(3)]))),
                "PrivateIsIn" => pon(ay(Ay::PrivTiene, vec![v(1), v(2)])),
                "AddOwnPrivateBySym" => ops.push(Op::Haz(ay(Ay::PrivPon, vec![v(0), v(2), v(1)]))),
                "GetOwnPrivateBySym" => pon(ay(Ay::PrivLee, vec![v(1), v(3)])),
                "PutOwnPrivateBySym" => ops.push(Op::Haz(ay(Ay::PrivCambia, vec![v(0), v(3), v(1)]))),
                "CreatePrivateName" => pon(ay(Ay::Privado, vec![s(1)?])),
                "GetPNameList" => pon(ay(Ay::Claves, vec![v(1)])),
                "GetNextPName" => pon(ay(Ay::SiguienteClave, vec![v(1)])),
                "Call" => pon(bajar_llamada(v(1), args(i.a[2])?)),
                "Call1" | "Call2" | "Call3" | "Call4" => pon(bajar_llamada(v(1), (2..i.tipos.len()).map(v).collect())),
                "CallRequire" => pon(Ex::Llama(v(1).b(), vec![num(2)])),
                // El objeto lo crea el propio `new`: el que prepara el bytecode sobra.
                "Construct" => { let mut a = args(i.a[2])?; if !a.is_empty() { a.remove(0); } pon(Ex::Nuevo(v(1).b(), a)) }
                "CallWithNewTarget" => {
                    let n = if i.op.ends_with("Long") {
                        // El número de argumentos está en un registro, cargado como constante en el mismo bloque.
                        ops.iter().rev().find_map(|o| match o { Op::Pon(r, e) if *r == i.r(3) => Some(if let Ex::Num(Real(n)) = e { Some(*n as u64) } else { None }), _ => None }).flatten().ok_or("número de argumentos desconocido")?
                    } else { i.a[3] };
                    let mut q = vec![v(1), v(2)];
                    q.extend(args(n)?.into_iter().skip(1));
                    ops.push(Op::Pon(d, ay(Ay::Construye, q)));
                }
                "CallDirect" | "CallDirectLongIndex" => return Err("llamada directa sin cierre".into()),
                "CallBuiltin" => {
                    let n = *t.internas.get(i.a[1] as usize).ok_or("función interna desconocida")?;
                    let mut a = args(i.a[2])?;
                    if !a.is_empty() { a.remove(0); }
                    if n == "$generatorSetDelegated" { delegado = true; continue }
                    if n == "$initRegexNamedGroups" { continue }
                    let e = interna(n, a)?;
                    pon(e);
                }
                "GetBuiltinClosure" => pon(Ex::Interna(t.internas.get(i.a[1] as usize).ok_or("función interna desconocida")?)),
                "Ret" => match cede.take() {
                    Some(q) => { ops.push(Op::Pon(CEDE, v(0))); if delegado { deleg.push(q) } fi = Fin::Salta(q) }
                    None => fi = Fin::Ret(v(0)),
                },
                "Catch" => pon(Ex::Capturada),
                "DirectEval" => pon(Ex::Llama(Ex::Interna("eval").b(), vec![v(1)])),
                "Throw" => fi = Fin::Lanza(v(0)),
                "Unreachable" => fi = Fin::Nada,
                "ThrowIfEmpty" => pon(ay(Ay::NoVacio, vec![v(1)])),
                "ThrowIfUndefined" => pon(ay(Ay::NoIndef, vec![v(1)])),
                "ThrowIfUndefinedInst" => ops.push(Op::Haz(ay(Ay::NoIndef, vec![v(0)]))),
                "ThrowIfThisInitialized" => {}
                "Debugger" => ops.push(Op::Depura),
                "CreateClosure" | "CreateGeneratorClosure" | "CreateAsyncClosure" => pon(Ex::Func(i.r(2), v(1).b())),
                "CreateGenerator" => pon(ay(Ay::Generador, vec![Ex::Func(i.r(2), v(1).b())])),
                "CreateBaseClass" | "CreateDerivedClass" => {
                    let der = op == "CreateDerivedClass";
                    let mut a = vec![Ex::Func(i.r(if der { 4 } else { 3 }), v(2).b())];
                    if der { a.push(v(3)) }
                    // Con el mismo registro para las dos salidas, queda la clase.
                    pon(ay(Ay::Clase, a));
                    if i.r(1) != d { ops.push(Op::Pon(i.r(1), Ex::Var(d).prop(Ex::Lit("prototype")))) }
                }
                "CreateThis" => { protos.push(i.r(2)); pon(Ex::Vacio) }
                "CreateThisForNew" | "CreateThisForSuper" => pon(Ex::Vacio),
                "SelectObject" => pon(v(2)),
                "LoadParam" => pon(if i.a[1] == 0 { Ex::Este } else { Ex::Param(i.r(1) - 1) }),
                "LoadConstUInt8" => pon(num(1)),
                "LoadConstInt" => pon(Ex::num(i.a[1] as i64 as f64)),
                "LoadConstDouble" => pon(Ex::num(f64::from_bits(i.a[1]))),
                "LoadConstBigInt" => pon(Ex::BigInt(ar.enteros.get(i.a[1] as usize).cloned().ok_or("entero grande inexistente")?)),
                "LoadConstString" => pon(s(1)?),
                "LoadConstEmpty" => pon(Ex::Vacio), "LoadConstUndefined" => pon(Ex::Indef), "LoadConstNull" => pon(Ex::Nulo),
                "LoadConstTrue" => pon(Ex::Bool(true)), "LoadConstFalse" => pon(Ex::Bool(false)), "LoadConstZero" => pon(Ex::num(0.0)),
                "CoerceThisNS" => pon(v(1)),
                "LoadThisNS" => pon(Ex::Este),
                "ToNumber" => pon(Ex::Un(Uni::Mas, v(1).b())),
                // Distinto de `+x`: admite enteros grandes.
                "ToNumeric" => pon(ay(Ay::ANumero, vec![v(1)])),
                "ToInt32" => pon(Ex::Bin(Bin::O, v(1).b(), Ex::num(0.0).b())),
                "ToUint32" => pon(Ex::Bin(Bin::DerU, v(1).b(), Ex::num(0.0).b())),
                "AddEmptyString" => pon(Ex::Plantilla(vec![cad(""), cad("")], vec![v(1)])),
                "ToPropertyKey" => pon(ay(Ay::AClave, vec![v(1)])),
                "GetArgumentsPropByVal" | "GetArgumentsPropByValLoose" | "GetArgumentsPropByValStrict" => pon(Ex::Args.prop(v(1))),
                "GetArgumentsLength" => pon(Ex::Args.prop(Ex::Lit("length"))),
                "ReifyArguments" | "ReifyArgumentsLoose" | "ReifyArgumentsStrict" => pon(Ex::Args),
                "CreateRegExp" => { let (Ex::Str(a), Ex::Str(b)) = (s2(ar, i, 1)?, s2(ar, i, 2)?) else { unreachable!() }; pon(Ex::Regex(a, b)) }
                "SwitchImm" | "UIntSwitchImm" | "StringSwitchImm" => {
                    let c = tablas.remove(&i.pos).unwrap_or_default().into_iter().map(|(e, p)| Ok((e, b_de(p)?))).collect::<Result<Vec<_>, String>>()?;
                    fi = Fin::Elige(v(0), c, b_de(valida(i.salto().unwrap_or(-1))?)?);
                }
                "StartGenerator" | "CompleteGenerator" => {}
                "SaveGenerator" => cede = Some(b_de(valida(i.salto().unwrap_or(-1))?)?),
                "ResumeGenerator" => {
                    let yi = cede_en.contains(&(bi as u32));
                    pon(if yi { Ex::Yield(Ex::Var(CEDE).b()) } else { Ex::Indef });
                    if yi { finales.push((bi as u32, i.r(1))); fi = Fin::Cede(sig()?, 0) } else { ops.push(Op::Pon(i.r(1), Ex::Bool(false))) }
                }
                "IteratorBegin" => pon(ay(Ay::Iterador, vec![v(1)])),
                "IteratorNext" => { pon(ay(Ay::Siguiente, vec![v(1)])); ops.push(Op::Pon(i.r(1), ay(Ay::Vivo, vec![v(1)]))) }
                "IteratorClose" => ops.push(Op::Haz(ay(Ay::Cierra, vec![v(0), num(1)]))),
                "Jmp" => fi = Fin::Salta(b_de(valida(i.salto().unwrap_or(-1))?)?),
                _ if op.starts_with('J') => {
                    let dst = b_de(valida(i.salto().unwrap_or(-1))?)?;
                    let sg = sig()?;
                    let c2 = |o: Bin| Ex::Bin(o, v(1).b(), v(2).b());
                    let (e, si) = match op.trim_end_matches('N') {
                        "JmpTrue" => (v(1), true), "JmpFalse" => (v(1), false),
                        "JmpUndefined" => (Ex::Bin(Bin::IgE, v(1).b(), Ex::Indef.b()), true),
                        "JLess" => (c2(Bin::Men), true), "JNotLess" => (c2(Bin::Men), false),
                        "JLessEqual" => (c2(Bin::MenIg), true), "JNotLessEqual" => (c2(Bin::MenIg), false),
                        "JGreater" => (c2(Bin::May), true), "JNotGreater" => (c2(Bin::May), false),
                        "JGreaterEqual" => (c2(Bin::MayIg), true), "JNotGreaterEqual" => (c2(Bin::MayIg), false),
                        "JEqual" => (c2(Bin::Ig), true), "JNotEqual" => (c2(invierte(Bin::Ig)), true),
                        "JStrictEqual" => (c2(Bin::IgE), true), "JStrictNotEqual" => (c2(invierte(Bin::IgE)), true),
                        "JmpTypeOfIs" => (tipo_en(v(1), i.a[2]), true),
                        "JmpBuiltinIs" | "JmpBuiltinIsNot" => {
                            let n = *t.internas.get(i.a[1] as usize).ok_or("función interna desconocida")?;
                            // Atajo de `f.call()` y `f.apply()`: la otra rama hace la llamada normal, que vale siempre.
                            if n.starts_with("$functionPrototype") { (Ex::Bool(false), op == "JmpBuiltinIs") } else { (Ex::Bin(Bin::IgE, v(2).b(), Ex::Interna(n).b()), op == "JmpBuiltinIs") }
                        }
                        _ => return Err(format!("salto {} sin traducir", i.op)),
                    };
                    fi = if si { Fin::Si(e, dst, sg) } else { Fin::Si(e, sg, dst) };
                }
                _ => return Err(format!("instrucción {} sin traducir", i.op)),
            }
        }
        let mut m: Vec<u32> = vec![];
        for &(a, b, h) in &man { if a <= p && p < b { let h = blo[&h]; if !m.contains(&h) { m.push(h) } } }
        bloques.push(Bloque { ops, fin: fi, man: m, pos: p });
    }
    // `f.prototype` leído solo para preparar un `new`, que ya lo lee por su cuenta.
    if !protos.is_empty() {
        for b in &mut bloques { for o in &mut b.ops { if let Op::Pon(_, e) = o && matches!(&*e, Ex::Prop(f, p) if matches!(**f, Ex::Var(r) if protos.contains(&r)) && matches!(&**p, Ex::Str(s) if **s == *cad("prototype"))) {
            let Ex::Prop(f, _) = e.toma() else { continue };
            *e = Ex::Ayuda(Ay::Prototipo, vec![*f]);
        } } }
    }
    if bloques.is_empty() { return Err("función sin código".into()) }
    // Tras cada `yield`, una copia de lo que sigue para `next()` y otra para `return()`.
    for (x, r) in finales {
        let Fin::Cede(s, _) = bloques[x as usize].fin else { continue };
        let n = bloques.len() as u32;
        for v in [false, true] {
            let mut q = bloques[s as usize].clone();
            q.ops.insert(0, Op::Pon(r, Ex::Bool(v)));
            bloques.push(q);
        }
        let b = &mut bloques[x as usize];
        b.fin = Fin::Cede(n, n + 1);
        if deleg.contains(&x) { for o in &mut b.ops { if let Op::Pon(_, e) = o && let Ex::Yield(v) = e { *e = Ex::Yield(Ex::Expande(v.toma().b()).b()) } } }
    }
    Ok(Bajada { cuerpo: Cuerpo { bloques, ambitos, nvars: 0 } })
}

fn s2(ar: &Archivo, i: &Instr, n: usize) -> Result<Ex, String> { ar.cadena(i.r(n)).map(Ex::Str) }

/// `typeof x` dentro de un conjunto de tipos.
fn tipo_en(x: Ex, m: u64) -> Ex {
    let m = m & 0x1ff;
    if m.count_ones() > 5 { return Ex::Un(Uni::No, tipo_en(x, !m & 0x1ff).b()) }
    let ig = |a: Ex, b: Ex| Ex::Bin(Bin::IgE, a.b(), b.b());
    let mut r: Option<Ex> = None;
    let mut pon = |e: Ex| r = Some(match r.take() { None => e, Some(p) => Ex::Log(Log::O, p.b(), e.b()) });
    let mut resto = m;
    if m & 0x102 == 0x102 { pon(ig(Ex::Un(Uni::Typeof, x.clone().b()), Ex::Lit("object"))); resto &= !0x102 }
    for (k, n) in ["undefined", "object", "string", "symbol", "boolean", "number", "bigint", "function", ""].into_iter().enumerate() {
        if resto >> k & 1 == 0 { continue }
        pon(match k {
            0 => ig(x.clone(), Ex::Indef),
            8 => ig(x.clone(), Ex::Nulo),
            1 => Ex::Log(Log::Y, ig(Ex::Un(Uni::Typeof, x.clone().b()), Ex::Lit("object")).b(), Ex::Bin(Bin::NoIgE, x.clone().b(), Ex::Nulo.b()).b()),
            _ => ig(Ex::Un(Uni::Typeof, x.clone().b()), Ex::Lit(n)),
        });
    }
    r.unwrap_or(Ex::Bool(false))
}

pub fn interna(n: &'static str, mut a: Vec<Ex>) -> Result<Ex, String> {
    let Some(p) = n.strip_prefix('$') else { return Ok(Ex::Llama(Ex::Interna(n).b(), a)) };
    let ay = |k: Ay, a: Vec<Ex>| Ok(Ex::Ayuda(k, a));
    match (p, a.len()) {
        ("silentSetPrototypeOf", 2) => ay(Ay::PonPadre, a),
        ("getTemplateObject", _) => ay(Ay::PlantillaDe, a),
        ("ensureObject", 2) => ay(Ay::ObjetoEs, a),
        ("getMethod", 2) => ay(Ay::Metodo, a),
        ("throwTypeError", 1) => ay(Ay::ErrorTipo, a),
        ("throwReferenceError", 1) => ay(Ay::ErrorRef, a),
        ("copyDataProperties", 2 | 3) => ay(Ay::CopiaProps, a),
        ("copyRestArgs", 1) => Ok(Ex::Ayuda(Ay::Resto, a)),
        ("arraySpread", 3) => ay(Ay::ExpandeEn, a),
        ("apply", 3) => { let t = a.remove(2); let v = a.remove(1); Ok(Ex::LlamaCon(a.remove(0).b(), t.b(), vec![Ex::Expande(v.b())])) }
        ("apply", 2) => { let v = a.remove(1); Ok(Ex::Nuevo(a.remove(0).b(), vec![Ex::Expande(v.b())])) }
("functionPrototypeApply" | "functionPrototypeCall", 1..) => { let f = a.remove(0); Ok(Ex::Llama(f.prop(Ex::Lit(if p.ends_with('y') { "apply" } else { "call" })).b(), a)) }
        ("applyWithNewTarget", 4) => { let nt = a.remove(3); let v = a.remove(1); Ok(Ex::Ayuda(Ay::Construye, vec![a.remove(0), nt, Ex::Expande(v.b())])) }
        ("applyArguments", 2) => { let t = a.remove(1); Ok(Ex::LlamaCon(a.remove(0).b(), t.b(), vec![Ex::Expande(Ex::Args.b())])) }
        ("applyArguments", 3) => { let nt = a.remove(2); Ok(Ex::Ayuda(Ay::Construye, vec![a.remove(0), nt, Ex::Expande(Ex::Args.b())])) }
        ("exponentiationOperator", 2) => { let b = a.remove(1); Ok(Ex::Bin(Bin::Exp, a.remove(0).b(), b.b())) }
        ("setFunctionName", _) => ay(Ay::NombraFn, a),
        ("exportAll", 2) => ay(Ay::ExportaTodo, a),
        ("requireFast", 1) => Ok(Ex::Llama(Ex::Global(cad("require")).b(), a)),
        ("makeAsyncIterator", 1) => ay(Ay::IterAsinc, a),
        ("awaitAsyncGenerator", 1) => ay(Ay::EsperaGen, a),
        _ => Err(format!("función interna {p} con {} argumentos sin traducir", a.len())),
    }
}
