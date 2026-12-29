//! Rellena `Material` desde un ELF x86-64 sin símbolos: funciones por `.eh_frame` y un seguimiento
//! sencillo de punteros en registros y pila. Es un sustituto de prueba del núcleo, más pobre que él.
use iced_x86::{Code, Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind, Register};
use lev_proyecto::material::*;
use object::{Object, ObjectSection, ObjectSymbol, ObjectSymbolTable, RelocationTarget, SectionKind};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

type V = Valor;
const ARGS: [usize; 6] = [7, 6, 2, 1, 8, 9]; // rdi rsi rdx rcx r8 r9

struct Bin {
    secc: Vec<(u64, u64, Vec<u8>, ClaseSeccion, String)>,
    plt: HashMap<u64, u32>,
    got: HashMap<u64, u32>,
    imps: Vec<Importacion>,
    punteros: BTreeMap<u64, u64>,
    func: BTreeMap<u64, u64>,
}
impl Bin {
    fn secc(&self, d: u64) -> Option<&(u64, u64, Vec<u8>, ClaseSeccion, String)> {
        self.secc.iter().find(|s| d >= s.0 && d < s.0 + s.1)
    }
    fn cadena(&self, d: u64) -> Option<String> {
        let s = self.secc(d).filter(|s| s.3 == ClaseSeccion::Constantes)?;
        let k = (d - s.0) as usize;
        let b = s.2.get(k..)?;
        let b = &b[..b.iter().position(|c| *c == 0)?];
        (b.len() >= 3 && b.iter().all(|c| (32..127).contains(c) || (9..14).contains(c) || *c == 27)).then(|| String::from_utf8_lossy(b).into())
    }
}

fn reg(r: Register) -> Option<usize> {
    r.is_gpr().then(|| r.full_register().number())
}
fn args_de(n: &str) -> Option<usize> {
    Some(match n {
        "malloc" | "free" | "strlen" | "puts" | "fclose" | "abort" | "exit" | "close" | "getenv" | "_Znwm" | "_ZdlPv" | "fflush" | "perror" | "strdup" | "atoi" | "remove" | "fgetc" | "getc" => 1,
        "strcmp" | "strcpy" | "strcat" | "strchr" | "strrchr" | "strstr" | "realloc" | "calloc" | "fopen" | "fputs" | "fputc" | "_ZdlPvm" | "stat" | "rename" | "strtod" => 2,
        "memcpy" | "memset" | "memmove" | "memcmp" | "strncmp" | "strncpy" | "read" | "write" | "fgets" | "strtol" | "strtoul" | "fseek" | "open" | "lseek" => 3,
        "fread" | "fwrite" | "__assert_fail" | "qsort" => 4,
        _ => return None,
    })
}

#[derive(Clone, Default, PartialEq)]
struct Est {
    r: [V; 16],
    p: BTreeMap<i64, V>,
}

struct Analisis {
    f: Funcion,
    usados: BTreeSet<usize>,
}

fn analizar(b: &Bin, dir: u64, ins: &[Instruction], params: &HashMap<u64, usize>) -> Analisis {
    let mut f = Funcion { dir, tam: b.func[&dir] - dir, nombre: format!("fun_{dir:x}"), ..Default::default() };
    // Bloques.
    let mut lid: BTreeSet<u64> = BTreeSet::from([dir]);
    let aqui: HashMap<u64, usize> = ins.iter().enumerate().map(|(k, i)| (i.ip(), k)).collect();
    // Destinos de tablas de saltos: entradas relativas de 32 bits que caen dentro.
    let mut tablas: Vec<u64> = vec![];
    for i in ins {
        if i.is_ip_rel_memory_operand() && i.mnemonic() == Mnemonic::Lea && b.secc(i.ip_rel_memory_address()).is_some_and(|s| s.3 == ClaseSeccion::Constantes) {
            let t = i.ip_rel_memory_address();
            let s = b.secc(t).unwrap();
            let mut k = (t - s.0) as usize;
            while let Some(x) = s.2.get(k..k + 4) {
                let d = t.wrapping_add_signed(i32::from_le_bytes(x.try_into().unwrap()) as i64);
                if !aqui.contains_key(&d) { break }
                tablas.push(d);
                k += 4;
            }
        }
    }
    lid.extend(&tablas);
    let mut salta_ind = false;
    for (k, i) in ins.iter().enumerate() {
        match i.flow_control() {
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall => continue,
            FlowControl::IndirectBranch => salta_ind = true,
            _ => {}
        }
        if i.op0_kind() == OpKind::NearBranch64 && aqui.contains_key(&i.near_branch_target()) {
            lid.insert(i.near_branch_target());
        }
        if let Some(s) = ins.get(k + 1) { lid.insert(s.ip()); }
    }
    let ini: Vec<usize> = lid.iter().filter_map(|d| aqui.get(d).copied()).collect::<BTreeSet<_>>().into_iter().collect();
    let nb = ini.len();
    let blq: HashMap<u64, usize> = ini.iter().enumerate().map(|(k, i)| (ins[*i].ip(), k)).collect();
    let mut suc = vec![vec![]; nb];
    for k in 0..nb {
        let fin = ini.get(k + 1).copied().unwrap_or(ins.len()) - 1;
        let i = &ins[fin];
        let cae = k + 1 < nb && ins[fin + 1].ip() == i.next_ip();
        match i.flow_control() {
            FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch => {
                if let Some(x) = blq.get(&i.near_branch_target()) { suc[k].push(*x) }
                if i.flow_control() == FlowControl::ConditionalBranch && cae { suc[k].push(k + 1) }
            }
            FlowControl::IndirectBranch => suc[k].extend(tablas.iter().filter_map(|d| blq.get(d))),
            FlowControl::Return | FlowControl::Exception | FlowControl::Interrupt => {}
            _ => if cae { suc[k].push(k + 1) },
        }
        suc[k].sort();
        suc[k].dedup();
    }
    let _ = salta_ind;
    let mut pred = vec![vec![]; nb];
    for k in 0..nb { for s in &suc[k] { pred[*s].push(k) } }
    // Registros de argumento vivos al entrar.
    let mut fab = InstructionInfoFactory::new();
    let (mut gen_, mut mata) = (vec![0u32; nb], vec![0u32; nb]);
    for k in 0..nb {
        for i in &ins[ini[k]..ini.get(k + 1).copied().unwrap_or(ins.len())] {
            let mut usa = 0u32;
            let mut def = 0u32;
            let cero = matches!(i.mnemonic(), Mnemonic::Xor | Mnemonic::Sub | Mnemonic::Pxor) && i.op_count() == 2 && i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register && i.op0_register() == i.op1_register();
            for u in fab.info(i).used_registers() {
                let Some(r) = reg(u.register()) else { continue };
                match u.access() {
                    OpAccess::Read | OpAccess::CondRead | OpAccess::ReadWrite | OpAccess::ReadCondWrite if !cero => { usa |= 1 << r; if u.access() == OpAccess::ReadWrite { def |= 1 << r } }
                    OpAccess::Write => def |= 1 << r,
                    _ if cero => def |= 1 << r,
                    _ => {}
                }
            }
            if i.mnemonic() == Mnemonic::Push { usa = 0 }
            let cola = i.mnemonic() == Mnemonic::Jmp && i.op0_kind() == OpKind::NearBranch64 && !aqui.contains_key(&i.near_branch_target());
            if i.flow_control() == FlowControl::Call || cola {
                let t = i.near_branch_target();
                let n = params.get(&t).copied().or_else(|| b.plt.get(&t).and_then(|x| args_de(&b.imps[*x as usize].nombre))).unwrap_or(0);
                ARGS[..n].iter().for_each(|r| usa |= 1 << r);
                def = 0xfc7;
            } else if i.flow_control() == FlowControl::IndirectCall {
                def |= 0xfc7;
            }
            gen_[k] |= usa & !mata[k];
            mata[k] |= def;
        }
    }
    let mut viva = gen_.clone();
    let mut cambia = true;
    while cambia {
        cambia = false;
        for k in (0..nb).rev() {
            let s = suc[k].iter().fold(0, |a, s| a | viva[*s]);
            let n = gen_[k] | s & !mata[k];
            if n != viva[k] { viva[k] = n; cambia = true }
        }
    }
    let usados: BTreeSet<usize> = ARGS.iter().enumerate().filter(|(_, r)| viva[0] >> **r & 1 == 1).map(|x| x.0).collect();

    // Seguimiento de valores.
    let mut vals: Vec<OrigenValor> = vec![OrigenValor::Pila(0)];
    let mut e0 = Est::default();
    e0.r[4] = V::Local { v: 0, desp: 0 };
    for k in &usados {
        vals.push(OrigenValor::Parametro(*k as u16));
        e0.r[ARGS[*k]] = V::Local { v: vals.len() as u32 - 1, desp: 0 };
    }
    let mut sal: Vec<Option<Est>> = vec![None; nb];
    let mut phis: Vec<(usize, u32, Result<usize, i64>)> = vec![];
    let mut cmps: BTreeMap<(u32, i64), BTreeSet<u64>> = BTreeMap::new();
    let mut brutas: Vec<(u32, OrigenValor)> = vec![];
    // Orden: postorden inverso.
    let mut orden = vec![];
    {
        let mut visto = vec![false; nb];
        for raiz in 0..nb {
            if visto[raiz] { continue }
            visto[raiz] = true;
            let mut pila = vec![(raiz, 0)];
            let base = orden.len();
            while let Some((k, j)) = pila.last_mut() {
                if let Some(s) = suc[*k].get(*j) { *j += 1; if !visto[*s] { visto[*s] = true; pila.push((*s, 0)) } } else { orden.push(*k); pila.pop(); }
            }
            orden[base..].reverse();
        }
    }
    for &k in &orden {
        let mut e = if k == 0 && pred[0].is_empty() { e0.clone() } else {
            let mut ps: Vec<&Est> = pred[k].iter().filter_map(|p| sal[*p].as_ref()).collect();
            if k == 0 { ps.push(&e0) }
            let falta = pred[k].iter().any(|p| sal[*p].is_none());
            if ps.is_empty() { Est { r: { let mut r = [V::Desconocido; 16]; r[4] = V::Desconocido; r }, p: BTreeMap::new() } } else {
                let mut e = Est::default();
                let mut nuevos = vec![];
                for r in 0..16 {
                    let v = ps[0].r[r];
                    let igual = ps.iter().all(|p| p.r[r] == v);
                    // La pila y el marco no cambian en los bucles.
                    e.r[r] = if igual && (!falta || r == 4 || r == 5 && matches!(v, V::Local { v: 0, .. })) { v } else if ps.iter().any(|p| matches!(p.r[r], V::Local { .. } | V::Dato(_))) {
                        vals.push(OrigenValor::Desconocido);
                        nuevos.push((vals.len() as u32 - 1, Ok(r)));
                        V::Local { v: vals.len() as u32 - 1, desp: 0 }
                    } else { V::Desconocido };
                }
                let claves: BTreeSet<i64> = ps.iter().flat_map(|p| p.p.keys().copied()).collect();
                for c in claves {
                    let v = ps[0].p.get(&c).copied().unwrap_or_default();
                    let igual = ps.iter().all(|p| p.p.get(&c).copied().unwrap_or_default() == v);
                    if igual && !falta { e.p.insert(c, v); } else if vals.len() < 200_000 {
                        vals.push(OrigenValor::Desconocido);
                        nuevos.push((vals.len() as u32 - 1, Err(c)));
                        e.p.insert(c, V::Local { v: vals.len() as u32 - 1, desp: 0 });
                    }
                }
                phis.extend(nuevos.into_iter().map(|(v, l)| (k, v, l)));
                e
            }
        };
        for i in &ins[ini[k]..ini.get(k + 1).copied().unwrap_or(ins.len())] {
            paso(b, i, &mut e, &mut f, &mut vals, &mut cmps, params, &aqui);
        }
        sal[k] = Some(e);
    }
    for (k, v, l) in phis {
        let mut a: Vec<V> = vec![];
        for e in pred[k].iter().filter_map(|p| sal[*p].as_ref()).chain((k == 0).then_some(&e0)) {
            let x = match l { Ok(r) => e.r[r], Err(c) => e.p.get(&c).copied().unwrap_or_default() };
            if x != (V::Local { v, desp: 0 }) && !a.contains(&x) { a.push(x) }
        }
        brutas.push((v, OrigenValor::Mezcla(a)));
    }
    for (v, o) in brutas { vals[v as usize] = o }
    f.casos = cmps.into_iter().filter(|c| c.1.len() >= 3).map(|((v, desp), c)| Casos { v, desp, constantes: c.into_iter().collect() }).collect();
    podar(&mut f, vals);
    f.parametros = usados.iter().max().map_or(0, |x| *x as u16 + 1);
    f.constantes.sort();
    f.constantes.dedup();
    f.cadenas.sort();
    f.cadenas.dedup();
    Analisis { f, usados }
}

/// Deja solo los valores que se citan y simplifica las mezclas triviales.
fn podar(f: &mut Funcion, mut vals: Vec<OrigenValor>) {
    // Alias de mezclas de un solo valor.
    for _ in 0..4 {
        let al: Vec<Option<V>> = vals.iter().map(|o| match o { OrigenValor::Mezcla(a) if a.len() == 1 => Some(a[0]), _ => None }).collect();
        if al.iter().all(|x| x.is_none()) { break }
        let r = |x: &mut V| {
            for _ in 0..8 {
                match *x { V::Local { v, desp } => match al[v as usize] {
                    Some(V::Local { v: w, desp: d }) if w != v => *x = V::Local { v: w, desp: d.wrapping_add(desp) },
                    Some(o) if desp == 0 && !matches!(o, V::Local { .. }) => *x = o,
                    _ => break,
                }, _ => break }
            }
        };
        let rv = |v: &mut u32, d: &mut i64| { let mut x = V::Local { v: *v, desp: *d }; r(&mut x); if let V::Local { v: a, desp } = x { *v = a; *d = desp } };
        for l in &mut f.llamadas { l.args.iter_mut().for_each(r) }
        f.retornos.iter_mut().for_each(r);
        for a in &mut f.accesos { rv(&mut a.v, &mut a.desp); r(&mut a.guarda) }
        for c in &mut f.casos { rv(&mut c.v, &mut c.desp) }
        for (k, o) in vals.iter_mut().enumerate() { match o {
            OrigenValor::Carga { v, desp } => rv(v, desp),
            OrigenValor::Mezcla(a) => { a.iter_mut().for_each(r); a.retain(|x| *x != V::Local { v: k as u32, desp: 0 }); a.dedup() }
            _ => {}
        } }
    }
    let mut usa = vec![false; vals.len()];
    let mut pila: Vec<u32> = vec![];
    let m = |x: V, p: &mut Vec<u32>| if let V::Local { v, .. } = x { p.push(v) };
    f.accesos.retain(|a| a.v != 0);
    f.casos.retain(|a| a.v != 0);
    f.accesos.iter().for_each(|a| { pila.push(a.v); m(a.guarda, &mut pila) });
    f.casos.iter().for_each(|a| pila.push(a.v));
    f.llamadas.iter().flat_map(|l| &l.args).chain(&f.retornos).for_each(|a| m(*a, &mut pila));
    while let Some(v) = pila.pop() {
        if std::mem::replace(&mut usa[v as usize], true) { continue }
        match &vals[v as usize] { OrigenValor::Carga { v, .. } => pila.push(*v), OrigenValor::Mezcla(a) => a.iter().for_each(|x| m(*x, &mut pila)), _ => {} }
    }
    let mut n = 0;
    let nuevo: Vec<u32> = usa.iter().map(|u| { n += *u as u32; n.wrapping_sub(1) }).collect();
    let r = |x: &mut V| if let V::Local { v, .. } = x { *v = nuevo[*v as usize] };
    for l in &mut f.llamadas { l.args.iter_mut().for_each(r) }
    f.retornos.iter_mut().for_each(r);
    for a in &mut f.accesos { a.v = nuevo[a.v as usize]; r(&mut a.guarda) }
    for c in &mut f.casos { c.v = nuevo[c.v as usize] }
    f.valores = vals.into_iter().zip(&usa).filter(|x| *x.1).map(|(mut o, _)| { match &mut o { OrigenValor::Carga { v, .. } => *v = nuevo[*v as usize], OrigenValor::Mezcla(a) => a.iter_mut().for_each(r), _ => {} } o }).collect();
}

#[allow(clippy::too_many_arguments)]
fn paso(b: &Bin, i: &Instruction, e: &mut Est, f: &mut Funcion, vals: &mut Vec<OrigenValor>, cmps: &mut BTreeMap<(u32, i64), BTreeSet<u64>>, params: &HashMap<u64, usize>, aqui: &HashMap<u64, usize>) {
    use Mnemonic as M;
    let nuevo = |o: OrigenValor, vals: &mut Vec<OrigenValor>| { vals.push(o); V::Local { v: vals.len() as u32 - 1, desp: 0 } };
    let dirdat = |d: u64| if b.func.contains_key(&d) { V::Funcion(d) } else { V::Dato(d) };
    // Dirección del operando de memoria.
    let mut mem: Option<(V, Option<u32>)> = None; // valor de la dirección y escala
    let hay_mem = (0..i.op_count()).any(|k| i.op_kind(k) == OpKind::Memory);
    if hay_mem {
        if i.is_ip_rel_memory_operand() {
            mem = Some((V::Dato(i.ip_rel_memory_address()), None));
        } else if i.segment_prefix() == Register::None {
            let d = i.memory_displacement64() as i64;
            let ba = reg(i.memory_base()).map_or(V::Desconocido, |r| e.r[r]);
            let ix = reg(i.memory_index()).map(|r| e.r[r]);
            let esc = i.memory_index_scale();
            let mas = |v: V| match v { V::Local { v, desp } => V::Local { v, desp: desp.wrapping_add(d) }, V::Dato(x) => V::Dato(x.wrapping_add_signed(d)), _ => V::Desconocido };
            mem = Some(match ix {
                None => (mas(ba), None),
                Some(V::Local { v, desp }) if v != 0 && esc == 1 && !matches!(ba, V::Local { .. } | V::Dato(_)) => (mas(V::Local { v, desp }), Some(1)),
                Some(_) => (mas(ba), Some(esc)),
            });
        }
    }
    let ancho = i.memory_size().size() as u8;
    let ancho = if ancho == 0 { 8 } else { ancho };
    let es_lea = i.mnemonic() == M::Lea;
    // Uso de datos.
    if let Some((V::Dato(d), _)) = mem {
        if let Some(s) = b.secc(d) {
            if b.cadena(d).is_some() && es_lea { f.cadenas.push(d) } else if b.func.contains_key(&d) || matches!(s.3, ClaseSeccion::Constantes | ClaseSeccion::Datos) {
                let uso = if es_lea { Uso::Direccion } else if i.op0_kind() == OpKind::Memory && !matches!(i.mnemonic(), M::Cmp | M::Test | M::Push | M::Call | M::Jmp) { Uso::Escribe } else { Uso::Lee };
                f.datos.push(UsoDato { dir: d, uso, ancho: if es_lea { 0 } else { ancho } });
            }
        }
    }
    let fuente = |e: &Est, k: u32| match i.op_kind(k) { OpKind::Register => reg(i.op_register(k)).filter(|_| i.op_register(k).size() == 8).map_or(V::Desconocido, |r| e.r[r]), OpKind::Memory => V::Desconocido, OpKind::NearBranch64 => V::Desconocido, _ => V::Numero(i.immediate(k)) };
    // Constantes.
    for k in 0..i.op_count() {
        if matches!(i.op_kind(k), OpKind::Immediate32 | OpKind::Immediate64 | OpKind::Immediate32to64 | OpKind::Immediate16) {
            let v = i.immediate(k);
            let v = if i.op_kind(k) == OpKind::Immediate32to64 && (v as i64) < 0 { v as u32 as u64 } else { v };
            if v > 255 { f.constantes.push(v) }
        }
    }
    // Accesos a través de punteros.
    let mut leido = V::Desconocido;
    if let (Some((dir, esc)), false) = (mem, es_lea) {
        let escribe = i.op0_kind() == OpKind::Memory && !matches!(i.mnemonic(), M::Cmp | M::Test | M::Push | M::Call | M::Jmp | M::Bt | M::Ucomisd | M::Ucomiss | M::Comisd | M::Comiss);
        let nat = match i.mnemonic() {
            M::Movsx | M::Movsxd | M::Cvtsi2sd | M::Cvtsi2ss => Naturaleza::ConSigno,
            M::Movzx => Naturaleza::SinSigno,
            M::Movss | M::Movsd | M::Addss | M::Addsd | M::Mulss | M::Mulsd | M::Subss | M::Subsd | M::Divss | M::Divsd | M::Ucomisd | M::Ucomiss | M::Comisd | M::Comiss => Naturaleza::Flotante,
            _ => Naturaleza::Desconocida,
        };
        match dir {
            V::Local { v, desp } if !matches!(i.mnemonic(), M::Nop) => {
                let guarda = if escribe && i.mnemonic() == M::Mov { fuente(e, 1) } else { V::Desconocido };
                if v == 0 {
                    if escribe { if i.mnemonic() == M::Mov && ancho == 8 && esc.is_none() { e.p.insert(desp, guarda); } else { for x in 0..(ancho as i64 + 7) / 8 { e.p.remove(&(desp + x * 8)); } } }
                    else if ancho == 8 { leido = e.p.get(&desp).copied().unwrap_or_default() }
                } else {
                    f.accesos.push(Acceso { v, desp, ancho, naturaleza: nat, escribe, escala: esc, guarda });
                    if !escribe && ancho == 8 && nat == Naturaleza::Desconocida {
                        leido = if esc.is_none() { nuevo(OrigenValor::Carga { v, desp }, vals) } else { nuevo(OrigenValor::Desconocido, vals) };
                    }
                    if i.mnemonic() == M::Cmp && matches!(i.op1_kind(), OpKind::Immediate8 | OpKind::Immediate8to32 | OpKind::Immediate32 | OpKind::Immediate8to16) && esc.is_none() { cmps.entry((v, desp)).or_default().insert(i.immediate(1)); }
                }
            }
            V::Dato(d) if !escribe && ancho == 8 => {
                leido = match b.punteros.get(&d) {
                    Some(p) if b.secc(d).is_some_and(|s| s.4 == ".got") => dirdat(*p),
                    _ if b.got.contains_key(&d) => V::Desconocido,
                    _ => nuevo(if esc.is_none() { OrigenValor::CargaGlobal(d) } else { OrigenValor::Desconocido }, vals),
                };
            }
            _ => {}
        }
    }
    match i.flow_control() {
        FlowControl::Call | FlowControl::IndirectCall | FlowControl::UnconditionalBranch | FlowControl::IndirectBranch => {
            let salto = matches!(i.flow_control(), FlowControl::UnconditionalBranch | FlowControl::IndirectBranch);
            if salto && (i.op0_kind() == OpKind::NearBranch64 && aqui.contains_key(&i.near_branch_target()) || i.op0_kind() == OpKind::Register) { return }
            let a = if i.op0_kind() == OpKind::NearBranch64 {
                let t = i.near_branch_target();
                match b.plt.get(&t) { Some(x) => Destino::Importacion(*x), None if b.func.contains_key(&t) => Destino::Funcion(t), None => return }
            } else if let Some((V::Dato(d), None)) = mem { b.got.get(&d).map_or(Destino::Indirecta, |x| Destino::Importacion(*x)) } else { Destino::Indirecta };
            let n = match &a { Destino::Funcion(t) => params.get(t).copied().unwrap_or(0), Destino::Importacion(x) => args_de(&b.imps[*x as usize].nombre).unwrap_or(1), Destino::Indirecta => 0 };
            let args = ARGS[..n].iter().map(|r| match e.r[*r] { V::Local { v: 0, desp } => nuevo(OrigenValor::Pila(desp), vals), x => x }).collect();
            f.llamadas.push(Llamada { sitio: i.ip(), a, args });
            for r in [0, 1, 2, 6, 7, 8, 9, 10, 11] { e.r[r] = V::Desconocido }
            e.r[0] = nuevo(OrigenValor::Retorno(f.llamadas.len() as u32 - 1), vals);
            if salto { f.retornos.push(e.r[0]) }
            return;
        }
        FlowControl::Return => { if matches!(e.r[0], V::Local { v, .. } if v != 0) { f.retornos.push(e.r[0]); f.devuelve = true } return }
        FlowControl::Next => {}
        _ => return,
    }
    let sp = |e: &mut Est, d: i64| if let V::Local { v, desp } = &mut e.r[4] { if *v == 0 { *desp += d } };
    match i.mnemonic() {
        M::Push => { let v = fuente(e, 0); sp(e, -8); if let V::Local { v: 0, desp } = e.r[4] { e.p.insert(desp, v); } }
        M::Pop => { let v = if let V::Local { v: 0, desp } = e.r[4] { e.p.get(&desp).copied().unwrap_or_default() } else { V::Desconocido }; sp(e, 8); if let Some(r) = reg(i.op0_register()) { e.r[r] = v } }
        M::Leave => { e.r[4] = e.r[5]; let v = if let V::Local { v: 0, desp } = e.r[4] { e.p.get(&desp).copied().unwrap_or_default() } else { V::Desconocido }; sp(e, 8); e.r[5] = v }
        M::Cmp | M::Test => {
            if let (M::Cmp, OpKind::Register, OpKind::Immediate8 | OpKind::Immediate8to32 | OpKind::Immediate32 | OpKind::Immediate8to64) = (i.mnemonic(), i.op0_kind(), i.op1_kind()) {
                if let Some(V::Local { v, desp: 0 }) = reg(i.op0_register()).map(|r| e.r[r]) { if let OrigenValor::Carga { v, desp } = vals[v as usize] { cmps.entry((v, desp)).or_default().insert(i.immediate(1)); } }
            }
        }
        _ => {
            let Some(r) = (i.op_count() > 0 && i.op0_kind() == OpKind::Register).then(|| reg(i.op0_register())).flatten() else { return };
            let t8 = i.op0_register().size() == 8;
            e.r[r] = match i.mnemonic() {
                M::Mov if t8 && hay_mem => leido,
                M::Mov if t8 => match fuente(e, 1) { V::Numero(n) => dirdat_num(b, n), x => x },
                M::Mov if i.op0_register().size() == 4 && !hay_mem && !matches!(i.op1_kind(), OpKind::Register) => dirdat_num(b, i.immediate(1)),
                M::Lea if t8 => match mem { Some((V::Dato(d), None)) => dirdat(d), Some((v, None)) => v, Some((V::Local { .. } | V::Dato(_), Some(_))) => nuevo(OrigenValor::Desconocido, vals), _ => V::Desconocido },
                M::Add | M::Sub if t8 => match (e.r[r], fuente(e, 1)) {
                    (V::Local { v, desp }, V::Numero(n)) => V::Local { v, desp: if i.mnemonic() == M::Add { desp.wrapping_add(n as i64) } else { desp.wrapping_sub(n as i64) } },
                    (V::Local { v: 0, .. }, _) => V::Desconocido,
                    (V::Desconocido | V::Numero(_), V::Desconocido) => V::Desconocido,
                    _ => nuevo(OrigenValor::Desconocido, vals),
                },
                M::And if t8 && r == 4 => e.r[r],
                m if m == M::Cmp || format!("{m:?}").starts_with("Cmov") && t8 => {
                    let o = if hay_mem { leido } else { fuente(e, 1) };
                    nuevo(OrigenValor::Mezcla(vec![e.r[r], o]), vals)
                }
                _ => V::Desconocido,
            };
        }
    }
    let _ = Code::INVALID;
}
fn dirdat_num(b: &Bin, n: u64) -> V {
    if n < 4096 || b.secc(n).is_none() { V::Numero(n) } else if b.func.contains_key(&n) { V::Funcion(n) } else { V::Dato(n) }
}

pub fn unidad(nombre: &str, datos: &[u8]) -> Unidad {
    use gimli::UnwindSection;
    let o = object::File::parse(datos).unwrap();
    assert!(o.symbols().next().is_none(), "el material debe venir sin símbolos");
    let clase = |s: &object::Section| {
        let n = s.name().unwrap_or("");
        match s.kind() {
            SectionKind::Text => ClaseSeccion::Codigo,
            _ if n.starts_with(".rodata") => ClaseSeccion::Constantes,
            _ if n.starts_with(".data") || n == ".bss" || n == ".tbss" || n == ".tdata" => ClaseSeccion::Datos,
            _ => ClaseSeccion::Tablas,
        }
    };
    let secc: Vec<_> = o.sections().filter(|s| s.address() != 0).map(|s| (s.address(), s.size(), s.data().unwrap_or(&[]).to_vec(), clase(&s), s.name().unwrap_or("").to_string())).collect();
    let mut b = Bin { secc, plt: HashMap::new(), got: HashMap::new(), imps: vec![], punteros: BTreeMap::new(), func: BTreeMap::new() };
    let mut idx: HashMap<String, u32> = HashMap::new();
    for (d, r) in o.dynamic_relocations().into_iter().flatten() {
        match r.target() {
            RelocationTarget::Symbol(s) => {
                let s = o.dynamic_symbol_table().unwrap().symbol_by_index(s).unwrap();
                if s.address() != 0 && !s.is_undefined() { b.punteros.insert(d, s.address()); continue }
                let n = s.name().unwrap().to_string();
                let k = *idx.entry(n.clone()).or_insert_with(|| { b.imps.push(Importacion { nombre: n, biblioteca: String::new() }); b.imps.len() as u32 - 1 });
                b.got.insert(d, k);
            }
            _ => { b.punteros.insert(d, r.addend() as u64); }
        }
    }
    for s in o.sections().filter(|s| s.name().is_ok_and(|n| n.starts_with(".plt"))) {
        let d = s.data().unwrap();
        for k in (0..d.len()).step_by(16) {
            let a = s.address() + k as u64;
            for i in Decoder::with_ip(64, &d[k..(k + 16).min(d.len())], a, DecoderOptions::NONE) {
                if i.op_count() == 1 && i.op0_kind() == OpKind::Memory && i.is_ip_rel_memory_operand() && let Some(n) = b.got.get(&i.ip_rel_memory_address()) { b.plt.insert(a, *n); }
            }
        }
    }
    // Funciones según las tablas de desenrollado, que sobreviven a `strip`.
    let eh = o.section_by_name(".eh_frame").unwrap();
    let ehf = gimli::EhFrame::new(eh.data().unwrap(), gimli::LittleEndian);
    let bases = gimli::BaseAddresses::default().set_eh_frame(eh.address()).set_text(o.section_by_name(".text").map_or(0, |s| s.address()));
    let mut en = ehf.entries(&bases);
    while let Ok(Some(x)) = en.next() {
        if let gimli::CieOrFde::Fde(p) = x && let Ok(f) = p.parse(gimli::EhFrame::cie_from_offset) {
            let (i, n) = (f.initial_address(), f.len());
            if n > 0 && b.secc(i).is_some_and(|s| s.4 == ".text") { b.func.insert(i, i + n); }
        }
    }
    let decodifica = |d: u64, fin: u64| -> Vec<Instruction> {
        let s = b.secc(d).unwrap();
        Decoder::with_ip(64, &s.2[(d - s.0) as usize..(fin - s.0) as usize], d, DecoderOptions::NONE).into_iter().collect()
    };
    let mut cod: BTreeMap<u64, Vec<Instruction>> = b.func.iter().collect::<Vec<_>>().par_iter().map(|(d, f)| (**d, decodifica(**d, **f))).collect::<Vec<_>>().into_iter().collect();
    // Trozos fríos: solo se llega a ellos con saltos condicionales desde otra función.
    let mut padre: BTreeMap<u64, u64> = BTreeMap::new();
    let mut llamadas: BTreeSet<u64> = BTreeSet::new();
    for (d, v) in &cod {
        for i in v.iter().filter(|i| i.op_count() == 1 && i.op0_kind() == OpKind::NearBranch64) {
            let t = i.near_branch_target();
            if i.flow_control() == FlowControl::Call { llamadas.insert(t); }
            if i.flow_control() == FlowControl::ConditionalBranch && t != *d && cod.contains_key(&t) { padre.insert(t, *d); }
        }
    }
    padre.retain(|h, _| !llamadas.contains(h));
    for (h, p) in &padre {
        if padre.contains_key(p) { continue }
        let x = cod.remove(h).unwrap();
        b.func.remove(h);
        cod.get_mut(p).unwrap().extend(x);
    }
    let mut params: HashMap<u64, usize> = HashMap::new();
    let mut fs = vec![];
    for _ in 0..4 {
        let r: Vec<Analisis> = cod.par_iter().map(|(d, v)| analizar(&b, *d, v, &params)).collect();
        params = r.iter().map(|a| (a.f.dir, a.usados.iter().max().map_or(0, |x| x + 1))).collect();
        fs = r.into_iter().map(|a| a.f).collect::<Vec<_>>();
    }
    // `main`: primer argumento de __libc_start_main en el arranque.
    let entrada = o.entry();
    let principal = b.secc(entrada).and_then(|s| {
        Decoder::with_ip(64, &s.2[(entrada - s.0) as usize..], entrada, DecoderOptions::NONE).into_iter().take(16).find_map(|i| {
            if i.mnemonic() == Mnemonic::Lea && i.op0_register() == Register::RDI { Some(i.ip_rel_memory_address()) } else if i.mnemonic() == Mnemonic::Mov && matches!(i.op0_register(), Register::RDI | Register::EDI) && i.op1_kind() != OpKind::Register { Some(i.immediate(1)) } else { None }
        })
    }).filter(|d| b.func.contains_key(d));
    let mut usadas: BTreeSet<u64> = fs.iter().flat_map(|f| f.cadenas.iter().copied()).collect();
    usadas.extend(b.punteros.values().filter(|p| b.cadena(**p).is_some()));
    Unidad {
        nombre: nombre.into(), lenguaje: "c".into(), entrada: Some(entrada), principal,
        cadenas: usadas.into_iter().map(|d| Cadena { dir: d, texto: b.cadena(d).unwrap() }).collect(),
        funciones: fs,
        punteros: b.punteros.iter().map(|x| (*x.0, *x.1)).collect(),
        secciones: b.secc.iter().map(|s| Seccion { nombre: s.4.clone(), dir: s.0, tam: s.1, clase: s.3 }).collect(),
        importaciones: b.imps,
        ..Default::default()
    }
}
