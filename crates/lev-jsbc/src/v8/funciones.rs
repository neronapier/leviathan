//! Funciones de una caché de código: qué objeto es cada cosa, y sus instrucciones.
use super::memoria::{Memoria, Val};
use super::tabla::{Operando, Tabla};
use crate::nucleo::ast::cad;
use rustc_hash::FxHashMap;
use std::sync::Arc;

pub struct Instr {
    pub pos: u32,
    /// Posición sin el prefijo de ensanche: de ella parten los saltos.
    pub base: u32,
    pub fin: u32,
    pub op: &'static str,
    /// El de V8, sin agrupar variantes: para mostrarlo.
    pub nombre: &'static str,
    pub a: [i32; 5],
    pub n: u8,
    pub ancho: u8,
}

pub struct Codigo {
    pub ins: Vec<Instr>,
    pub constantes: Vec<Val>,
    /// (inicio, fin, destino, registro con el contexto).
    pub manejadores: Vec<(u32, u32, u32, i32)>,
    /// Registro que recibe `new.target` o la generadora.
    pub nt: Option<i32>,
}

/// Descripción de un ámbito.
#[derive(Clone, Debug, Default)]
pub struct Ambito {
    pub tipo: &'static str,
    /// Casilla y nombre de cada variable del contexto.
    pub nombres: Vec<(u32, Arc<[u16]>)>,
    /// Nombre de la función, y casilla o registro en que se guarda si hace falta.
    pub funcion: Option<(Option<Arc<[u16]>>, &'static str, i32)>,
    pub ini: i32,
    pub fin: i32,
    pub fuera: Option<Val>,
    pub modulo: Option<(Val, Vec<(Arc<[u16]>, i32)>)>,
}

pub struct Funcion {
    pub obj: u32,
    pub nombre: Arc<[u16]>,
    pub clase: &'static str,
    pub estricta: bool,
    /// `length` y parámetros formales sin `this`.
    pub largo: u32,
    pub formales: u32,
    pub ambito: Option<Ambito>,
    pub ini: i32,
    pub fin: i32,
    /// `Ok(None)`: el motor aún no la había compilado y el archivo no la contiene.
    pub codigo: Result<Option<Codigo>, String>,
}

pub struct Archivo {
    pub m: Memoria,
    pub funciones: Vec<Funcion>,
    /// Función de cada objeto.
    pub de: FxHashMap<u32, u32>,
}

pub fn leer(m: Memoria) -> Result<Archivo, String> {
    let Val::Obj(r) = m.raiz else { return Err("la caché no contiene ninguna función".into()) };
    if m.clase(m.raiz) != "shared_function_info" { return Err(format!("la raíz de la caché no es una función, sino «{}»", m.clase(m.raiz))) }
    // Primero la principal; después, en el orden del archivo.
    let mut v: Vec<u32> = m.de_clase("shared_function_info").into_iter().filter(|x| *x != r).collect();
    v.insert(0, r);
    let mut funciones = vec![];
    let mut de = FxHashMap::default();
    for o in v { de.insert(o, funciones.len() as u32); funciones.push(funcion(&m, o)?) }
    let mut m = m;
    for f in &funciones { if let Ok(Some(c)) = &f.codigo { casillas_de_clase(&mut m, c) } }
    Ok(Archivo { m, funciones, de })
}

/// Las claves calculadas de los campos y los nombres privados van en variables que pone el motor (`.class-field-0`, `#x`).
/// Si su nombre es de los que no están en el archivo, se conocen por cómo se escriben.
fn casillas_de_clase(m: &mut Memoria, c: &Codigo) {
    let mut pila = vec![];
    let mut creado = None;
    let mut antes: Option<&Instr> = None;
    for i in &c.ins {
        match i.op {
            "CreateBlockContext" => creado = c.constantes.get(i.a[0] as usize).copied(),
            "CreateFunctionContext" | "CreateFunctionContextWithCells" | "CreateEvalContext" | "CreateCatchContext" | "CreateWithContext" => creado = None,
            "PushContext" => pila.push(creado.take()),
            "PopContext" => { pila.pop(); }
            op if op.starts_with("StaCurrentContextSlot") => if let (Some(Some(Val::Obj(o))), Some(a)) = (pila.last(), antes) {
                let que = match a.op {
                    "ToName" => ".class-field-",
                    "CallRuntime" if m.t.internas.get(a.a[0] as usize) == Some(&"CreatePrivateNameSymbol") => "#",
                    _ => "",
                };
                if !que.is_empty() { m.de_clases.insert((*o, i.a[0] as u32), que); }
            },
            _ => {}
        }
        if !(i.op == "Ldar" && antes.is_some_and(|a| a.op == "ToName" && a.n > 0 && a.a[0] == i.a[0])) { antes = Some(i) }
    }
}

fn funcion(m: &Memoria, o: u32) -> Result<Funcion, String> {
    const S: &str = "SharedFunctionInfo";
    let t = m.t;
    let fl = m.campo_n(o, S, "flags")?;
    let datos = match m.campo(o, S, "trusted_function_data") { Ok(d @ Val::Obj(_)) => d, _ => match m.campo(o, S, "function_data") { Ok(d) => d, Err(_) => m.campo(o, S, "untrusted_function_data")? } };
    let ns = m.campo(o, S, "name_or_scope_info")?;
    let ambito = if m.clase(ns) == "scope_info" { Some(ambito(m, ns)?) } else { None };
    let nombre = match &ambito { Some(a) => a.funcion.as_ref().and_then(|f| f.0.clone()), None => m.cadena(ns) }.unwrap_or_else(|| cad(""));
    let (mut ini, mut fin) = ambito.as_ref().map_or((0, 0), |a| (a.ini, a.fin));
    let codigo = match m.clase(datos) {
        "bytecode_array" => match datos { Val::Obj(b) => codigo(m, b).map(Some), _ => Ok(None) },
        "interpreter_data" => match datos { Val::Obj(d) => match m.campo(d, "InterpreterData", "bytecode_array")? { Val::Obj(b) => codigo(m, b).map(Some), _ => Err("bytecode ausente".into()) }, _ => Ok(None) },
        c if c.starts_with("uncompiled_data") => {
            if let Val::Obj(d) = datos { ini = m.campo_n(d, "UncompiledData", "start_position")? as i32; fin = m.campo_n(d, "UncompiledData", "end_position")? as i32 }
            Ok(None)
        }
        // `CompileLazy`: descartada tras compilarla.
        "" if Memoria::smi(datos).is_some() => Ok(None),
        c => Err(format!("código de tipo «{c}», desconocido")),
    };
    let formales = m.campo_n(o, S, "formal_parameter_count")?;
    // Cuenta también a `this`.
    let formales = formales.saturating_sub(1);
    let largo = m.campo_n(o, S, "length")?;
    Ok(Funcion {
        obj: o, nombre, clase: t.enumerado("FunctionKind", t.bits("SharedFunctionInfoFlags", "function_kind", fl)),
        estricta: t.bits("SharedFunctionInfoFlags", "is_strict", fl) == 1,
        largo: if largo == 0xffff { formales } else { largo }, formales, ambito, ini, fin, codigo,
    })
}

pub fn ambito(m: &Memoria, v: Val) -> Result<Ambito, String> {
    let Val::Obj(o) = v else { return Ok(Ambito::default()) };
    let t = m.t;
    let f = |c| t.bits("ScopeFlags", c, m.campo_n(o, "ScopeInfo", "flags").unwrap_or(0));
    m.campo_n(o, "ScopeInfo", "flags")?;
    let n = m.campo_n(o, "ScopeInfo", "context_local_count")? as usize;
    if n > m.palabras(o) * 1024 { return Err("ámbito dañado".into()) }
    let en_linea = n < 75;
    let mut r = Ambito { tipo: t.enumerado("ScopeType", f("scope_type")), ..Default::default() };
    let cab = if f("has_context_extension_slot") == 1 { 3 } else { 2 };
    let hay_funcion = t.enumerado("VariableAllocationInfo", f("function_variable"));
    let posicion = matches!(r.tipo, "FUNCTION_SCOPE" | "SCRIPT_SCOPE" | "REPL_MODE_SCOPE" | "EVAL_SCOPE" | "MODULE_SCOPE" | "SHADOW_REALM_SCOPE") || r.tipo == "CLASS_SCOPE" && f("is_empty") == 0;
    let w = t.w;
    let mut p = w;
    let mut nmod = 0;
    for (c, fijo) in &t.ambito {
        if let Some(x) = fijo { p = *x }
        let falta = || "ámbito cortado".to_string();
        let mut smi = || { let v = Memoria::smi(m.en(o, p)); p += w; v.ok_or_else(falta) };
        match *c {
            "flags" => p += t.campo("ScopeInfo", "flags")?.1,
            "optional_padding" => p += 4,
            "parameter_count" | "context_local_count" => p += w,
            "context_local_names" => if en_linea { for i in 0..n { r.nombres.push((cab + i as u32, m.cadena(m.en(o, p)).ok_or("variable sin nombre")?)); p += w } },
            "context_local_names_hashtable" => if !en_linea {
                if let Val::Obj(h) = m.en(o, p) { for i in 2..m.palabras(h) { if let (Some(s), Some(x)) = (m.cadena(m.pal(h, i)), Memoria::smi(m.pal(h, i + 1))) && (x as usize) < n { r.nombres.push((cab + x as u32, s)) } } }
                if r.nombres.len() != n { return Err("tabla de nombres dañada".into()) }
                r.nombres.sort_by_key(|x| x.0);
                p += w;
            },
            "context_local_infos" => p += w * n,
            "saved_class_variable_info" => if f("has_saved_class_variable") == 1 { p += w },
            "function_variable_info" => if hay_funcion != "NONE" { let s = m.cadena(m.en(o, p)); p += w; r.funcion = Some((s, hay_funcion, Memoria::smi(m.en(o, p)).unwrap_or(-1))); p += w },
            "inferred_function_name" => if f("has_inferred_function_name") == 1 { p += w },
            "position_info" => if fijo.is_some() || posicion { r.ini = smi()?; r.fin = smi()? },
            "outer_scope_info" => if f("has_outer_scope_info") == 1 { r.fuera = Some(m.en(o, p)); p += w },
            "locals_block_list" => if f("has_locals_block_list") == 1 { p += w },
            "module_variable_count" => if r.tipo == "MODULE_SCOPE" { nmod = smi()? },
            "module_info" => if r.tipo == "MODULE_SCOPE" { r.modulo = Some((m.en(o, p), vec![])); p += w },
            "module_variables" => for _ in 0..nmod.clamp(0, m.palabras(o) as i32) {
                let s = m.cadena(m.en(o, p)).ok_or("variable de módulo sin nombre")?;
                let i = Memoria::smi(m.en(o, p + w)).ok_or_else(falta)?;
                if let Some(x) = &mut r.modulo { x.1.push((s, i)) }
                p += 3 * w;
            },
            _ => {}
        }
    }
    if !m.de_clases.is_empty() { for (s, x) in &mut r.nombres { if let Some(que) = m.de_clases.get(&(o, *s)) && x.starts_with(&cad("$lectura_")) { *x = cad(&format!("{que}{}", String::from_utf16_lossy(x))) } } }
    Ok(r)
}

fn codigo(m: &Memoria, o: u32) -> Result<Codigo, String> {
    const B: &str = "BytecodeArray";
    let t = m.t;
    let n = usize::try_from(Memoria::smi(m.campo(o, B, "length").unwrap_or(m.pal(o, 1))).ok_or("bytecode sin longitud")?).map_err(|_| "longitud negativa")?;
    let ini = t.fin(B);
    let b = m.bytes(o, ini, n).ok_or("bytecode cortado")?;
    let constantes = m.matriz(m.campo(o, B, "constant_pool")?).ok_or("tabla de constantes dañada")?;
    let ins = decodificar(t, &b)?;
    let h = m.tabla_bytes(m.campo(o, B, "handler_table")?).ok_or("tabla de manejadores dañada")?;
    let h: Vec<u32> = h.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect();
    let nt = m.campo_n(o, B, "incoming_new_target_or_generator_register")? as i32;
    let marco = m.campo_n(o, B, "frame_size")? / 8;
    if marco > 1 << 20 { return Err("demasiados registros".into()) }
    Ok(Codigo {
        ins, constantes, nt: (nt != 0).then_some(nt),
        manejadores: h.chunks_exact(4).map(|c| (c[0], c[1], c[2] >> t.manejador, t.registro0.wrapping_sub(c[3] as i32))).collect(),
    })
}

fn decodificar(t: &Tabla, b: &[u8]) -> Result<Vec<Instr>, String> {
    let mut v = vec![];
    let mut p = 0;
    while p < b.len() {
        let pos = p as u32;
        let mut ancho = 1;
        let mut f = t.formas.get(b[p] as usize);
        for (n, a) in [("Wide", 2), ("ExtraWide", 4)] { if f.is_some_and(|f| f.nombre == n) { ancho = a } }
        if ancho > 1 { p += 1; f = b.get(p).and_then(|c| t.formas.get(*c as usize)) }
        let f = f.ok_or_else(|| format!("instrucción desconocida en la posición {pos}"))?;
        let base = p as u32;
        p += 1;
        let mut a = [0i32; 5];
        for (k, o) in f.ops.iter().enumerate() {
            let n = if let Operando::Fijo(n) = o { *n as usize } else { ancho };
            let c = b.get(p..p + n).ok_or("bytecode cortado")?;
            p += n;
            let x = c.iter().rev().fold(0u32, |s, x| s << 8 | *x as u32);
            let s = 32 - n as u32 * 8;
            *a.get_mut(k).ok_or("demasiados operandos")? = if matches!(o, Operando::Reg | Operando::Lista | Operando::Con) { (x << s) as i32 >> s } else { x as i32 };
        }
        // `Star0`…`Star15` son `Star` con el registro en el código.
        let (mut op, mut n) = (f.nombre, f.ops.len() as u8);
        if let Some(r) = op.strip_prefix("Star").and_then(|x| x.parse::<i32>().ok()) { op = "Star"; a[0] = t.registro0 - r; n = 1 }
        // Desde la 15 el hueco de «sin iniciar» es otro, y hay una variante que solo ayuda al compilador.
        let nombre = op;
        op = match op {
            "LdaTdzHole" => "LdaTheHole", "ThrowReferenceErrorIfTdzHole" => "ThrowReferenceErrorIfHole",
            "ThrowSuperNotCalledIfTdzHole" => "ThrowSuperNotCalledIfHole", "ThrowSuperAlreadyCalledIfNotTdzHole" => "ThrowSuperAlreadyCalledIfNotHole",
            "DefineNamedOwnPropertyInLiteral" => "DefineNamedOwnProperty",
            _ => op,
        };
        v.push(Instr { pos, base, fin: p as u32, op, nombre, a, n, ancho: ancho as u8 });
    }
    Ok(v)
}

impl Instr {
    /// Posición a la que salta, si es un salto con un solo destino.
    pub fn salto(&self, c: &[Val]) -> Option<Result<u32, String>> {
        if !self.op.starts_with("Jump") { return None }
        let d = if self.op.ends_with("Constant") { match c.get(self.a[0] as usize).copied().and_then(Memoria::smi) { Some(d) => d, None => return Some(Err("salto sin destino".into())) } } else { self.a[0] };
        let d = if self.op == "JumpLoop" { -(d as i64) } else { d as i64 };
        Some(u32::try_from(self.base as i64 + d).map_err(|_| "salto fuera de la función".into()))
    }
    /// Casos de un `switch` por tabla: valor y destino.
    pub fn casos(&self, c: &[Val]) -> Result<Vec<(i32, u32)>, String> {
        let (ini, n, v0) = if self.op == "SwitchOnGeneratorState" { (self.a[1], self.a[2], 0) } else { (self.a[0], self.a[1], self.a[2]) };
        let t = (ini as usize).checked_add(n as usize).and_then(|f| c.get(ini as usize..f)).ok_or("tabla de saltos fuera de las constantes")?;
        // Los huecos de la tabla siguen de largo.
        t.iter().enumerate().filter_map(|(i, v)| Memoria::smi(*v).map(|d| u32::try_from(self.base as i64 + d as i64).map(|d| (v0.wrapping_add(i as i32), d)).map_err(|_| "salto fuera de la función".into()))).collect()
    }
}

pub fn registro(t: &Tabla, r: i32) -> String {
    match r { -1 => "<context>".into(), -2 => "<closure>".into(), 2 => "<this>".into(), r if r > 2 => format!("a{}", r - 3), r => format!("r{}", t.registro0 - r) }
}

/// Constante en una línea.
pub fn constante(ar: &Archivo, v: Val) -> String {
    if let Some(s) = ar.m.cadena(v) { return crate::nucleo::escribir::comillas(&s) }
    if let Some(n) = Memoria::smi(v) { return n.to_string() }
    if let Val::Obj(o) = v {
        if let Some(f) = ar.de.get(&o) { return format!("función {f} {}", String::from_utf16_lossy(&ar.funciones[*f as usize].nombre)) }
        return ar.m.clase(v).to_string();
    }
    match v { Val::Raiz(_) => ar.m.raiz_de(v).to_string(), Val::Lectura(p, d) => format!("solo lectura {p}:{d:#x}"), _ => "?".into() }
}

pub fn desensamblar(ar: &Archivo, c: &Codigo) -> String {
    use std::fmt::Write;
    let t = ar.m.t;
    let mut s = String::new();
    for i in &c.ins {
        let _ = write!(s, "{:4} {}{}", i.pos, i.nombre, match i.ancho { 2 => ".Wide", 4 => ".ExtraWide", _ => "" });
        let f = t.formas.iter().find(|f| f.nombre == i.nombre);
        for k in 0..i.n as usize {
            s.push_str(if k == 0 { " " } else { ", " });
            let a = i.a[k];
            let o = f.and_then(|f| f.ops.get(k)).copied().unwrap_or(Operando::Reg);
            let _ = match o {
                Operando::Reg => match (i.op, k) {
                    ("ForInPrepare", _) => write!(s, "{}-{}", registro(t, a), registro(t, a - 2)),
                    ("ForInNext" | "ForOfNext", 2) | ("CallRuntimeForPair", 3) | ("FindNonDefaultConstructorOrConstruct", 2) => write!(s, "{}-{}", registro(t, a), registro(t, a - 1)),
                    _ => write!(s, "{}", registro(t, a)),
                },
                Operando::Lista => { let n = i.a[k + 1]; if n == 0 { write!(s, "{0}-{0}", registro(t, a)) } else { write!(s, "{}-{}", registro(t, a), registro(t, a.wrapping_sub(n - 1))) } }
                _ => write!(s, "[{a}]"),
            };
        }
        if let Some(Ok(d)) = i.salto(&c.constantes) { let _ = write!(s, " (@ {d})"); }
        if i.op.starts_with("Switch") && let Ok(v) = i.casos(&c.constantes) { let _ = write!(s, " {{ {} }}", v.iter().map(|(v, d)| format!("{v}: @{d}")).collect::<Vec<_>>().join(", ")); }
        let k = match i.op {
            "LdaConstant" | "LdaGlobal" | "LdaGlobalInsideTypeof" | "StaGlobal" | "CreateObjectLiteral" | "CreateArrayLiteral" | "CreateRegExpLiteral" | "CreateClosure" | "CreateBlockContext" | "CreateFunctionContext" | "CreateFunctionContextWithCells" | "GetTemplateObject" | "ThrowReferenceErrorIfHole" => 0,
            "GetNamedProperty" | "SetNamedProperty" | "DefineNamedOwnProperty" | "GetNamedPropertyFromSuper" | "CreateCatchContext" => 1,
            o if o.starts_with("LdaLookup") || o == "StaLookupSlot" => 0,
            _ => 9,
        };
        if k < 5 && let Some(v) = c.constantes.get(i.a[k] as usize) { let _ = write!(s, "  ; {}", constante(ar, *v)); }
        match i.op { "CallRuntime" | "CallRuntimeForPair" => { let _ = write!(s, "  ; {}", t.internas.get(i.a[0] as usize).unwrap_or(&"?")); } "InvokeIntrinsic" => { let _ = write!(s, "  ; {}", t.intrinsecas.get(i.a[0] as usize).unwrap_or(&"?")); } "CallJSRuntime" => { let _ = write!(s, "  ; {}", t.contexto.get((i.a[0] as usize).wrapping_sub(3)).unwrap_or(&"?")); } _ => {} }
        s.push('\n');
    }
    for (a, b, h, r) in &c.manejadores { let _ = writeln!(s, "     de {a} a {b}, manejador en {h} con el contexto en {}", registro(t, *r)); }
    s
}
