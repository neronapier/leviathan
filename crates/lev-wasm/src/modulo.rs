//! Lectura del módulo: tipos, índices y nombres.

use crate::ir::Ty;
use std::collections::{BTreeMap, HashMap, HashSet};
use wasmparser::*;

pub struct Funcion<'a> {
    pub indice: u32,
    pub valida: FuncToValidate<ValidatorResources>,
    pub cuerpo: FunctionBody<'a>,
}

pub struct Dato<'a> {
    /// Memoria y expresión de posición; ninguna si es pasivo.
    pub donde: Option<(u32, Cte)>,
    pub bytes: &'a [u8],
}

pub struct Elem {
    pub donde: Option<(u32, Cte)>,
    pub declarado: bool,
    pub items: Vec<Cte>,
}

/// Expresión constante de inicialización.
#[derive(Clone, Debug)]
pub enum Cte {
    I32(i32),
    I64(i64),
    F32(u32),
    F64(u64),
    Glob(u32),
    Func(u32),
    Nula,
    Bin(&'static str, Box<Cte>, Box<Cte>),
    Rara(String),
}

pub struct Imp {
    pub modulo: String,
    pub campo: String,
}

#[derive(Default)]
pub struct Modulo<'a> {
    pub tipos: Vec<SubType>,
    /// Índice de tipo de cada función.
    pub funcs: Vec<u32>,
    pub imp_funcs: Vec<Imp>,
    pub globs: Vec<GlobalType>,
    pub imp_globs: Vec<Imp>,
    pub ini_globs: Vec<Cte>,
    pub mems: Vec<MemoryType>,
    pub imp_mems: Vec<Imp>,
    pub tablas: Vec<TableType>,
    pub imp_tablas: Vec<Imp>,
    pub ini_tablas: Vec<Option<Cte>>,
    pub etiquetas: u32,
    pub exportes: Vec<(String, ExternalKind, u32)>,
    pub arranque: Option<u32>,
    pub datos: Vec<Dato<'a>>,
    pub elems: Vec<Elem>,
    pub codigo: Vec<Funcion<'a>>,
    pub nombre: Option<String>,
    pub nom_func: BTreeMap<u32, String>,
    pub nom_glob: BTreeMap<u32, String>,
    pub nom_local: HashMap<u32, BTreeMap<u32, String>>,
    pub notas: Vec<String>,
    /// Módulos incluidos en un componente.
    pub interiores: Vec<(usize, usize)>,
    // Nombres ya válidos en C.
    pub c_func: Vec<String>,
    pub c_glob: Vec<String>,
    /// Segmentos de la memoria 0 por dirección.
    orden: Vec<(u32, usize)>,
    /// Primer tipo igual a cada uno: en wasm las firmas se comparan por estructura.
    canon: Vec<u32>,
    /// Nombres del ámbito global.
    pub globales: HashSet<String>,
}

pub fn ty(v: ValType) -> Ty {
    match v {
        ValType::I32 => Ty::I32,
        ValType::I64 => Ty::I64,
        ValType::F32 => Ty::F32,
        ValType::F64 => Ty::F64,
        ValType::V128 => Ty::V128,
        ValType::Ref(_) => Ty::Ref,
    }
}

fn cte(x: &ConstExpr) -> Cte {
    let mut p: Vec<Cte> = vec![];
    for (n, op) in x.get_operators_reader().into_iter().enumerate() {
        let Ok(op) = op else { return Cte::Rara("ilegible".into()) };
        if n > 200 {
            return Cte::Rara("expresión constante demasiado larga".into());
        }
        let mut bin = |o: &'static str| match (p.pop(), p.pop()) {
            (Some(b), Some(a)) => Cte::Bin(o, Box::new(a), Box::new(b)),
            _ => Cte::Rara("incompleta".into()),
        };
        let v = match op {
            Operator::End => break,
            Operator::I32Const { value } => Cte::I32(value),
            Operator::I64Const { value } => Cte::I64(value),
            Operator::F32Const { value } => Cte::F32(value.bits()),
            Operator::F64Const { value } => Cte::F64(value.bits()),
            Operator::GlobalGet { global_index } => Cte::Glob(global_index),
            Operator::RefFunc { function_index } => Cte::Func(function_index),
            Operator::RefNull { .. } => Cte::Nula,
            Operator::I32Add | Operator::I64Add => bin("+"),
            Operator::I32Sub | Operator::I64Sub => bin("-"),
            Operator::I32Mul | Operator::I64Mul => bin("*"),
            o => return Cte::Rara(crate::desens::mnemonico(&o)),
        };
        p.push(v);
    }
    if p.len() == 1 { p.remove(0) } else { Cte::Rara("incompleta".into()) }
}

impl<'a> Modulo<'a> {
    pub fn lee(bytes: &'a [u8]) -> Result<Modulo<'a>, String> {
        let mut m = Modulo::default();
        let mut val = Validator::new_with_features(WasmFeatures::all());
        let mut declaradas = 0usize;
        let mut hondo = 0u32;
        for p in Parser::new(0).parse_all(bytes) {
            let p = match p {
                Ok(p) => p,
                Err(e) => {
                    if m.funcs.is_empty() && m.exportes.is_empty() && m.interiores.is_empty() {
                        return Err(format!("no es un módulo WebAssembly legible: está cortado o dañado en el byte {}", e.offset()));
                    }
                    m.notas.push(format!("módulo cortado o dañado en el byte {}: falta lo que iba detrás", e.offset()));
                    break;
                }
            };
            match &p {
                Payload::Version { encoding: Encoding::Component, .. } if hondo == 0 => hondo = 1,
                Payload::ModuleSection { unchecked_range, .. } => m.interiores.push((unchecked_range.start as usize, (unchecked_range.end as usize).min(bytes.len()))),
                _ => {}
            }
            if hondo > 0 {
                continue;
            }
            match val.payload(&p) {
                Ok(ValidPayload::Func(f, b)) => {
                    m.codigo.push(Funcion { indice: f.index, valida: f, cuerpo: b });
                    continue;
                }
                Ok(_) => {}
                Err(e) => {
                    if m.codigo.is_empty() && !matches!(p, Payload::DataSection(_) | Payload::End(_) | Payload::CustomSection(_)) {
                        return Err(format!("módulo WebAssembly no válido: {e}"));
                    }
                    m.notas.push(format!("módulo no válido: {e}"));
                    if !matches!(p, Payload::DataSection(_)) {
                        break;
                    }
                }
            }
            if let Err(e) = m.seccion(p, &mut declaradas) {
                m.notas.push(format!("sección ilegible: {e}"));
            }
        }
        if declaradas > m.codigo.len() && m.interiores.is_empty() {
            m.notas.push(format!("faltan los cuerpos de {} funciones declaradas", declaradas - m.codigo.len()));
        }
        m.nombra();
        Ok(m)
    }

    fn seccion(&mut self, p: Payload<'a>, declaradas: &mut usize) -> Result<(), wasmparser::Error> {
        match p {
            Payload::TypeSection(r) => {
                for g in r {
                    self.tipos.extend(g?.into_types());
                }
            }
            Payload::ImportSection(r) => {
                for i in r.into_imports() {
                    let i = i?;
                    let x = Imp { modulo: i.module.into(), campo: i.name.into() };
                    match i.ty {
                        TypeRef::Func(t) | TypeRef::FuncExact(t) => {
                            self.funcs.push(t);
                            self.imp_funcs.push(x);
                        }
                        TypeRef::Table(t) => {
                            self.tablas.push(t);
                            self.ini_tablas.push(None);
                            self.imp_tablas.push(x);
                        }
                        TypeRef::Memory(t) => {
                            self.mems.push(t);
                            self.imp_mems.push(x);
                        }
                        TypeRef::Global(t) => {
                            self.globs.push(t);
                            self.imp_globs.push(x);
                        }
                        TypeRef::Tag(_) => self.etiquetas += 1,
                    }
                }
            }
            Payload::FunctionSection(r) => {
                for t in r {
                    self.funcs.push(t?);
                    *declaradas += 1;
                }
            }
            Payload::TableSection(r) => {
                for t in r {
                    let t = t?;
                    self.tablas.push(t.ty);
                    self.ini_tablas.push(match t.init {
                        TableInit::RefNull => None,
                        TableInit::Expr(e) => Some(cte(&e)),
                    });
                }
            }
            Payload::MemorySection(r) => {
                for t in r {
                    self.mems.push(t?);
                }
            }
            Payload::GlobalSection(r) => {
                for g in r {
                    let g = g?;
                    self.globs.push(g.ty);
                    self.ini_globs.push(cte(&g.init_expr));
                }
            }
            Payload::ExportSection(r) => {
                for e in r {
                    let e = e?;
                    self.exportes.push((e.name.into(), e.kind, e.index));
                }
            }
            Payload::StartSection { func, .. } => self.arranque = Some(func),
            Payload::ElementSection(r) => {
                for e in r {
                    let e = e?;
                    let (donde, declarado) = match e.kind {
                        ElementKind::Passive => (None, false),
                        ElementKind::Declared => (None, true),
                        ElementKind::Active { table_index, offset_expr } => (Some((table_index.unwrap_or(0), cte(&offset_expr))), false),
                    };
                    let mut items = vec![];
                    match e.items {
                        ElementItems::Functions(r) => {
                            for f in r {
                                items.push(Cte::Func(f?));
                            }
                        }
                        ElementItems::Expressions(_, r) => {
                            for x in r {
                                items.push(cte(&x?));
                            }
                        }
                    }
                    self.elems.push(Elem { donde, declarado, items });
                }
            }
            Payload::DataSection(r) => {
                for d in r {
                    let d = d?;
                    let donde = match d.kind {
                        DataKind::Passive => None,
                        DataKind::Active { memory_index, offset_expr } => Some((memory_index, cte(&offset_expr))),
                    };
                    self.datos.push(Dato { donde, bytes: d.data });
                }
            }
            Payload::CustomSection(c) => {
                if let KnownCustom::Name(r) = c.as_known() {
                    // Nombres dañados: se usa lo que se pueda leer.
                    for n in r.into_iter().map_while(Result::ok) {
                        let lee = |n: NameMap| n.into_iter().map_while(Result::ok).map(|x| (x.index, x.name.to_string())).collect::<BTreeMap<_, _>>();
                        match n {
                            Name::Module { name, .. } => self.nombre = Some(name.into()),
                            Name::Function(n) => self.nom_func = lee(n),
                            Name::Global(n) => self.nom_glob = lee(n),
                            Name::Local(n) => {
                                for f in n.into_iter().map_while(Result::ok) {
                                    self.nom_local.insert(f.index, lee(f.names));
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn nombra(&mut self) {
        let mut usados: HashSet<String> = HashSet::new();
        let exp = |k: ExternalKind, i: usize| self.exportes.iter().find(|e| e.1 == k && e.2 as usize == i).map(|e| e.0.clone());
        let mut exp_f: HashMap<usize, String> = HashMap::new();
        for e in self.exportes.iter().filter(|e| matches!(e.1, ExternalKind::Func | ExternalKind::FuncExact)) {
            exp_f.entry(e.2 as usize).or_insert_with(|| e.0.clone());
        }
        let imp = |v: &[Imp], i: usize| v.get(i).map(|x| format!("{}_{}", x.modulo, x.campo));
        let mut fija = |x: String| {
            let mut n = x.clone();
            let mut k = 1;
            while !usados.insert(n.clone()) {
                k += 1;
                n = format!("{x}_{k}");
            }
            n
        };
        let c_func = (0..self.funcs.len())
            .map(|i| {
                let n = self.nom_func.get(&(i as u32)).cloned().or_else(|| imp(&self.imp_funcs, i)).or_else(|| exp_f.get(&i).cloned());
                fija(n.map_or_else(|| format!("f{i}"), |n| identificador(&n)))
            })
            .collect();
        let c_glob = (0..self.globs.len())
            .map(|i| {
                let n = self.nom_glob.get(&(i as u32)).cloned().or_else(|| imp(&self.imp_globs, i)).or_else(|| exp(ExternalKind::Global, i));
                fija(n.map_or_else(|| format!("g{i}"), |n| identificador(&n)))
            })
            .collect();
        self.orden = self.datos.iter().enumerate().filter_map(|(i, d)| if let Some((0, Cte::I32(b))) = d.donde { Some((b as u32, i)) } else { None }).collect();
        self.orden.sort();
        let mut vistos: HashMap<String, u32> = HashMap::new();
        for i in 0..self.tipos.len() as u32 {
            let k = self.tipo_func(i).map_or(format!("{i}"), |f| format!("{:?}{:?}", f.params(), f.results()));
            let c = *vistos.entry(k).or_insert(i);
            self.canon.push(c);
        }
        self.c_func = c_func;
        self.c_glob = c_glob;
        self.globales = usados;
    }

    pub fn canon(&self, t: u32) -> u32 {
        self.canon.get(t as usize).copied().unwrap_or(t)
    }

    pub fn tipo_func(&self, t: u32) -> Option<&FuncType> {
        match &self.tipos.get(t as usize)?.composite_type.inner {
            CompositeInnerType::Func(f) => Some(f),
            _ => None,
        }
    }

    pub fn firma(&self, f: u32) -> Option<&FuncType> {
        self.tipo_func(*self.funcs.get(f as usize)?)
    }

    /// Texto terminado en cero que empieza en una dirección de los datos iniciales.
    pub fn texto(&self, dir: u32) -> Option<&str> {
        if dir < 256 {
            return None;
        }
        let (b, k) = self.orden[..self.orden.partition_point(|x| x.0 <= dir)].last()?;
        let d = &self.datos[*k];
        let i = (dir - b) as usize;
        if i >= d.bytes.len() || i > 0 && d.bytes[i - 1] != 0 {
            return None;
        }
            let v = &d.bytes[i..];
            let n = v.iter().take(400).position(|&c| c == 0)?;
            let s = std::str::from_utf8(&v[..n]).ok()?;
            (n >= 2 && !s.chars().any(|c| c.is_control() && !"\n\t\r".contains(c))).then_some(s)
    }
    /// Ese texto, recortado para una nota.
    pub fn cadena(&self, dir: u32) -> Option<String> {
            let s = self.texto(dir)?;
            let mut r: String = s.chars().take(60).collect::<String>().escape_debug().to_string();
            if s.chars().count() > 60 {
                r.push('…');
            }
            Some(r.replace("*/", "*\\/"))
    }
}

const RESERVADAS: &[&str] = &[
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
    "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "bool", "true", "false", "nullptr",
    "memoria0", "w_dir_t", "main", "fabsf", "ceilf", "floorf", "truncf", "rintf", "sqrtf", "copysignf", "fabs", "ceil", "floor", "trunc", "rint", "sqrt", "copysign", "NULL", "asm", "typeof", "alignas", "alignof", "constexpr", "thread_local", "static_assert", "memoria", "memoria_tam", "trampa", "ref", "v128", "inicia",
];

/// Convierte un nombre cualquiera en un identificador de C.
pub fn identificador(s: &str) -> String {
    let mut r: String = s.chars().take(200).map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if r.is_empty() || r.starts_with(|c: char| c.is_ascii_digit()) {
        r.insert(0, '_');
    }
    let del_preludio = r.starts_with("M_") || r.starts_with("w_") || r.starts_with("INT") && r.ends_with("_MIN") || matches!(&*r, "INFINITY" | "NAN");
    let numerada = |p: &str| r.strip_prefix(p).is_some_and(|x| !x.is_empty() && x.bytes().all(|c| c.is_ascii_digit()));
    let del_preludio = del_preludio || numerada("T") || numerada("R") || numerada("tabla") || r.starts_with("dato") || r.starts_with("etiqueta_");
    if RESERVADAS.contains(&&*r) || del_preludio || r.ends_with("_t") && (r.starts_with("int") || r.starts_with("uint")) {
        r.push('_');
    }
    r
}
