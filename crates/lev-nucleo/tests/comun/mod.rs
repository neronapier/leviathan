//! Carga de programas para las pruebas del verificador.
#![allow(unused_imports, dead_code)]
use iced_x86::{Decoder, DecoderOptions, OpKind};
use lev_nucleo::{convenio::*, func::*, generar::*, verificar::*};
use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind, SymbolKind};
use std::collections::{BTreeMap, HashMap};
use rustc_hash::FxHashMap;
use std::sync::RwLock;

mod abi;
pub mod enlazar;
pub mod muta;

pub struct Prog {
    secc: Vec<(u64, Vec<u8>, bool, bool)>, // dirección, datos, ejecutable, constante
    pub func: BTreeMap<u64, String>,
    plt: HashMap<u64, String>,
    got: HashMap<u64, String>,
    pub firmas: RwLock<FxHashMap<u64, Firma>>,
    pub exigidos: RwLock<FxHashMap<u64, Ret>>,
    conv: &'static Convenio,
    bin: Option<lev_binario::Binario>,
}
fn conocida(n: &str, conv: &Convenio) -> Option<Firma> {
    // (enteros, variádica, no vuelve, devuelve)
    let (e, v, nv, r) = match n.trim_start_matches('_') {
        "printf" => (1, true, false, Ret::Entero(32)),
        "printf_chk" => (2, true, false, Ret::Entero(32)),
        "puts" => (1, false, false, Ret::Entero(32)),
        "memset" | "memcpy" | "memmove" | "memcpy_chk" => (3, false, false, Ret::Entero(64)),
        "strlen" | "malloc" => (1, false, false, Ret::Entero(64)),
        "strcmp" => (2, false, false, Ret::Entero(32)),
        "free" => (1, false, false, Ret::Nada),
        "exit" | "Exit" => (1, false, true, Ret::Nada),
        "abort" | "stack_chk_fail" => (0, false, true, Ret::Nada),
        _ => return None,
    };
    Some(Firma { nombre: n.into(), params: (0..e).map(|k| (if conv.arq == Arq::X86 { Lugar::Pila(4 + 4 * k as i64) } else { Lugar::Entero(k) }, conv.ptr)).collect(), ret: if r == Ret::Entero(64) { Ret::Entero(conv.ptr) } else { r }, variadica: v, no_vuelve: nv, modifica: None, limpia: 0, sucia: false })
}
impl Prog {
    pub fn abrir(ruta: &str) -> Prog {
        let datos = std::fs::read(ruta).unwrap();
        let o = object::File::parse(&*datos).unwrap();
        if std::env::var("LEV_CARGADOR").is_ok() || o.format() != object::BinaryFormat::Elf || o.architecture() != object::Architecture::X86_64 {
            return Self::abrir_con_cargador(&datos);
        }
        let got_secc: Vec<_> = o.sections().filter(|s| s.name().is_ok_and(|n| n.starts_with(".got"))).map(|s| s.address()..s.address() + s.size()).collect();
        let mut got = HashMap::new();
        for (d, r) in o.dynamic_relocations().into_iter().flatten() {
            if !got_secc.iter().any(|g| g.contains(&d)) {
                continue;
            }
            if let RelocationTarget::Symbol(s) = r.target() {
                got.insert(d, o.dynamic_symbol_table().unwrap().symbol_by_index(s).unwrap().name().unwrap().to_string());
            }
        }
        use object::ObjectSymbolTable;
        let secc: Vec<_> = o.sections().filter(|s| s.address() != 0).map(|s| {
            let k = s.kind();
            let mut v = s.data().unwrap_or(&[]).to_vec();
            v.resize(s.size() as usize, 0);
            (s.address(), v, k == SectionKind::Text, matches!(k, SectionKind::ReadOnlyData | SectionKind::ReadOnlyString | SectionKind::ReadOnlyDataWithRel) || s.name().is_ok_and(|n| n.starts_with(".data.rel.ro") || n == ".got" && std::env::var("LEV_SIN_GOT").is_err()))
        }).collect();
        let mut secc = secc;
        for (d, r) in o.dynamic_relocations().into_iter().flatten() {
            let v = match r.target() {
                RelocationTarget::Absolute => r.addend() as u64,
                RelocationTarget::Symbol(s) if !got.contains_key(&d) => match o.dynamic_symbol_table().unwrap().symbol_by_index(s) {
                    Ok(s) if s.address() != 0 => s.address().wrapping_add_signed(r.addend()),
                    _ => continue,
                },
                _ => continue,
            };
            if let Some(s) = secc.iter_mut().find(|s| d >= s.0 && d + 8 <= s.0 + s.1.len() as u64) {
                let k = (d - s.0) as usize;
                s.1[k..k + 8].copy_from_slice(&v.to_le_bytes());
            }
        }
        let mut plt = HashMap::new();
        for s in o.sections().filter(|s| s.name().is_ok_and(|n| n.starts_with(".plt"))) {
            let d = s.data().unwrap();
            for k in (0..d.len()).step_by(16) {
                let a = s.address() + k as u64;
                for i in Decoder::with_ip(64, &d[k..(k + 16).min(d.len())], a, DecoderOptions::NONE) {
                    if i.op_count() == 1 && i.op0_kind() == OpKind::Memory && i.is_ip_rel_memory_operand() {
                        if let Some(n) = got.get(&i.ip_rel_memory_address()) {
                            plt.insert(a, n.clone());
                        }
                    }
                }
            }
        }
        let func = o.symbols().filter(|s| s.kind() == SymbolKind::Text && s.size() > 0 && !s.name().is_ok_and(|n| n.contains(".cold"))).map(|s| (s.address(), s.name().unwrap().to_string())).collect();
        Prog { secc, func, plt, got, firmas: RwLock::default(), exigidos: RwLock::default(), conv: &SYSV, bin: None }
    }
    fn abrir_con_cargador(datos: &[u8]) -> Prog {
        let b = lev_binario::cargar(datos).unwrap();
        let conv = abi::convenio(b.abi);
        let nombre = |i: &lev_binario::Importacion| i.nombre.clone();
        let plt: HashMap<u64, String> = b.importaciones.iter().filter_map(|i| Some((i.trampolin?, nombre(i)))).collect();
        let got = b.importaciones.iter().filter_map(|i| Some((i.ranura?, nombre(i)))).collect();
        let func = b.funciones.iter().filter(|f| !plt.contains_key(&f.dir)).map(|f| (f.dir, f.nombre.clone().unwrap_or_else(|| format!("fun_{:x}", f.dir)))).collect();
        let secc = b.regiones.iter().filter(|r| r.r || r.x).map(|r| {
            let mut v = r.datos.clone();
            v.resize((r.tam as usize).min(1 << 28).max(v.len()), 0);
            (r.dir, v, r.x, !r.w || r.nombre.starts_with(".got") || r.nombre.starts_with(".data.rel.ro") || r.nombre.contains("__DATA_CONST") || r.nombre.ends_with("__got"))
        }).collect();
        Prog { secc, func, plt, got, firmas: RwLock::default(), exigidos: RwLock::default(), conv, bin: Some(b) }
    }
    fn bytes(&self, d: u64, n: usize) -> Option<&[u8]> {
        self.secc.iter().find(|s| d >= s.0 && d < s.0 + s.1.len() as u64).and_then(|s| s.1.get((d - s.0) as usize..)?.get(..n))
    }
}
impl Entorno for Prog {
    /// Con LEV_RETORNO, como si se pudiera llamar a todas desde fuera: es cuando menos se aclara.
    fn exportada(&self, _dir: u64) -> bool {
        std::env::var_os("LEV_RETORNO").is_some()
    }
    fn codigo(&self, d: u64) -> Option<&[u8]> {
        let d = if self.conv.arq == Arq::Arm32 { d & !1 } else { d };
        self.secc.iter().find(|s| s.2 && d >= s.0 && d < s.0 + s.1.len() as u64).map(|s| &s.1[(d - s.0) as usize..])
    }
    fn es_funcion(&self, d: u64) -> bool {
        self.func.contains_key(&d) || self.plt.contains_key(&d)
    }
    fn firma(&self, d: u64) -> Option<Firma> {
        self.plt.get(&d).and_then(|n| conocida(n, self.conv)).or_else(|| self.firmas.read().unwrap().get(&d).cloned())
    }
    fn importada(&self, r: u64) -> Option<Firma> {
        let n = self.got.get(&r)?;
        Some(conocida(n, self.conv).unwrap_or(Firma { nombre: n.clone(), params: vec![], ret: Ret::Desconocido, variadica: true, no_vuelve: false, modifica: None, limpia: 0, sucia: false }))
    }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        if self.got.contains_key(&(d & !(self.conv.ptr as u64 / 8 - 1))) {
            return None;
        }
        let s = self.secc.iter().find(|s| s.3 && d >= s.0 && d < s.0 + s.1.len() as u64)?;
        let b = s.1.get((d - s.0) as usize..)?.get(..w as usize / 8)?;
        let suma = |a, x: &u8| a << 8 | *x as u64;
        Some(if self.conv.mayor() { b.iter().fold(0, suma) } else { b.iter().rev().fold(0, suma) })
    }
    fn convenio(&self) -> &'static Convenio {
        self.conv
    }
    fn valores_de_entrada(&self, d: u64) -> Vec<(lev_nucleo::ir::Reg, u64)> {
        self.bin.iter().flat_map(|b| b.valores_de_entrada(d)).map(|(r, v)| (lev_nucleo::ir::Reg::x(r), v)).collect()
    }
    fn retorno_exigido(&self, d: u64) -> Option<Ret> {
        self.exigidos.read().unwrap().get(&d).copied()
    }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String {
        // Los símbolos locales se repiten y pueden llevar puntos: con la dirección quedan únicos y válidos.
        match (self.func.get(&d), self.plt.get(&d)) {
            (Some(n), _) if n == "main" || n == "_start" => n.clone(),
            (Some(n), _) => format!("{}_{d:x}", n.replace(|c: char| !c.is_ascii_alphanumeric(), "_")),
            (_, Some(n)) => n.clone(),
            _ => format!("fun_{d:x}"),
        }
    }
    fn importada(&self, r: u64) -> String {
        self.got.get(&r).cloned().unwrap_or(format!("importada_{r:x}"))
    }
    fn dato(&self, d: u64) -> Option<String> {
        let s = self.secc.iter().find(|s| s.3 && d >= s.0 && d < s.0 + s.1.len() as u64)?;
        let b = &s.1[(d - s.0) as usize..];
        let b = &b[..b.iter().position(|c| *c == 0)?];
        (b.len() > 1 && b.iter().all(|c| (32..127).contains(c) || *c == 10 || *c == 9)).then(|| format!("{:?}", std::str::from_utf8(b).unwrap()))
    }
}

impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> {
        self.bytes(d, 1).map(|b| b[0])
    }
    fn es_ranura(&self, d: u64) -> bool {
        self.got.contains_key(&d)
    }
}
