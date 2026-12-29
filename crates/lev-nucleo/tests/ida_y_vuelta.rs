//! Decompila funciones reales y ejecuta el C generado frente al código máquina original.
//! LEV_PROGRAMAS: ejecutables separados por `:`; LEV_VER: nombres de función que se imprimen (o `*`).
//! LEV_SIN_GOT: trata la GOT como memoria variable, para ejercitar las llamadas a destinos desconocidos.
//! Los ELF de x86-64 se cargan con sus símbolos, sin nada del programa; los demás, o todos con
//! LEV_CARGADOR, con `lev-binario`.
use iced_x86::{Decoder, DecoderOptions, OpKind};
use lev_nucleo::{c::{FuncionC, PRELUDIO}, convenio::*, func::*, generar::*, verificar::*};
use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind, SymbolKind};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};
use rustc_hash::FxHashMap;
use std::sync::RwLock;


#[path = "comun/abi.rs"]
mod abi;

struct Prog {
    secc: Vec<(u64, Vec<u8>, bool, bool)>, // dirección, datos, ejecutable, constante
    func: BTreeMap<u64, String>,
    plt: HashMap<u64, String>,
    got: HashMap<u64, String>,
    firmas: RwLock<FxHashMap<u64, Firma>>,
    exigidos: RwLock<FxHashMap<u64, Ret>>,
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
    fn abrir(ruta: &str) -> Prog {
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
    fn codigo(&self, d: u64) -> Option<&[u8]> {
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
        Some(b.iter().rev().fold(0, |a, x| a << 8 | *x as u64))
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
fn compilar(p: &Prog, dirs: &[u64], ruta: &str) {
    let fs: Vec<FuncionC> = dirs.par_iter().filter_map(|d| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| generar(&construir(p, *d).ok()?, p).ok())).ok()?).collect();
    let mut t = String::from(PRELUDIO);
    let mut hechas = std::collections::BTreeSet::new();
    for f in &fs {
        hechas.insert(f.nombre.clone());
        t += &(f.prototipo() + "\n");
    }
    for n in p.plt.values().chain(p.got.values()) {
        if hechas.insert(n.clone()) {
            t += &format!("{};\n", conocida(n, p.conv).map_or(format!("uint64_t {n}()"), |f| f.declaracion()));
        }
    }
    let mut lineas = vec![];
    for f in &fs {
        lineas.push((t.matches('\n').count() + 1, f.nombre.clone()));
        t += &f.escribir();
    }
    let c = std::env::temp_dir().join(format!("lev_{}.c", ruta.rsplit('/').next().unwrap()));
    std::fs::write(&c, t).unwrap();
    let o = std::process::Command::new("gcc").args(["-std=gnu17", "-fsyntax-only", "-fmax-errors=0", "-fwrapv", "-Wno-builtin-declaration-mismatch", "-fdiagnostics-plain-output"]).arg(&c).output().unwrap();
    let e = String::from_utf8_lossy(&o.stderr);
    let (mut clases, mut malas) = (BTreeMap::<String, (u32, String)>::new(), std::collections::BTreeSet::new());
    for l in e.lines().filter(|l| l.contains("error: ")) {
        let n: usize = l.split(':').nth(1).and_then(|x| x.parse().ok()).unwrap_or(0);
        let k = lineas.partition_point(|x| x.0 <= n).saturating_sub(1);
        malas.insert(k);
        let x = clases.entry(l.split("error: ").nth(1).unwrap().split(['‘', '\'']).step_by(2).collect::<Vec<_>>().join("_")).or_insert((0, l.to_string()));
        x.0 += 1;
    }
    println!("  gcc: {} de {} funciones sin errores", fs.len() - malas.len(), fs.len());
    let mut v: Vec<_> = clases.into_iter().collect();
    v.sort_by_key(|x| std::cmp::Reverse(x.1.0));
    v.iter().take(8).for_each(|(k, (n, l))| println!("    {n} × {k} ({l})"));
}
/// LEV_CASOS baja el número de entradas por función para iterar deprisa.
fn casos() -> u64 {
    std::env::var("LEV_CASOS").ok().and_then(|v| v.parse().ok()).unwrap_or(120)
}
#[test]
fn c_equivale_al_original() {
    let progs = std::env::var("LEV_PROGRAMAS").unwrap_or_else(|_| {
        let c = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../corpus/bin/");
        ["basico_elf_O0", "basico_elf_O1", "basico_elf_O2", "basico_elf_O3", "division_elf_O2"].map(|o| format!("{c}{o}")).join(":")
    });
    let ver = std::env::var("LEV_VER").unwrap_or_default();
    let mut total = 0;
    let mut vacios: Vec<String> = vec![];
    for ruta in progs.split(':') {
        let t = std::time::Instant::now();
        let p = Prog::abrir(ruta);
        let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
        let hacer = |d: &u64| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| construir(&p, *d))).unwrap_or_else(|_| Err("fallo interno al construir".into()));
        let rondas = lev_nucleo::programa::estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
        let tc = t.elapsed();
        let solo = std::env::var("LEV_SOLO").is_ok();
        let elegidas: Vec<u64> = dirs.iter().copied().filter(|d| !solo || ver.split(',').any(|v| v == p.func[d])).collect();
        let res: Vec<(u64, Result<(Resultado, String), String>)> = elegidas.par_iter().map(|d| (*d, hacer(d).and_then(|f| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let c = generar(&f, &p)?;
                Ok((comparar(&p, *d, &f, &c, casos()), c.escribir()))
            })).unwrap_or_else(|_| Err("fallo interno al generar o comparar".into()))
        }))).collect();
        let mut indef = 0;
        // LEV_COMPILA=1: gcc comprueba que el texto es C válido (solo juez de la prueba).
        if std::env::var("LEV_COMPILA").is_ok() {
            compilar(&p, &elegidas, ruta);
        }
        let (mut bien, mut poca, mut dif, mut no) = (0, 0, 0, BTreeMap::<String, u32>::new());
        for (d, r) in &res {
            let n = &p.func[d];
            let v = ver == "*" || ver.split(',').any(|v| v == n);
            match r {
                Ok((r, c)) => {
                    indef += (r.indefinidos > 0) as u32;
                    if v { println!("{c}   // {} casos ({} indefinidos), dudas {:?}\n", r.validas, r.indefinidos, r.dudas) }
                    if let Some(x) = &r.dif {
                        dif += 1;
                        if dif <= 50 { println!("  DISTINTA {n}: {x}") }
                    } else if r.validas >= 30 { bien += 1 } else { poca += 1 }
                }
                Err(e) => {
                    println!("  SIN DECOMPILAR {n}: {e}");
                    if v { println!("{n}: {e}") }
                    *no.entry(e.split(" en 0x").next().unwrap().to_string() + e.rsplit_once(": ").map_or("", |x| x.1)).or_default() += 1
                }
            }
        }
        total += dif;
        // Un binario sin símbolos no tiene funciones que comparar: eso no es pasar la prueba.
        if bien + poca + dif == 0 { vacios.push(ruta.to_string()) }
        println!("{}: {} funciones ({rondas} rondas); iguales {bien}, pocas entradas {poca}, con casos indefinidos {indef}, distintas {dif}, sin decompilar {}; {tc:.1?} + {:.1?}", ruta.rsplit('/').next().unwrap(), res.len(), no.values().sum::<u32>(), t.elapsed() - tc);
        let mut no: Vec<_> = no.into_iter().collect();
        no.sort_by_key(|x| std::cmp::Reverse(x.1));
        no.iter().take(12).for_each(|(e, n)| println!("    {n} × {e}"));
    }
    assert!(vacios.is_empty(), "no se comparó ninguna función de: {}", vacios.join(", "));
    assert_eq!(total, 0, "hay funciones cuyo C no se comporta como el original");
}
