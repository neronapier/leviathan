//! Une el cargador (`lev-binario`) con el decompilador y el verificador (`lev-nucleo`).
use crate::analisis::Control;
use crate::material;
use crate::modelo::*;
use lev_proyecto::material as m;
use crate::verificar::{Informe, Nivel, Opciones};
use anyhow::{anyhow, bail, Result};
use iced_x86::{FlowControl, Formatter, IntelFormatter};
use lev_binario::prototipos::{self, ClaseTipo, Plataforma, Prototipo};
use lev_binario::{Abi, Arquitectura, Binario, ClaseCadena, Formato, Texto};
use lev_nucleo::convenio::{Arq, Convenio, Corto, Instr, AAPCS32, AAPCS32_SUAVE, AAPCS64, APPLE64, ARM64_WIN, ILP32, ILP32D, LP64, LP64D, SYSV, WIN64, PPC32, PPC64, PPC64LE, X86};
use lev_nucleo::c::{Dest, FuncionC, Param, Ty};
use lev_nucleo::func::{Canario, Ef, Entorno, FinB, Firma, Func, Lugar, Objetivo, Ret};
use lev_nucleo::generar::{generar, Nombres};
use lev_nucleo::ir::{masc, Nodo};
use lev_nucleo::programa::{construir_seguro, estabilizar};
use lev_nucleo::tipar::{self, tipar};
use lev_nucleo::verificar::{comparar_grabando, comparar_otro, Grabacion, Imagen};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::Ordering::Relaxed;
use std::sync::RwLock;

pub(crate) struct Prog {
    pub(crate) bin: Binario,
    /// Ranura o trampolín -> importación.
    pub(crate) ranuras: FxHashMap<u64, usize>,
    pub(crate) trampolines: FxHashMap<u64, usize>,
    pub(crate) protos: Vec<Option<Firma>>,
    /// Identificadores de C, únicos.
    pub(crate) nombres: FxHashMap<u64, String>,
    pub(crate) importadas: Vec<String>,
    pub(crate) cadenas: FxHashMap<u64, usize>,
    firmas: RwLock<FxHashMap<u64, Firma>>,
    exigidos: RwLock<FxHashMap<u64, Ret>>,
    canario: Option<Canario>,
    /// Lo que se sabe de un programa de Go; `None` en los demás.
    pub(crate) go: Option<crate::go::Programa>,
}

pub(crate) fn convenio(a: Abi) -> &'static Convenio {
    match a {
        Abi::SysV => &SYSV,
        Abi::Win64 => &WIN64,
        Abi::SysV32 | Abi::Win32 => &X86,
        Abi::Aapcs64 => &AAPCS64,
        Abi::WinArm64 => &ARM64_WIN,
        Abi::AppleArm64 => &APPLE64,
        Abi::Lp64d => &LP64D,
        Abi::Lp64 => &LP64,
        Abi::Ilp32d => &ILP32D,
        Abi::Ilp32 => &ILP32,
        Abi::Aapcs32 => &AAPCS32,
        Abi::Aapcs32Suave => &AAPCS32_SUAVE,
        Abi::Ppc32 => &PPC32,
        Abi::Ppc64 { mayor: true } => &PPC64,
        Abi::Ppc64 { mayor: false } => &PPC64LE,
        Abi::Mips(m) => lev_nucleo::convenio::de_mips(lev_nucleo::mips::Modo { x64: m.x64, mayor: m.mayor, fr: m.fr, nan2008: m.nan2008 }, m.suave),
    }
}
/// Traduce un prototipo de C al convenio de llamada. `None` si algún valor viaja de una forma que
/// no se puede saber sin conocer la estructura.
fn firma(p: &Prototipo, conv: &Convenio, limpia: bool) -> Option<Firma> {
    let ancho = |c: ClaseTipo| match c {
        ClaseTipo::Entero(w, _) => Some(w.max(8)),
        ClaseTipo::Palabra(_) | ClaseTipo::Puntero | ClaseTipo::ListaVariable => Some(conv.ptr),
        _ => None,
    };
    // `long double` solo es un `double` corriente en Windows y en ARM64 de Apple.
    let doble = std::ptr::eq(conv, &WIN64) || std::ptr::eq(conv, &ARM64_WIN) || std::ptr::eq(conv, &APPLE64);
    let (mut e, mut f, mut pila) = (0u8, 0u8, conv.pila0);
    let mut sueltos = 0;
    let mut params = vec![];
    // Posición de cada argumento de o32, en palabras, y si aún pueden ir en registros reales.
    let (mut palabra, mut reales) = (0i64, !p.variadica);
    let o32 = matches!(conv.arq, Arq::Mips(m) if !m.x64);
    for (n, (_, t)) in p.parametros.iter().enumerate() {
        let flot = match t.clase {
            ClaseTipo::Flotante(w) => Some(w),
            ClaseTipo::LongDouble if doble => Some(64),
            _ => None,
        };
        let w = flot.or_else(|| ancho(t.clase))?;
        // Un `float` viaja como `double`: el prototipo de C ya no diría lo que hay en el registro.
        if matches!(conv.arq, Arq::Ppc(_)) && flot == Some(32) {
            return None;
        }
        if conv.arq == Arq::X86 {
            // Todo va en la pila, en huecos de 4 bytes.
            for _ in 0..if w > 32 { 2 } else { 1 } {
                params.push((Lugar::Pila(pila), w.min(32)));
                pila += 4;
            }
            continue;
        }
        if o32 {
            let n = if w > 32 { 2 } else { 1 };
            palabra = (palabra + n - 1) & -n;
            reales &= flot.is_some();
            let lugar = if reales && (f as usize) < conv.flotantes.len() {
                f += 1;
                Lugar::Flotante(f - 1)
            } else if palabra < 4 {
                if n > 1 {
                    return None;
                }
                Lugar::Entero(palabra as u8)
            } else {
                Lugar::Pila(4 * palabra)
            };
            params.push((lugar, w));
            palabra += n;
            continue;
        }
        // Aún no se sabe expresar un valor repartido entre dos registros.
        if conv.ptr == 32 && !conv.arq.es_x86() && w > 32 && (flot.is_none() || f as usize >= conv.flotantes.len()) {
            return None;
        }
        // Los reales de ARM van en registros de 32 bits, y los `double`, en los pares: aún no se sabe expresar un `float` en
        // la mitad alta de un par, ni en la baja si otro ocupa la alta.
        if conv.arq == Arq::Arm32 && flot == Some(32) && !conv.flotantes.is_empty() && !p.variadica {
            if sueltos > 0 {
                return None;
            }
            sueltos += 1;
        }
        let lugar = if conv.comunes {
            // Cada posición tiene su registro, sea entero o flotante.
            match (n, flot) {
                (n, Some(_)) if n < conv.fijos && !(conv.var_entera && p.variadica) => Lugar::Flotante(n as u8),
                (n, _) if n < conv.fijos => Lugar::Entero(n as u8),
                _ => Lugar::Pila(conv.pila0 + 8 * (n - conv.fijos) as i64),
            }
        } else if flot.is_some() && (f as usize) < conv.flotantes.len() && !(conv.arq == Arq::Arm32 && p.variadica) {
            f += 1;
            Lugar::Flotante(f - 1)
        } else if (flot.is_none() || conv.var_entera) && (e as usize) < conv.fijos {
            // En RISC-V, los reales que ya no caben en sus registros pasan a los enteros.
            e += 1;
            Lugar::Entero(e - 1)
        } else {
            // Apple junta en la pila los argumentos cortos.
            if std::ptr::eq(conv, &APPLE64) && w < 64 {
                return None;
            }
            pila += conv.hueco;
            Lugar::Pila(pila - conv.hueco)
        };
        params.push((lugar, w));
    }
    let ret = match p.retorno.clase {
        // Sin registros reales en el convenio, el resto del registro entero queda sin definir.
        ClaseTipo::Flotante(_) if conv.flot.is_none() && !conv.x87() => return None,
        ClaseTipo::Vacio => Ret::Nada,
        ClaseTipo::Flotante(w) => Ret::Flotante(w),
        ClaseTipo::LongDouble if doble => Ret::Flotante(64),
        ClaseTipo::LongDouble if conv.x87() => Ret::Real80,
        // Un entero corto deja sin definir el resto de EAX: solo se promete lo que cabe en su tipo.
        c => Ret::Entero(if ancho(c)? == 64 { 64 } else { 32 }),
    };
    let limpia = if limpia && !p.variadica { pila - conv.pila0 } else { 0 };
    Some(Firma { nombre: p.nombre.into(), params, ret, variadica: p.variadica, no_vuelve: p.no_retorna, modifica: None, limpia, sucia: conv.ptr == 64 && conv.corto != Corto::Signo && ret == Ret::Entero(32) })
}
/// En Windows de 32 bits las bibliotecas del sistema usan stdcall y las de C, cdecl.
fn es_stdcall(bin: &Binario, i: &lev_binario::Importacion) -> bool {
    let b = i.biblioteca.to_ascii_lowercase();
    bin.abi == Abi::Win32 && !["msvc", "ucrt", "vcruntime", "api-ms-win-crt", "crtdll", "cyg", "lib"].iter().any(|n| b.starts_with(n))
}

impl Prog {
    fn nuevo(bin: Binario) -> Self {
        let go = crate::go::Programa::nuevo(&bin);
        let conv = convenio(bin.abi);
        let plataforma = if bin.formato == Formato::Pe || bin.formato == Formato::Coff { Plataforma::Windows } else { Plataforma::Posix };
        let mut usados: FxHashSet<String> = FxHashSet::default();
        let mut unico = |n: &str, d: u64| {
            let mut s = sanear(n);
            if crate::gui::reservada(&s) || !usados.insert(s.clone()) {
                s = format!("{s}_{d:x}");
                usados.insert(s.clone());
            }
            s
        };
        let importadas: Vec<String> = bin.importaciones.iter().map(|i| sanear(&i.nombre)).collect();
        let protos = bin.importaciones.iter().map(|i| {
            let n = lev_binario::nombres::sin_adorno(&i.original, bin.formato, bin.arquitectura);
            let mut f = prototipos::buscar(n, plataforma).and_then(|p| firma(&p, conv, es_stdcall(&bin, i)));
            if f.is_none() && prototipos::no_retorna(&i.original, plataforma) {
                f = Some(Firma { nombre: n.into(), params: vec![], ret: Ret::Nada, variadica: false, no_vuelve: true, modifica: None, limpia: 0, sucia: false });
            }
            f
        }).collect();
        let indice = |f: fn(&lev_binario::Importacion) -> Option<u64>| bin.importaciones.iter().enumerate().filter_map(|(k, i)| Some((f(i)?, k))).collect::<FxHashMap<_, _>>();
        let mut trampolines = indice(|i| i.trampolin);
        if bin.arquitectura == Arquitectura::Arm32 {
            // Delante de una entrada de la PLT puede haber `bx pc; nop`, para llegar desde Thumb con un salto.
            let thumb: Vec<_> = trampolines.iter().filter(|(d, _)| bin.leer(d.wrapping_sub(4)) == Some([0x78, 0x47, 0xc0, 0x46])).map(|(d, k)| (d - 3, *k)).collect();
            trampolines.extend(thumb);
        }
        importadas.iter().for_each(|n| { unico(n, 0); });
        let nombres = bin.funciones.iter().filter(|f| !trampolines.contains_key(&f.dir))
            .map(|f| (f.dir, unico(&f.nombre.clone().unwrap_or_else(|| format!("fun_{:x}", f.dir)), f.dir))).collect();
        // Donde el canario no está en el bloque del hilo, es un dato de la biblioteca de C.
        let canario = if conv.canario.is_some() || bin.formato != Formato::Elf { None } else {
            const N: &str = "__stack_chk_guard";
            bin.importaciones.iter().find(|i| i.original == N).and_then(|i| i.ranura).map(Canario::Ranura)
                .or_else(|| bin.simbolos.iter().find(|s| s.original == N && !s.es_funcion).map(|s| Canario::Dato(s.dir)))
        };
        Prog {
            ranuras: indice(|i| i.ranura),
            trampolines,
            protos,
            nombres,
            importadas,
            cadenas: bin.cadenas.iter().enumerate().filter(|c| c.1.clase == ClaseCadena::C).map(|(k, c)| (c.dir, k)).collect(),
            canario,
            bin,
            firmas: RwLock::default(),
            exigidos: RwLock::default(),
            go,
        }
    }
    /// Memoria que nadie cambia después de cargar el programa. En la GOT solo escribe el cargador;
    /// las ranuras de importación no cuentan, porque su valor no se conoce.
    pub(crate) fn fija(&self, d: u64) -> bool {
        !self.ranuras.contains_key(&(d & !(self.convenio().ptr as u64 / 8 - 1)))
            && self.bin.region(d).is_some_and(|r| r.r && (!r.w || [".data.rel.ro", ".got"].iter().any(|n| r.nombre.starts_with(n)) || r.nombre.contains("__DATA_CONST") || r.nombre.ends_with("__got")) && d - r.dir < r.datos.len() as u64)
    }
}
impl Entorno for Prog {
    fn codigo(&self, d: u64) -> Option<&[u8]> {
        // En ARM el bit 0 solo dice que es código de Thumb.
        let d = if self.bin.arquitectura == Arquitectura::Arm32 { d & !1 } else { d };
        self.bin.region(d).filter(|r| r.x).and_then(|r| r.datos.get((d - r.dir) as usize..)).filter(|b| !b.is_empty())
    }
    fn es_funcion(&self, d: u64) -> bool {
        self.nombres.contains_key(&d) || self.trampolines.contains_key(&d)
    }
    fn firma(&self, d: u64) -> Option<Firma> {
        match self.trampolines.get(&d) {
            Some(k) => self.protos[*k].clone(),
            None if let Some(f) = self.go.as_ref().and_then(|g| g.firma(d)) => Some(Firma { nombre: self.funcion(d), ..f }),
            None => self.firmas.read().unwrap_or_else(|e| e.into_inner()).get(&d).cloned().map(|f| Firma { no_vuelve: f.no_vuelve || self.go.as_ref().is_some_and(|g| g.no_vuelve(d)), ..f })
                .or_else(|| Some(Firma { nombre: self.funcion(d), ..self.go.as_ref()?.respaldo(d)? })),
        }
    }
    fn importada(&self, r: u64) -> Option<Firma> {
        let k = *self.ranuras.get(&r)?;
        // En MIPS toda llamada a una biblioteca lee aquí su destino: sin prototipo también hay que saber a quién se llama.
        let mips = matches!(self.convenio().arq, Arq::Mips(_));
        self.protos[k].clone().or_else(|| mips.then(|| Firma { nombre: self.importadas[k].clone(), params: vec![], ret: Ret::Desconocido, variadica: true, no_vuelve: false, modifica: None, limpia: 0, sucia: false }))
    }
    fn constante(&self, d: u64, w: u8) -> Option<u64> {
        let n = w as u64 / 8;
        if n == 0 || n > 8 || !self.fija(d) || !self.fija(d.checked_add(n - 1)?) {
            return None;
        }
        let mayor = self.convenio().mayor();
        if let (Some(b), false) = (self.bin.leer::<8>(d), mayor) {
            return Some(u64::from_le_bytes(b) & masc(w));
        }
        (0..n).try_fold(0, |a, i| Some(a << 8 | self.bin.leer::<1>(d + if mayor { i } else { n - 1 - i })?[0] as u64))
    }
    fn convenio(&self) -> &'static Convenio {
        self.go.as_ref().map_or_else(|| convenio(self.bin.abi), |g| g.interna)
    }
    fn convenio_de(&self, d: u64) -> &'static Convenio {
        self.go.as_ref().map_or_else(|| self.convenio(), |g| g.convenio(d))
    }
    fn amplia_pila(&self, d: u64) -> bool {
        self.go.as_ref().is_some_and(|g| g.amplia.contains(&d))
    }
    fn resultados(&self, d: u64) -> Option<(u8, u8)> {
        self.go.as_ref()?.resultados(d)
    }
    fn entradas(&self, d: u64, guarda: Option<(u8, u8)>) -> Option<(u8, u8)> {
        self.go.as_ref()?.entradas(d, guarda)
    }
    fn por_puntero(&self, d: u64) -> bool {
        self.go.as_ref().is_none_or(|g| g.citadas.contains(&d))
    }
    fn sin_convenio(&self, d: u64) -> bool {
        self.go.as_ref().is_some_and(|g| g.datos.funciones.get(&d).is_none_or(|f| f.abi == lev_binario::go_meta::AbiGo::Desconocida))
    }
    fn duda_de(&self, d: u64) -> Option<&'static str> {
        self.go.as_ref()?.duda(d)
    }
    fn valores_de_entrada(&self, d: u64) -> Vec<(lev_nucleo::ir::Reg, u64)> {
        self.bin.valores_de_entrada(d).into_iter().map(|(r, v)| (lev_nucleo::ir::Reg::x(r), v)).collect()
    }
    fn canario_global(&self) -> Option<Canario> {
        self.canario
    }
    fn retorno_exigido(&self, d: u64) -> Option<Ret> {
        self.exigidos.read().unwrap_or_else(|e| e.into_inner()).get(&d).cloned()
    }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> {
        self.bin.leer::<1>(d).map(|b| b[0])
    }
    fn es_ranura(&self, d: u64) -> bool {
        self.ranuras.contains_key(&d)
    }
}
impl Nombres for Prog {
    fn funcion(&self, d: u64) -> String {
        self.trampolines.get(&d).map(|k| &self.importadas[*k]).or_else(|| self.nombres.get(&d)).cloned().unwrap_or_else(|| format!("fun_{d:x}"))
    }
    fn importada(&self, r: u64) -> String {
        self.ranuras.get(&r).map_or_else(|| format!("importada_{r:x}"), |k| self.importadas[*k].clone())
    }
}
/// Literal de C con los mismos bytes.
pub(crate) fn literal(t: &str) -> String {
    let mut s = String::from("\"");
    for b in t.bytes() {
        match b {
            b'"' => s.push_str("\\\""),
            b'\\' => s.push_str("\\\\"),
            b'\n' => s.push_str("\\n"),
            b'\r' => s.push_str("\\r"),
            b'\t' => s.push_str("\\t"),
            // `??` podría formar un trígrafo.
            b'?' => s.push_str("\\?"),
            32..127 => s.push(b as char),
            // Tres cifras octales siempre: así no absorbe la cifra siguiente.
            _ => s.push_str(&format!("\\{b:03o}")),
        }
    }
    s + "\""
}

fn hexa(d: u64) -> String {
    format!("{d:x}")
}
/// Texto de una instrucción de las arquitecturas que no son x86.
fn desensamblar(a: Arquitectura, d: u64, palabra: u32) -> Texto {
    match a {
        Arquitectura::Riscv64 | Arquitectura::Riscv32 => lev_binario::desensamblar_riscv(d, palabra, a == Arquitectura::Riscv64),
        Arquitectura::Ppc32 | Arquitectura::Ppc64 => lev_binario::desensamblar_ppc(d, palabra, a == Arquitectura::Ppc64),
        Arquitectura::Mips32 | Arquitectura::Mips64 => lev_binario::desensamblar_mips(d, palabra, a == Arquitectura::Mips64),
        _ => {
            let t = lev_binario::desensamblar_arm64(d, palabra);
            Texto { nemonico: t.nemonico, operandos: t.operandos, destino: t.destino, termina_bloque: t.termina_bloque }
        }
    }
}
fn instrucciones(p: &Prog, f: &Func) -> (Vec<Instruccion>, Vec<String>) {
    let mut fmt = IntelFormatter::new();
    fmt.options_mut().set_hex_prefix("0x");
    fmt.options_mut().set_hex_suffix("");
    fmt.options_mut().set_space_after_operand_separator(true);
    let mut cabezas: BTreeSet<u64> = [f.dir].into();
    let v = f.instrucciones.iter().flat_map(|(d, i)| {
        if p.bin.arquitectura == Arquitectura::Arm32 {
            // Un bloque IT se traduce de una vez, pero son varias instrucciones.
            let (mut v, mut k) = (vec![], 0);
            let b = p.codigo(*d).unwrap_or(&[]);
            while k < i.len() {
                let resto = b.get(k..i.len().min(b.len())).unwrap_or(&[]);
                let (t, n) = lev_binario::desensamblar_arm32(d + k as u64, resto);
                if t.termina_bloque {
                    cabezas.insert(d + (k + n) as u64);
                    cabezas.extend(t.destino);
                }
                v.push(Instruccion { dir: d + k as u64, bytes: resto.iter().take(n).map(|b| format!("{b:02x}")).collect(), nem: t.nemonico, ops: t.operandos, destino: t.destino.map(hexa) });
                k += n;
            }
            return v;
        }
        let bytes = p.codigo(*d).map_or(String::new(), |c| c.iter().take(i.len()).map(|b| format!("{b:02x}")).collect());
        let i = match i {
            Instr::X86(i) => i,
            Instr::Fija(_, _, 8) => {
                // Un salto de MIPS se traduce con su ranura, pero son dos instrucciones.
                let x64 = p.bin.arquitectura == Arquitectura::Mips64;
                return [*d, d + 4].map(|d| {
                    let t = lev_binario::desensamblar_mips(d, p.bin.u32(d).unwrap_or(0), x64);
                    if t.termina_bloque {
                        cabezas.insert(i.sigue());
                        cabezas.extend(t.destino);
                    }
                    let b = p.bin.leer::<4>(d).unwrap_or_default();
                    Instruccion { dir: d, bytes: b.iter().map(|b| format!("{b:02x}")).collect(), nem: t.nemonico, ops: t.operandos, destino: t.destino.map(hexa) }
                }).into();
            }
            Instr::Fija(_, palabra, _) => {
                let t = desensamblar(p.bin.arquitectura, *d, *palabra);
                if t.termina_bloque {
                    cabezas.insert(i.sigue());
                    cabezas.extend(t.destino);
                }
                return vec![Instruccion { dir: *d, bytes, nem: t.nemonico, ops: t.operandos, destino: t.destino.map(hexa) }];
            }
        };
        let (mut nem, mut ops) = (String::new(), String::new());
        fmt.format_mnemonic(i, &mut nem);
        fmt.format_all_operands(i, &mut ops);
        let salta = matches!(i.flow_control(), FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch | FlowControl::Call);
        let destino = (salta && i.near_branch_target() != 0).then(|| i.near_branch_target());
        if !matches!(i.flow_control(), FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall) {
            cabezas.insert(i.next_ip());
            cabezas.extend(destino);
        }
        vec![Instruccion { dir: *d, bytes, nem: nem.to_uppercase(), ops, destino: destino.map(hexa) }]
    }).collect();
    (v, cabezas.into_iter().map(hexa).collect())
}
fn referencias(p: &Prog, f: &Func) -> Vec<Ref> {
    let mut vistas = FxHashSet::default();
    let mut v = vec![];
    for a in f.b.iter().flat_map(|b| &b.ef).filter_map(|e| if let Ef::Llamar { a, .. } = &e.1 { Some(a) } else { None }) {
        let (d, nombre, externa) = match a {
            Objetivo::Directo(d) => (*d, p.funcion(*d), p.trampolines.contains_key(d)),
            Objetivo::Importada(r) => (*r, Nombres::importada(p, *r), true),
            Objetivo::Indirecto(_) => continue,
        };
        if vistas.insert(d) {
            v.push(Ref { clase: "funcion".into(), nombre, dir: d, externa, ..Default::default() });
        }
    }
    v
}

/// El segmento de datos por hilo de un ejecutable ELF de x86-64. Queda justo debajo de la base (FS): un bloque del mismo
/// tamaño, redondeado a su alineación, conserva cada desplazamiento. Con direcciones dentro que ajustar no se emite.
fn datos_de_hilo(b: &[u8]) -> Option<m::Dato> {
    use object::{elf, read::elf::{ElfFile64, ProgramHeader}, Object};
    let o = ElfFile64::<object::Endianness>::parse(b).ok().filter(|o| o.architecture() == object::Architecture::X86_64)?;
    let e = o.endian();
    let s = o.elf_program_headers().iter().find(|s| s.p_type(e) == elf::PT_TLS)?;
    let (dir, alin) = (s.p_vaddr(e), s.p_align(e).max(1));
    let tam = s.p_memsz(e).checked_next_multiple_of(alin).filter(|t| *t > 0 && *t < 1 << 24 && alin <= 4096)?;
    if o.dynamic_relocations().into_iter().flatten().any(|r| r.0 >= dir && r.0 - dir < tam) {
        return None;
    }
    let v = s.data(e, b).ok()?;
    let util = v.iter().rposition(|x| *x != 0).map_or(0, |k| k + 1);
    let declaracion = format!("_Thread_local _Alignas({alin}) uint8_t datos_hilo[{tam}]");
    let valores = if util == 0 { String::new() } else { format!(" = {{{}}}", v[..util].iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")) };
    Some(m::Dato { dir, tam, nombre: "datos_hilo".into(), definicion: format!("{declaracion}{valores};"), declaracion, bytes: v[..util].to_vec(), ..Default::default() })
}
/// Reescribe los modismos del compilador. Un fallo interno anula la función en lugar de dejarla a medias.
fn saturada(f: &mut Func) -> Result<(), String> {
    catch_unwind(AssertUnwindSafe(|| { lev_saturacion::funcion::simplificar(f, &lev_saturacion::funcion::opciones()); })).map_err(|_| "fallo interno al reescribir modismos".into())
}

/// Demuestra que el C hace lo mismo que las instrucciones para toda entrada (nivel N3).
fn demostrar(p: &Prog, f: &Func, c: &FuncionC) -> Result<(), String> {
    catch_unwind(AssertUnwindSafe(|| lev_logica::funciones::demostrar_funcion(p, f, c, Default::default()).map(|_| ()))).unwrap_or_else(|_| Err("fallo interno al demostrar".into()))
}

/// Los tipos recuperados, como los necesita quien reescribe el C. Los campos, igual que se declaran.
fn para_tipar(ts: &[lev_proyecto::Tipo]) -> tipar::Tipos {
    use lev_proyecto::{ClaseTipo, Papel, TipoCampo};
    let mut r = tipar::Tipos::default();
    for (k, t) in ts.iter().enumerate() {
        let mut fin = 0;
        let campos = t.campos.iter().filter(|c| {
            let va = c.desp >= fin;
            if va { fin = c.desp + c.ancho as u64 }
            va
        }).map(|c| {
            let w = c.ancho as u8 * 8;
            let (t, apunta) = match &c.tipo {
                TipoCampo::Puntero(k) => (None, k.map(|k| k as usize).filter(|k| *k < ts.len())),
                TipoCampo::Flotante => (Some(Ty::F(w)), None),
                TipoCampo::Entero { con_signo: Some(true) } => (Some(Ty::I(w)), None),
                TipoCampo::Entero { .. } => (Some(Ty::N(w)), None),
            };
            tipar::Campo { desp: c.desp, nombre: c.nombre.as_str().into(), t, apunta }
        }).collect();
        r.estructuras.push(tipar::Estructura { nombre: format!("struct {}", t.nombre).into(), campos });
        if matches!(t.clase, ClaseTipo::Enumeracion { .. }) { continue }
        r.globales.extend(t.globales.iter().map(|g| (*g, k)));
        for (f, p) in &t.usos {
            match p {
                Papel::Parametro(n) => { r.params.insert((f.dir, *n as usize), k); }
                Papel::Retorno => { r.retornos.insert(f.dir, k); }
            }
        }
    }
    r
}
fn lineas(origen: Vec<(usize, u64)>) -> Vec<Linea> {
    let mut l: std::collections::BTreeMap<usize, Vec<String>> = Default::default();
    origen.into_iter().for_each(|(n, d)| l.entry(n).or_default().push(hexa(d)));
    l.into_iter().map(|(n, dirs)| Linea { n, dirs }).collect()
}
/// La función escrita con los tipos recuperados. `None` si no hay nada que cambiar, o si lo escrito no pasa las
/// mismas comprobaciones que `antes` con al menos el mismo nivel: entonces se queda como estaba.
fn con_tipos(p: &Prog, f: &Func, c: &FuncionC, d: u64, ts: &tipar::Tipos, antes: &Informe, g: &Grabacion, op: &Opciones) -> Option<(FuncionC, Informe)> {
    catch_unwind(AssertUnwindSafe(|| {
        let n = tipar(c, d, ts, true)?;
        let vale = |n: FuncionC| {
            let mut i = Informe::nuevo(antes.nombre.clone(), d, Ok(comparar_otro(p, f, &n, g)), op);
            if antes.nivel == Nivel::N3 { i.demostrada(demostrar(p, f, &n)) }
            (!i.diverge && i.nivel >= antes.nivel).then_some((n, i))
        };
        // Si los bucles reescritos no se dejan comprobar igual de bien, al menos los campos.
        vale(n).or_else(|| vale(tipar(c, d, ts, false)?))
    })).ok()?
}

/// Comprueba el C de una función y, si vale, también escrito con los tipos recuperados: lo que se ejecuta del original para
/// lo primero sirve para lo segundo. Devuelve el C con tipos, si se queda.
fn evidencia(p: &Prog, d: u64, c: &FuncionC, nombre: &str, ts: &tipar::Tipos, op: &Opciones) -> Result<(Informe, Option<(FuncionC, Informe)>), String> {
    let mut f = construir_seguro(p, d)?;
    if op.saturar { saturada(&mut f)? }
    let duda = p.duda_de(d).filter(|x| f.dudas.insert((*x).into()));
    let (r, g) = catch_unwind(AssertUnwindSafe(|| comparar_grabando(p, &f, c, op.entradas as u64))).map_err(|_| "fallo interno al generar o comparar")?;
    let mut inf = Informe::nuevo(nombre.into(), d, Ok(r), op);
    if op.demostrar { inf.demostrada(demostrar(p, &f, c)) }
    if inf.diverge { return Ok((inf, None)) }
    if let Some(x) = duda { f.dudas.remove(x); }
    let otro = con_tipos(p, &f, c, d, ts, &inf, &g, op);
    Ok((inf, otro))
}

/// Decompila y verifica todas las funciones, repartidas entre todos los núcleos.
pub fn decompilar(b: &[u8], nombre: &str, op: &Opciones, ctl: &Control) -> Result<(Programa, Vec<Informe>, Vec<String>)> {
    ctl.fijar(format!("Cargando {nombre}"), 0)?;
    let bin = lev_binario::cargar(b).map_err(|e| anyhow!(e))?;
    let p = Prog::nuevo(bin);
    let dirs: Vec<u64> = p.bin.funciones.iter().map(|f| f.dir).filter(|d| p.nombres.contains_key(d) && p.codigo(*d).is_some()).collect();
    if dirs.is_empty() {
        bail!("no se encontró ninguna función");
    }
    ctl.fijar(format!("Deduciendo las firmas de {nombre}"), 0)?;
    estabilizar(&p, &dirs, |d| p.funcion(d), &p.firmas, &p.exigidos);
    let datos = material::Datos::nuevo(&p, b);
    ctl.fijar(format!("Decompilando {nombre}"), dirs.len())?;
    let hechas: Vec<_> = dirs.par_iter().with_max_len(1).map(|&d| {
        if ctl.cancelar.load(Relaxed) {
            return None;
        }
        let mut fun = Funcion { id: p.funcion(d), nombre: p.bin.funcion(d).and_then(|f| f.nombre.clone()).unwrap_or_else(|| p.funcion(d)), dir: d, ..Default::default() };
        let mut usa: Vec<u64> = vec![];
        let mut proto = format!("uint64_t {}();", p.funcion(d));
        let mut mat = m::Funcion { dir: d, nombre: p.funcion(d), estado: m::EstadoTexto::Parcial, ..Default::default() };
        let mut citados = BTreeSet::new();
        let mut arbol = None;
        let r = construir_seguro(&p, d).and_then(|mut f| {
            if let Some(x) = p.duda_de(d) { f.dudas.insert(x.into()); }
            // Va antes que todo lo demás: el C, las referencias y el verificador ven la misma función.
            if op.saturar {
                saturada(&mut f)?;
            }
            (fun.instrucciones, fun.bloques_basicos) = instrucciones(&p, &f);
            fun.tam = f.instrucciones.values().map(|i| i.len() as u64).sum();
            fun.refs = referencias(&p, &f);
            usa = (0..f.g.tam() as u32).filter_map(|i| if let Nodo::Const(c) = f.g.n(lev_nucleo::ir::Id(i)) { Some(c) } else { None }).filter(|c| p.cadenas.contains_key(c)).collect();
            catch_unwind(AssertUnwindSafe(|| {
                let v = material::Vista::nueva(&p, &datos, &f);
                mat = material::funcion(&p, &v, &f);
                mat.saltos_sin_resolver = f.b.iter().filter(|b| matches!(b.fin, FinB::Indirecto { .. })).map(|b| b.dir.0).collect();
                let c = generar(&f, &v)?;
                citados = v.citados.take();
                proto = c.prototipo();
                arbol = Some(c);
                Ok(())
            })).unwrap_or_else(|_| Err("fallo interno al generar o comparar".into()))
        });
        fun.error = r.err();
        // Lo que se compruebe después de lo que tiene C sustituye a esto.
        let inf = Informe::nuevo(fun.nombre.clone(), d, Err(fun.error.clone().unwrap_or_default()), op);
        ctl.hechas.fetch_add(1, Relaxed);
        mat.origen_nombre = if p.bin.funcion(d).is_some_and(|f| f.nombre.is_some()) { m::OrigenNombre::Real } else { m::OrigenNombre::Inventado };
        mat.fuente = p.bin.depuracion.as_ref().and_then(|x| x.archivos.get(x.funcion(d)?.archivo? as usize).cloned());
        Some((fun, inf, usa, proto, mat, citados, arbol))
    }).collect();
    ctl.comprobar()?;
    let mut usos: FxHashMap<u64, Vec<String>> = FxHashMap::default();
    let (mut funciones, mut informes) = (vec![], vec![]);
    let mut hechas: Vec<_> = hechas.into_iter().flatten().collect();
    let mats: Vec<m::Funcion> = hechas.iter_mut().map(|h| std::mem::take(&mut h.4)).collect();
    let citados: BTreeSet<u64> = hechas.iter_mut().flat_map(|h| std::mem::take(&mut h.5)).collect();
    // Con lo que hace cada función se sabe qué hay detrás de los punteros. Después se comprueba cada una, sin tipos y con ellos.
    let vacia = material::Globales::default();
    let mut previa = material::unidad(&p, &datos, nombre, mats, &vacia, String::new());
    let tipos = lev_proyecto::tipos_de(&previa);
    let mut mats = std::mem::take(&mut previa.funciones);
    drop(previa);
    let ts = para_tipar(&tipos);
    ctl.fijar(format!("Verificando {nombre}"), hechas.len())?;
    let usa_tipos = hechas.par_iter_mut().with_max_len(1).map(|h| {
        if ctl.cancelar.load(Relaxed) { return false }
        let r = h.6.as_ref().map(|c| evidencia(&p, h.0.dir, c, &h.0.nombre, &ts, op));
        ctl.hechas.fetch_add(1, Relaxed);
        match r {
            None => false,
            Some(Err(e)) => {
                (h.1, h.6) = (Informe::nuevo(h.0.nombre.clone(), h.0.dir, Err(e.clone()), op), None);
                h.0.error = Some(e);
                false
            }
            Some(Ok((inf, None))) => { h.1 = inf; false }
            Some(Ok((_, Some((c, i))))) => {
                (h.3, h.1, h.6) = (c.prototipo(), i, Some(c));
                true
            }
        }
    }).reduce(|| false, |a, b| a | b);
    ctl.comprobar()?;
    // Lo que el verificador da por incorrecto no se compila: queda como comentario.
    mats.iter_mut().zip(&hechas).for_each(|(x, h)| x.estado = if h.6.is_some() && !h.1.diverge { m::EstadoTexto::Completo } else { m::EstadoTexto::Parcial });
    // Se escribe al final: hay que saber cómo ha quedado declarado lo que se llama.
    let declaradas: FxHashMap<u64, Vec<Option<std::sync::Arc<str>>>> = hechas.iter().filter_map(|h| {
        let c = h.6.as_ref().filter(|c| !c.variadica)?;
        Some((h.0.dir, c.params.iter().map(|(n, _)| c.punteros.iter().find(|x| x.0 == *n).map(|x| x.1.clone())).collect()))
    }).collect();
    let hilo = datos_de_hilo(b);
    // Sin datos propios, FS sigue señalando a los de la biblioteca de C.
    let base_hilo = (p.bin.formato == Formato::Elf && p.bin.arquitectura == Arquitectura::X86_64).then(|| hilo.as_ref().map_or("(uint64_t)__builtin_thread_pointer()".to_string(), |h| format!("(uint64_t)datos_hilo + {}", h.tam)));
    let firmas = |a: &Dest, k: usize| {
        let importada = match a { Dest::Func(d, _) => p.trampolines.get(d), Dest::Ranura(d, _) => p.ranuras.get(d), _ => None };
        if let Some(i) = importada { return if p.protos[*i].as_ref().is_some_and(|f| !f.variadica) { Param::Entero } else { Param::Libre } }
        match a { Dest::Func(d, _) => declaradas.get(d), _ => None }.map_or(Param::Libre, |v| v.get(k).cloned().flatten().map_or(Param::Entero, Param::Puntero))
    };
    // La firma con que la llaman las demás vale también para la que no se da por buena.
    let definiciones: Vec<String> = hechas.iter().map(|h| h.6.as_ref().map_or(String::new(), |c| c.definicion())).collect();
    let del_runtime = p.go.as_ref().map(|g| g.llamadas(|d| p.funcion(d))).unwrap_or_default();
    hechas.par_iter_mut().for_each(|h| if let Some(mut c) = h.6.take() {
        c.base_hilo = base_hilo.clone();
        let (texto, origen) = c.escribir_con_origen(&firmas);
        // Lo que Go conserva de la función va delante, en un comentario.
        let nota = p.go.as_ref().and_then(|g| g.comentario(h.0.dir)).unwrap_or_default();
        let texto = p.go.as_ref().map_or_else(|| texto.clone(), |g| g.anota(&p.bin, &del_runtime, &texto));
        let salto = nota.matches('\n').count();
        (h.0.c, h.0.lineas) = (Some(nota + &texto), lineas(origen.into_iter().map(|(n, d)| (n + salto, d)).collect()));
    });
    ctl.comprobar()?;
    let textos: Vec<&str> = hechas.iter().filter_map(|h| h.0.c.as_deref()).collect();
    let mut glob = material::globales(&p, &datos, &citados, &textos, &mats, &dirs.iter().copied().collect());
    drop(textos);
    if let Some(d) = hilo.filter(|_| hechas.iter().any(|h| h.0.c.as_ref().is_some_and(|c| c.contains("datos_hilo")))) {
        glob.declaraciones += &format!("\n/* Datos propios de cada hilo; al final está la base que usa el código. */\nextern {};\n", d.declaracion);
        glob.definiciones += &format!("\n{}\n", d.definicion);
        glob.datos.push(d);
    }
    let cabecera = material::cabecera(&p, &datos, &glob, &mats) + &glob.declaraciones;
    let mut cabecera = cabecera;
    // Destinos de llamada que no figuran como función: el arranque de la tabla de enlace, sobre todo.
    let propias: FxHashSet<u64> = dirs.iter().copied().collect();
    let ajenas: BTreeSet<&str> = hechas.iter().flat_map(|h| &h.0.refs).filter(|r| !r.externa && !propias.contains(&r.dir)).map(|r| &r.nombre[..]).collect();
    ajenas.into_iter().for_each(|n| cabecera += &format!("uint64_t {n}();\n"));
    let preludio = cabecera.clone();
    if usa_tipos { cabecera += &format!("\n{}", lev_proyecto::declarar_tipos(&tipos, true)) }
    cabecera += "\n/* Funciones del programa */\n";
    let mut fs = vec![];
    for (((mut f, i, usa, proto, ..), mut mat), definicion) in hechas.into_iter().zip(mats).zip(definiciones) {
        f.c = f.c.map(|c| material::aclarar(&c, &glob));
        mat.texto = f.c.clone().unwrap_or_default();
        if !definicion.is_empty() { mat.firma = definicion }
        fs.push(mat);
        for c in usa.into_iter().collect::<BTreeSet<_>>() {
            usos.entry(c).or_default().push(hexa(f.dir));
        }
        cabecera += &(proto + "\n");
        funciones.push(f);
        informes.push(i);
    }
    let b = &p.bin;
    let programa = Programa {
        formato: match b.formato { Formato::Elf => "ELF", Formato::Pe => "PE", Formato::MachO => "Mach-O", Formato::Coff => "COFF" }.into(),
        lenguaje: match b.arquitectura { Arquitectura::X86_64 => "x86-64", Arquitectura::X86 => "x86", Arquitectura::Arm64 => "ARM64", Arquitectura::Riscv64 => "RISC-V de 64 bits", Arquitectura::Riscv32 => "RISC-V de 32 bits", Arquitectura::Arm32 => "ARM de 32 bits", Arquitectura::Ppc32 => "PowerPC de 32 bits", Arquitectura::Ppc64 => if b.mayor { "PowerPC de 64 bits, big endian" } else { "PowerPC de 64 bits" }, Arquitectura::Mips32 | Arquitectura::Mips64 => match (b.arquitectura == Arquitectura::Mips64, b.mayor) { (true, false) => "MIPS de 64 bits", (true, true) => "MIPS de 64 bits, big endian", (false, false) => "MIPS de 32 bits", (false, true) => "MIPS de 32 bits, big endian" } }.into(),
        bloques: b.regiones.iter().map(|r| Bloque { nombre: r.nombre.clone(), x: r.x, w: r.w, inicio: r.dir, tam: r.tam }).collect(),
        externas: b.importaciones.iter().zip(&p.importadas).map(|(i, n)| Simbolo { nombre: n.clone(), dir: i.trampolin.or(i.ranura).unwrap_or(0) }).collect(),
        cadenas: b.cadenas.iter().map(|c| Cadena { dir: c.dir, texto: c.texto.clone(), usos: usos.remove(&c.dir).unwrap_or_default() }).collect(),
        funciones,
        cabecera,
        datos: glob.definiciones.clone(),
        unidad: Some(Box::new(m::Unidad { usa_tipos, ..material::unidad(&p, &datos, nombre, fs, &glob, preludio) })),
    };
    let mut notas = p.bin.notas.clone();
    if let Some(g) = &p.go { notas.extend(g.datos.notas.iter().cloned()) }
    notas.extend(glob.notas);
    notas.dedup();
    Ok((programa, informes, notas))
}

#[cfg(test)]
#[path = "mutantes.rs"]
mod mutantes;
