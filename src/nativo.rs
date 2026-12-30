//! Une el cargador (`lev-binario`) con el decompilador y el verificador (`lev-nucleo`).
use crate::analisis::{sha256, Control};
use crate::correcciones::{self, Aplicables, Tipo as TipoC};
use crate::memoria::{Consulta, DePrograma, Entrada, Paso, Responde};
use crate::material;
use crate::modelo::*;
use lev_proyecto::material as m;
use crate::verificar::{Informe, Nivel, Opciones};
use anyhow::{anyhow, bail, Result};
use iced_x86::{FlowControl, Formatter, IntelFormatter};
use lev_binario::prototipos::{self, ClaseTipo, Plataforma, Prototipo};
use lev_binario::{Abi, Arquitectura, Binario, ClaseCadena, Formato, Texto};
use lev_nucleo::convenio::{Arq, Convenio, Corto, Instr, AAPCS32, AAPCS32_SUAVE, AAPCS64, APPLE64, ARM64_WIN, ILP32, ILP32D, LP64, LP64D, SYSV, WIN64, PPC32, PPC64, PPC64LE, SPARC32, SPARC64, M68K, X86};
use lev_nucleo::c::{Dest, FuncionC, Param, Ty};
use lev_nucleo::func::{Canario, Ef, Entorno, FinB, Firma, Func, Lugar, Objetivo, Pedida, Ret};
use lev_nucleo::generar::{generar, Nombres};
use lev_nucleo::ir::{masc, Nodo, Reg};
use lev_nucleo::programa::{construir_seguro, estabilizar_con, resumir, Resumen};
use lev_nucleo::tipar::{self, tipar};
use lev_nucleo::verificar::{comparar, comparar_grabando, comparar_otro, Grabacion, Imagen};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, Mutex, RwLock};

/// Lo que solo depende del archivo.
pub(crate) struct Comun {
    pub(crate) bin: Binario,
    /// Ranura o trampolín -> importación.
    pub(crate) ranuras: FxHashMap<u64, usize>,
    pub(crate) trampolines: FxHashMap<u64, usize>,
    /// Trampolín -> función del propio programa.
    enlaces: FxHashMap<u64, u64>,
    pub(crate) protos: Vec<Option<Firma>>,
    /// Identificadores de C, únicos.
    pub(crate) nombres: FxHashMap<u64, String>,
    pub(crate) importadas: Vec<String>,
    pub(crate) cadenas: FxHashMap<u64, usize>,
    canario: Option<Canario>,
    /// Los datos propios de cada hilo que se pueden declarar, y qué registro tiene la base y cómo se escribe en C.
    datos_hilo: Option<m::Dato>,
    base_hilo: Option<(Reg, String)>,
    exportadas: FxHashSet<u64>,
    /// Lo que se sabe de un programa de Go; `None` en los demás.
    pub(crate) go: Option<crate::go::Programa>,
}
/// Lo que se deduce del programa entero o pide el usuario: cambia de un análisis a otro del mismo archivo.
#[derive(Default)]
struct Estado {
    firmas: RwLock<FxHashMap<u64, Firma>>,
    exigidos: RwLock<FxHashMap<u64, Ret>>,
    pedidas: FxHashMap<u64, Pedida>,
}
/// Lo que ha preguntado un cálculo sobre el estado.
#[derive(Default)]
struct Preguntas {
    hechas: FxHashSet<Consulta>,
    v: Vec<(Consulta, u32)>,
}
/// Un programa y su estado. Todo lo que no está en `Comun` se responde por aquí y, si alguien vigila, queda anotado:
/// quien añada algo que pueda cambiar entre análisis tiene que hacerlo pasar por una `Consulta`.
pub(crate) struct Prog {
    comun: Arc<Comun>,
    estado: Arc<Estado>,
    memoria: Arc<DePrograma>,
    preguntas: Option<Mutex<Preguntas>>,
    /// Función de la que no se cuenta lo que pide el usuario.
    sin: Option<u64>,
}
impl Deref for Prog {
    type Target = Comun;
    fn deref(&self) -> &Comun {
        &self.comun
    }
}
fn codifica<T: Serialize>(clase: u8, x: &T) -> Vec<u8> {
    postcard::to_extend(x, vec![clase]).expect("en memoria siempre se puede")
}
impl Prog {
    fn con(comun: Arc<Comun>, memoria: Arc<DePrograma>, pedidas: FxHashMap<u64, Pedida>) -> Self {
        // Los votos de quienes la llaman no cambian lo que ha dicho el usuario.
        let exigidos = RwLock::new(pedidas.iter().filter_map(|(d, p)| Some((*d, p.ret?))).collect());
        Prog { comun, estado: Arc::new(Estado { exigidos, pedidas, ..Default::default() }), memoria, preguntas: None, sin: None }
    }
    fn otra(&self, vigilar: bool, sin: Option<u64>) -> Self {
        Prog { comun: self.comun.clone(), estado: self.estado.clone(), memoria: self.memoria.clone(), preguntas: vigilar.then(Default::default), sin }
    }
    fn anota(&self, c: Consulta, r: impl FnOnce() -> Vec<u8>) {
        let Some(p) = &self.preguntas else { return };
        let mut p = p.lock().unwrap_or_else(|e| e.into_inner());
        if p.hechas.insert(c) {
            let r = self.memoria.numero(r());
            p.v.push((c, r));
        }
    }
    /// Anota también lo que preguntó otro cálculo cuyo resultado se aprovecha en este.
    fn hereda(&self, e: &Entrada) {
        e.lecturas.iter().for_each(|(c, _)| self.anota(*c, || self.respuesta(*c)));
    }
    /// Lo que se sabe de la firma de una función del programa, deducido o, si no se pudo, dicho por el usuario.
    fn firma_propia(&self, d: u64) -> Option<Firma> {
        self.estado.firmas.read().unwrap_or_else(|e| e.into_inner()).get(&d).cloned().map(|f| Firma { no_vuelve: f.no_vuelve || self.go.as_ref().is_some_and(|g| g.no_vuelve(d)), ..f })
            .or_else(|| Some(Firma { nombre: self.funcion(d), ..self.go.as_ref()?.respaldo(d)? }))
            .or_else(|| {
                let p = self.estado.pedidas.get(&d)?;
                Some(Firma { nombre: self.funcion(d), params: p.params.clone()?, ret: p.ret?, variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: p.ret == Some(Ret::Entero(32)) })
            })
    }
    fn exigido(&self, d: u64) -> Option<Ret> {
        self.estado.exigidos.read().unwrap_or_else(|e| e.into_inner()).get(&d).cloned()
    }
    /// Deduce las firmas de todas las funciones, con lo que ya se sepa de otras veces.
    fn estabilizar(&self, dirs: &[u64]) {
        estabilizar_con(self, dirs, &|d| self.funcion(d), &self.estado.firmas, &self.estado.exigidos, &|d| self.resumen(d));
    }
    fn resumen(&self, d: u64) -> Option<Resumen> {
        self.memoria.recordar(Paso::Resumen, d, [self.sin.is_some() as u8; 32], self, |p| resumir(p, d, p.funcion(d))).0
    }
}
impl Responde for Prog {
    fn respuesta(&self, c: Consulta) -> Vec<u8> {
        match c {
            Consulta::Firma(d) => codifica(0, &self.firma_propia(d)),
            Consulta::Exigido(d) => codifica(1, &self.exigido(d)),
            Consulta::Pedida(d) => codifica(2, &self.estado.pedidas.get(&d)),
        }
    }
    fn vigilado(&self) -> Self {
        self.otra(true, self.sin)
    }
    fn anotadas(self) -> Vec<(Consulta, u32)> {
        self.preguntas.map(|p| p.into_inner().unwrap_or_else(|e| e.into_inner()).v).unwrap_or_default()
    }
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
        Abi::Sparc32 => &SPARC32,
        Abi::Sparc64 => &SPARC64,
        Abi::M68k => &M68K,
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
                (n, Some(_)) if n < conv.flotantes.len() && !(conv.var_entera && p.variadica) => Lugar::Flotante(n as u8),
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
/// Las que llama el compilador para operar con reales de 128 bits, que ninguna cabecera declara. En SPARC V9 reciben la
/// dirección de cada uno; en RISC-V de 64 bits, sus dos mitades en registros enteros. En ARM64 van en un registro
/// vectorial entero, que aún no se sabe expresar.
fn ayudante(n: &str, conv: &Convenio) -> Option<Firma> {
    use Lugar::{Entero as E, Flotante as F};
    let (params, ret) = if std::ptr::eq(conv, &SPARC64) {
        match n.strip_prefix("_Qp_")? {
            "add" | "sub" | "mul" | "div" => (vec![(E(0), 64), (E(1), 64), (E(2), 64)], Ret::Nada),
            "sqrt" => (vec![(E(0), 64), (E(1), 64)], Ret::Nada),
            "cmp" | "cmpe" | "feq" | "fne" | "flt" | "fle" | "fgt" | "fge" => (vec![(E(0), 64), (E(1), 64)], Ret::Entero(32)),
            "dtoq" => (vec![(E(0), 64), (F(1), 64)], Ret::Nada),
            "stoq" => (vec![(E(0), 64), (F(1), 32)], Ret::Nada),
            "itoq" | "uitoq" => (vec![(E(0), 64), (E(1), 32)], Ret::Nada),
            "xtoq" | "uxtoq" => (vec![(E(0), 64), (E(1), 64)], Ret::Nada),
            "qtod" => (vec![(E(0), 64)], Ret::Flotante(64)),
            "qtos" => (vec![(E(0), 64)], Ret::Flotante(32)),
            "qtoi" | "qtoui" => (vec![(E(0), 64)], Ret::Entero(32)),
            "qtox" | "qtoux" => (vec![(E(0), 64)], Ret::Entero(64)),
            _ => return None,
        }
    } else if std::ptr::eq(conv, &LP64D) {
        let q = |k: u8| (0..2 * k).map(|r| (E(r), 64)).collect();
        match n {
            "__addtf3" | "__subtf3" | "__multf3" | "__divtf3" => (q(2), Ret::Par),
            "__eqtf2" | "__netf2" | "__lttf2" | "__letf2" | "__gttf2" | "__getf2" | "__unordtf2" => (q(2), Ret::Entero(64)),
            "__extenddftf2" => (vec![(F(0), 64)], Ret::Par),
            "__extendsftf2" => (vec![(F(0), 32)], Ret::Par),
            "__trunctfdf2" => (q(1), Ret::Flotante(64)),
            "__trunctfsf2" => (q(1), Ret::Flotante(32)),
            "__floatsitf" | "__floatunsitf" => (vec![(E(0), 32)], Ret::Par),
            "__floatditf" | "__floatunditf" => (vec![(E(0), 64)], Ret::Par),
            "__fixtfsi" | "__fixunstfsi" => (q(1), Ret::Entero(32)),
            "__fixtfdi" | "__fixunstfdi" => (q(1), Ret::Entero(64)),
            _ => return None,
        }
    } else {
        return None;
    };
    Some(Firma { nombre: n.into(), params, ret, variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: false })
}
/// En Windows de 32 bits las bibliotecas del sistema usan stdcall y las de C, cdecl.
fn es_stdcall(bin: &Binario, i: &lev_binario::Importacion) -> bool {
    let b = i.biblioteca.to_ascii_lowercase();
    bin.abi == Abi::Win32 && !["msvc", "ucrt", "vcruntime", "api-ms-win-crt", "crtdll", "cyg", "lib"].iter().any(|n| b.starts_with(n))
}

impl Comun {
    fn nuevo(bin: Binario, b: &[u8]) -> Self {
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
            let mut f = prototipos::buscar(n, plataforma).and_then(|p| firma(&p, conv, es_stdcall(&bin, i))).or_else(|| ayudante(n, conv));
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
        let mut enlaces: FxHashMap<u64, u64> = bin.enlaces.iter().copied().collect();
        if bin.arquitectura == Arquitectura::Arm32 {
            let thumb: Vec<_> = enlaces.iter().filter(|(d, _)| bin.leer(d.wrapping_sub(4)) == Some([0x78, 0x47, 0xc0, 0x46])).map(|(d, k)| (d - 3, *k)).collect();
            enlaces.extend(thumb);
        }
        importadas.iter().for_each(|n| { unico(n, 0); });
        let nombres = bin.funciones.iter().filter(|f| !trampolines.contains_key(&f.dir))
            .map(|f| (f.dir, unico(&f.nombre.clone().unwrap_or_else(|| format!("fun_{:x}", f.dir)), f.dir))).collect::<FxHashMap<_, _>>();
        enlaces.retain(|d, k| !nombres.contains_key(d) && !trampolines.contains_key(d) && nombres.contains_key(k));
        // Donde el canario no está en el bloque del hilo, es un dato de la biblioteca de C.
        let canario = if conv.canario.is_some() || bin.formato != Formato::Elf { None } else {
            const N: &str = "__stack_chk_guard";
            bin.importaciones.iter().find(|i| i.original == N).and_then(|i| i.ranura).map(Canario::Ranura)
                .or_else(|| bin.simbolos.iter().find(|s| s.original == N && !s.es_funcion).map(|s| Canario::Dato(s.dir)))
        };
        let exportadas = bin.simbolos.iter().filter(|s| s.exportado && s.es_funcion).map(|s| s.dir).collect();
        let datos_hilo = datos_de_hilo(b);
        let base = match &datos_hilo {
            Some(h) => Some(format!("(uint64_t)datos_hilo + {}", h.tam)),
            // Sin datos propios, el registro del hilo sigue señalando a los de la biblioteca de C.
            None => (bin.formato == Formato::Elf && !bin.hilo).then(|| "(uint64_t)__builtin_thread_pointer()".to_string()),
        };
        let base_hilo = base.map(|b| (conv.base_hilo(), b));
        Comun {
            ranuras: indice(|i| i.ranura),
            trampolines,
            enlaces,
            protos,
            nombres,
            importadas,
            cadenas: bin.cadenas.iter().enumerate().filter(|c| c.1.clase == ClaseCadena::C).map(|(k, c)| (c.dir, k)).collect(),
            canario,
            datos_hilo,
            base_hilo,
            exportadas,
            bin,
            go,
        }
    }
}
impl Prog {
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
        self.nombres.contains_key(&d) || self.trampolines.contains_key(&d) || self.enlaces.contains_key(&d)
    }
    fn destino(&self, d: u64) -> u64 {
        self.enlaces.get(&d).copied().unwrap_or(d)
    }
    fn firma(&self, d: u64) -> Option<Firma> {
        match self.trampolines.get(&d) {
            Some(k) => self.protos[*k].clone(),
            // El trampolín puede usar registros que la función no toca.
            None if let Some(k) = self.enlaces.get(&d) => self.firma(*k).map(|f| Firma { modifica: None, ..f }),
            None if let Some(f) = self.go.as_ref().and_then(|g| g.firma(d)) => Some(Firma { nombre: self.funcion(d), ..f }),
            None => {
                let f = self.firma_propia(d);
                self.anota(Consulta::Firma(d), || codifica(0, &f));
                f
            }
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
        let r = self.exigido(d);
        self.anota(Consulta::Exigido(d), || codifica(1, &r));
        r
    }
    fn exportada(&self, d: u64) -> bool {
        self.exportadas.contains(&d)
    }
    fn pedida(&self, d: u64) -> Option<Pedida> {
        if self.sin == Some(d) { return None }
        let r = self.estado.pedidas.get(&d);
        self.anota(Consulta::Pedida(d), || codifica(2, &r));
        r.cloned()
    }
}
impl Imagen for Prog {
    fn byte(&self, d: u64) -> Option<u8> {
        self.bin.leer::<1>(d).map(|b| b[0])
    }
    fn es_ranura(&self, d: u64) -> bool {
        self.ranuras.contains_key(&d)
    }
    fn hilo_en_c(&self) -> bool {
        self.base_hilo.is_some()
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
        Arquitectura::Sparc32 | Arquitectura::Sparc64 => lev_binario::desensamblar_sparc(d, palabra, a == Arquitectura::Sparc64),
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
        if matches!(p.bin.arquitectura, Arquitectura::Arm32 | Arquitectura::M68k) {
            // De largo variable; y un bloque IT se traduce de una vez, pero son varias instrucciones.
            let texto = if p.bin.arquitectura == Arquitectura::M68k { lev_binario::desensamblar_m68k } else { lev_binario::desensamblar_arm32 };
            let (mut v, mut k) = (vec![], 0);
            let b = p.codigo(*d).unwrap_or(&[]);
            while k < i.len() {
                let resto = b.get(k..i.len().min(b.len())).unwrap_or(&[]);
                let (t, n) = texto(d + k as u64, resto);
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
            Instr::Fija(_, _, n @ (8 | 12)) => {
                // Un salto con su ranura de retardo se traduce de una vez, pero son dos instrucciones; en SPARC puede seguir el
                // tamaño de una estructura.
                return (0..u64::from(*n) / 4).map(|k| d + 4 * k).map(|d| {
                    let t = desensamblar(p.bin.arquitectura, d, p.bin.u32(d).unwrap_or(0));
                    if t.termina_bloque {
                        cabezas.insert(i.sigue());
                        cabezas.extend(t.destino);
                    }
                    let b = p.bin.leer::<4>(d).unwrap_or_default();
                    Instruccion { dir: d, bytes: b.iter().map(|b| format!("{b:02x}")).collect(), nem: t.nemonico, ops: t.operandos, destino: t.destino.map(hexa) }
                }).collect();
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
            if va { fin = c.desp + c.ancho as u64 * c.elementos.max(1) as u64 }
            // Una lista no es un valor: lo que se lee de ella se escribe por su desplazamiento.
            va && c.elementos <= 1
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
/// La función con lo que el programa hace dudar de su convenio. Toda comprobación parte de aquí: si a una le faltara la duda,
/// un C con tipos podría llegar a un nivel que al C sin tipos se le niega.
fn construir_con_duda(p: &Prog, d: u64) -> Result<Func, String> {
    let mut f = construir_seguro(p, d)?;
    if let Some(x) = p.duda_de(d) { f.dudas.insert(x.into()); }
    Ok(f)
}
/// Lo que se ejecutó del original al comprobar el C sin tipos, y en qué se apoya: sirve para comprobar otro C de la misma
/// función sin repetirlo. Falta si aquel resultado se recordaba.
type Ejecutado = Option<(Func, Grabacion)>;
/// Comprueba el C sin tipos de una función.
fn evidencia(p: &Prog, d: u64, c: &FuncionC, nombre: &str, op: &Opciones) -> (Result<Informe, String>, Ejecutado, Arc<Entrada>) {
    let mut hecho = None;
    let clave = Sha256::digest(codifica(0, c)).into();
    let (r, e) = p.memoria.recordar(Paso::Comparar, d, clave, p, |p| {
        let mut f = construir_con_duda(p, d)?;
        if op.saturar { saturada(&mut f)? }
        let (r, g) = catch_unwind(AssertUnwindSafe(|| comparar_grabando(p, &f, c, op.entradas as u64))).map_err(|_| "fallo interno al generar o comparar")?;
        let mut inf = Informe::nuevo(nombre.into(), d, Ok(r), op);
        if op.demostrar { inf.demostrada(demostrar(p, &f, c)) }
        hecho = Some((f, g));
        Ok(inf)
    });
    (r, hecho, e)
}
/// Lo que el usuario dice de cómo se declara el parámetro `k`.
type Fijos = Vec<(usize, TipoC)>;

/// La función escrita con los tipos recuperados. `None` si no hay nada que cambiar, o si lo escrito no pasa las
/// mismas comprobaciones que `antes` con al menos el mismo nivel: entonces se queda como estaba. Dice además si se declara
/// como quiere el usuario y en qué se apoya la comprobación.
fn con_tipos(p: &Prog, c: &FuncionC, d: u64, ts: &tipar::Tipos, libres: &tipar::Tipos, fijos: &Fijos, antes: &Informe, ya: (&Ejecutado, &Entrada), op: &Opciones) -> Option<(FuncionC, Informe, bool, Arc<Entrada>)> {
    catch_unwind(AssertUnwindSafe(|| {
        let vale = |n: FuncionC, suyo: bool| {
            let (i, e) = comprobar(p, &n, d, antes, ya, op);
            let i = i?;
            (!i.diverge && i.nivel >= antes.nivel).then_some((n, i, suyo, e))
        };
        if !fijos.is_empty() {
            for para in [true, false] {
                let mut n = tipar(c, d, ts, para).unwrap_or_else(|| c.clone());
                if fijos.iter().all(|(k, t)| fijar(&mut n, *k, t, ts.params.get(&(d, *k)).map(|e| &ts.estructuras[*e].nombre[..]))) && let Some(x) = vale(n, true) { return Some(x) }
            }
        }
        // Si los bucles reescritos no se dejan comprobar igual de bien, al menos los campos.
        vale(tipar(c, d, libres, true)?, false).or_else(|| vale(tipar(c, d, libres, false)?, false))
    })).ok()?
}
/// Declara un parámetro como dice el usuario; falso si no se puede.
fn fijar(c: &mut FuncionC, k: usize, t: &TipoC, suya: Option<&str>) -> bool {
    let Some((n, _)) = c.params.get(k).cloned() else { return false };
    let hay = c.punteros.iter().find(|p| p.0 == n).map(|p| p.1.clone());
    match t {
        TipoC::Valor(Ty::F(w)) => c.params[k].1 == Ty::F(*w),
        TipoC::Valor(t) => lev_nucleo::fijar::declarar(c, &n, *t),
        TipoC::Puntero => hay.is_some() || lev_nucleo::fijar::apuntar(c, &n, "void *"),
        TipoC::Elementos(t) => { let t = format!("{} *", t.nombre()); hay.as_deref().map_or_else(|| lev_nucleo::fijar::apuntar(c, &n, &t), |h| h == t) }
        // La estructura la ponen los tipos recuperados, que ya saben que es suya; salvo si la función no la mira.
        TipoC::Estructura(_) => hay.map_or_else(|| suya.is_some_and(|s| lev_nucleo::fijar::apuntar(c, &n, &format!("{s} *"))), |h| h.starts_with("struct ")),
        TipoC::Vacio => false,
    }
}
/// Comprueba un C ya con tipos. Los nombres de las estructuras y de sus campos no dicen nada al verificador, así que se
/// comprueba con otros fijos: que cambien, o que se numeren de otra forma, no obliga a repetirlo.
fn comprobar(p: &Prog, n: &FuncionC, d: u64, antes: &Informe, (hecho, e): (&Ejecutado, &Entrada), op: &Opciones) -> (Option<Informe>, Arc<Entrada>) {
    let mut n = n.clone();
    let mut vistas: FxHashMap<String, Arc<str>> = FxHashMap::default();
    lev_nucleo::fijar::renombrar_tipos(&mut n, &mut |t| {
        let k = vistas.len();
        t.starts_with("struct ").then(|| vistas.entry(t.into()).or_insert_with(|| format!("struct t{k}").into()).clone())
    }, &|_, d| Some(format!("campo_{d:x}").into()));
    let demuestra = antes.nivel == Nivel::N3;
    let clave = Sha256::digest(codifica(demuestra as u8, &n)).into();
    p.memoria.recordar(Paso::Comprobar, d, clave, p, |p| {
        catch_unwind(AssertUnwindSafe(|| {
            let informe = |r| Informe::nuevo(antes.nombre.clone(), d, Ok(r), op);
            let demostrada = |mut i: Informe, f: &Func| { if demuestra { i.demostrada(demostrar(p, f, &n)) } i };
            if let Some((f, g)) = hecho {
                p.hereda(e);
                return Some(demostrada(informe(comparar_otro(p, f, &n, g)), f));
            }
            let mut f = construir_con_duda(p, d).ok()?;
            if op.saturar { saturada(&mut f).ok()? }
            Some(demostrada(informe(comparar(p, d, &f, &n, op.entradas as u64)), &f))
        })).ok()?
    })
}

/// Lo que se obtiene de una función sin contar con los tipos de las demás. El C está por comprobar.
#[derive(Serialize, Deserialize)]
struct Hecha {
    fun: Funcion,
    inf: Informe,
    /// Cadenas que cita.
    usa: Vec<u64>,
    proto: String,
    mat: m::Funcion,
    /// Datos que cita por su nombre.
    citados: BTreeSet<u64>,
    arbol: Option<FuncionC>,
    /// No se sabe si el original devuelve algo: el C devuelve lo que deja en el registro.
    quiza: bool,
}
fn hacer(p: &Prog, datos: &material::Datos, d: u64, op: &Opciones) -> Hecha {
    let mut fun = Funcion { id: p.funcion(d), nombre: p.bin.funcion(d).and_then(|f| f.nombre.clone()).unwrap_or_else(|| p.funcion(d)), dir: d, ..Default::default() };
    let mut usa: Vec<u64> = vec![];
    let mut proto = format!("uint64_t {}();", p.funcion(d));
    let mut mat = m::Funcion { dir: d, nombre: p.funcion(d), estado: m::EstadoTexto::Parcial, ..Default::default() };
    let mut citados = BTreeSet::new();
    let (mut arbol, mut quiza) = (None, false);
    let r = construir_con_duda(p, d).and_then(|mut f| {
        // Va antes que todo lo demás: el C, las referencias y el verificador ven la misma función.
        if op.saturar {
            saturada(&mut f)?;
        }
        (fun.instrucciones, fun.bloques_basicos) = instrucciones(p, &f);
        fun.tam = f.instrucciones.values().map(|i| i.len() as u64).sum();
        fun.refs = referencias(p, &f);
        quiza = f.quiza && f.ret != lev_nucleo::func::Ret::Nada;
        usa = (0..f.g.tam() as u32).filter_map(|i| if let Nodo::Const(c) = f.g.n(lev_nucleo::ir::Id(i)) { Some(c) } else { None }).filter(|c| p.cadenas.contains_key(c)).collect();
        catch_unwind(AssertUnwindSafe(|| {
            let v = material::Vista::nueva(p, datos, &f);
            mat = material::funcion(p, &v, &f);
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
    mat.origen_nombre = if p.bin.funcion(d).is_some_and(|f| f.nombre.is_some()) { m::OrigenNombre::Real } else { m::OrigenNombre::Inventado };
    mat.fuente = p.bin.depuracion.as_ref().and_then(|x| x.archivos.get(x.funcion(d)?.archivo? as usize).cloned());
    Hecha { fun, inf, usa, proto, mat, citados, arbol, quiza }
}

/// En x86 de 32 bits los argumentos van en la pila y los retira quien llama. Lo que se aparte de eso no se ve en el C.
fn fuera_de_la_pila(f: &Firma) -> String {
    let nombre = |r: Reg| match r { Reg::RAX => "eax", Reg::RCX => "ecx", _ => "edx" };
    let regs: Vec<String> = f.params.iter().enumerate().filter_map(|(k, (l, _))| matches!(l, Lugar::Entero(_)).then(|| format!("param_{} en {}", k + 1, nombre(lev_nucleo::convenio::X86.registro(*l))))).collect();
    let mut s = String::new();
    if !regs.is_empty() { s += &format!("/* Recibe {}. */\n", regs.join(", ")) }
    if f.limpia > 0 { s += &format!("/* Retira {} bytes de argumentos al volver. */\n", f.limpia) }
    s
}

/// Las firmas del usuario que el código admite.
struct Firmas {
    /// Programa con todas ellas puestas.
    p: Prog,
    /// Programa solo con las que se han podido comprobar, si hay alguna que no.
    seguro: Option<Prog>,
    /// Las que no se aplican, y por qué.
    fallidas: BTreeMap<u64, String>,
}
/// Pone las firmas del usuario y separa las que el código contradice (no se aplican) y las que no se pueden comprobar.
fn firmar(comun: Comun, memoria: Arc<DePrograma>, dirs: &[u64], a: &Aplicables) -> Firmas {
    let comun = Arc::new(comun);
    let mut fallidas = a.fallidas.clone();
    let mut pedidas: FxHashMap<u64, Pedida> = a.firmas.iter().map(|(d, x)| (*d, x.1.clone())).collect();
    let p = loop {
        let p = Prog::con(comun.clone(), memoria.clone(), pedidas.clone());
        p.estabilizar(dirs);
        let mal: Vec<(u64, &str)> = a.firmas.iter().filter(|x| pedidas.contains_key(x.0)).filter_map(|(d, (c, q))| {
            let f = p.resumen(*d)?.firma;
            if f.variadica { Some((*d, "la función recibe argumentos variables")) }
            else if Some(&f.params) != q.params.as_ref() { Some((*d, "el código usa parámetros que no están en ella, o de otro tamaño")) }
            else if !c.devuelve(f.ret) { Some((*d, "el código no devuelve eso")) }
            else { None }
        }).collect();
        if mal.is_empty() { break p }
        for (d, m) in mal { pedidas.remove(&d); fallidas.insert(d, m.into()); }
    };
    // Añadir un parámetro que no se usa, o devolver más de lo que se creía, lo comprueba la propia función. Devolver
    // menos, o de otra forma, es algo que solo dice el usuario.
    let dudosas: Vec<u64> = pedidas.keys().copied().filter(|d| match (p.resumen(*d), p.otra(false, Some(*d)).resumen(*d)) {
        (Some(a), Some(b)) => a.firma.ret != b.firma.ret && !matches!((b.firma.ret, a.firma.ret), (Ret::Nada, Ret::Entero(_)) | (Ret::Entero(_), Ret::Entero(64))),
        _ => true,
    }).collect();
    let seguro = (!dudosas.is_empty()).then(|| {
        dudosas.iter().for_each(|d| { pedidas.remove(d); });
        let q = Prog::con(comun.clone(), memoria.clone(), pedidas);
        q.estabilizar(dirs);
        q
    });
    Firmas { p, seguro, fallidas }
}

/// Decompila y verifica todas las funciones, repartidas entre todos los núcleos.
pub fn decompilar(b: &[u8], nombre: &str, op: &Opciones, ctl: &Control) -> Result<(Programa, Vec<Informe>, Vec<String>)> {
    ctl.fijar(format!("Cargando {nombre}"), 0)?;
    let bin = lev_binario::cargar(b).map_err(|e| anyhow!(e))?;
    let comun = Comun::nuevo(bin, b);
    let dirs: Vec<u64> = comun.bin.funciones.iter().map(|f| f.dir).filter(|d| comun.nombres.contains_key(d) && comun.bin.region(*d).is_some_and(|r| r.x && *d - r.dir < r.datos.len() as u64)).collect();
    if dirs.is_empty() {
        bail!("no se encontró ninguna función");
    }
    let huella = sha256(b);
    let sesion = ctl.sesion();
    let memoria = sesion.memoria.de(&huella);
    memoria.empezar();
    let conv = convenio(comun.bin.abi);
    let largo = if conv.ptr == 32 || matches!(comun.bin.formato, Formato::Pe | Formato::Coff) { 32 } else { 64 };
    let suyo = Aplicables::nuevo(&sesion.correcciones.de(&huella), comun.go.as_ref().map_or(conv, |g| g.interna), largo, |d| comun.nombres.contains_key(&d));
    ctl.fijar(format!("Deduciendo las firmas de {nombre}"), 0)?;
    let Firmas { p, seguro, fallidas } = firmar(comun, memoria.clone(), &dirs, &suyo);
    ctl.comprobar()?;
    let datos = material::Datos::nuevo(&p, b);
    ctl.fijar(format!("Decompilando {nombre}"), dirs.len())?;
    let hechas: Vec<_> = dirs.par_iter().with_max_len(1).map(|&d| {
        if ctl.cancelar.load(Relaxed) {
            return None;
        }
        let r = memoria.recordar(Paso::Base, d, [0; 32], &p, |p| hacer(p, &datos, d, op));
        ctl.hechas.fetch_add(1, Relaxed);
        Some(r)
    }).collect();
    ctl.comprobar()?;
    let mut usos: FxHashMap<u64, Vec<String>> = FxHashMap::default();
    let (mut funciones, mut informes) = (vec![], vec![]);
    let (mut hechas, entradas): (Vec<Hecha>, Vec<Arc<Entrada>>) = hechas.into_iter().flatten().unzip();
    let mats: Vec<m::Funcion> = hechas.iter_mut().map(|h| std::mem::take(&mut h.mat)).collect();
    let citados: BTreeSet<u64> = hechas.iter_mut().flat_map(|h| std::mem::take(&mut h.citados)).collect();
    // Con lo que hace cada función se sabe qué hay detrás de los punteros. Después se comprueba cada una, sin tipos y con ellos.
    let vacia = material::Globales::default();
    let mut previa = material::unidad(&p, &datos, nombre, mats, &vacia, String::new());
    // Un campo o un tipo no se pueden llamar como una función: el texto no los distinguiría.
    let propios: FxHashSet<&str> = p.nombres.values().chain(&p.importadas).map(|n| n.as_str()).collect();
    let mut de_tipos = suyo.tipos.clone();
    de_tipos.nombres.retain(|n| !propios.contains(n.1.as_str()));
    de_tipos.campos.retain(|n| !propios.contains(n.2.as_str()));
    de_tipos.apuntan.retain(|x| !fallidas.contains_key(&x.0));
    for e in &mut de_tipos.propias {
        if propios.contains(e.nombre.as_str()) { e.nombre = format!("estructura_u{}", e.id) }
        for c in &mut e.campos { if propios.contains(c.nombre.as_str()) { c.nombre = format!("campo_{:x}", c.desp) } }
    }
    previa.correccion = de_tipos.clone();
    let tipos = lev_proyecto::tipos_de(&previa);
    let mut mats = std::mem::take(&mut previa.funciones);
    drop(previa);
    // Lo pedido que no ha podido ser: los accesos de uno y otro se contradicen.
    let contradichas: FxHashSet<u64> = de_tipos.apuntan.iter().filter(|(d, p, a)| a.buscar(&tipos).is_some() && a.buscar(&tipos) != lev_proyecto::Ancla::Uso(*d, *p).buscar(&tipos)).map(|x| x.0).collect();
    let libres = para_tipar(&tipos);
    let mut ts = para_tipar(&tipos);
    let mut fijos: FxHashMap<u64, Fijos> = FxHashMap::default();
    for (d, (c, _)) in suyo.firmas.iter().filter(|x| !fallidas.contains_key(x.0)) {
        for (k, (t, _)) in c.params.iter().enumerate() {
            if let TipoC::Elementos(t) = t { ts.elementos.insert((*d, k), *t); }
            fijos.entry(*d).or_default().push((k, t.clone()));
        }
    }
    ctl.fijar(format!("Verificando {nombre}"), hechas.len())?;
    let ninguno = vec![];
    let (usan, con): (Vec<bool>, Vec<[Option<Arc<Entrada>>; 2]>) = hechas.par_iter_mut().with_max_len(1).map(|h| {
        if ctl.cancelar.load(Relaxed) { return (false, [None, None]) }
        let d = h.fun.dir;
        let (mut hecho, mut apoyo) = (None, None);
        if let Some(c) = &h.arbol {
            let (r, x, e) = evidencia(&p, d, c, &h.fun.nombre, op);
            (hecho, apoyo) = (x, Some(e));
            match r {
                Ok(i) => h.inf = i,
                Err(e) => {
                    (h.inf, h.arbol) = (Informe::nuevo(h.fun.nombre.clone(), d, Err(e.clone()), op), None);
                    h.fun.error = Some(e);
                }
            }
        }
        let mios = fijos.get(&d).unwrap_or(&ninguno);
        let r = if h.inf.diverge { None } else { h.arbol.as_ref().zip(apoyo.as_deref()).and_then(|(c, e)| con_tipos(&p, c, d, &ts, &libres, mios, &h.inf, (&hecho, e), op)) };
        ctl.hechas.fetch_add(1, Relaxed);
        let aplicados = mios.is_empty() || r.as_ref().is_some_and(|r| r.2);
        let (cambia, apoyos) = (r.is_some(), [apoyo, r.as_ref().map(|r| r.3.clone())]);
        if let Some((c, i, ..)) = r { (h.proto, h.inf, h.arbol) = (c.prototipo(), i, Some(c)) }
        if !aplicados { h.inf.correcciones.push("los tipos de los parámetros que ha puesto el usuario no se aplican: con ellos el C no pasa las mismas comprobaciones".into()) }
        if contradichas.contains(&d) { h.inf.correcciones.push("la estructura que ha puesto el usuario no se aplica: los accesos a memoria la contradicen".into()) }
        (cambia, apoyos)
    }).unzip();
    let usa_tipos = usan.contains(&true);
    ctl.comprobar()?;
    // Lo que el verificador da por incorrecto no se compila: queda como comentario.
    mats.iter_mut().zip(&hechas).for_each(|(x, h)| x.estado = if h.arbol.is_some() && !h.inf.diverge { m::EstadoTexto::Completo } else { m::EstadoTexto::Parcial });
    // Las marcas de lo corregido, y el tope de lo que no se ha podido comprobar.
    hechas.par_iter_mut().zip(entradas.par_iter().zip(&con)).for_each(|(h, (e, con))| {
        let d = h.fun.dir;
        if let Some(m) = fallidas.get(&d) {
            h.inf.correcciones.push(format!("la firma que ha puesto el usuario no se aplica: {m}"));
        } else if let Some((c, _)) = suyo.firmas.get(&d) {
            h.inf.correcciones.push(format!("firma puesta por el usuario: {}", c.escribir(&h.fun.id)));
        }
        if let Some(s) = &seguro && e.lecturas.iter().chain(con.iter().flatten().flat_map(|e| &e.lecturas)).any(|(c, r)| memoria.numero(s.respuesta(*c)) != *r) {
            correcciones::limitar(&mut h.inf, "depende de una firma que ha puesto el usuario y que no se ha podido comprobar");
        }
    });
    // Se escribe al final: hay que saber cómo ha quedado declarado lo que se llama.
    let declaradas: FxHashMap<u64, Vec<Option<std::sync::Arc<str>>>> = hechas.iter().filter_map(|h| {
        let c = h.arbol.as_ref().filter(|c| !c.variadica)?;
        Some((h.fun.dir, c.params.iter().map(|(n, _)| c.punteros.iter().find(|x| x.0 == *n).map(|x| x.1.clone())).collect()))
    }).collect();
    let firmas = |a: &Dest, k: usize| {
        let importada = match a { Dest::Func(d, _) => p.trampolines.get(d), Dest::Ranura(d, _) => p.ranuras.get(d), _ => None };
        if let Some(i) = importada { return if p.protos[*i].as_ref().is_some_and(|f| !f.variadica) { Param::Entero } else { Param::Libre } }
        match a { Dest::Func(d, _) => declaradas.get(d), _ => None }.map_or(Param::Libre, |v| v.get(k).cloned().flatten().map_or(Param::Entero, Param::Puntero))
    };
    // La firma con que la llaman las demás vale también para la que no se da por buena.
    let definiciones: Vec<String> = hechas.iter().map(|h| h.arbol.as_ref().map_or(String::new(), |c| c.definicion())).collect();
    let del_runtime = p.go.as_ref().map(|g| g.llamadas(|d| p.funcion(d))).unwrap_or_default();
    hechas.par_iter_mut().for_each(|h| if let Some(mut c) = h.arbol.take() {
        c.base_hilo = p.base_hilo.clone();
        let (texto, origen) = c.escribir_con_origen(&firmas);
        // Lo que Go conserva de la función va delante, en un comentario.
        let mut nota = p.go.as_ref().and_then(|g| g.comentario(h.fun.dir)).unwrap_or_default();
        if h.quiza { nota += "/* Puede que el original no devuelva nada: este es el valor que deja en el registro de retorno. */\n" }
        if p.bin.arquitectura == Arquitectura::X86 && let Some(f) = p.firma(h.fun.dir) { nota += &fuera_de_la_pila(&f) }
        let texto = p.go.as_ref().map_or_else(|| texto.clone(), |g| g.anota(&p.bin, &del_runtime, &texto));
        let salto = nota.matches('\n').count();
        (h.fun.c, h.fun.lineas) = (Some(nota + &texto), lineas(origen.into_iter().map(|(n, d)| (n + salto, d)).collect()));
    });
    ctl.comprobar()?;
    let textos: Vec<&str> = hechas.iter().filter_map(|h| h.fun.c.as_deref()).collect();
    let mut glob = material::globales(&p, &datos, &citados, &textos, &mats, &dirs.iter().copied().collect());
    drop(textos);
    if let Some(d) = p.datos_hilo.clone().filter(|_| hechas.iter().any(|h| h.fun.c.as_ref().is_some_and(|c| c.contains("datos_hilo")))) {
        glob.declaraciones += &format!("\n/* Datos propios de cada hilo; al final está la base que usa el código. */\nextern {};\n", d.declaracion);
        glob.definiciones += &format!("\n{}\n", d.definicion);
        glob.datos.push(d);
    }
    let cabecera = material::cabecera(&p, &datos, &glob, &mats) + &glob.declaraciones;
    let mut cabecera = cabecera;
    // Destinos de llamada que no figuran como función: el arranque de la tabla de enlace, sobre todo.
    let propias: FxHashSet<u64> = dirs.iter().copied().collect();
    let ajenas: BTreeSet<&str> = hechas.iter().flat_map(|h| &h.fun.refs).filter(|r| !r.externa && !propias.contains(&r.dir)).map(|r| &r.nombre[..]).collect();
    ajenas.into_iter().for_each(|n| cabecera += &format!("uint64_t {n}();\n"));
    let preludio = cabecera.clone();
    if usa_tipos { cabecera += &format!("\n{}", lev_proyecto::declarar_tipos(&tipos, true)) }
    cabecera += "\n/* Funciones del programa */\n";
    let mut fs = vec![];
    for ((Hecha { fun: mut f, inf: i, usa, proto, .. }, mut mat), definicion) in hechas.into_iter().zip(mats).zip(definiciones) {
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
    let mut programa = Programa {
        formato: match b.formato { Formato::Elf => "ELF", Formato::Pe => "PE", Formato::MachO => "Mach-O", Formato::Coff => "COFF" }.into(),
        lenguaje: match b.arquitectura { Arquitectura::X86_64 => "x86-64", Arquitectura::X86 => "x86", Arquitectura::Arm64 => "ARM64", Arquitectura::Riscv64 => "RISC-V de 64 bits", Arquitectura::Riscv32 => "RISC-V de 32 bits", Arquitectura::Arm32 => "ARM de 32 bits", Arquitectura::Ppc32 => "PowerPC de 32 bits", Arquitectura::Sparc32 => "SPARC de 32 bits", Arquitectura::Sparc64 => "SPARC de 64 bits", Arquitectura::M68k => "Motorola 68000", Arquitectura::Ppc64 => if b.mayor { "PowerPC de 64 bits, big endian" } else { "PowerPC de 64 bits" }, Arquitectura::Mips32 | Arquitectura::Mips64 => match (b.arquitectura == Arquitectura::Mips64, b.mayor) { (true, false) => "MIPS de 64 bits", (true, true) => "MIPS de 64 bits, big endian", (false, false) => "MIPS de 32 bits", (false, true) => "MIPS de 32 bits, big endian" } }.into(),
        bloques: b.regiones.iter().map(|r| Bloque { nombre: r.nombre.clone(), x: r.x, w: r.w, inicio: r.dir, tam: r.tam }).collect(),
        externas: b.importaciones.iter().zip(&p.importadas).map(|(i, n)| Simbolo { nombre: n.clone(), dir: i.trampolin.or(i.ranura).unwrap_or(0) }).collect(),
        cadenas: b.cadenas.iter().map(|c| Cadena { dir: c.dir, texto: c.texto.clone(), usos: usos.remove(&c.dir).unwrap_or_default() }).collect(),
        funciones,
        cabecera,
        datos: glob.definiciones.clone(),
        huella,
        largo,
        sin_firmas: p.go.as_ref().map(|_| "Las firmas de Go salen del propio programa y no se corrigen.".into()),
        tipos,
        // El primero de cada dirección que no es el bloque entero.
        globales: glob.datos.iter().filter(|d| d.definicion.is_empty()).map(|d| Simbolo { nombre: d.nombre.clone(), dir: d.dir }).collect(),
        unidad: Some(Box::new(m::Unidad { usa_tipos, correccion: de_tipos, ..material::unidad(&p, &datos, nombre, fs, &glob, preludio) })),
    };
    let params = suyo.firmas.iter().filter(|x| !fallidas.contains_key(x.0)).map(|(d, (c, _))| (*d, c.params.iter().map(|x| x.1.clone()).collect())).collect();
    correcciones::nombrar(&mut programa, &mut informes, &suyo, &params);
    let mut notas = p.bin.notas.clone();
    if let Some(g) = &p.go { notas.extend(g.datos.notas.iter().cloned()) }
    notas.extend(glob.notas);
    notas.dedup();
    Ok((programa, informes, notas))
}

#[cfg(test)]
#[path = "mutantes.rs"]
mod mutantes;
