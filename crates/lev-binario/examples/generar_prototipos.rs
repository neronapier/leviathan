//! Genera `datos/prototipos.bin`. No forma parte del programa.
//!
//!     cargo run --release --example generar_prototipos -- <Windows.Win32.winmd> <Windows.Wdk.winmd> datos/prototipos.bin
//!
//! Los `.winmd` son los metadatos win32metadata de Microsoft; se han tomado del repositorio `microsoft/windows-rs` (MIT o
//! Apache-2.0), carpeta `crates/tools/package/compat/`. El segundo aporta las funciones `Nt*`, `Zw*` y `Rtl*`. Las firmas
//! de C se leen de las cabeceras instaladas de glibc y MinGW-w64: se preprocesan con `cc -E` y las interpreta el
//! analizador de declaraciones de abajo.
//!
//!     cargo run --release --example generar_prototipos -- libre <musl instalado> datos/prototipos-libre.bin
//!
//! Hace la tabla de la edición libre solo con musl (`make install-headers prefix=<carpeta>`, junto a su `COPYRIGHT`) y las
//! cabeceras de MinGW-w64 que declaran una licencia permisiva o el dominio público.

use std::collections::{BTreeMap, HashMap};
use std::io::Write;
use std::process::{Command, Stdio};
use windows_metadata::reader::{Index, Item, TypeCategory};
use windows_metadata::{HasAttributes, Type};

#[derive(Clone, Debug)]
enum T {
    /// (texto, clase)
    Base(String, &'static str),
    /// Nombre de `typedef` con el tipo al que equivale.
    Alias(String, Box<T>),
    Ptr(Box<T>),
    Const(Box<T>),
    Fun(Box<T>, Vec<T>, bool),
    Arr(Box<T>, String),
}

impl T {
    fn clase(&self) -> &'static str {
        match self {
            T::Base(_, c) => c,
            T::Alias(_, t) | T::Const(t) => t.clase(),
            _ => "p",
        }
    }
    fn texto(&self, dentro: &str) -> String {
        let con = |b: &str| if dentro.is_empty() { b.to_string() } else { format!("{b} {dentro}") };
        match self {
            T::Base(n, _) | T::Alias(n, _) => con(n),
            T::Ptr(t) => match **t {
                T::Fun(..) | T::Arr(..) => t.texto(&format!("(*{dentro})")),
                _ => t.texto(&format!("*{dentro}")),
            },
            T::Const(t) => match **t {
                T::Ptr(_) => t.texto(&if dentro.is_empty() { "const".into() } else { format!("const {dentro}") }),
                _ => format!("const {}", t.texto(dentro)),
            },
            T::Arr(t, n) => t.texto(&format!("{dentro}[{n}]")),
            T::Fun(r, p, v) => {
                let mut p: Vec<String> = p.iter().map(|p| p.texto("")).collect();
                if *v {
                    p.push("...".into());
                }
                r.texto(&format!("{dentro}({})", if p.is_empty() { "void".into() } else { p.join(", ") }))
            }
        }
    }
}

#[derive(Clone, Debug)]
struct Firma {
    biblioteca: String,
    retorno: T,
    parametros: Vec<(String, T)>,
    variadica: bool,
    no_retorna: bool,
}

type Tabla = BTreeMap<String, Firma>;

// ---------------------------------------------------------------- C

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Id(String),
    Otro(String),
}

fn trocear(s: &str) -> Vec<Tok> {
    let b = s.as_bytes();
    let (mut v, mut i) = (vec![], 0);
    while i < b.len() {
        let c = b[i];
        if c == b'#' && (i == 0 || b[i - 1] == b'\n') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if c.is_ascii_whitespace() {
            i += 1;
        } else if c.is_ascii_alphanumeric() || c == b'_' {
            let p = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || (b[i] == b'.' && c.is_ascii_digit())) {
                i += 1;
            }
            let t = s[p..i].to_string();
            v.push(if c.is_ascii_digit() { Tok::Otro(t) } else { Tok::Id(t) });
        } else if c == b'"' || c == b'\'' {
            let p = i;
            i += 1;
            while i < b.len() && b[i] != c {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
            v.push(Tok::Otro(s[p..i.min(s.len())].to_string()));
        } else if s[i..].starts_with("...") {
            v.push(Tok::Otro("...".into()));
            i += 3;
        } else {
            v.push(Tok::Otro((c as char).to_string()));
            i += 1;
        }
    }
    v
}

struct C {
    t: Vec<Tok>,
    p: usize,
    tipos: HashMap<String, T>,
    /// `long` mide 64 bits (Linux) o 32 (Windows).
    largo64: bool,
    tabla: Tabla,
    biblioteca: String,
    no_retorna: bool,
    etiqueta: Option<String>,
    /// Un tipo sin declarar detrás de un puntero se admite: se sabe cómo se pasa aunque no qué es.
    opacos: bool,
}

type Res<X> = Result<X, String>;

impl C {
    fn ver(&self) -> &str {
        match self.t.get(self.p) {
            Some(Tok::Id(s) | Tok::Otro(s)) => s,
            None => "",
        }
    }
    fn come(&mut self, s: &str) -> bool {
        let si = self.ver() == s && self.p < self.t.len();
        self.p += usize::from(si);
        si
    }
    fn exige(&mut self, s: &str) -> Res<()> {
        if self.come(s) { Ok(()) } else { Err(format!("se esperaba {s} y hay {}", self.ver())) }
    }
    /// Salta un grupo equilibrado que empieza aquí.
    fn grupo(&mut self) {
        let mut n = 0;
        while self.p < self.t.len() {
            match self.ver() {
                "(" | "[" | "{" => n += 1,
                ")" | "]" | "}" => n -= 1,
                _ => {}
            }
            self.p += 1;
            if n <= 0 {
                return;
            }
        }
    }
    fn atributos(&mut self) {
        loop {
            match self.ver() {
                "__attribute__" | "__attribute" | "__declspec" | "_declspec" => {
                    self.p += 1;
                    let ini = self.p;
                    self.grupo();
                    self.no_retorna |= self.t[ini..self.p].iter().any(|t| matches!(t, Tok::Id(s) if s == "noreturn" || s == "__noreturn__"));
                }
                "__asm__" | "asm" | "__asm" => {
                    self.p += 1;
                    let ini = self.p;
                    self.grupo();
                    let e: String = self.t[ini..self.p].iter().filter_map(|t| if let Tok::Otro(s) = t { s.strip_prefix('"')?.strip_suffix('"') } else { None }).collect();
                    if !e.is_empty() {
                        self.etiqueta = Some(e);
                    }
                }
                "_Noreturn" => {
                    self.p += 1;
                    self.no_retorna = true;
                }
                "__extension__" | "__restrict" | "__restrict__" | "restrict" | "__inline" | "__inline__" | "inline" | "__cdecl" | "__stdcall" | "__fastcall" | "_cdecl" | "volatile" | "__volatile__" | "register" | "__ptr32" | "__ptr64" | "__unaligned" | "_Nullable" | "_Nonnull" => self.p += 1,
                _ => return,
            }
        }
    }

    /// Especificadores de declaración: (tipo, es typedef, es estática).
    fn especificadores(&mut self) -> Res<(T, bool, bool)> {
        let (mut es_typedef, mut estatica, mut cte) = (false, false, false);
        let mut base: Option<T> = None;
        let mut pal: Vec<String> = vec![];
        loop {
            self.atributos();
            let t = self.ver().to_string();
            match t.as_str() {
                "typedef" => es_typedef = true,
                "static" => estatica = true,
                "extern" | "auto" | "_Thread_local" | "__thread" => {}
                "const" | "__const" | "__const__" => cte = true,
                "void" | "char" | "short" | "int" | "long" | "float" | "double" | "signed" | "unsigned" | "__signed__" | "_Bool" | "__int64" | "__int128" | "__int32" | "__int16" | "__int8" | "_Complex" | "__complex__" | "_Float128" | "__float128" | "_Float16" | "_Float32" | "_Float64"
                | "_Float32x" | "_Float64x" | "__builtin_va_list" => pal.push(t),
                "struct" | "union" | "enum" => {
                    self.p += 1;
                    self.atributos();
                    let mut nombre = t.clone();
                    if let Some(Tok::Id(n)) = self.t.get(self.p) {
                        nombre = format!("{t} {n}");
                        self.p += 1;
                    }
                    self.atributos();
                    if t == "enum" && self.come(":") {
                        self.especificadores()?;
                    }
                    if self.ver() == "{" {
                        self.grupo();
                    }
                    base = Some(T::Base(nombre, if t == "enum" { "i32" } else { "s" }));
                    continue;
                }
                _ => {
                    if base.is_none() && pal.is_empty() && let Some(x) = self.tipos.get(&t) {
                        base = Some(T::Alias(t, Box::new(x.clone())));
                    } else if base.is_none() && pal.is_empty() && self.opaco() {
                        base = Some(T::Base(t, "s"));
                    } else {
                        break;
                    }
                }
            }
            self.p += 1;
        }
        let b = match base {
            Some(b) => b,
            None if pal.is_empty() => return Err(format!("tipo desconocido: {}", self.ver())),
            None => self.basico(&pal)?,
        };
        Ok((if cte { T::Const(Box::new(b)) } else { b }, es_typedef, estatica))
    }

    fn opaco(&self) -> bool {
        let sig = |n: usize| match self.t.get(self.p + n) { Some(Tok::Id(s) | Tok::Otro(s)) => s.as_str(), None => "" };
        self.opacos && matches!(self.t.get(self.p), Some(Tok::Id(_))) && (sig(1) == "*" || sig(1) == "const" && sig(2) == "*")
    }

    fn basico(&self, p: &[String]) -> Res<T> {
        let n = |s: &str| p.iter().filter(|x| *x == s).count();
        let sin = n("unsigned") > 0;
        let par = |i, u| if sin { u } else { i };
        let largos = n("long");
        if n("_Complex") + n("__complex__") > 0 {
            return Ok(T::Base(p.join(" "), "s"));
        }
        let (texto, c) = if n("void") > 0 {
            ("void", "v")
        } else if n("__builtin_va_list") > 0 {
            ("va_list", "a")
        } else if n("_Bool") > 0 {
            ("bool", "u8")
        } else if n("char") > 0 {
            if n("signed") + n("__signed__") > 0 { ("signed char", "i8") } else { par(("char", "i8"), ("unsigned char", "u8")) }
        } else if n("float") + n("_Float32") > 0 {
            ("float", "f32")
        } else if n("double") > 0 && largos > 0 {
            ("long double", "l")
        } else if n("double") + n("_Float64") + n("_Float32x") > 0 {
            ("double", "f64")
        } else if n("_Float64x") > 0 {
            ("_Float64x", "l")
        } else if n("_Float128") + n("__float128") > 0 {
            ("_Float128", "f128")
        } else if n("_Float16") > 0 {
            ("_Float16", "f16")
        } else if n("__int128") > 0 {
            par(("__int128", "i128"), ("unsigned __int128", "u128"))
        } else if n("short") + n("__int16") > 0 {
            par(("short", "i16"), ("unsigned short", "u16"))
        } else if n("__int8") > 0 {
            par(("char", "i8"), ("unsigned char", "u8"))
        } else if largos > 1 || n("__int64") > 0 {
            par(("long long", "i64"), ("unsigned long long", "u64"))
        } else if largos == 1 {
            if self.largo64 { par(("long", "wi"), ("unsigned long", "wu")) } else { par(("long", "i32"), ("unsigned long", "u32")) }
        } else {
            par(("int", "i32"), ("unsigned int", "u32"))
        };
        Ok(T::Base(texto.into(), c))
    }

    /// Declarador; devuelve el nombre, el tipo completo y los parámetros si es directamente una función.
    #[allow(clippy::type_complexity)]
    fn declarador(&mut self, mut t: T) -> Res<(Option<String>, T, Option<Vec<(String, T)>>)> {
        loop {
            self.atributos();
            if self.come("*") {
                t = T::Ptr(Box::new(t));
            } else if matches!(self.ver(), "const" | "__const") {
                self.p += 1;
                t = T::Const(Box::new(t));
            } else {
                break;
            }
        }
        let mut nombre = None;
        let mut interior = None;
        if let Some(Tok::Id(n)) = self.t.get(self.p) {
            nombre = Some(n.clone());
            self.p += 1;
        } else if self.ver() == "(" {
            // Paréntesis de agrupación, salvo que abra una lista de parámetros de un declarador abstracto.
            let sig = self.t.get(self.p + 1).cloned();
            let agrupa = match &sig {
                Some(Tok::Otro(s)) => s == "*" || s == "(",
                Some(Tok::Id(s)) => !self.tipos.contains_key(s) && !matches!(s.as_str(), "void" | "const" | "char" | "int" | "unsigned" | "long" | "struct" | "double" | "float" | "short" | "signed" | "enum" | "union" | "register"),
                None => false,
            };
            if agrupa {
                interior = Some(self.p + 1);
                self.grupo();
            }
        }
        let mut pars = None;
        let mut capas = vec![];
        loop {
            self.atributos();
            if self.ver() == "[" {
                let ini = self.p;
                self.grupo();
                let n: String = self.t[ini + 1..self.p - 1].iter().filter_map(|t| match t { Tok::Id(s) | Tok::Otro(s) if !s.starts_with("static") && !s.contains("restrict") => Some(s.as_str()), _ => None }).collect();
                capas.push(Err(n));
            } else if self.come("(") {
                let l = self.parametros()?;
                if pars.is_none() && capas.is_empty() {
                    pars = Some(l.0.clone());
                }
                capas.push(Ok(l));
            } else {
                break;
            }
        }
        for c in capas.into_iter().rev() {
            t = match c {
                Err(n) => T::Arr(Box::new(t), n),
                Ok((p, v)) => T::Fun(Box::new(t), p.into_iter().map(|p| p.1).collect(), v),
            };
        }
        if let Some(i) = interior {
            let fin = std::mem::replace(&mut self.p, i);
            let r = self.declarador(t)?;
            self.exige(")")?;
            self.p = fin;
            // `(nombre)(parámetros)` sigue siendo una función corriente.
            let p = if matches!(r.1, T::Fun(..)) { r.2.or(pars) } else { None };
            return Ok((r.0, r.1, p));
        }
        Ok((nombre, t, pars))
    }

    fn parametros(&mut self) -> Res<(Vec<(String, T)>, bool)> {
        let mut v = vec![];
        if self.come(")") {
            return Ok((v, false));
        }
        loop {
            if self.come("...") {
                self.exige(")")?;
                return Ok((v, true));
            }
            let (t, _, _) = self.especificadores()?;
            let (n, t, _) = self.declarador(t)?;
            let t = match t {
                T::Arr(e, _) => T::Ptr(e),
                f @ T::Fun(..) => T::Ptr(Box::new(f)),
                t => t,
            };
            if !(v.is_empty() && n.is_none() && t.clase() == "v") {
                v.push((n.unwrap_or_default().trim_start_matches('_').to_string(), t));
            }
            if self.come(")") {
                return Ok((v, false));
            }
            self.exige(",")?;
        }
    }

    fn declaracion(&mut self) -> Res<()> {
        (self.no_retorna, self.etiqueta) = (false, None);
        if self.come(";") {
            return Ok(());
        }
        if matches!(self.ver(), "_Static_assert") {
            return Err("aserción".into());
        }
        let (base, es_typedef, estatica) = self.especificadores()?;
        if self.come(";") {
            return Ok(());
        }
        loop {
            let (n, t, pars) = self.declarador(base.clone())?;
            let Some(n) = n else { return Err("sin nombre".into()) };
            if es_typedef {
                // MinGW de 64 bits los define con `__int64`, pero en 32 bits miden como un puntero.
                let t = match (n.as_str(), t) {
                    ("size_t" | "uintptr_t" | "rsize_t", T::Base(x, _)) => T::Base(x, "wu"),
                    ("ssize_t" | "intptr_t" | "ptrdiff_t", T::Base(x, _)) => T::Base(x, "wi"),
                    (_, t) => t,
                };
                self.tipos.insert(n, t);
            } else if let (T::Fun(r, _, var), Some(p), false) = (t, pars, estatica) {
                let f = Firma { biblioteca: self.biblioteca.clone(), retorno: *r, parametros: p, variadica: var, no_retorna: self.no_retorna };
                if let Some(e) = self.etiqueta.take() {
                    self.anotar(e, f.clone());
                }
                self.anotar(n, f);
            }
            if self.ver() == "{" {
                self.grupo();
                return Ok(());
            }
            if self.come(";") {
                return Ok(());
            }
            if self.come("=") {
                return Err("inicializador".into());
            }
            self.exige(",")?;
        }
    }

    fn anotar(&mut self, n: String, f: Firma) {
        let e = self.tabla.entry(n).or_insert_with(|| f.clone());
        e.no_retorna |= f.no_retorna;
        // Una redeclaración con nombres de parámetro vale más que una sin ellos.
        if e.parametros.len() == f.parametros.len() && e.parametros.iter().all(|p| p.0.is_empty()) {
            e.parametros = f.parametros;
        }
    }

    fn todo(mut self) -> Tabla {
        let mut fallos: BTreeMap<String, usize> = BTreeMap::new();
        while self.p < self.t.len() {
            let ini = self.p;
            if let Err(e) = self.declaracion() {
                *fallos.entry(e).or_default() += 1;
                self.p = ini;
                while self.p < self.t.len() && !self.come(";") {
                    if self.ver() == "{" {
                        self.grupo();
                        if self.ver() != ";" && !matches!(self.t.get(self.p), Some(Tok::Otro(_))) {
                            break;
                        }
                    } else if matches!(self.ver(), "(" | "[") {
                        self.grupo();
                    } else {
                        self.p += 1;
                    }
                }
            }
        }
        eprintln!("  declaraciones no entendidas: {fallos:?}");
        self.tabla
    }
}

fn preprocesar(cc: &str, op: &[&str], cabeceras: &str) -> String {
    preprocesado(cc, &[&["-P"], op].concat(), cabeceras)
}

fn preprocesado(cc: &str, op: &[&str], cabeceras: &str) -> String {
    let fuente: String = cabeceras.split_whitespace().map(|c| format!("#if __has_include(<{c}>)\n#include <{c}>\n#endif\n")).collect();
    let mut h = Command::new(cc).args(["-E", "-x", "c", "-"]).args(op).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap_or_else(|e| panic!("{cc}: {e}"));
    h.stdin.take().unwrap().write_all(fuente.as_bytes()).unwrap();
    let s = h.wait_with_output().unwrap();
    assert!(s.status.success(), "{cc} -E ha fallado");
    String::from_utf8_lossy(&s.stdout).into_owned()
}

fn de_c(texto: &str, largo64: bool, biblioteca: &str, opacos: bool) -> Tabla {
    C { t: trocear(texto), p: 0, tipos: HashMap::new(), largo64, tabla: Tabla::new(), biblioteca: biblioteca.into(), no_retorna: false, etiqueta: None, opacos }.todo()
}

// ---------------------------------------------------------------- Edición libre

/// ¿Declara una cabecera de MinGW-w64 una licencia que permita usarla sin más que su aviso? `DISCLAIMER` es, en ese
/// proyecto, el archivo con el texto de la ZPL 2.1. Lo que genera WIDL no dice nada, y el resto va caso por caso.
fn admitida(t: &str) -> bool {
    let c: String = t.chars().take(6000).collect::<String>().split(|c: char| c.is_whitespace() || c == '*').filter(|x| !x.is_empty()).collect::<Vec<_>>().join(" ").to_lowercase();
    !t.contains("General Public License")
        && !c.contains("autogenerated by widl")
        && ["placed in the public domain", "for use in the public domain", "refer to the file disclaimer", "zope public license", "permission is hereby granted, free of charge"].iter().any(|x| c.contains(x))
}

/// Deja solo las líneas que vienen de cabeceras admitidas; las macros de las demás ya se han aplicado, pero no se copian.
fn de_admitidas(texto: &str) -> String {
    let mut vistas: BTreeMap<&str, bool> = BTreeMap::new();
    let (mut s, mut vale) = (String::new(), false);
    for l in texto.lines() {
        if let Some(r) = l.strip_prefix("# ") {
            let f = r.split('"').nth(1).unwrap_or("");
            vale = *vistas.entry(f).or_insert_with(|| std::fs::read(f).is_ok_and(|b| admitida(&String::from_utf8_lossy(&b))));
        } else if vale {
            s += l;
            s.push('\n');
        }
    }
    eprintln!("  cabeceras: {} admitidas, {} fuera", vistas.values().filter(|x| **x).count(), vistas.values().filter(|x| !**x).count());
    s
}

const API: &str = "winsock2.h ws2tcpip.h windows.h winternl.h mswsock.h shellapi.h shlobj.h shlwapi.h commctrl.h commdlg.h psapi.h tlhelp32.h iphlpapi.h icmpapi.h \
 wininet.h winhttp.h wincrypt.h bcrypt.h ncrypt.h dpapi.h dbghelp.h setupapi.h cfgmgr32.h newdev.h userenv.h wtsapi32.h lm.h ole2.h oleauto.h objbase.h combaseapi.h \
 roapi.h winstring.h olectl.h uxtheme.h dwmapi.h gdiplus.h mmsystem.h winspool.h imagehlp.h aclapi.h sddl.h authz.h powrprof.h pdh.h ntsecapi.h security.h schannel.h \
 credui.h wincred.h usp10.h imm.h msi.h msiquery.h wintrust.h softpub.h mscat.h richedit.h d3d9.h d3d11.h dxgi.h dsound.h dinput.h xinput.h GL/gl.h GL/glu.h winsvc.h \
 rpc.h rpcndr.h urlmon.h ras.h raserror.h snmp.h mapi.h avrt.h evntrace.h evntprov.h winevt.h werapi.h winperf.h vfw.h virtdisk.h fltuser.h restartmanager.h taskschd.h \
 windns.h dhcpcsdk.h nb30.h wlanapi.h bluetoothapis.h hidsdi.h winusb.h winscard.h sfc.h srrestoreptapi.h cpl.h vssym32.h htmlhelp.h lmaccess.h ddeml.h dde.h loadperf.h \
 mprapi.h traffic.h qos.h rtutils.h threadpoolapiset.h processsnapshot.h pathcch.h strsafe.h versionhelpers.h shellscalingapi.h compressapi.h cabinet.h fci.h fdi.h";

/// Tipos que declaran cabeceras que no entran en la tabla libre (`stddef.h` de gcc, `minwindef.h`, `minwinbase.h` y las que
/// genera WIDL), escritos aquí a partir de la documentación pública de Windows: solo el nombre y cómo se pasa cada uno.
const BASICOS: &str = "
typedef unsigned long long size_t; typedef long _off_t, off_t; typedef long long _off64_t, off64_t; typedef long long ptrdiff_t; typedef unsigned short wchar_t;
typedef unsigned long ULONG, *PULONG, DWORD, *PDWORD, *LPDWORD, COLORREF, *LPCOLORREF;
typedef unsigned short USHORT, *PUSHORT, WORD, *PWORD, *LPWORD, ATOM;
typedef unsigned char UCHAR, *PUCHAR, BYTE, *PBYTE, *LPBYTE;
typedef char *PSZ; typedef float FLOAT, *PFLOAT; typedef double DOUBLE, DATE; typedef long *LPLONG;
typedef int INT, *PINT, *LPINT, BOOL, *PBOOL, *LPBOOL, WINBOOL, *PWINBOOL, *LPWINBOOL, HFILE; typedef unsigned int UINT, *PUINT;
typedef void *LPVOID; typedef const void *LPCVOID;
typedef unsigned __int64 UINT_PTR, *PUINT_PTR; typedef __int64 INT_PTR;
typedef UINT_PTR WPARAM; typedef INT_PTR LPARAM, LRESULT;
typedef void *HANDLE; typedef HANDLE *LPHANDLE, *SPHANDLE, HGLOBAL, HLOCAL, GLOBALHANDLE, LOCALHANDLE;
typedef struct HKEY__ *HKEY; typedef HKEY *PHKEY; typedef struct HINSTANCE__ *HINSTANCE; typedef HINSTANCE HMODULE;
typedef struct HRGN__ *HRGN; typedef struct HRSRC__ *HRSRC; typedef struct HMETAFILE__ *HMETAFILE; typedef struct HTASK__ *HTASK;
typedef struct HKL__ *HKL; typedef struct HWINSTA__ *HWINSTA; typedef struct HSPRITE__ *HSPRITE; typedef struct HSTR__ *HSTRG; typedef struct HLSURF__ *HLSURF;
typedef __int64 (*FARPROC)(void), (*NEARPROC)(void), (*PROC)(void);
typedef struct _FILETIME FILETIME, *PFILETIME, *LPFILETIME; typedef struct _SYSTEMTIME SYSTEMTIME, *PSYSTEMTIME, *LPSYSTEMTIME;
typedef struct _SECURITY_ATTRIBUTES SECURITY_ATTRIBUTES, *PSECURITY_ATTRIBUTES, *LPSECURITY_ATTRIBUTES;
typedef struct _OVERLAPPED OVERLAPPED, *POVERLAPPED, *LPOVERLAPPED; typedef struct _RTL_CRITICAL_SECTION CRITICAL_SECTION, *PCRITICAL_SECTION, *LPCRITICAL_SECTION;
typedef struct _WIN32_FIND_DATAA WIN32_FIND_DATAA, *PWIN32_FIND_DATAA, *LPWIN32_FIND_DATAA; typedef struct _WIN32_FIND_DATAW WIN32_FIND_DATAW, *PWIN32_FIND_DATAW, *LPWIN32_FIND_DATAW;
typedef struct _REASON_CONTEXT REASON_CONTEXT, *PREASON_CONTEXT; typedef enum _FINDEX_INFO_LEVELS FINDEX_INFO_LEVELS;
typedef void (*LPOVERLAPPED_COMPLETION_ROUTINE)(DWORD, DWORD, LPOVERLAPPED);
typedef DWORD (*LPTHREAD_START_ROUTINE)(LPVOID); typedef struct _CONTEXT *LPCONTEXT; typedef struct _DEBUG_EVENT *LPDEBUG_EVENT;
typedef struct _PROCESS_HEAP_ENTRY *LPPROCESS_HEAP_ENTRY; typedef struct _OVERLAPPED_ENTRY *LPOVERLAPPED_ENTRY; typedef HANDLE HOLEMENU;
typedef enum _FINDEX_SEARCH_OPS FINDEX_SEARCH_OPS; typedef enum _GET_FILEEX_INFO_LEVELS GET_FILEEX_INFO_LEVELS;
typedef enum _FILE_INFO_BY_HANDLE_CLASS FILE_INFO_BY_HANDLE_CLASS; typedef enum _READ_DIRECTORY_NOTIFY_INFORMATION_CLASS READ_DIRECTORY_NOTIFY_INFORMATION_CLASS;
typedef wchar_t OLECHAR, *LPOLESTR, *BSTR; typedef const wchar_t *LPCOLESTR; typedef BSTR *LPBSTR; typedef LPOLESTR *SNB;
typedef short VARIANT_BOOL; typedef unsigned short VARTYPE; typedef WORD CLIPFORMAT; typedef ULONG PROPID, SFGAOF; typedef DWORD OLE_COLOR;
typedef struct tagVARIANT VARIANT, VARIANTARG, *LPVARIANT, *LPVARIANTARG; typedef union tagCY CY; typedef struct tagDEC DECIMAL, *LPDECIMAL;
typedef enum tagSYSKIND SYSKIND; typedef enum tagCALLCONV CALLCONV; typedef struct HSTRING__ *HSTRING; typedef struct HSTRING_BUFFER__ *HSTRING_BUFFER;
typedef struct IUnknown *LPUNKNOWN; typedef struct IStream *LPSTREAM; typedef struct IStorage *LPSTORAGE; typedef struct IMoniker *LPMONIKER; typedef struct IBindCtx *LPBC;
typedef struct IDataObject *LPDATAOBJECT; typedef struct IDropTarget *LPDROPTARGET; typedef struct IMessageFilter *LPMESSAGEFILTER; typedef struct ILockBytes *LPLOCKBYTES;
typedef struct IOleClientSite *LPOLECLIENTSITE; typedef struct IDropSource *LPDROPSOURCE; typedef struct IClassFactory *LPCLASSFACTORY;
typedef struct IPersistStorage *LPPERSISTSTORAGE; typedef struct IPersistStream *LPPERSISTSTREAM; typedef CY *LPCY;
typedef struct tagFORMATETC FORMATETC, *LPFORMATETC; typedef struct tagSTGMEDIUM STGMEDIUM, *LPSTGMEDIUM;
typedef struct _ITEMIDLIST ITEMIDLIST, *LPITEMIDLIST; typedef const struct _ITEMIDLIST *LPCITEMIDLIST;
";

/// Lo que ponen los compiladores de Linux en lugar de la función corriente. Las firmas son las de la especificación LSB.
const PROTEGIDAS: &str = "
extern int __printf_chk(int flag, const char *format, ...);
extern int __fprintf_chk(FILE *stream, int flag, const char *format, ...);
extern int __sprintf_chk(char *str, int flag, size_t strlen, const char *format, ...);
extern int __snprintf_chk(char *str, size_t maxlen, int flag, size_t strlen, const char *format, ...);
extern int __vprintf_chk(int flag, const char *format, va_list ap);
extern int __vfprintf_chk(FILE *stream, int flag, const char *format, va_list ap);
extern int __vsprintf_chk(char *str, int flag, size_t strlen, const char *format, va_list ap);
extern int __vsnprintf_chk(char *str, size_t maxlen, int flag, size_t strlen, const char *format, va_list ap);
";

fn libre(musl: &str) -> (Tabla, Tabla) {
    let copia = std::fs::read_to_string(format!("{musl}/COPYRIGHT")).expect("falta el COPYRIGHT de musl junto a sus cabeceras");
    assert!(copia.contains("standard MIT license"), "{musl} no parece musl");
    eprintln!("musl");
    let c = preprocesar("cc", &["-D_GNU_SOURCE", "-O2", "-nostdinc", "-isystem", &format!("{musl}/include")], POSIX) + INTERNAS + PROTEGIDAS;
    let mut posix = de_c(&c, true, "", false);
    // glibc cambia de nombre estas funciones según la norma de C con la que se compile.
    let otras: Vec<_> = posix.iter().filter(|(n, _)| n.ends_with("scanf") || n.starts_with("strto") && !n.starts_with("strtok") && !n.ends_with('d') && !n.ends_with('f') || n.starts_with("wcsto") && (n.ends_with('l') || n.ends_with("max")))
        .flat_map(|(n, f)| ["__isoc99_", "__isoc23_"].map(|p| (format!("{p}{n}"), f.clone()))).collect();
    posix.extend(otras);
    eprintln!("MinGW-w64, CRT");
    let op = ["-D_GNU_SOURCE", "-DMINGW_HAS_SECURE_API=1"];
    let crt = de_c(&(BASICOS.to_string() + &de_admitidas(&preprocesado("x86_64-w64-mingw32-gcc", &op, CRT)) + INTERNAS_CRT), false, "msvcrt.dll", true);
    eprintln!("MinGW-w64, Windows");
    // Las cabeceras no dicen en qué DLL está cada función.
    let mut win = de_c(&(BASICOS.to_string() + &de_admitidas(&preprocesado("x86_64-w64-mingw32-gcc", &[op[0], op[1], "-DSECURITY_WIN32"], API))), false, "", true);
    win.extend(crt);
    win.retain(|k, _| !k.starts_with("__mingw") && !k.starts_with("__builtin"));
    eprintln!("POSIX {}, Windows {}", posix.len(), win.len());
    (posix, win)
}

const POSIX: &str = "assert.h complex.h ctype.h errno.h fenv.h inttypes.h locale.h math.h setjmp.h signal.h stdio.h stdlib.h string.h strings.h \
 threads.h time.h uchar.h wchar.h wctype.h aio.h arpa/inet.h cpio.h dirent.h dlfcn.h fcntl.h fmtmsg.h fnmatch.h ftw.h glob.h grp.h iconv.h \
 langinfo.h libgen.h mqueue.h monetary.h net/if.h netdb.h netinet/in.h netinet/ether.h nl_types.h poll.h pthread.h pwd.h regex.h sched.h search.h semaphore.h spawn.h \
 sys/file.h sys/ioctl.h sys/ipc.h sys/mman.h sys/msg.h sys/resource.h sys/select.h sys/sem.h sys/shm.h sys/socket.h sys/stat.h sys/statvfs.h sys/time.h \
 sys/times.h sys/types.h sys/uio.h sys/un.h sys/utsname.h sys/wait.h syslog.h termios.h unistd.h utime.h utmpx.h wordexp.h \
 alloca.h argp.h argz.h byteswap.h crypt.h envz.h err.h error.h execinfo.h fstab.h fts.h getopt.h gshadow.h ifaddrs.h link.h malloc.h mcheck.h mntent.h \
 obstack.h printf.h pty.h resolv.h shadow.h stdio_ext.h sys/auxv.h sys/epoll.h sys/eventfd.h sys/fanotify.h sys/fsuid.h sys/inotify.h sys/klog.h sys/mount.h \
 sys/personality.h sys/prctl.h sys/ptrace.h sys/quota.h sys/random.h sys/reboot.h sys/sendfile.h sys/signalfd.h sys/statfs.h sys/swap.h sys/syscall.h sys/sysinfo.h \
 sys/syslog.h sys/timerfd.h sys/timex.h sys/vfs.h sys/xattr.h ucontext.h utmp.h values.h sys/rseq.h sys/pidfd.h sys/sysmacros.h sys/capability.h zlib.h";

/// Lo que usan los compiladores y no está en ninguna cabecera pública.
const INTERNAS: &str = "
extern int __libc_start_main(int (*main)(int, char **, char **), int argc, char **argv, void (*init)(void), void (*fini)(void), void (*rtld_fini)(void), void *stack_end) __attribute__((noreturn));
extern void __stack_chk_fail(void) __attribute__((noreturn));
extern void __stack_chk_fail_local(void) __attribute__((noreturn));
extern void __chk_fail(void) __attribute__((noreturn));
extern void __fortify_fail(const char *msg) __attribute__((noreturn));
extern int __cxa_atexit(void (*f)(void *), void *arg, void *dso);
extern int __cxa_thread_atexit(void (*f)(void *), void *arg, void *dso);
extern int __cxa_thread_atexit_impl(void (*f)(void *), void *arg, void *dso);
extern void __cxa_finalize(void *dso);
extern void __gmon_start__(void);
extern void *__cxa_allocate_exception(unsigned long tam);
extern void __cxa_free_exception(void *exc);
extern void __cxa_throw(void *exc, void *tipo, void (*destructor)(void *)) __attribute__((noreturn));
extern void __cxa_rethrow(void) __attribute__((noreturn));
extern void *__cxa_begin_catch(void *exc);
extern void __cxa_end_catch(void);
extern void __cxa_bad_cast(void) __attribute__((noreturn));
extern void __cxa_bad_typeid(void) __attribute__((noreturn));
extern void __cxa_throw_bad_array_new_length(void) __attribute__((noreturn));
extern void __cxa_pure_virtual(void) __attribute__((noreturn));
extern void __cxa_deleted_virtual(void) __attribute__((noreturn));
extern void __cxa_call_unexpected(void *exc) __attribute__((noreturn));
extern void __cxa_call_terminate(void *exc) __attribute__((noreturn));
extern int __cxa_guard_acquire(long long *guarda);
extern void __cxa_guard_release(long long *guarda);
extern void __cxa_guard_abort(long long *guarda);
extern void *__cxa_get_globals(void);
extern char *__cxa_demangle(const char *nombre, char *salida, unsigned long *tam, int *estado);
extern void *__dynamic_cast(const void *obj, const void *origen, const void *destino, long desp);
extern void _Unwind_Resume(void *exc) __attribute__((noreturn));
extern int _Unwind_RaiseException(void *exc);
extern int _Unwind_Resume_or_Rethrow(void *exc);
extern void _Unwind_DeleteException(void *exc);
extern int _Unwind_Backtrace(int (*f)(void *, void *), void *arg);
extern unsigned long _Unwind_GetIP(void *ctx);
extern unsigned long _Unwind_GetIPInfo(void *ctx, int *antes);
extern void *_Unwind_GetLanguageSpecificData(void *ctx);
extern unsigned long _Unwind_GetRegionStart(void *ctx);
extern void _Unwind_SetGR(void *ctx, int reg, unsigned long v);
extern void _Unwind_SetIP(void *ctx, unsigned long v);
extern int __gxx_personality_v0(int version, int acciones, unsigned long clase, void *exc, void *ctx);
extern void *__tls_get_addr(void *indice);
extern void __longjmp_chk(void *env, int val) __attribute__((noreturn));
extern void *__memcpy_chk(void *dest, const void *src, unsigned long n, unsigned long max);
extern void *__memmove_chk(void *dest, const void *src, unsigned long n, unsigned long max);
extern void *__mempcpy_chk(void *dest, const void *src, unsigned long n, unsigned long max);
extern void *__memset_chk(void *s, int c, unsigned long n, unsigned long max);
extern char *__strcpy_chk(char *dest, const char *src, unsigned long max);
extern char *__stpcpy_chk(char *dest, const char *src, unsigned long max);
extern char *__strcat_chk(char *dest, const char *src, unsigned long max);
extern char *__strncpy_chk(char *dest, const char *src, unsigned long n, unsigned long max);
extern char *__stpncpy_chk(char *dest, const char *src, unsigned long n, unsigned long max);
extern char *__strncat_chk(char *dest, const char *src, unsigned long n, unsigned long max);
extern void __assert_rtn(const char *func, const char *archivo, int linea, const char *expr) __attribute__((noreturn));
";

const CRT: &str = "assert.h conio.h ctype.h direct.h dirent.h errno.h fcntl.h float.h io.h locale.h malloc.h math.h mbstring.h memory.h process.h search.h setjmp.h share.h signal.h \
 stdio.h stdlib.h string.h sys/locking.h sys/stat.h sys/timeb.h sys/types.h sys/utime.h time.h wchar.h wctype.h sec_api/stdio_s.h sec_api/stdlib_s.h sec_api/string_s.h sec_api/time_s.h sec_api/wchar_s.h sec_api/conio_s.h sec_api/mbstring_s.h";

const INTERNAS_CRT: &str = "
extern void __cdecl _cexit(void);
extern void __cdecl _c_exit(void);
extern void __cdecl _amsg_exit(int codigo) __attribute__((noreturn));
extern int __cdecl __getmainargs(int *argc, char ***argv, char ***env, int comodines, void *info);
extern int __cdecl __wgetmainargs(int *argc, unsigned short ***argv, unsigned short ***env, int comodines, void *info);
extern void __cdecl __set_app_type(int tipo);
extern void __cdecl _initterm(void (**inicio)(void), void (**fin)(void));
extern int __cdecl _initterm_e(int (**inicio)(void), int (**fin)(void));
extern int __cdecl _XcptFilter(unsigned long codigo, void *info);
extern void __cdecl _CxxThrowException(void *objeto, void *info) __attribute__((noreturn));
extern void __cdecl __std_terminate(void) __attribute__((noreturn));
extern void __cdecl _invalid_parameter_noinfo_noreturn(void) __attribute__((noreturn));
extern void __cdecl _purecall(void) __attribute__((noreturn));
extern void __cdecl __report_gsfailure(unsigned long long cookie) __attribute__((noreturn));
extern void __cdecl __fastfail(unsigned int codigo) __attribute__((noreturn));
extern void __cdecl __security_check_cookie(unsigned long long cookie);
extern void __cdecl __report_rangecheckfailure(void) __attribute__((noreturn));
";

// ---------------------------------------------------------------- Windows

fn tipo_w(ix: &Index, t: &Type, nivel: u32) -> T {
    let b = |n: &str, c| T::Base(n.into(), c);
    match t {
        Type::Void => b("void", "v"),
        Type::Bool => b("bool", "u8"),
        Type::Char => b("WCHAR", "u16"),
        Type::I8 => b("INT8", "i8"),
        Type::U8 => b("BYTE", "u8"),
        Type::I16 => b("SHORT", "i16"),
        Type::U16 => b("WORD", "u16"),
        Type::I32 => b("int", "i32"),
        Type::U32 => b("DWORD", "u32"),
        Type::I64 => b("LONGLONG", "i64"),
        Type::U64 => b("ULONGLONG", "u64"),
        Type::F32 => b("float", "f32"),
        Type::F64 => b("double", "f64"),
        Type::ISize => b("INT_PTR", "wi"),
        Type::USize => b("UINT_PTR", "wu"),
        Type::PtrMut(x, n) | Type::PtrConst(x, n) => {
            let mut x = tipo_w(ix, x, nivel + 1);
            if matches!(t, Type::PtrConst(..)) {
                x = T::Const(Box::new(x));
            }
            (0..*n).fold(x, |x, _| T::Ptr(Box::new(x)))
        }
        Type::RefMut(x) => T::Ptr(Box::new(tipo_w(ix, x, nivel + 1))),
        Type::RefConst(x) => T::Ptr(Box::new(T::Const(Box::new(tipo_w(ix, x, nivel + 1))))),
        Type::Array(x) => T::Ptr(Box::new(tipo_w(ix, x, nivel + 1))),
        Type::ArrayFixed(x, n) => T::Arr(Box::new(tipo_w(ix, x, nivel + 1)), n.to_string()),
        Type::ClassName(n) | Type::ValueName(n) => {
            let corto = n.name.rsplit('/').next().unwrap_or(&n.name).to_string();
            // Los metadatos llaman PWSTR y PSTR a lo que las cabeceras escriben LPWSTR y LPSTR.
            let corto = match corto.as_str() {
                "PWSTR" => "LPWSTR".into(),
                "PSTR" => "LPSTR".into(),
                "PCWSTR" => "LPCWSTR".into(),
                "PCSTR" => "LPCSTR".into(),
                "Guid" => "GUID".into(),
                _ => corto,
            };
            let clase = ix.get(&n.namespace, &n.name).next().map_or("s", |d| match d.category() {
                TypeCategory::Interface | TypeCategory::Class | TypeCategory::Delegate => "p",
                TypeCategory::Enum => d.underlying_type().map_or("i32", |t| tipo_w(ix, &t, nivel + 1).clase()),
                _ => {
                    // HANDLE, BOOL, HRESULT...: estructuras de un solo campo que solo dan nombre a otro tipo.
                    let mut campos = d.fields();
                    match (d.has_attribute("NativeTypedefAttribute") || d.has_attribute("MetadataTypedefAttribute"), campos.next()) {
                        (true, Some(f)) if nivel < 8 => tipo_w(ix, &f.ty(), nivel + 1).clase(),
                        _ => "s",
                    }
                }
            });
            // Una interfaz se maneja siempre por puntero.
            if clase == "p" && ix.get(&n.namespace, &n.name).next().is_some_and(|d| d.category() == TypeCategory::Interface) {
                return T::Ptr(Box::new(T::Base(corto, "s")));
            }
            T::Base(corto, clase)
        }
        _ => b("void *", "p"),
    }
}

/// Los metadatos marcan los parámetros de solo lectura con un atributo, no en el tipo.
fn constante(t: T) -> T {
    match t {
        T::Ptr(x) if !matches!(*x, T::Const(_)) => T::Ptr(Box::new(T::Const(x))),
        T::Base(n, c) => T::Base(match n.as_str() { "LPWSTR" => "LPCWSTR".into(), "LPSTR" => "LPCSTR".into(), _ => n }, c),
        t => t,
    }
}

fn de_winmd(rutas: &[String]) -> Tabla {
    let ix = Index::new(rutas.iter().map(|r| windows_metadata::reader::File::read(r).expect("no se puede leer el .winmd")).collect());
    let mut t = Tabla::new();
    for i in ix.items() {
        let Item::Fn(m) = i else { continue };
        let Some(mapa) = m.impl_map() else { continue };
        let s = m.signature(&[]);
        let mut nombres = vec![String::new(); s.types.len()];
        let mut lectura = vec![false; s.types.len()];
        for p in m.params() {
            if let Some(n) = usize::from(p.sequence()).checked_sub(1).and_then(|k| nombres.get_mut(k)) {
                *n = p.name().replace([' ', ':'], "_");
                lectura[usize::from(p.sequence()) - 1] = p.has_attribute("ConstAttribute");
            }
        }
        let f = Firma {
            biblioteca: mapa.import_scope().name().to_string(),
            retorno: tipo_w(&ix, &s.return_type, 0),
            parametros: nombres
                .into_iter()
                .zip(s.types.iter().zip(lectura).map(|(x, c)| {
                    let t = tipo_w(&ix, x, 0);
                    if c { constante(t) } else { t }
                }))
                .collect(),
            variadica: s.flags.contains(windows_metadata::MethodCallAttributes::VARARG),
            no_retorna: m.has_attribute("DoesNotReturnAttribute"),
        };
        // Algunas funciones se declaran una vez por arquitectura y el índice no tiene orden: se elige siempre la misma.
        let clave = |f: &Firma| format!("{f:?}");
        let e = t.entry(mapa.import_name().to_string()).or_insert_with(|| f.clone());
        if clave(&f) < clave(e) {
            *e = f;
        }
    }
    t
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if let [m, musl, salida] = &a[..] && m == "libre" {
        let (posix, win) = libre(musl);
        return escribir(posix, win, salida);
    }
    let [winmd @ .., salida] = &a[..] else { panic!("uso: generar_prototipos <.winmd>... <salida> | libre <musl> <salida>") };
    eprintln!("glibc");
    let c = preprocesar("cc", &["-D_GNU_SOURCE", "-O2", "-U_FORTIFY_SOURCE", "-D_FORTIFY_SOURCE=2"], POSIX) + INTERNAS;
    let mut posix = de_c(&c, true, "", false);
    // glibc anterior a la 2.38 exporta las mismas funciones con otro prefijo.
    let previas: Vec<_> = posix.iter().filter_map(|(n, f)| Some((format!("__isoc99_{}", n.strip_prefix("__isoc23_")?), f.clone()))).collect();
    posix.extend(previas);
    eprintln!("MinGW-w64");
    let c = preprocesar("x86_64-w64-mingw32-gcc", &["-D_GNU_SOURCE", "-DMINGW_HAS_SECURE_API=1"], CRT) + INTERNAS_CRT;
    let crt = de_c(&c, false, "msvcrt.dll", false);
    eprintln!("metadatos");
    let mut win = de_winmd(winmd);
    let n = win.len();
    for (k, f) in crt {
        if !k.starts_with("__mingw") && !k.starts_with("__builtin") {
            win.entry(k).or_insert(f);
        }
    }
    eprintln!("POSIX {}, Windows {n}, CRT {}", posix.len(), win.len() - n);
    escribir(posix, win, salida);
}

fn escribir(posix: Tabla, win: Tabla, salida: &str) {
    let mut tipos: BTreeMap<(String, &str), usize> = BTreeMap::new();
    let mut bibs: BTreeMap<String, usize> = BTreeMap::new();
    for f in posix.values().chain(win.values()) {
        for t in std::iter::once(&f.retorno).chain(f.parametros.iter().map(|p| &p.1)) {
            tipos.insert((t.texto(""), t.clase()), 0);
        }
        if !f.biblioteca.is_empty() {
            bibs.insert(f.biblioteca.clone(), 0);
        }
    }
    let mut s = String::new();
    for (i, ((t, c), n)) in tipos.iter_mut().enumerate() {
        *n = i;
        s += &format!("T\t{c}\t{t}\n");
    }
    for (i, (b, n)) in bibs.iter_mut().enumerate() {
        *n = i + 1;
        s += &format!("L\t{b}\n");
    }
    for (clave, tabla) in [("P", &posix), ("W", &win)] {
        for (nombre, f) in tabla {
            let id = |t: &T| tipos[&(t.texto(""), t.clase())];
            let marcas = match (f.variadica, f.no_retorna) {
                (true, true) => "vn",
                (true, false) => "v",
                (false, true) => "n",
                _ => "-",
            };
            s += &format!("{clave}\t{nombre}\t{marcas} {} {}", bibs.get(&f.biblioteca).copied().unwrap_or(0), id(&f.retorno));
            for (n, t) in &f.parametros {
                s += &format!(" {}:{n}", id(t));
            }
            s.push('\n');
        }
    }
    let mut z = flate2::write::DeflateEncoder::new(vec![], flate2::Compression::best());
    z.write_all(s.as_bytes()).unwrap();
    let z = z.finish().unwrap();
    eprintln!("{} tipos, {} KB de texto, {} KB comprimidos", tipos.len(), s.len() / 1024, z.len() / 1024);
    std::fs::write(salida, z).unwrap();
}
