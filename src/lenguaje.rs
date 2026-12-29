//! Estima el lenguaje de origen de un ejecutable nativo por lo que dejan su compilador y sus bibliotecas:
//! firmas con estructura comprobable, secciones, símbolos e importaciones. Un texto suelto no basta: un programa
//! que hable de PyInstaller (Leviathan, por ejemplo) también lo contiene.
//! Es una heurística: las huellas se pueden borrar o falsificar.
use goblin::{mach::Mach, Object};
use memchr::memmem;
use std::collections::BTreeSet;

pub const PYINSTALLER: &str = "Python empaquetado (PyInstaller)";
pub const JAR: &str = "Java empaquetado (JAR incrustado)";
pub const BUNDLE: &str = ".NET empaquetado";

#[derive(Debug)]
pub struct Deteccion {
    pub lenguaje: &'static str,
    pub pistas: Vec<String>,
}

/// Lo que declara el ejecutable.
#[derive(Default)]
pub struct Vista {
    pub pe: bool,
    pub secciones: Vec<(String, std::ops::Range<usize>)>,
    pub simbolos: BTreeSet<String>,
    pub bibliotecas: BTreeSet<String>,
}
impl Vista {
    pub fn nueva(b: &[u8]) -> Self {
        let mut v = Vista::default();
        match Object::parse(b) {
            Ok(Object::Elf(e)) => {
                for s in &e.section_headers {
                    let r = if s.sh_type == goblin::elf::section_header::SHT_NOBITS { 0..0 } else { rango(s.sh_offset, s.sh_size) };
                    v.secciones.push((e.shdr_strtab.get_at(s.sh_name).unwrap_or("").into(), r));
                }
                v.simbolos.extend(e.syms.iter().filter_map(|s| e.strtab.get_at(s.st_name)).chain(e.dynsyms.iter().filter_map(|s| e.dynstrtab.get_at(s.st_name))).map(String::from));
                v.bibliotecas.extend(e.libraries.iter().map(|l| l.to_string()));
            }
            Ok(Object::PE(p)) => {
                v.pe = true;
                v.secciones.extend(p.sections.iter().map(|s| (s.name().unwrap_or("").to_string(), rango(s.pointer_to_raw_data.into(), s.size_of_raw_data.into()))));
                v.simbolos.extend(p.imports.iter().map(|i| i.name.to_string()).chain(p.exports.iter().filter_map(|e| e.name.map(String::from))));
                v.bibliotecas.extend(p.libraries.iter().map(|l| l.to_string()));
            }
            Ok(Object::Mach(m)) => {
                let (m, base) = match m {
                    Mach::Binary(m) => (Some(m), 0),
                    // Todas las mitades de un universal salen del mismo código fuente.
                    Mach::Fat(f) => (
                        f.get(0).ok().and_then(|a| match a { goblin::mach::SingleArch::MachO(m) => Some(m), _ => None }),
                        f.arches().ok().and_then(|a| a.first().map(|a| a.offset as u64)).unwrap_or(0),
                    ),
                };
                if let Some(m) = m {
                    for (s, _) in m.segments.sections().flatten().flatten() {
                        v.secciones.push((s.name().unwrap_or("").into(), rango(base + u64::from(s.offset), s.size)));
                    }
                    v.simbolos.extend(m.symbols().flatten().map(|(n, _)| n.strip_prefix('_').unwrap_or(n).to_string()));
                    v.bibliotecas.extend(m.libs.iter().map(|l| l.to_string()));
                }
            }
            _ => {
                use object::{Object as _, ObjectSection, ObjectSymbol};
                if let Some(f) = crate::identificar::objeto_coff(b).and_then(|_| object::File::parse(b).ok()) {
                    v.pe = true;
                    v.secciones.extend(f.sections().map(|s| (s.name().unwrap_or("").to_string(), s.file_range().map_or(0..0, |r| rango(r.0, r.1)))));
                    v.simbolos.extend(f.symbols().filter_map(|s| s.name().ok().map(String::from)));
                }
            }
        }
        v.simbolos.remove("");
        v
    }
    pub fn seccion<'b>(&self, b: &'b [u8], n: &str) -> Option<&'b [u8]> {
        self.secciones.iter().find(|s| s.0 == n).and_then(|s| b.get(s.1.clone()))
    }
    fn simbolo(&self, prefijo: &str) -> Option<&str> {
        self.simbolos.range(prefijo.to_string()..).next().map(String::as_str).filter(|s| s.starts_with(prefijo))
    }
    fn biblioteca(&self, parte: &str) -> Option<&str> {
        self.bibliotecas.iter().map(String::as_str).find(|l| l.to_ascii_lowercase().contains(parte))
    }
}
fn rango(o: u64, n: u64) -> std::ops::Range<usize> {
    o as usize..o.saturating_add(n) as usize
}

fn be32(b: &[u8], i: usize) -> Option<usize> {
    Some(u32::from_be_bytes(b.get(i..i + 4)?.try_into().ok()?) as usize)
}
fn le(b: &[u8], i: usize, n: usize) -> Option<usize> {
    Some(b.get(i..i.checked_add(n)?)?.iter().rev().fold(0, |a, x| a << 8 | *x as usize))
}

/// El archivo de PyInstaller acaba en una marca con sus medidas y la versión de Python.
fn pyinstaller(b: &[u8]) -> Option<String> {
    memmem::rfind_iter(b, b"MEI\x0c\x0b\x0a\x0b\x0e").take(64).find_map(|i| {
        let (n, toc, largo, v) = (be32(b, i + 8)?, be32(b, i + 12)?, be32(b, i + 16)?, be32(b, i + 20)?);
        // El archivo termina con la marca, de 24 bytes en versiones antiguas y 88 en las demás.
        let cabe = n >= 24 && n <= i + 88 && toc.checked_add(largo)? <= n;
        let v = if v >= 100 { (v / 100, v % 100) } else { (v / 10, v % 10) };
        (cabe && (2..=3).contains(&v.0)).then(|| format!("archivo de PyInstaller para Python {}.{}", v.0, v.1))
    })
}
/// Un ZIP pegado al final del ejecutable, con manifiesto de Java en su índice.
fn jar(b: &[u8]) -> Option<String> {
    let cola = b.len().saturating_sub(66_000);
    let i = cola + memmem::rfind(&b[cola..], b"PK\x05\x06")?;
    let indice = b.get(i.checked_sub(le(b, i + 12, 4)?)?..i)?;
    (indice.starts_with(b"PK\x01\x02") && memmem::find(indice, b"META-INF/MANIFEST.MF").is_some()).then(|| "JAR al final del archivo".into())
}
/// El lanzador de .NET guarda, delante de una firma fija, dónde empieza el paquete; cero si no lo lleva dentro.
fn bundle(b: &[u8]) -> Option<String> {
    const FIRMA: [u8; 32] = [
        0x8b, 0x12, 0x02, 0xb9, 0x6a, 0x61, 0x20, 0x38, 0x72, 0x7b, 0x93, 0x02, 0x14, 0xd7, 0xa0, 0x32, 0x13, 0xf5, 0xb9, 0xe6, 0xef, 0xae, 0x33, 0x18, 0xee, 0x3b, 0x2d, 0xce, 0x24, 0xb3, 0x6a, 0xae,
    ];
    memmem::find_iter(b, &FIRMA).find_map(|i| {
        let d = le(b, i.checked_sub(8)?, 8)?;
        (d > 0 && (1..100).contains(&le(b, d, 4)?)).then(|| "paquete de archivo único de .NET".into())
    })
}
fn go(b: &[u8], v: &Vista) -> Option<String> {
    if let Some(s) = v.secciones.iter().map(|s| &s.0).find(|s| [".go.buildinfo", ".gopclntab", "__go_buildinfo", "__gopclntab"].contains(&s.as_str())) {
        return Some(format!("sección {s}"));
    }
    // En Windows no hay sección propia: la marca va alineada a 16 y la siguen el tamaño de puntero y unas banderas.
    memmem::find_iter(b, b"\xff Go buildinf:").any(|i| i % 16 == 0 && b.get(i + 14).is_some_and(|p| [0, 4, 8].contains(p)) && b.get(i + 15).is_some_and(|f| *f < 4)).then(|| "información de compilación de Go".into())
}
fn rust(b: &[u8]) -> Option<String> {
    memmem::find_iter(b, b"/rustc/").find_map(|i| {
        let h = b.get(i + 7..i + 48)?;
        (h[40] == b'/' && h[..40].iter().all(u8::is_ascii_hexdigit)).then(|| format!("rutas de rustc {}", String::from_utf8_lossy(&h[..9])))
    })
}
/// Texto que solo tiene sentido dentro de una sección concreta, o en un ejecutable de Windows.
fn dice(b: &[u8], t: &str) -> Option<String> {
    memmem::find(b, t.as_bytes()).map(|_| format!("«{t}»"))
}

enum H {
    Simbolo(&'static str),
    Biblioteca(&'static str),
    Seccion(&'static str),
}
use H::*;
/// De más a menos específico: un programa en Rust o Go también usa la biblioteca de C.
const HUELLAS: &[(&str, &[H])] = &[
    ("Java compilado (GraalVM Native Image)", &[Simbolo("graal_create_isolate"), Seccion(".svm_heap"), Seccion("__svm_heap")]),
    ("Kotlin (Kotlin/Native)", &[Simbolo("Konan_main"), Simbolo("kfun:")]),
    ("Swift", &[Biblioteca("swiftcore"), Seccion("__swift5_typeref"), Seccion("swift5_typeref"), Seccion(".sw5tyrf")]),
    ("Rust", &[Simbolo("rust_eh_personality"), Simbolo("rust_begin_unwind"), Simbolo("__rust_alloc")]),
    ("Zig", &[Simbolo("__zig_"), Simbolo("builtin.default_panic")]),
    ("Nim", &[Simbolo("NimMain"), Simbolo("nimGC_")]),
    ("D", &[Simbolo("_d_run_main"), Simbolo("_Dmain"), Biblioteca("phobos"), Biblioteca("druntime")]),
    ("Haskell", &[Simbolo("hs_main"), Simbolo("stg_ap_"), Biblioteca("libhsbase"), Biblioteca("libhsrts")]),
    ("OCaml", &[Simbolo("caml_startup"), Simbolo("caml_main")]),
    ("Crystal", &[Simbolo("__crystal_main")]),
    ("Fortran", &[Simbolo("_gfortran_"), Biblioteca("libgfortran"), Biblioteca("libifcore")]),
    ("Ada", &[Simbolo("__gnat_"), Biblioteca("libgnat")]),
    ("COBOL", &[Simbolo("cob_init"), Biblioteca("libcob")]),
    ("Visual Basic 6 o 5", &[Biblioteca("msvbvm")]),
    ("Free Pascal", &[Simbolo("FPC_"), Simbolo("fpc_"), Seccion("fpc.resources")]),
    ("Objective-C", &[Seccion("__objc_classlist"), Simbolo("objc_msgSend")]),
    ("C++", &[
        Simbolo("__gxx_personality_v0"), Simbolo("__CxxFrameHandler"), Simbolo("_CxxThrowException"), Simbolo("_ZNSt"), Simbolo("_ZSt"), Simbolo("_ZNKSt"), Simbolo("_ZTV"),
        Biblioteca("libstdc++"), Biblioteca("libc++"), Biblioteca("msvcp"),
    ]),
    ("C", &[
        Simbolo("__libc_start_main"), Simbolo("__mingw_"), Biblioteca("msvcrt"), Biblioteca("vcruntime"), Biblioteca("api-ms-win-crt"), Biblioteca("ucrtbase"),
        Biblioteca("libc.so"), Biblioteca("libc.musl"), Biblioteca("libsystem"), Seccion(".comment"),
    ]),
];

/// Candidatos en orden de preferencia; vacío si no hay huellas.
pub fn detectar(b: &[u8], v: &Vista) -> Vec<Deteccion> {
    let mut r: Vec<Deteccion> = vec![];
    let mut pon = |lenguaje: &'static str, pistas: Vec<String>| {
        if !pistas.is_empty() {
            match r.iter_mut().find(|d| d.lenguaje == lenguaje) {
                Some(d) => d.pistas.extend(pistas),
                None => r.push(Deteccion { lenguaje, pistas }),
            }
        }
    };
    pon(PYINSTALLER, pyinstaller(b).into_iter().collect());
    pon(JAR, jar(b).into_iter().collect());
    pon(BUNDLE, bundle(b).into_iter().collect());
    pon("Go", go(b, v).into_iter().collect());
    pon("Rust", rust(b).into_iter().collect());
    // Electron es Chromium con Node: exporta la interfaz de complementos de Node.
    if v.simbolo("napi_create_function").is_some() {
        pon("JavaScript (Electron)", dice(b, "ELECTRON_RUN_AS_NODE").filter(|_| memmem::find(b, b"electron.asar").is_some() || memmem::find(b, b"app.asar").is_some()).into_iter().collect());
        pon("C++ (con un motor de JavaScript dentro)", vec!["interfaz de complementos de Node.js".into()]);
    }
    if v.pe && v.seccion(b, ".rsrc").is_some_and(|r| memmem::find(r, b"P\0A\0C\0K\0A\0G\0E\0I\0N\0F\0O\0").is_some()) {
        // Free Pascal con Lazarus imita los recursos de Delphi, pero deja su nombre.
        pon(if dice(b, "FPC ").is_some() { "Free Pascal" } else { "Delphi" }, vec!["recurso PACKAGEINFO".into()]);
    }
    for (lenguaje, hs) in HUELLAS {
        let pistas = hs.iter().filter_map(|h| match h {
            Simbolo(s) => v.simbolo(s).map(|s| format!("símbolo {}", s.chars().take(60).collect::<String>())),
            Biblioteca(l) => v.biblioteca(l).map(|l| format!("biblioteca {l}")),
            Seccion(n) => v.secciones.iter().any(|s| s.0 == *n).then(|| format!("sección {n}")),
        }).take(4).collect();
        pon(lenguaje, pistas);
    }
    // Sin símbolos ni bibliotecas (enlazado estático) quedan los nombres de los tipos de la biblioteca estándar.
    let tipos = if v.pe { &[".?AVexception@std@@", ".?AVtype_info@@", "St9exception"][..] } else { &["St9exception", "St9type_info", "St9bad_alloc"] };
    if let Some(p) = tipos.iter().find_map(|t| memmem::find(b, format!("{t}\0").as_bytes()).map(|_| format!("tipo {t}"))) {
        let i = r.iter().position(|d| d.lenguaje == "C").unwrap_or(r.len());
        if !r.iter().any(|d| d.lenguaje == "C++") {
            r.insert(i, Deteccion { lenguaje: "C++", pistas: vec![p] });
        }
    }
    r
}

/// Compresor o protector, por las secciones que crea o por su marca en la cabecera.
pub fn proteccion(b: &[u8], v: &Vista) -> Option<&'static str> {
    const SECCIONES: &[(&str, &str)] = &[
        ("UPX0", "UPX"), (".vmp0", "VMProtect"), (".vmp1", "VMProtect"), (".themida", "Themida"), (".winlice", "WinLicense"), (".aspack", "ASPack"), (".petite", "Petite"),
        (".MPRESS1", "MPRESS"), ("MPRESS1", "MPRESS"), (".enigma1", "Enigma Protector"), ("PEC2", "PECompact"), (".nsp0", "NsPack"),
    ];
    // UPX deja su marca justo detrás de la cabecera, aunque se cambien los nombres de las secciones.
    if memmem::find(&b[..b.len().min(4096)], b"UPX!").is_some() {
        return Some("UPX");
    }
    SECCIONES.iter().find(|(n, _)| v.pe && v.secciones.iter().any(|s| s.0 == *n)).map(|s| s.1)
}

/// Versión escrita detrás de `marca`: solo cuenta si la sigue un número.
fn version(b: &[u8], marca: &str) -> Option<String> {
    memmem::find_iter(b, marca.as_bytes()).take(1000).find_map(|i| {
        let t: String = b[i..].iter().take(60).take_while(|c| (32..127).contains(*c)).map(|c| *c as char).collect();
        let r = &t[marca.len()..];
        let r = if marca.ends_with('(') { r.split_once(") ")?.1 } else { r };
        r.starts_with(|c: char| c.is_ascii_digit()).then(|| t.trim().to_string())
    })
}

pub fn compilador(b: &[u8], v: &Vista, leng: &str) -> Option<String> {
    // En ELF los compiladores firman en `.comment`; en el resto no hay un lugar fijo.
    let donde = v.seccion(b, ".comment").unwrap_or(if v.pe || leng == "Rust" { b } else { &[] });
    Some(match leng {
        "Go" => memmem::find_iter(b, b"go1.").take(1000).find_map(|i| {
            let v: String = b[i + 2..].iter().take(12).take_while(|c| c.is_ascii_digit() || **c == b'.').map(|c| *c as char).collect();
            (v.len() >= 4).then(|| format!("Go {}", v.trim_end_matches('.')))
        }).unwrap_or_else(|| "Go".into()),
        "Rust" => version(donde, "rustc version ").unwrap_or_else(|| "rustc".into()),
        "Delphi" => version(b, "Embarcadero Delphi for ").unwrap_or_else(|| "Delphi".into()),
        "Free Pascal" => version(b, "FPC ").unwrap_or_else(|| "Free Pascal".into()),
        // Clang primero: sus programas de Linux llevan también la marca de GCC de la biblioteca C.
        _ => version(donde, "clang version ").or_else(|| version(donde, "GCC: (").map(|t| t.replacen("GCC: ", "GCC ", 1)))?,
    })
}

/// Nombre para la ficha. Un programa mixto lo dice: no se sabe cuál de los dos lenguajes pesa más.
pub fn nombre(d: &[Deteccion]) -> Option<String> {
    let p = d.first()?;
    Some(match d.iter().find(|x| x.lenguaje == "C++") {
        Some(_) if ["Rust", "Go", "Swift", "Fortran", "Objective-C"].contains(&p.lenguaje) => format!("{} y C++", p.lenguaje),
        _ => p.lenguaje.into(),
    })
}

#[cfg(test)]
mod pruebas {
    use super::*;

    /// Los textos que nombran a otra herramienta no hacen que el programa sea suyo.
    #[test]
    fn hablar_de_algo_no_es_serlo() {
        let mut b = b"\x7fELF".to_vec();
        b.resize(8192, 0);
        b.extend(b"PyInstaller _MEIPASS MEI\x0c\x0b\x0a\x0b\x0e\0\0\0\0 UPX! UPX0 META-INF/MANIFEST.MF launch4j \xff Go buildinf: DOTNET_BUNDLE_EXTRACT_BASE_DIR /rustc/ Embarcadero Delphi zig_zag_scan");
        let v = Vista { simbolos: ["zig_zag_scan".to_string()].into(), ..Vista::default() };
        assert!(detectar(&b, &v).is_empty(), "{:?}", detectar(&b, &v));
        assert_eq!(proteccion(&b, &v), None);
    }
    #[test]
    fn pyinstaller_con_medidas() {
        let mut b = vec![7u8; 1000];
        b.extend(b"MEI\x0c\x0b\x0a\x0b\x0e");
        for n in [588u32, 100, 400, 311] {
            b.extend(n.to_be_bytes());
        }
        b.resize(1088, 0);
        assert_eq!(detectar(&b, &Vista::default())[0].pistas, ["archivo de PyInstaller para Python 3.11"]);
        // Medidas imposibles.
        b[1008..1012].copy_from_slice(&u32::MAX.to_be_bytes());
        assert!(detectar(&b, &Vista::default()).is_empty());
    }
}
