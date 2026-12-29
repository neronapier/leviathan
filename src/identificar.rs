//! Identifica un archivo por su contenido, nunca por su extensión.
use anyhow::{Context, Result};
use goblin::Object;
use serde::Serialize;
use std::path::Path;

#[derive(Serialize, Clone, PartialEq, Debug)]
#[serde(rename_all = "snake_case")]
pub enum Clase {
    Nativo,
    Bytecode,
    Paquete,
    Desconocido,
}
#[derive(Serialize, Clone)]
pub struct Tipo {
    pub clase: Clase,
    pub formato: String,
    pub arquitectura: Option<String>,
    /// Motor que lo decompila, si no es código máquina.
    #[serde(skip)]
    pub motor: Option<&'static crate::motores::Motor>,
}
fn t(clase: Clase, formato: &str) -> Tipo {
    Tipo { clase, formato: formato.into(), arquitectura: None, motor: None }
}

pub fn identificar(ruta: &Path) -> Result<Tipo> {
    let b = std::fs::read(ruta).with_context(|| format!("no se pudo leer {}", ruta.display()))?;
    Ok(identificar_bytes(&b))
}

pub fn identificar_bytes(b: &[u8]) -> Tipo {
    let en = |i: usize, m: &[u8]| b.get(i..i + m.len()) == Some(m);
    if let Some((m, f)) = crate::motores::reconocer(b) {
        // Un ensamblado de .NET también declara un procesador.
        let arquitectura = if en(0, b"MZ") { nativo(b).and_then(|t| t.arquitectura) } else { None };
        return Tipo { clase: Clase::Bytecode, formato: f.into(), arquitectura, motor: Some(m) };
    }
    for (i, m, n) in [
        (0usize, &[0xd0u8, 0xcf, 0x11, 0xe0, 0xa1, 0xb1, 0x1a, 0xe1][..], "OLE compuesto (MSI u otro)"),
        (0, b"!<arch>\ndebian", "Paquete DEB"),
        (0, &[0xed, 0xab, 0xee, 0xdb], "Paquete RPM"),
        (0, b"xar!", "Paquete PKG (macOS)"),
        (0, b"HM3W", "Mapa de Warcraft III"),
        (0, b"MPQ\x1a", "MPQ"),
        (0, b"MPQ\x1b", "MPQ"),
        (0, b"MSCF", "Cabinet"),
        (0, b"PK\x03\x04", "ZIP (MSIX u otro)"),
        (0, b"7z\xbc\xaf\x27\x1c", "7-Zip"),
        (0, &[0x1f, 0x8b], "GZIP"),
        (0, b"\xfd7zXZ\0", "XZ"),
        (0, &[0x28, 0xb5, 0x2f, 0xfd], "Zstandard"),
        (257, b"ustar", "TAR"),
    ] {
        if en(i, m) {
            return t(Clase::Paquete, n);
        }
    }
    if b.len() > 512 && en(b.len() - 512, b"koly") {
        return t(Clase::Paquete, "Imagen DMG (macOS)");
    }
    nativo(b).unwrap_or_else(|| match crate::motores::reconocer_plugin(b) {
        Some((m, f)) => Tipo { clase: Clase::Bytecode, formato: f.into(), arquitectura: None, motor: Some(m) },
        None => t(Clase::Desconocido, "Desconocido"),
    })
}
/// Lo que sí se puede decir de un archivo que no se reconoce: qué parece y por qué no se abre. `true` si es un programa
/// cortado o dañado, no otra cosa.
pub fn parece(b: &[u8]) -> Option<(&'static str, &'static str, bool)> {
    let en = |i: usize| b.get(i..i + 4).map(|x| u32::from_le_bytes([x[0], x[1], x[2], x[3]]));
    if b.is_empty() { return Some(("Vacío", "el archivo está vacío", false)) }
    if b.starts_with(b"\x7fELF") { return Some(("ELF dañado", "empieza como un programa ELF, pero está cortado o dañado: sus tablas no están enteras", true)) }
    if b.starts_with(b"MZ") {
        let pe = en(0x3c).map(|x| x as usize);
        if pe.is_none_or(|p| p >= b.len()) || pe.and_then(en) == Some(0x4550) { return Some(("PE dañado", "empieza como un programa de Windows, pero está cortado o dañado: sus tablas no están enteras", true)) }
        return Some(("Programa de MS-DOS", "es un programa de MS-DOS de 16 bits, y todavía no se decompilan", false));
    }
    if matches!(en(0), Some(0xfeed_face | 0xfeed_facf | 0xcefa_edfe | 0xcffa_edfe | 0xbeba_feca)) { return Some(("Mach-O dañado", "empieza como un programa de macOS, pero está cortado o dañado: sus tablas no están enteras", true)) }
    let texto = std::str::from_utf8(&b[..b.len().min(1 << 16)]).map_or_else(|e| e.error_len().is_none() && e.valid_up_to() > 0, |_| true);
    if texto && !b[..b.len().min(1 << 16)].iter().any(|c| *c < 32 && !matches!(c, b'\n' | b'\r' | b'\t' | 12 | 27)) { return Some(("Texto", "es un archivo de texto, no un programa compilado", false)) }
    None
}
fn nativo(b: &[u8]) -> Option<Tipo> {
    Some(match Object::parse(b) {
        Ok(Object::PE(pe)) => {
            Tipo {
                clase: Clase::Nativo,
                formato: "PE".into(),
                arquitectura: Some(match pe.header.coff_header.machine {
                    0x8664 => "x86-64".into(),
                    0x14c => "x86".into(),
                    0xaa64 => "ARM64".into(),
                    0x1c0 | 0x1c2 | 0x1c4 => "ARM".into(),
                    m => format!("0x{m:x}"),
                }),
                motor: None,
            }
        }
        Ok(Object::Elf(e)) => Tipo {
            clase: Clase::Nativo,
            formato: "ELF".into(),
            arquitectura: Some(match e.header.e_machine {
                62 => "x86-64".into(),
                3 => "x86".into(),
                183 => "ARM64".into(),
                // `BE8` y las de orden mayor aún no se admiten.
                40 if e.little_endian => "ARM de 32 bits".into(),
                40 => "ARM de 32 bits, big endian".into(),
                243 => if e.is_64 { "RISC-V de 64 bits".into() } else { "RISC-V de 32 bits".into() },
                8 => format!("MIPS de {} bits{}", if e.is_64 { 64 } else { 32 }, if e.little_endian { "" } else { ", big endian" }),
                20 if e.little_endian => "PowerPC de 32 bits, little endian".into(),
                20 => "PowerPC de 32 bits".into(),
                21 => if e.little_endian { "PowerPC de 64 bits".into() } else { "PowerPC de 64 bits, big endian".into() },
                2 | 18 => "SPARC de 32 bits".into(),
                43 => "SPARC de 64 bits".into(),
                4 => "Motorola 68000".into(),
                22 => "s390x".into(),
                258 => "LoongArch".into(),
                m => format!("máquina {m}"),
            }),
            motor: None,
        },
        Ok(Object::Mach(goblin::mach::Mach::Binary(m))) => Tipo {
            clase: Clase::Nativo,
            formato: "Mach-O".into(),
            arquitectura: Some(match m.header.cputype {
                0x0100_0007 => "x86-64".into(),
                0x0100_000c => "ARM64".into(),
                c => format!("cpu 0x{c:x}"),
            }),
            motor: None,
        },
        Ok(Object::Mach(goblin::mach::Mach::Fat(_))) => t(Clase::Nativo, "Mach-O universal"),
        _ => Tipo { clase: Clase::Nativo, formato: "COFF".into(), arquitectura: Some(objeto_coff(b)?.into()), motor: None },
    })
}

/// Un objeto COFF no tiene firma: solo se acepta si todas sus tablas encajan en el archivo y contiene código.
/// Devuelve su arquitectura.
pub fn objeto_coff(b: &[u8]) -> Option<&'static str> {
    use object::{Object as _, ObjectSection, ObjectSymbol};
    let arq = |m: u16| Some(match m { 0x8664 => "x86-64", 0x14c => "x86", 0xaa64 => "ARM64", _ => return None });
    let u16en = |i: usize| b.get(i..i + 2).map(|x| u16::from_le_bytes([x[0], x[1]]));
    // La forma ampliada empieza por 0000 FFFF y lleva la máquina en el cuarto campo.
    let m = if b.starts_with(&[0, 0, 0xff, 0xff]) { arq(u16en(6)?)? } else { arq(u16en(0)?)? };
    let f = object::File::parse(b).ok().filter(|f| f.format() == object::BinaryFormat::Coff)?;
    let codigo = f.sections().any(|s| s.kind() == object::SectionKind::Text && s.size() > 0);
    let enteras = f.sections().all(|s| s.data().is_ok() && s.name().is_ok_and(|n| !n.is_empty() && n.chars().all(|c| !c.is_control())));
    (codigo && enteras && f.symbols().take(1000).all(|s| s.name().is_ok())).then_some(m)
}
