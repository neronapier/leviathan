//! Código máquina sin formato (firmware, volcados de memoria): nada en él dice qué procesador es ni dónde se carga,
//! así que lo indica quien lo abre. Se envuelve en un ELF mínimo para seguir el mismo camino que un programa.
use anyhow::{bail, ensure, Result};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Maquina {
    X86_64,
    X86,
    Arm64,
    Riscv64,
    Riscv32,
    Arm32,
    Thumb,
    Mips32,
    Mips32el,
    Mips64,
    Mips64el,
    Ppc32,
    Ppc64,
    Ppc64le,
    Sparc32,
    Sparc64,
    M68k,
}
impl Maquina {
    pub const TODAS: [Maquina; 17] = [Maquina::X86_64, Maquina::X86, Maquina::Arm64, Maquina::Riscv64, Maquina::Riscv32, Maquina::Arm32, Maquina::Thumb, Maquina::Mips32, Maquina::Mips32el, Maquina::Mips64, Maquina::Mips64el, Maquina::Ppc32, Maquina::Ppc64, Maquina::Ppc64le, Maquina::Sparc32, Maquina::Sparc64, Maquina::M68k];
    pub fn nombre(self) -> &'static str {
        match self {
            Maquina::X86_64 => "x86-64",
            Maquina::X86 => "x86",
            Maquina::Arm64 => "ARM64",
            Maquina::Riscv64 => "RISC-V de 64 bits",
            Maquina::Riscv32 => "RISC-V de 32 bits",
            Maquina::Arm32 => "ARM de 32 bits",
            Maquina::Thumb => "ARM de 32 bits (Thumb)",
            Maquina::Mips32 => "MIPS de 32 bits, big endian",
            Maquina::Mips32el => "MIPS de 32 bits",
            Maquina::Mips64 => "MIPS de 64 bits, big endian",
            Maquina::Mips64el => "MIPS de 64 bits",
            Maquina::Ppc32 => "PowerPC de 32 bits",
            Maquina::Ppc64 => "PowerPC de 64 bits, big endian",
            Maquina::Ppc64le => "PowerPC de 64 bits",
            Maquina::Sparc32 => "SPARC de 32 bits",
            Maquina::Sparc64 => "SPARC de 64 bits",
            Maquina::M68k => "Motorola 68000",
        }
    }
    /// Nombre corto para la línea de órdenes.
    pub fn clave(self) -> &'static str {
        match self {
            Maquina::X86_64 => "x86-64",
            Maquina::X86 => "x86",
            Maquina::Arm64 => "arm64",
            Maquina::Riscv64 => "riscv64",
            Maquina::Riscv32 => "riscv32",
            Maquina::Arm32 => "arm32",
            Maquina::Thumb => "thumb",
            Maquina::Mips32 => "mips32",
            Maquina::Mips32el => "mips32el",
            Maquina::Mips64 => "mips64",
            Maquina::Mips64el => "mips64el",
            Maquina::Ppc32 => "ppc32",
            Maquina::Ppc64 => "ppc64",
            Maquina::Ppc64le => "ppc64le",
            Maquina::Sparc32 => "sparc32",
            Maquina::Sparc64 => "sparc64",
            Maquina::M68k => "m68k",
        }
    }
    /// Número de máquina y marcas de la cabecera ELF.
    fn cabecera(self) -> (u16, u32) {
        match self {
            Maquina::X86_64 => (62, 0),
            Maquina::X86 => (3, 0),
            Maquina::Arm64 => (183, 0),
            // Instrucciones comprimidas y `double` en registros, lo corriente en Linux.
            Maquina::Riscv64 | Maquina::Riscv32 => (243, 5),
            // EABI 5 con los reales en registros enteros, como en los microcontroladores.
            Maquina::Arm32 | Maquina::Thumb => (40, 0x0500_0200),
            // Versión 2 del conjunto, y en 32 bits el convenio o32.
            Maquina::Mips32 | Maquina::Mips32el => (8, 0x7000_1000),
            Maquina::Mips64 | Maquina::Mips64el => (8, 0x8000_0000),
            Maquina::Ppc32 => (20, 0),
            // ELFv2.
            Maquina::Ppc64 | Maquina::Ppc64le => (21, 2),
            Maquina::Sparc32 => (2, 0),
            Maquina::Sparc64 => (43, 0),
            Maquina::M68k => (4, 0),
        }
    }
    fn es64(self) -> bool {
        !matches!(self, Maquina::X86 | Maquina::Riscv32 | Maquina::Arm32 | Maquina::Thumb | Maquina::Mips32 | Maquina::Mips32el | Maquina::Ppc32 | Maquina::Sparc32 | Maquina::M68k)
    }
    /// ¿Va primero en memoria el byte de más peso?
    fn mayor(self) -> bool {
        matches!(self, Maquina::Mips32 | Maquina::Mips64 | Maquina::Ppc32 | Maquina::Ppc64 | Maquina::Sparc32 | Maquina::Sparc64 | Maquina::M68k)
    }
    /// Múltiplo en el que empieza toda instrucción.
    fn alineacion(self) -> u64 {
        match self {
            Maquina::X86_64 | Maquina::X86 => 1,
            Maquina::Arm64 | Maquina::Arm32 | Maquina::Mips32 | Maquina::Mips32el | Maquina::Mips64 | Maquina::Mips64el | Maquina::Ppc32 | Maquina::Ppc64 | Maquina::Ppc64le | Maquina::Sparc32 | Maquina::Sparc64 => 4,
            Maquina::Riscv64 | Maquina::Riscv32 | Maquina::Thumb | Maquina::M68k => 2,
        }
    }
}
impl std::str::FromStr for Maquina {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        Self::TODAS.into_iter().find(|m| m.clave().eq_ignore_ascii_case(s)).ok_or_else(|| format!("se admite {}", Self::TODAS.map(Self::clave).join(", ")))
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Bruto {
    pub maquina: Maquina,
    /// Dirección que ocupa el primer byte.
    pub base: u64,
    pub entrada: u64,
}

/// Dirección escrita en hexadecimal, con o sin «0x».
pub fn direccion(t: &str) -> Result<u64, String> {
    let t = t.trim().replace('_', "");
    u64::from_str_radix(t.strip_prefix("0x").or(t.strip_prefix("0X")).unwrap_or(&t), 16).map_err(|_| format!("«{t}» no es una dirección hexadecimal"))
}

pub fn envolver(b: &[u8], x: Bruto) -> Result<Vec<u8>> {
    let ancho = if x.maquina.es64() { 1u64 << 48 } else { 1 << 32 };
    ensure!(!b.is_empty(), "el archivo está vacío");
    let Some(fin) = x.base.checked_add(b.len() as u64).filter(|f| *f <= ancho) else {
        bail!("el archivo no cabe a partir de 0x{:x} en {}", x.base, x.maquina.nombre());
    };
    ensure!((x.base..fin).contains(&x.entrada), "la entrada 0x{:x} queda fuera del archivo", x.entrada);
    let n = x.maquina.alineacion();
    ensure!(x.base % n == 0 && x.entrada % n == 0, "en {} las direcciones de código son múltiplos de {n}", x.maquina.nombre());
    // En ARM, el bit 0 de la entrada elige Thumb.
    let entrada = x.entrada | u64::from(x.maquina == Maquina::Thumb);
    // El desplazamiento y la dirección deben coincidir dentro de la página.
    let inicio = 0x1000 + x.base % 0x1000;
    let n = b.len() as u64;
    let mut v = b"\x7fELF".to_vec();
    let (es64, mayor) = (x.maquina.es64(), x.maquina.mayor());
    v.extend([1 + u8::from(es64), 1 + u8::from(mayor), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let mut pon = |bytes: usize, xs: &[u64]| for x in xs {
        if mayor { v.extend(&x.to_be_bytes()[8 - bytes..]) } else { v.extend(&x.to_le_bytes()[..bytes]) }
    };
    let (maquina, marcas) = x.maquina.cabecera();
    let p = if es64 { 8 } else { 4 };
    pon(2, &[2, maquina.into()]);
    pon(4, &[1]);
    pon(p, &[entrada, if es64 { 64 } else { 52 }, 0]);
    pon(4, &[marcas.into()]);
    pon(2, if es64 { &[64, 56, 1, 0, 0, 0] } else { &[52, 32, 1, 0, 0, 0] });
    if es64 { pon(4, &[1, 7]) } else { pon(4, &[1]) }
    pon(p, &[inicio, x.base, x.base, n, n]);
    if !es64 { pon(4, &[7]) }
    pon(p, &[0x1000]);
    v.resize(inicio as usize, 0);
    v.extend(b);
    Ok(v)
}

#[cfg(test)]
mod pruebas {
    use super::*;

    #[test]
    fn se_carga_donde_se_pide() {
        // Cada función devuelve su argumento más uno; la segunda la llama la primera en x86-64.
        let casos: [(Maquina, &[u8]); 17] = [
            (Maquina::X86_64, &[0x8d, 0x47, 0x01, 0xc3]),
            (Maquina::X86, &[0x8b, 0x44, 0x24, 0x04, 0x40, 0xc3]),
            (Maquina::Arm64, &[0x00, 0x04, 0x00, 0x11, 0xc0, 0x03, 0x5f, 0xd6]),
            (Maquina::Riscv64, &[0x05, 0x25, 0x82, 0x80]),
            (Maquina::Riscv32, &[0x05, 0x05, 0x82, 0x80]),
            (Maquina::Arm32, &[0x01, 0x00, 0x80, 0xe2, 0x1e, 0xff, 0x2f, 0xe1]),
            (Maquina::Thumb, &[0x40, 0x1c, 0x70, 0x47]),
            (Maquina::Mips32, &[0x03, 0xe0, 0x00, 0x08, 0x24, 0x82, 0x00, 0x01]),
            (Maquina::Mips32el, &[0x08, 0x00, 0xe0, 0x03, 0x01, 0x00, 0x82, 0x24]),
            (Maquina::Mips64, &[0x03, 0xe0, 0x00, 0x08, 0x24, 0x82, 0x00, 0x01]),
            (Maquina::Mips64el, &[0x08, 0x00, 0xe0, 0x03, 0x01, 0x00, 0x82, 0x24]),
            (Maquina::Ppc32, &[0x38, 0x63, 0x00, 0x01, 0x4e, 0x80, 0x00, 0x20]),
            (Maquina::Ppc64, &[0x38, 0x63, 0x00, 0x01, 0x4e, 0x80, 0x00, 0x20]),
            (Maquina::Ppc64le, &[0x01, 0x00, 0x63, 0x38, 0x20, 0x00, 0x80, 0x4e]),
            (Maquina::Sparc32, &[0x81, 0xc3, 0xe0, 0x08, 0x90, 0x02, 0x20, 0x01]),
            (Maquina::Sparc64, &[0x81, 0xc3, 0xe0, 0x08, 0x90, 0x02, 0x20, 0x01]),
            (Maquina::M68k, &[0x20, 0x2f, 0x00, 0x04, 0x52, 0x80, 0x4e, 0x75]),
        ];
        for (maquina, b) in casos {
            for base in [0x1000, 0x7c00, 0x8000_0010] {
                let e = envolver(b, Bruto { maquina, base, entrada: base }).unwrap();
                let bin = lev_binario::cargar(&e).unwrap();
                assert!(bin.funciones.iter().any(|f| f.dir == base | u64::from(maquina == Maquina::Thumb)), "{maquina:?} {base:x}");
            }
        }
    }
    #[test]
    fn datos_imposibles() {
        let x = |maquina, base, entrada| envolver(&[0; 16], Bruto { maquina, base, entrada }).is_err();
        assert!(x(Maquina::X86, 0xffff_fff8, 0xffff_fff8));
        assert!(x(Maquina::X86_64, u64::MAX, u64::MAX));
        assert!(x(Maquina::X86_64, 0x1000, 0x1010));
        assert!(x(Maquina::Arm64, 0x1002, 0x1002));
        assert!(x(Maquina::Riscv64, 0x1001, 0x1001));
        assert!(Maquina::TODAS.into_iter().all(|m| m.clave().parse() == Ok(m)));
        assert!(envolver(&[], Bruto { maquina: Maquina::X86, base: 0, entrada: 0 }).is_err());
        assert_eq!(direccion("0x7C00"), Ok(0x7c00));
        assert!(direccion("hola").is_err());
    }
}
