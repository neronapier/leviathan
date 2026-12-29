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
}
impl Maquina {
    pub const TODAS: [Maquina; 7] = [Maquina::X86_64, Maquina::X86, Maquina::Arm64, Maquina::Riscv64, Maquina::Riscv32, Maquina::Arm32, Maquina::Thumb];
    pub fn nombre(self) -> &'static str {
        match self {
            Maquina::X86_64 => "x86-64",
            Maquina::X86 => "x86",
            Maquina::Arm64 => "ARM64",
            Maquina::Riscv64 => "RISC-V de 64 bits",
            Maquina::Riscv32 => "RISC-V de 32 bits",
            Maquina::Arm32 => "ARM de 32 bits",
            Maquina::Thumb => "ARM de 32 bits (Thumb)",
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
        }
    }
    fn es64(self) -> bool {
        !matches!(self, Maquina::X86 | Maquina::Riscv32 | Maquina::Arm32 | Maquina::Thumb)
    }
    /// Múltiplo en el que empieza toda instrucción.
    fn alineacion(self) -> u64 {
        match self {
            Maquina::X86_64 | Maquina::X86 => 1,
            Maquina::Arm64 | Maquina::Arm32 => 4,
            Maquina::Riscv64 | Maquina::Riscv32 | Maquina::Thumb => 2,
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
    let c16 = |v: &mut Vec<u8>, xs: &[u16]| xs.iter().for_each(|x| v.extend(x.to_le_bytes()));
    let (maquina, marcas) = x.maquina.cabecera();
    if !x.maquina.es64() {
        v.extend([1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        c16(&mut v, &[2, maquina]);
        [1, entrada as u32, 52, 0, marcas].iter().for_each(|x| v.extend(x.to_le_bytes()));
        c16(&mut v, &[52, 32, 1, 0, 0, 0]);
        [1, inicio as u32, x.base as u32, x.base as u32, n as u32, n as u32, 7, 0x1000].iter().for_each(|x| v.extend(x.to_le_bytes()));
    } else {
        v.extend([2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        c16(&mut v, &[2, maquina]);
        v.extend(1u32.to_le_bytes());
        [x.entrada, 64, 0].iter().for_each(|x| v.extend(x.to_le_bytes()));
        v.extend(marcas.to_le_bytes());
        c16(&mut v, &[64, 56, 1, 0, 0, 0]);
        [1u32, 7].iter().for_each(|x| v.extend(x.to_le_bytes()));
        [inicio, x.base, x.base, n, n, 0x1000].iter().for_each(|x| v.extend(x.to_le_bytes()));
    }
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
        let casos: [(Maquina, &[u8]); 7] = [
            (Maquina::X86_64, &[0x8d, 0x47, 0x01, 0xc3]),
            (Maquina::X86, &[0x8b, 0x44, 0x24, 0x04, 0x40, 0xc3]),
            (Maquina::Arm64, &[0x00, 0x04, 0x00, 0x11, 0xc0, 0x03, 0x5f, 0xd6]),
            (Maquina::Riscv64, &[0x05, 0x25, 0x82, 0x80]),
            (Maquina::Riscv32, &[0x05, 0x05, 0x82, 0x80]),
            (Maquina::Arm32, &[0x01, 0x00, 0x80, 0xe2, 0x1e, 0xff, 0x2f, 0xe1]),
            (Maquina::Thumb, &[0x40, 0x1c, 0x70, 0x47]),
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
