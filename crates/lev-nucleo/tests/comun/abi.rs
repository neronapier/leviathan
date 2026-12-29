//! Convenio de llamada de un programa abierto con `lev-binario`.
use lev_binario::Abi;
use lev_nucleo::convenio::*;

pub fn convenio(a: Abi) -> &'static Convenio {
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
        Abi::Mips(m) => de_mips(lev_nucleo::mips::Modo { x64: m.x64, mayor: m.mayor, fr: m.fr, nan2008: m.nan2008 }, m.suave),
    }
}
