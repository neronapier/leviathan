//! Lo que cambia de una arquitectura a otra: registros, convenio de llamada y descodificación.
use crate::func::{Entorno, Firma, Lugar, Ret, PARAM};
use crate::ir::*;
use crate::mips::Modo;
use iced_x86::{Decoder, DecoderOptions, Instruction, Mnemonic, OpKind};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arq { X64, X86, Arm64, Riscv64, Riscv32, Arm32, Mips(Modo), Ppc(crate::ppc::Modo), Sparc(crate::sparc::Modo), M68k }
impl Arq {
    pub fn es_x86(self) -> bool {
        matches!(self, Arq::X64 | Arq::X86)
    }
}
/// Qué deja en la mitad alta del registro una función que devuelve un entero de 32 bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Corto { Ceros, Signo }

/// Conjunto de registros.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Regs([u64; 4]);
impl Regs {
    pub fn de(rs: &[Reg]) -> Self {
        let mut s = Self::default();
        rs.iter().for_each(|r| s.pon(*r));
        s
    }
    pub fn pon(&mut self, r: Reg) {
        self.0[r.0 as usize / 64] |= 1 << (r.0 % 64);
    }
    pub fn quita(&mut self, r: Reg) {
        self.0[r.0 as usize / 64] &= !(1 << (r.0 % 64));
    }
    pub fn tiene(&self, r: Reg) -> bool {
        self.0[r.0 as usize / 64] >> (r.0 % 64) & 1 == 1
    }
    pub fn une(self, o: Self) -> Self {
        Self(std::array::from_fn(|k| self.0[k] | o.0[k]))
    }
    pub fn comun(self, o: Self) -> Self {
        Self(std::array::from_fn(|k| self.0[k] & o.0[k]))
    }
}

/// Convenio de llamada. Los desplazamientos se cuentan desde la pila al entrar en la función.
pub struct Convenio {
    pub arq: Arq,
    /// Bits de un puntero.
    pub ptr: u8,
    /// Registros de argumentos enteros. Los `fijos` primeros se llenan en orden; los demás solo
    /// cuentan si la función los lee.
    pub enteros: &'static [Reg],
    pub fijos: usize,
    pub flotantes: &'static [Reg],
    /// Resultado entero, su segunda mitad y resultado de coma flotante.
    pub ent: Reg,
    pub seg: Reg,
    pub flot: Option<Reg>,
    pub sp: Reg,
    /// Registro con la dirección de retorno; sin él, está en la pila.
    pub enlace: Option<Reg>,
    /// Registros que una llamada puede cambiar.
    pub volatiles: &'static [Reg],
    /// Registros que la función debe devolver como estaban, incluido el de enlace.
    pub guardados: &'static [Reg],
    /// Bytes que ocupa la dirección de retorno en la pila.
    pub ret_pila: i64,
    /// Primer argumento en la pila y tamaño de cada hueco.
    pub pila0: i64,
    pub hueco: i64,
    /// Cada posición tiene un solo registro, entero o flotante (Win64).
    pub comunes: bool,
    /// AL dice cuántos registros vectoriales lleva una llamada variádica.
    pub al: bool,
    /// Los argumentos variables van siempre en la pila (Apple ARM64).
    pub var_pila: bool,
    /// Registro base y desplazamiento del canario de la pila.
    pub canario: Option<(Reg, u64)>,
    pub corto: Corto,
    /// Un `float` va en su registro con los 32 bits altos a uno (RISC-V).
    pub encajado: bool,
    /// Los argumentos variables van como enteros, aunque sean de coma flotante.
    pub var_entera: bool,
    /// Registro con la dirección del bloque del hilo, si no es uno de sistema.
    pub hilo: Option<Reg>,
    /// Lo propio de los convenios de Go; `None` en los demás.
    pub go: Option<Go>,
}
/// Reglas de Go que no tiene ningún convenio de C.
#[derive(Clone, Copy)]
pub struct Go {
    pub clase: ClaseGo,
    /// Registros de los resultados, en orden: enteros y de coma flotante.
    pub ent: &'static [Reg],
    pub flot: &'static [Reg],
    /// Registros que valen cero al entrar y al volver.
    pub ceros: &'static [Reg],
    /// Dónde empiezan los argumentos y resultados de la pila, desde la pila al entrar.
    pub desp: i64,
    /// La gorrutina en curso y el contexto de la función anónima.
    pub gorrutina: Option<Reg>,
    pub contexto: Reg,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClaseGo {
    /// ABIInternal: argumentos y resultados en registros.
    Interna,
    /// ABI0: argumentos y resultados en la pila de quien llama.
    Pila,
    /// `gcWriteBarrier`: conserva todo menos el registro en que devuelve el hueco.
    Barrera,
}
impl PartialEq for Convenio {
    fn eq(&self, o: &Self) -> bool {
        std::ptr::eq(self, o)
    }
}
impl std::fmt::Debug for Convenio {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}{}", self.arq, self.go.as_ref().map_or(String::new(), |g| format!(" de Go ({:?})", g.clase)))
    }
}

const fn seguidos<const N: usize>(ini: u8, paso: u8) -> [Reg; N] {
    let mut v = [Reg(0); N];
    let mut k = 0;
    while k < N {
        v[k] = Reg(ini + paso * k as u8);
        k += 1;
    }
    v
}
const fn une<const A: usize, const B: usize, const N: usize>(a: [Reg; A], b: [Reg; B]) -> [Reg; N] {
    let mut v = [Reg(0); N];
    let mut k = 0;
    while k < N {
        v[k] = if k < A { a[k] } else { b[k - A] };
        k += 1;
    }
    v
}
const BANDERAS: [Reg; 5] = seguidos(16, 1);
const BANDERAS_ARM: [Reg; 4] = [Reg::CF, Reg::ZF, Reg::SF, Reg::OF];

// Las mitades altas de los YMM son volátiles siempre, incluso en Windows, donde XMM6-XMM15 se conservan.
// De la x87, lo que haya en la pila y los códigos de condición; la palabra de control se conserva.
const AMPLIADOS: [Reg; 52] = une::<32, 20, 52>(seguidos(64, 1), une::<16, 4, 20>(seguidos(160, 1), seguidos(186, 1)));
const VOL_SYSV: [Reg; 98] = une::<46, 52, 98>(une::<41, 5, 46>(une::<9, 32, 41>([Reg(0), Reg(1), Reg(2), Reg(6), Reg(7), Reg(8), Reg(9), Reg(10), Reg(11)], seguidos(32, 1)), BANDERAS), AMPLIADOS);
const VOL_WIN: [Reg; 76] = une::<24, 52, 76>(une::<19, 5, 24>(une::<7, 12, 19>([Reg(0), Reg(1), Reg(2), Reg(8), Reg(9), Reg(10), Reg(11)], seguidos(32, 1)), BANDERAS), AMPLIADOS);
const VOL_X86: [Reg; 76] = une::<24, 52, 76>(une::<19, 5, 24>(une::<3, 16, 19>([Reg(0), Reg(1), Reg(2)], seguidos(32, 1)), BANDERAS), AMPLIADOS);
// x0-x18 y x30; de v8-v15 solo se protege la mitad baja.
const VOL_ARM: [Reg; 80] = une::<76, 4, 80>(une::<20, 56, 76>(une::<19, 1, 20>(seguidos(64, 1), [Reg(94)]), une::<16, 40, 56>(seguidos(96, 1), une::<8, 32, 40>(seguidos(113, 2), seguidos(128, 1)))), BANDERAS_ARM);
const VOL_ARM_WIN: [Reg; 79] = une::<75, 4, 79>(une::<19, 56, 75>(une::<18, 1, 19>(seguidos(64, 1), [Reg(94)]), une::<16, 40, 56>(seguidos(96, 1), une::<8, 32, 40>(seguidos(113, 2), seguidos(128, 1)))), BANDERAS_ARM);
const GUARDA_ARM: [Reg; 20] = une::<12, 8, 20>(seguidos(83, 1), seguidos(112, 2));

pub static SYSV: Convenio = Convenio {
    arq: Arq::X64, ptr: 64,
    enteros: &[Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg(8), Reg(9)], fijos: 6, flotantes: &seguidos::<8>(32, 2),
    ent: Reg::RAX, seg: Reg::RDX, flot: Some(Reg(32)), sp: Reg::RSP, enlace: None,
    volatiles: &VOL_SYSV, guardados: &[Reg(3), Reg(5), Reg(12), Reg(13), Reg(14), Reg(15)],
    ret_pila: 8, pila0: 8, hueco: 8, comunes: false, al: true, var_pila: false, canario: Some((Reg::FS, 0x28)), go: None,
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: None,
};
pub static WIN64: Convenio = Convenio {
    arq: Arq::X64, ptr: 64,
    enteros: &[Reg::RCX, Reg::RDX, Reg(8), Reg(9)], fijos: 4, flotantes: &seguidos::<4>(32, 2),
    ent: Reg::RAX, seg: Reg::RDX, flot: Some(Reg(32)), sp: Reg::RSP, enlace: None,
    volatiles: &VOL_WIN, guardados: &une::<8, 20, 28>([Reg(3), Reg(5), Reg(6), Reg(7), Reg(12), Reg(13), Reg(14), Reg(15)], seguidos(44, 1)),
    ret_pila: 8, pila0: 0x28, hueco: 8, comunes: true, al: false, var_pila: false, canario: None, go: None,
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: None,
};
/// Sirve para cdecl, stdcall, thiscall, fastcall y las funciones locales de GCC con registros: cuáles
/// se usan y cuántos bytes de argumentos retira la función se ve en su código.
pub static X86: Convenio = Convenio {
    arq: Arq::X86, ptr: 32,
    enteros: &[Reg::RCX, Reg::RDX, Reg::RAX], fijos: 0, flotantes: &[],
    ent: Reg::RAX, seg: Reg::RDX, flot: None, sp: Reg::RSP, enlace: None,
    volatiles: &VOL_X86, guardados: &[Reg::RBX, Reg::RBP, Reg::RSI, Reg::RDI],
    ret_pila: 4, pila0: 4, hueco: 4, comunes: false, al: false, var_pila: true, canario: Some((Reg::GS, 0x14)), go: None,
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: None,
};
pub static AAPCS64: Convenio = Convenio {
    arq: Arq::Arm64, ptr: 64,
    // X8 lleva la dirección del resultado cuando es una estructura grande.
    enteros: &seguidos::<9>(64, 1), fijos: 8, flotantes: &seguidos::<8>(96, 2),
    ent: Reg(64), seg: Reg(65), flot: Some(Reg(96)), sp: Reg::SP, enlace: Some(Reg(94)),
    volatiles: &VOL_ARM, guardados: &GUARDA_ARM,
    ret_pila: 0, pila0: 0, hueco: 8, comunes: false, al: false, var_pila: false, canario: Some((Reg::TPIDR, 0x28)), go: None,
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: None,
};
/// X18 no se toca (es de la plataforma) y los argumentos variables van en la pila.
pub static APPLE64: Convenio = Convenio { volatiles: &VOL_ARM_WIN, var_pila: true, canario: None, ..AAPCS64 };
pub static ARM64_WIN: Convenio = Convenio { volatiles: &VOL_ARM_WIN, canario: None, ..AAPCS64 };

// RISC-V: ra, t0-t6, a0-a7, ft0-ft11 y fa0-fa7. gp y tp no cambian en todo el programa.
const VOL_RISCV: [Reg; 36] = une::<16, 20, 36>(une::<4, 12, 16>([Reg(65), Reg(69), Reg(70), Reg(71)], une::<8, 4, 12>(seguidos(74, 1), seguidos(92, 1))), une::<8, 12, 20>(seguidos(96, 2), une::<8, 4, 12>(seguidos(116, 2), seguidos(152, 2))));
// Sin argumentos en coma flotante, el convenio no protege ningún registro real.
const VOL_RISCV_SUAVE: [Reg; 48] = une::<16, 32, 48>(une::<4, 12, 16>([Reg(65), Reg(69), Reg(70), Reg(71)], une::<8, 4, 12>(seguidos(74, 1), seguidos(92, 1))), seguidos(96, 2));
const ENT_RISCV: [Reg; 13] = une::<3, 10, 13>([Reg(65), Reg(72), Reg(73)], seguidos(82, 1));
const GUARDA_RISCV: [Reg; 25] = une::<13, 12, 25>(ENT_RISCV, une::<2, 10, 12>(seguidos(112, 2), seguidos(132, 2)));
pub static LP64D: Convenio = Convenio {
    arq: Arq::Riscv64, ptr: 64,
    enteros: &seguidos::<8>(74, 1), fijos: 8, flotantes: &seguidos::<8>(116, 2),
    ent: Reg(74), seg: Reg(75), flot: Some(Reg(116)), sp: Reg(66), enlace: Some(Reg(65)),
    volatiles: &VOL_RISCV, guardados: &GUARDA_RISCV,
    ret_pila: 0, pila0: 0, hueco: 8, comunes: false, al: false, var_pila: false, canario: None,
    corto: Corto::Signo, encajado: true, var_entera: true, hilo: Some(Reg(68)), go: None,
};
pub static LP64: Convenio = Convenio { flotantes: &[], flot: None, volatiles: &VOL_RISCV_SUAVE, guardados: &ENT_RISCV, ..LP64D };
pub static ILP32D: Convenio = Convenio { arq: Arq::Riscv32, ptr: 32, hueco: 4, corto: Corto::Ceros, ..LP64D };
pub static ILP32: Convenio = Convenio { arq: Arq::Riscv32, ptr: 32, hueco: 4, corto: Corto::Ceros, ..LP64 };

// ARM de 32 bits: r0-r3, r12, lr, d0-d7, d16-d31, las banderas, GE y las de FPSCR. Las direcciones de función llevan en el
// bit 0 si son de Thumb.
const RESTO_ARM32: [Reg; 12] = une::<4, 8, 12>(BANDERAS_ARM, une::<4, 4, 8>(seguidos(176, 1), seguidos(186, 1)));
const VOL_ARM32: [Reg; 42] = une::<6, 36, 42>([Reg(64), Reg(65), Reg(66), Reg(67), Reg(76), Reg(78)], une::<24, 12, 36>(une::<8, 16, 24>(seguidos(96, 1), seguidos(112, 1)), RESTO_ARM32));
const GUARDA_ARM32: [Reg; 17] = une::<9, 8, 17>([Reg(68), Reg(69), Reg(70), Reg(71), Reg(72), Reg(73), Reg(74), Reg(75), Reg(78)], seguidos(104, 1));
/// Con los reales en registros de VFP (`hf`).
pub static AAPCS32: Convenio = Convenio {
    arq: Arq::Arm32, ptr: 32,
    enteros: &seguidos::<4>(64, 1), fijos: 4, flotantes: &seguidos::<8>(96, 1),
    ent: Reg(64), seg: Reg(65), flot: Some(Reg(96)), sp: Reg(77), enlace: Some(Reg(78)),
    volatiles: &VOL_ARM32, guardados: &GUARDA_ARM32,
    ret_pila: 0, pila0: 0, hueco: 4, comunes: false, al: false, var_pila: false, canario: None,
    corto: Corto::Ceros, encajado: false, var_entera: true, hilo: None, go: None,
};
/// Con los reales en registros enteros.
pub static AAPCS32_SUAVE: Convenio = Convenio { flotantes: &[], flot: None, ..AAPCS32 };

// MIPS: v0, v1, a0-a3, t0-t9 (en n64, a0-a7, t0-t3, t8 y t9), at, ra, HI, LO y las condiciones; `gp` solo se conserva en n64.
const VOL_MIPS: [Reg; 28] = une::<18, 10, 28>(une::<15, 3, 18>(seguidos(65, 1), [Reg(88), Reg(89), Reg(95)]), une::<2, 8, 10>([crate::mips::HI, crate::mips::LO], seguidos(176, 1)));
const VOL_O32: [Reg; 55] = une::<29, 26, 55>(une::<1, 28, 29>([Reg(92)], VOL_MIPS), une::<20, 6, 26>(seguidos(96, 2), seguidos(138, 4)));
const VOL_N64: [Reg; 52] = une::<28, 24, 52>(VOL_MIPS, seguidos(96, 2));
const ENT_MIPS: [Reg; 10] = une::<8, 2, 10>(seguidos(80, 1), [Reg(94), Reg(95)]);
const ENT_N64: [Reg; 11] = une::<1, 10, 11>([Reg(92)], ENT_MIPS);
const GUARDA_O32: [Reg; 16] = une::<10, 6, 16>(ENT_MIPS, seguidos(136, 4));
const GUARDA_N64: [Reg; 19] = une::<11, 8, 19>(ENT_N64, seguidos(144, 2));
const O32: Convenio = Convenio {
    arq: Arq::X86, ptr: 32,
    // Los dos primeros reales van en f12 y f14, si no hay antes un entero. Quien llama reserva sitio para a0-a3.
    enteros: &seguidos::<4>(68, 1), fijos: 4, flotantes: &[Reg(120), Reg(124)],
    ent: Reg(66), seg: Reg(67), flot: Some(Reg(96)), sp: Reg(93), enlace: Some(Reg(95)),
    volatiles: &VOL_O32, guardados: &GUARDA_O32,
    ret_pila: 0, pila0: 16, hueco: 4, comunes: false, al: false, var_pila: false, canario: None,
    corto: Corto::Ceros, encajado: false, var_entera: true, hilo: None, go: None,
};
const N64: Convenio = Convenio {
    ptr: 64, enteros: &seguidos::<8>(68, 1), fijos: 8, flotantes: &seguidos::<8>(120, 2),
    volatiles: &VOL_N64, guardados: &GUARDA_N64, pila0: 0, hueco: 8, comunes: true, corto: Corto::Signo, ..O32
};
/// Convenio de MIPS del modo que dicen los bits de `n`: 1 orden mayor, 2 IEEE 754-2008, 4 reales en registros enteros y
/// 8 registros reales de 64 bits (o32).
const fn mips(x64: bool, n: u8) -> Convenio {
    let c = if x64 { N64 } else { O32 };
    let arq = Arq::Mips(Modo { x64, mayor: n & 1 != 0, fr: x64 || n & 8 != 0, nan2008: n & 2 != 0 });
    // Sin reales en el convenio no se comparte ninguna posición.
    if n & 4 != 0 { Convenio { arq, flotantes: &[], flot: None, comunes: false, ..c } } else { Convenio { arq, ..c } }
}
static MIPS32: [Convenio; 16] = [mips(false, 0), mips(false, 1), mips(false, 2), mips(false, 3), mips(false, 4), mips(false, 5), mips(false, 6), mips(false, 7),
    mips(false, 8), mips(false, 9), mips(false, 10), mips(false, 11), mips(false, 12), mips(false, 13), mips(false, 14), mips(false, 15)];
static MIPS64: [Convenio; 8] = [mips(true, 0), mips(true, 1), mips(true, 2), mips(true, 3), mips(true, 4), mips(true, 5), mips(true, 6), mips(true, 7)];
/// o32 o n64, con sus variantes.
pub fn de_mips(m: Modo, suave: bool) -> &'static Convenio {
    let n = m.mayor as usize | (m.nan2008 as usize) << 1 | (suave as usize) << 2;
    if m.x64 { &MIPS64[n] } else { &MIPS32[n | (m.fr as usize) << 3] }
}

// PowerPC: r0, r3-r12, LR, CTR, CA, OV, SO, los campos de CR que no son 2, 3 y 4, f0-f13, v0-v19 y la segunda mitad de los
// registros que contienen los reales. Con 64 bits, r2 es la base de la TOC y r13, el hilo; con 32, el hilo es r2.
const VOL_PPC: [Reg; 122] = {
    use crate::ppc::{cr, vsr, CA, CTR, LR, OV, SO};
    let (mut v, mut n, mut k) = ([Reg(64); 122], 1, 0);
    while k < 10 { v[n] = Reg(67 + k); n += 1; k += 1; }
    let sueltos = [LR, CTR, CA, OV, SO];
    k = 0;
    while k < 5 { v[n] = sueltos[k as usize]; n += 1; k += 1; }
    k = 0;
    while k < 32 { if k < 8 || k >= 20 { v[n] = cr(k as u32); n += 1; } k += 1; }
    k = 0;
    while k < 32 { v[n] = vsr(k as u32, 1); n += 1; if k < 14 { v[n] = vsr(k as u32, 0); n += 1; } k += 1; }
    k = 32;
    while k < 52 { v[n] = vsr(k as u32, 0); v[n + 1] = vsr(k as u32, 1); n += 2; k += 1; }
    assert!(n == 122);
    v
};
const GUARDA_PPC: [Reg; 73] = {
    use crate::ppc::{cr, vsr, LR};
    let (mut v, mut n, mut k) = ([LR; 73], 1, 14);
    while k < 32 { v[n] = Reg(64 + k); v[n + 1] = vsr(k as u32, 0); n += 2; k += 1; }
    k = 8;
    while k < 20 { v[n] = cr(k as u32); n += 1; k += 1; }
    k = 52;
    while k < 64 { v[n] = vsr(k as u32, 0); v[n + 1] = vsr(k as u32, 1); n += 2; k += 1; }
    assert!(n == 73);
    v
};
const PPC32_BASE: Convenio = Convenio {
    arq: Arq::Ppc(crate::ppc::Modo { x64: false, mayor: true }), ptr: 32,
    enteros: &seguidos::<8>(67, 1), fijos: 8, flotantes: &seguidos::<8>(98, 2),
    ent: Reg(67), seg: Reg(68), flot: Some(Reg(98)), sp: Reg(65), enlace: Some(crate::ppc::LR),
    volatiles: &VOL_PPC, guardados: &GUARDA_PPC,
    ret_pila: 0, pila0: 8, hueco: 4, comunes: false, al: false, var_pila: false, canario: Some((Reg(66), 0xffff_8ff8)),
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: Some(Reg(66)), go: None,
};
/// System V de 32 bits: los `float` viajan como `double`.
pub static PPC32: Convenio = PPC32_BASE;
const ELFV2: Convenio = Convenio {
    arq: Arq::Ppc(crate::ppc::Modo { x64: true, mayor: false }), ptr: 64, flotantes: &seguidos::<13>(98, 2),
    pila0: 96, hueco: 8, canario: Some((Reg(77), 0x7010u64.wrapping_neg())), corto: Corto::Signo, var_entera: true, hilo: Some(Reg(77)), ..PPC32_BASE
};
/// ELFv2 de 64 bits, en los dos órdenes.
pub static PPC64LE: Convenio = ELFV2;
pub static PPC64: Convenio = Convenio { arq: Arq::Ppc(crate::ppc::Modo { x64: true, mayor: true }), ..ELFV2 };

// SPARC: g1-g5, o0-o5, o7, Y, las condiciones y todos los reales; g6 y g7 son del sistema. `save` y `restore` conservan los
// locales y los de entrada.
const VOL_SPARC: [Reg; 69] = une::<12, 57, 69>(une::<5, 7, 12>(seguidos(65, 1), une::<6, 1, 7>(seguidos(72, 1), [Reg(79)])),
    une::<4, 53, 57>(BANDERAS_ARM, une::<17, 36, 53>(seguidos(160, 1), une::<4, 32, 36>(crate::sparc::XCC, seguidos(96, 2)))));
/// V8: los reales también viajan como enteros, y al pie de cada marco hay sitio para una ventana, la dirección de la
/// estructura que se devuelve y los seis primeros argumentos.
pub static SPARC32: Convenio = SPARC;
const SPARC: Convenio = Convenio {
    arq: Arq::Sparc(crate::sparc::Modo { x64: false, v9: true }), ptr: 32,
    enteros: &seguidos::<6>(72, 1), fijos: 6, flotantes: &[],
    ent: Reg(72), seg: Reg(73), flot: Some(Reg(96)), sp: Reg(78), enlace: Some(Reg(79)),
    volatiles: &VOL_SPARC, guardados: &une::<1, 16, 17>([Reg(79)], seguidos(80, 1)),
    ret_pila: 0, pila0: 92, hueco: 4, comunes: false, al: false, var_pila: false, canario: Some((Reg(71), 0x14)),
    corto: Corto::Ceros, encajado: false, var_entera: true, hilo: Some(Reg(71)), go: None,
};
/// V9: cada posición tiene un solo registro, y un `float` va en la segunda mitad del suyo. De la séptima a la
/// decimosexta solo lo tienen los reales, y los demás van en su sitio de la pila.
pub static SPARC64: Convenio = Convenio {
    arq: Arq::Sparc(crate::sparc::Modo { x64: true, v9: true }), ptr: 64, flotantes: &seguidos::<16>(96, 2),
    pila0: 176, hueco: 8, comunes: true, canario: Some((Reg(71), 0x28)), corto: Corto::Signo, ..SPARC
};

/// m68k: argumentos en la pila, como en x86 de 32 bits; a1 lleva la dirección de la estructura que se devuelve. Los reales se
/// devuelven en fp0.
pub static M68K: Convenio = Convenio {
    arq: Arq::M68k, ptr: 32,
    enteros: &[Reg(73)], fijos: 0, flotantes: &[],
    ent: Reg(64), seg: Reg(65), flot: None, sp: Reg(79), enlace: None,
    volatiles: &une::<9, 8, 17>(une::<4, 5, 9>([Reg(64), Reg(65), Reg(72), Reg(73)], BANDERAS), une::<4, 4, 8>([Reg(160), Reg(161), Reg(168), Reg(169)], seguidos(186, 1))),
    guardados: &une::<11, 12, 23>(une::<6, 5, 11>(seguidos(66, 1), seguidos(74, 1)), une::<6, 6, 12>(seguidos(162, 1), seguidos(170, 1))),
    ret_pila: 4, pila0: 4, hueco: 4, comunes: false, al: false, var_pila: true, canario: None, go: None,
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: None,
};

// ABIInternal de Go (cmd/compile/abi-internal.md). Los registros fijos (gorrutina, contexto y marco) van detrás de los
// de argumentos: solo cuentan si la función los lee.
const GO64_ENT: [Reg; 12] = [Reg::RAX, Reg::RBX, Reg::RCX, Reg::RDI, Reg::RSI, Reg(8), Reg(9), Reg(10), Reg(11), Reg::RDX, Reg(14), Reg::MARCO];
const GO64_FLOT: [Reg; 15] = seguidos(32, 2);
/// Todos menos RSP, RBP y R14 (la gorrutina); de X15, que vale cero, solo cambia lo que hay por encima de 128 bits.
const VOL_GO64: [Reg; 100] = une::<48, 52, 100>(une::<43, 5, 48>(une::<13, 30, 43>([Reg(0), Reg(1), Reg(2), Reg(3), Reg(6), Reg(7), Reg(8), Reg(9), Reg(10), Reg(11), Reg(12), Reg(13), Reg(15)], seguidos(32, 1)), BANDERAS), AMPLIADOS);
/// En ABI0 nadie conserva la gorrutina ni el cero: quien llama los repone.
const VOL_GO64_PILA: [Reg; 103] = une::<100, 3, 103>(VOL_GO64, [Reg(14), Reg(62), Reg(63)]);
const GO_ARM_ENT: [Reg; 19] = une::<16, 3, 19>(seguidos(64, 1), [Reg::x(26), Reg::x(28), Reg::MARCO]);
const GO_ARM_FLOT: [Reg; 16] = seguidos(96, 2);
/// Todos menos X18 (de la plataforma), X28 (la gorrutina), X29 y SP.
const VOL_GO_ARM: [Reg; 96] = une::<92, 4, 96>(une::<28, 64, 92>(une::<18, 10, 28>(seguidos(64, 1), une::<9, 1, 10>(seguidos(83, 1), [Reg(94)])), seguidos(96, 1)), BANDERAS_ARM);
const GO64: Go = Go { clase: ClaseGo::Interna, ent: GO64_ENT.split_at(9).0, flot: &GO64_FLOT, ceros: &[Reg(62), Reg(63), Reg::DF], desp: 8, gorrutina: Some(Reg(14)), contexto: Reg::RDX };
const GO_ARM: Go = Go { clase: ClaseGo::Interna, ent: GO_ARM_ENT.split_at(16).0, flot: &GO_ARM_FLOT, ceros: &[], desp: 8, gorrutina: Some(Reg::x(28)), contexto: Reg::x(26) };
pub static GO_X64: Convenio = Convenio {
    arq: Arq::X64, ptr: 64,
    enteros: &GO64_ENT, fijos: 9, flotantes: &GO64_FLOT,
    ent: Reg::RAX, seg: Reg::RBX, flot: Some(Reg(32)), sp: Reg::RSP, enlace: None,
    volatiles: &VOL_GO64, guardados: &[Reg::RBP, Reg(14), Reg(62), Reg(63)],
    ret_pila: 8, pila0: 8, hueco: 8, comunes: false, al: false, var_pila: false, canario: None, go: Some(GO64),
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: None,
};
pub static GO_X64_PILA: Convenio = Convenio {
    enteros: &[Reg::MARCO, Reg::RDX, Reg(14)], fijos: 0, flotantes: &[], volatiles: &VOL_GO64_PILA, guardados: &[Reg::RBP],
    go: Some(Go { clase: ClaseGo::Pila, ent: &[], flot: &[], ceros: &[Reg::DF], ..GO64 }), ..GO_X64
};
/// Devuelve en R11 el hueco del búfer de la barrera de escritura; de lo demás solo toca los registros vectoriales.
pub static GO_X64_BARRERA: Convenio = Convenio {
    enteros: &[Reg(11), Reg(14)], fijos: 0, flotantes: &[], ent: Reg(11), volatiles: &une::<31, 57, 88>(une::<1, 30, 31>([Reg(11)], seguidos(32, 1)), une::<5, 52, 57>(BANDERAS, AMPLIADOS)),
    guardados: &[Reg(0), Reg(1), Reg(2), Reg(3), Reg(5), Reg(6), Reg(7), Reg(8), Reg(9), Reg(10), Reg(12), Reg(13), Reg(14), Reg(15)],
    go: Some(Go { clase: ClaseGo::Barrera, ent: &[Reg(11)], flot: &[], ceros: &[], ..GO64 }), ..GO_X64
};
pub static GO_ARM64: Convenio = Convenio {
    arq: Arq::Arm64, ptr: 64,
    enteros: &GO_ARM_ENT, fijos: 16, flotantes: &GO_ARM_FLOT,
    ent: Reg(64), seg: Reg(65), flot: Some(Reg(96)), sp: Reg::SP, enlace: Some(Reg(94)),
    volatiles: &VOL_GO_ARM, guardados: &[Reg::x(28), Reg::x(29), Reg(94)],
    ret_pila: 0, pila0: 8, hueco: 8, comunes: false, al: false, var_pila: false, canario: None, go: Some(GO_ARM),
    corto: Corto::Ceros, encajado: false, var_entera: false, hilo: None,
};
pub static GO_ARM64_PILA: Convenio = Convenio {
    enteros: &[Reg::MARCO, Reg::x(26), Reg::x(28)], fijos: 0, flotantes: &[],
    go: Some(Go { clase: ClaseGo::Pila, ent: &[], flot: &[], ceros: &[], ..GO_ARM }), ..GO_ARM64
};
/// Devuelve en X25 el hueco; X16, X17 y X27 son de uso temporal.
pub static GO_ARM64_BARRERA: Convenio = Convenio {
    enteros: &[Reg::x(25), Reg::x(28)], fijos: 0, flotantes: &[], ent: Reg::x(25), volatiles: &une::<69, 4, 73>(une::<5, 64, 69>([Reg::x(16), Reg::x(17), Reg::x(25), Reg::x(27), Reg(94)], seguidos(96, 1)), BANDERAS_ARM),
    guardados: &une::<16, 10, 26>(seguidos(64, 1), une::<6, 4, 10>(seguidos(83, 1), [Reg::x(26), Reg::x(28), Reg::x(29), Reg(94)])),
    go: Some(Go { clase: ClaseGo::Barrera, ent: &[Reg::x(25)], flot: &[], ceros: &[], ..GO_ARM }), ..GO_ARM64
};

impl Convenio {
    /// ¿Va primero en memoria el byte de más peso?
    pub fn mayor(&self) -> bool {
        matches!(self.arq, Arq::Mips(Modo { mayor: true, .. }) | Arq::Ppc(crate::ppc::Modo { mayor: true, .. }) | Arq::Sparc(_) | Arq::M68k)
    }
    /// ¿Se devuelve un `float` en la mitad alta del registro de los reales?
    pub fn real_alto(&self) -> bool {
        matches!(self.arq, Arq::Sparc(_))
    }
    /// ¿Un `float` ocupa la mitad baja de un registro de los reales y deja la otra como estaba? En o32, donde van por parejas.
    pub fn real_bajo(&self) -> bool {
        matches!(self.arq, Arq::Mips(Modo { x64: false, .. })) && self.flot.is_some()
    }
    /// ¿Es volver ir a `a`, con lo que había al entrar en el registro de enlace? En SPARC contiene la dirección de la llamada:
    /// se vuelve detrás de su ranura, o de la palabra que dice cuánto ocupa la estructura devuelta.
    pub fn es_vuelta(&self, enlace: u64, a: u64) -> bool {
        if matches!(self.arq, Arq::Sparc(_)) { matches!(a.wrapping_sub(enlace) & masc(self.ptr), 8 | 12) } else { a == enlace }
    }
    /// Desplazamiento, dentro de un dato de `n` bytes, de los `k` que empiezan en el byte `o`: en bits, desde el de menos peso.
    pub fn bits_en(&self, n: i64, o: i64, k: i64) -> i64 {
        8 * if self.mayor() { n - o - k } else { o }
    }
    /// ¿Es uno de los de Go, y de esta clase?
    pub fn es_go(&self, c: ClaseGo) -> bool {
        self.go.as_ref().is_some_and(|g| g.clase == c)
    }
    /// Registros de los `e` primeros resultados enteros y los `f` primeros de coma flotante.
    pub fn resultados(&self, (e, f): (u8, u8)) -> impl Iterator<Item = Reg> + '_ {
        let (a, b) = self.go.as_ref().map_or((&[][..], &[][..]), |g| (g.ent, g.flot));
        a.iter().take(e as usize).chain(b.iter().take(f as usize)).copied()
    }
    /// Registro con la base del bloque del hilo.
    pub fn base_hilo(&self) -> Reg {
        self.hilo.unwrap_or(match self.arq { Arq::X64 => Reg::FS, Arq::X86 => Reg::GS, _ => Reg::TPIDR })
    }
    /// Registro (o variable de pila) en que llega un parámetro.
    pub fn registro(&self, l: Lugar) -> Reg {
        match l {
            Lugar::Entero(n) => self.enteros[n as usize],
            Lugar::Flotante(n) => self.flotantes[n as usize],
            Lugar::Pila(d) => Reg((PARAM + (d / self.hueco) as u32) as u8),
        }
    }
    /// Registro del segundo resultado. Dos `double` van en los dos primeros vectoriales, donde el convenio lo permite
    /// (no en Win64, que devuelve esas estructuras por memoria, ni en 32 bits).
    pub fn segundo(&self, ret: Ret) -> Reg {
        match (ret, self.flot, self.flotantes) {
            (Ret::ParFlot, Some(_), _) if matches!(self.arq, Arq::Mips(_)) => Reg::v(2, false),
            // En SPARC V9 las posiciones son comunes solo para los argumentos: así vuelven también las mitades de un `long double`.
            (Ret::ParFlot, Some(f), [a, b, ..]) if f == *a && (!self.comunes || matches!(self.arq, Arq::Sparc(_))) => *b,
            _ => self.seg,
        }
    }
    /// El registro del segundo real que se devuelve, si no hace a la vez de segundo entero.
    pub fn segundo_real(&self) -> Option<Reg> {
        Some(self.segundo(Ret::ParFlot)).filter(|r| *r != self.seg && self.go.is_none())
    }
    /// El del tercero, donde una estructura de tres o cuatro reales también vuelve en registros.
    pub fn tercero_real(&self) -> Option<Reg> {
        self.flotantes.get(2).copied().filter(|_| self.go.is_none() && matches!(self.arq, Arq::Arm64 | Arq::Sparc(crate::sparc::Modo { x64: true, .. })))
    }
    /// Dónde puede haber ya parámetros en la pila. En ELFv2 una función local puede recibirlos en la zona que el convenio
    /// guarda para los registros: LLVM no la reserva si no hace falta.
    pub fn pila_local(&self) -> i64 {
        match self.arq {
            Arq::Ppc(m) if m.x64 => 32,
            // La dirección donde se devuelve una estructura o un real de 128 bits es un parámetro más, delante de todos.
            Arq::Sparc(m) if !m.x64 => 64,
            _ => self.pila0,
        }
    }
    /// ¿Se devuelven valores de 80 bits en ST(0)? Los `long double` de System V y todo flotante en 32 bits. En m68k, fp0
    /// ocupa el mismo sitio, aunque no sea una pila: está «lleno» si la función lo ha escrito.
    pub fn x87(&self) -> bool {
        self.st() && !self.comunes
    }
    /// ¿Tiene registros de coma flotante de 80 bits?
    pub fn st(&self) -> bool {
        self.arq.es_x86() || self.arq == Arq::M68k
    }
    /// Registro en el que también se devuelve el resultado entero: en m68k los punteros van en a0, y en d0 por si acaso.
    pub fn copia_ent(&self) -> Option<Reg> {
        (self.arq == Arq::M68k).then_some(Reg(72))
    }
    /// ¿Puede esta función dejar un valor en ST(0)? Si no se sabe, sí: quien lo use lo dirá.
    pub fn deja_st0(&self, f: Option<&Firma>) -> bool {
        self.go.is_none() && self.x87() && f.is_none_or(|f| match f.ret {
            Ret::Real80 | Ret::Desconocido => true,
            Ret::Flotante(_) if self.flot.is_none() => true,
            _ => f.modifica.is_some_and(|m| m.tiene(Reg::vacio(0))),
        })
    }
    pub fn es_vectorial(&self, r: Reg) -> bool {
        if self.arq.es_x86() { (32..64).contains(&r.0) } else { (96..160).contains(&r.0) }
    }
    /// ¿Es un registro de uso general? Los de ARM64 y RISC-V comparten números con los YMM.
    pub fn es_general(&self, r: Reg) -> bool {
        match self.arq { Arq::X64 | Arq::X86 => r.0 < 16, Arq::Arm64 => (64..95).contains(&r.0), Arq::Riscv64 | Arq::Riscv32 => (65..96).contains(&r.0), Arq::Arm32 => (64..79).contains(&r.0), Arq::Mips(_) | Arq::Sparc(_) => (65..96).contains(&r.0), Arq::Ppc(_) => (64..96).contains(&r.0), Arq::M68k => (64..80).contains(&r.0) }
    }
}

/// NOP de Thumb. Con ella se guardan también los de 16 bits, que en RISC-V son otra cosa.
const NOP_THUMB: u32 = 0xf3af_8000;
/// NOP de m68k, repetida: sola se confundiría con una de RISC-V.
const NOP_M68K: u32 = 0x4e71_4e71;
/// Instrucción descodificada.
#[derive(Clone, Copy, Debug)]
pub enum Instr {
    X86(Instruction),
    /// Dirección, palabra y bytes que ocupa. De un bloque IT de Thumb, solo la primera instrucción.
    Fija(u64, u32, u8),
}
impl Instr {
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        match self { Instr::X86(i) => i.len(), Instr::Fija(.., n) => *n as usize }
    }
    pub fn sigue(&self) -> u64 {
        match self { Instr::X86(i) => i.next_ip(), Instr::Fija(d, _, n) => d.wrapping_add(*n as u64) }
    }
    /// ¿Es relleno entre funciones: no hace nada?
    pub fn relleno(&self) -> bool {
        match self {
            Instr::X86(i) => i.mnemonic() == Mnemonic::Nop
                || matches!(i.mnemonic(), Mnemonic::Lea | Mnemonic::Mov | Mnemonic::Xchg) && i.op0_kind() == OpKind::Register && match i.op1_kind() {
                    OpKind::Register => i.op1_register() == i.op0_register() && i.op0_register().size() == if i.code_size() == iced_x86::CodeSize::Code64 { 8 } else { 4 },
                    OpKind::Memory => i.mnemonic() == Mnemonic::Lea && i.memory_base() == i.op0_register() && i.memory_index() == iced_x86::Register::None && i.memory_displacement64() == 0,
                    _ => false,
                },
            // Los valores no se confunden entre arquitecturas: los de una no existen en las otras.
            Instr::Fija(_, p, n) => matches!((*p, *n), (0xd503_201f | 0x13 | 0xe1a0_0000 | 0xe320_f000 | 0x6000_0000 | 0x0100_0000 | NOP_THUMB | 0, 4) | (1 | NOP_THUMB | NOP_M68K, 2)),
        }
    }
    /// ¿Es de las que usan la pila por definición (`push`, `call`...)?
    pub fn de_pila(&self) -> bool {
        use Mnemonic as M;
        matches!(self, Instr::X86(i) if matches!(i.mnemonic(), M::Push | M::Pop | M::Leave | M::Call | M::Ret))
    }
    /// Bytes de argumentos que retira al volver (`ret n`).
    pub fn limpia(&self) -> i64 {
        match self { Instr::X86(i) if i.mnemonic() == Mnemonic::Ret && i.op_count() == 1 => i.immediate16() as i64, _ => 0 }
    }
}

/// Por qué no hay traducción.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NoTraducida {
    /// En esa dirección no puede haber código.
    NoEsCodigo(String),
    SinSemantica(String),
}
impl NoTraducida {
    pub fn texto(self) -> String {
        match self { NoTraducida::NoEsCodigo(x) | NoTraducida::SinSemantica(x) => x }
    }
}
/// Descodifica y traduce la instrucción de una dirección.
pub fn traducir(e: &dyn Entorno, g: &mut Grafo, d: u64) -> Result<(Vec<Paso>, Instr), NoTraducida> {
    use NoTraducida::*;
    let cod = e.codigo(d).ok_or_else(|| NoEsCodigo(format!("el flujo sale del código en 0x{d:x}")))?;
    let arq = e.convenio().arq;
    match arq {
        Arq::X64 | Arq::X86 => {
            let i = Decoder::with_ip(if arq == Arq::X64 { 64 } else { 32 }, cod, d, DecoderOptions::NONE).decode();
            if i.is_invalid() {
                return Err(NoEsCodigo(format!("instrucción inválida en 0x{d:x}")));
            }
            if let (Arq::X86, Some(p)) = (arq, pide_pc(e, g, &i)) {
                return Ok((vec![p], Instr::X86(i)));
            }
            #[cfg(feature = "ampliado")]
            let ps = crate::x86::traducir_seguido(g, &i, cod);
            #[cfg(not(feature = "ampliado"))]
            let ps = crate::x86::traducir(g, &i);
            let ps = ps.map_err(|x| {
                let t = format!("instrucción sin semántica en 0x{d:x}: {:?}", x.0);
                // Un programa corriente no puede ejecutarlas.
                if i.is_privileged() { NoEsCodigo(t) } else { SinSemantica(t) }
            })?;
            Ok((ps, Instr::X86(i)))
        }
        Arq::Arm64 => {
            let p = cod.first_chunk::<4>().map(|b| u32::from_le_bytes(*b)).ok_or_else(|| NoEsCodigo(format!("instrucción inválida en 0x{d:x}")))?;
            let ps = crate::arm64::traducir(g, d, p).map_err(|x| SinSemantica(format!("instrucción sin semántica en 0x{d:x}: {}", x.1)))?;
            Ok((ps, Instr::Fija(d, p, 4)))
        }
        Arq::Riscv64 | Arq::Riscv32 => {
            use crate::riscv::{largo, traducir, Xlen};
            let invalida = || NoEsCodigo(format!("instrucción inválida en 0x{d:x}"));
            let bajo = cod.first_chunk::<2>().map(|b| u16::from_le_bytes(*b) as u32).ok_or_else(invalida)?;
            let n = largo(bajo);
            let p = if n == 2 { bajo } else { cod.first_chunk::<4>().map(|b| u32::from_le_bytes(*b)).ok_or_else(invalida)? };
            let ps = traducir(g, d, p, if arq == Arq::Riscv64 { Xlen::X64 } else { Xlen::X32 }).map_err(|x| SinSemantica(format!("instrucción sin semántica en 0x{d:x}: {}", x.1)))?;
            Ok((ps, Instr::Fija(d, p, n)))
        }
        Arq::Ppc(m) => {
            let p = palabra_ppc(cod, m).ok_or_else(|| NoEsCodigo(format!("instrucción inválida en 0x{d:x}")))?;
            // `ld r2, 24(r1)` tras una llamada repone la TOC, que en todo el módulo es la misma: la guardó quien sirve de paso.
            if m.x64 && p == 0xe841_0018 {
                return Ok((vec![Paso { efectos: vec![], regs: vec![], fin: Fin::Sigue(Destino(d.wrapping_add(4), 0)) }], Instr::Fija(d, p, 4)));
            }
            // El código de operación 0 no existe: tras una llamada que no vuelve suele estar el dato que precede a la función
            // siguiente (la distancia a `.got2`, con `-fPIC`).
            if p >> 26 == 0 { return Err(NoEsCodigo(format!("instrucción inválida en 0x{d:x}"))) }
            let mut ps = crate::ppc::traducir(g, d, p, m).map_err(|x| SinSemantica(format!("instrucción sin semántica en 0x{d:x}: {}", x.1)))?;
            for q in &mut ps {
                destino_ppc(e, g, d, q, m);
            }
            Ok((ps, Instr::Fija(d, p, 4)))
        }
        Arq::Sparc(m) => {
            let n = crate::sparc::largo(cod, m).ok_or_else(|| NoEsCodigo(format!("instrucción inválida en 0x{d:x}")))?;
            let p = crate::sparc::palabra(cod, 0).unwrap_or(0);
            // Una palabra a cero o el tamaño de una estructura detiene el programa.
            if p >> 22 == 0 { return Err(NoEsCodigo(format!("instrucción inválida en 0x{d:x}"))) }
            let mut ps = crate::sparc::traducir(g, d, cod, m).map_err(|x| SinSemantica(format!("instrucción sin semántica en 0x{d:x}: {}", x.1)))?;
            if let Some(q) = ps.last_mut() { pide_pc_sparc(e, g, d, q) }
            Ok((ps, Instr::Fija(d, p, n)))
        }
        Arq::M68k => {
            let bajo = |k| crate::m68k::palabra(cod, k).unwrap_or(0);
            let p = if bajo(0) == 0x4e71 { NOP_M68K } else { bajo(0) << 16 | bajo(2) };
            let (ps, n) = crate::m68k::traducir(g, d, cod).map_err(|x| match &*x.1 {
                "sin asignar" | "instrucción incompleta" | "campo reservado" => NoEsCodigo(format!("instrucción inválida en 0x{d:x}")),
                m => SinSemantica(format!("instrucción sin semántica en 0x{d:x}: {m}")),
            })?;
            Ok((ps, Instr::Fija(d, p, n)))
        }
        Arq::Mips(m) => {
            let n = crate::mips::largo(cod, m).ok_or_else(|| NoEsCodigo(format!("instrucción inválida en 0x{d:x}")))?;
            let ps = crate::mips::traducir_con(g, d, cod, m, true).map_err(|x| SinSemantica(format!("instrucción sin semántica en 0x{d:x}: {}", x.1)))?;
            Ok((ps, Instr::Fija(d, crate::mips::palabra(cod, 0, m).unwrap_or(0), n)))
        }
        Arq::Arm32 => {
            use crate::arm32::{largo, traducir};
            let n = largo(d, cod).ok_or_else(|| NoEsCodigo(format!("instrucción inválida en 0x{d:x}")))?;
            let ps = traducir(g, d, cod).map_err(|x| SinSemantica(format!("instrucción sin semántica en 0x{d:x}: {}", x.1)))?;
            let bajo = |k: usize| cod.get(k..k + 2).map_or(0, |b| u16::from_le_bytes([b[0], b[1]]) as u32);
            let p = if d & 1 == 0 {
                bajo(2) << 16 | bajo(0)
            } else if n == 2 {
                if matches!(bajo(0), 0xbf00 | 0x46c0) { NOP_THUMB } else { bajo(0) }
            } else if bajo(0) >> 11 >= 0x1d {
                bajo(0) << 16 | bajo(2)
            } else {
                bajo(0)
            };
            Ok((ps, Instr::Fija(d, p, n)))
        }
    }
}
fn palabra_ppc(cod: &[u8], m: crate::ppc::Modo) -> Option<u32> {
    cod.first_chunk::<4>().map(|b| if m.mayor { u32::from_be_bytes(*b) } else { u32::from_le_bytes(*b) })
}
/// Las llamadas a través de un trozo de la PLT leen aquí mismo su ranura, y las que entran detrás del cálculo de la TOC van
/// al inicio de la función.
fn destino_ppc(e: &dyn Entorno, g: &mut Grafo, d: u64, q: &mut Paso, m: crate::ppc::Modo) {
    let en = |x: u64| e.codigo(x).and_then(|c| palabra_ppc(c, m)).unwrap_or(0);
    // `addis r2, r12, n` (o `lis r2, n` en un programa de direcciones fijas); `addi r2, r2, n`
    let global = |x: u64| if m.x64 && matches!(en(x.wrapping_sub(8)) >> 16, 0x3c4c | 0x3c40) && en(x.wrapping_sub(4)) >> 16 == 0x3842 { x.wrapping_sub(8) } else { x };
    let propio = |x: u64| {
        let y = global(x);
        // Volver al principio de la función en curso no es llamarla.
        y == x || y <= d && d - y <= 0x4_0000 && !(1..=(d - y) / 4).any(|k| e.es_funcion(y + 4 * k))
    };
    let salta = |x: &mut Destino| if x.0 != d.wrapping_add(4) && !propio(x.0) { x.0 = global(x.0) };
    let ranura = |x: u64| crate::ppc::ranura_plt(|k| en(x.wrapping_add(4 * k)), m);
    let leida = |g: &mut Grafo, q: &mut Paso, (r, k): (Reg, i64)| {
        let w = if m.x64 { 64 } else { 32 };
        let b = q.regs.iter().find(|x| x.0 == r).map_or_else(|| g.reg(r), |x| x.1);
        let (b, k) = (g.un(U::Trunc, b, w), g.k(k as u64 & masc(w), w));
        let a = g.bin(B::Add, b, k);
        let a = g.un(U::Zext, a, 64);
        let (t, v) = g.tmp(w);
        q.efectos.push(Efecto::Leer { t, w, dir: a });
        g.un(U::Zext, v, 64)
    };
    match &mut q.fin {
        Fin::Llama { a, .. } => if let Some(x) = g.constante(*a) {
            let n = match ranura(x) {
                // Si no vuelve hay que saberlo ya, y la ranura aún depende de lo que valga r30: basta el propio trozo.
                Some(_) if e.firma(x).is_some_and(|f| f.no_vuelve) => g.k(x, 64),
                Some(s) => leida(g, q, s),
                None => g.k(global(x), 64),
            };
            if let Fin::Llama { a, .. } = &mut q.fin { *a = n }
        },
        Fin::Sigue(x) if x.0 != d.wrapping_add(4) => match ranura(x.0) {
            Some(s) => { let a = leida(g, q, s); q.fin = Fin::Indirecto(a) }
            None => salta(x),
        },
        Fin::Rama { si, no, .. } => { salta(si); salta(no) }
        _ => {}
    }
}
/// `__sparc_get_pc_thunk`: suma a un registro la dirección de la llamada. Se hace aquí mismo, como si no se llamara.
fn pide_pc_sparc(e: &dyn Entorno, g: &mut Grafo, d: u64, q: &mut Paso) {
    let Fin::Llama { a, vuelve } = q.fin else { return };
    let Some(r) = g.constante(a).and_then(|a| e.codigo(a)).and_then(crate::sparc::suma_pc) else { return };
    let r = Reg::x(r);
    let v = q.regs.iter().find(|x| x.0 == r).map_or_else(|| g.reg(r), |x| x.1);
    let w = e.convenio().ptr;
    let (v, k) = (g.un(U::Trunc, v, w), g.k(d & masc(w), w));
    let v = g.bin(B::Add, v, k);
    let v = g.un(U::Zext, v, 64);
    q.regs.retain(|x| x.0 != r);
    q.regs.push((r, v));
    q.fin = Fin::Sigue(Destino(vuelve, 0));
}
/// El código independiente de la posición de 32 bits averigua su dirección con `call` a la instrucción
/// siguiente, o a una función que solo copia la dirección de retorno en un registro.
fn pide_pc(e: &dyn Entorno, g: &mut Grafo, i: &Instruction) -> Option<Paso> {
    if i.mnemonic() != Mnemonic::Call || i.op_kind(0) != OpKind::NearBranch32 {
        return None;
    }
    let (a, sigue) = (i.near_branch32() as u64, i.next_ip32() as u64);
    let k = g.k(sigue, 64);
    let fin = Fin::Sigue(Destino(sigue, 0));
    if a == sigue {
        let sp = g.reg(Reg::RSP);
        let sp = g.un(U::Trunc, sp, 32);
        let m = g.k(-4i64 as u64, 32);
        let n = g.bin(B::Add, sp, m);
        let n = g.un(U::Zext, n, 64);
        let val = g.k(sigue, 32);
        return Some(Paso { efectos: vec![Efecto::Escribir { w: 32, dir: n, val }], regs: vec![(Reg::RSP, n)], fin });
    }
    match *e.codigo(a)?.first_chunk::<4>()? {
        // mov r32, [esp]; ret
        [0x8b, m, 0x24, 0xc3] if m & 0xc7 == 4 && m != 0x24 => Some(Paso { efectos: vec![], regs: vec![(Reg(m >> 3 & 7), k)], fin }),
        _ => None,
    }
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn conjunto_de_256() {
        let mut s = Regs::default();
        for n in 0..=255 {
            assert!(!s.tiene(Reg(n)));
            s.pon(Reg(n));
            assert!((0..=255).all(|k| s.tiene(Reg(k)) == (k <= n)));
        }
    }
    #[test]
    fn volatiles_y_guardados_no_se_cruzan() {
        for (k, c) in [&SYSV, &WIN64, &X86, &AAPCS64, &APPLE64, &ARM64_WIN, &GO_X64, &GO_X64_PILA, &GO_X64_BARRERA, &GO_ARM64, &GO_ARM64_PILA, &GO_ARM64_BARRERA, &LP64D, &LP64, &ILP32D, &ILP32, &AAPCS32, &AAPCS32_SUAVE, &PPC32, &SPARC32, &SPARC64, &M68K, &PPC64, &PPC64LE].into_iter().chain(&MIPS32).chain(&MIPS64).enumerate() {
            let v = Regs::de(c.volatiles);
            let mut vistos = Regs::default();
            for r in c.volatiles {
                assert!(!vistos.tiene(*r), "convenio {k}: {r:?} repetido");
                vistos.pon(*r);
            }
            // El de enlace está en las dos: una llamada lo cambia, y la función vuelve con el valor que traía.
            assert_eq!(v.comun(Regs::de(c.guardados)), Regs::de(c.enlace.as_slice()), "convenio {k}");
            if let Some(g) = &c.go {
                // La gorrutina y el marco se conservan; los argumentos y resultados, no.
                assert!(!v.tiene(c.sp) && c.enteros[..c.fijos].iter().chain(c.flotantes).chain(g.ent).chain(g.flot).all(|r| v.tiene(*r)), "convenio {k}");
                assert!(g.clase == ClaseGo::Pila || g.ceros.iter().chain(&g.gorrutina).all(|r| !v.tiene(*r)), "convenio {k}");
                continue;
            }
            assert!(!v.tiene(c.sp) && c.enteros.iter().chain(c.flotantes).chain([&c.ent, &c.seg]).all(|r| v.tiene(*r)), "convenio {k}");
        }
        let v = Regs::de(WIN64.volatiles);
        assert!(v.tiene(Reg::ymm(6, false)) && v.tiene(Reg::ymm(15, true)) && !v.tiene(Reg::xmm(6, false)) && !v.tiene(Reg::xmm(15, true)));
        assert!(v.tiene(Reg::st(0, true)) && v.tiene(Reg::cc(3)) && !v.tiene(Reg::CW) && !v.tiene(Reg::TOPE));
        assert!(!Regs::de(AAPCS64.volatiles).tiene(Reg::v(8, false)) && Regs::de(AAPCS64.volatiles).tiene(Reg::v(8, true)));
        assert!(Regs::de(AAPCS64.volatiles).tiene(Reg::x(18)) && !Regs::de(APPLE64.volatiles).tiene(Reg::x(18)));
    }
}
