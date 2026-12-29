//! Lo que cambia de una arquitectura a otra: registros, convenio de llamada y descodificación.
use crate::func::{Entorno, Firma, Lugar, Ret, PARAM};
use crate::ir::*;
use iced_x86::{Decoder, DecoderOptions, Instruction, Mnemonic, OpKind};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arq { X64, X86, Arm64 }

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
};
pub static WIN64: Convenio = Convenio {
    arq: Arq::X64, ptr: 64,
    enteros: &[Reg::RCX, Reg::RDX, Reg(8), Reg(9)], fijos: 4, flotantes: &seguidos::<4>(32, 2),
    ent: Reg::RAX, seg: Reg::RDX, flot: Some(Reg(32)), sp: Reg::RSP, enlace: None,
    volatiles: &VOL_WIN, guardados: &une::<8, 20, 28>([Reg(3), Reg(5), Reg(6), Reg(7), Reg(12), Reg(13), Reg(14), Reg(15)], seguidos(44, 1)),
    ret_pila: 8, pila0: 0x28, hueco: 8, comunes: true, al: false, var_pila: false, canario: None, go: None,
};
/// Sirve para cdecl, stdcall, thiscall, fastcall y las funciones locales de GCC con registros: cuáles
/// se usan y cuántos bytes de argumentos retira la función se ve en su código.
pub static X86: Convenio = Convenio {
    arq: Arq::X86, ptr: 32,
    enteros: &[Reg::RCX, Reg::RDX, Reg::RAX], fijos: 0, flotantes: &[],
    ent: Reg::RAX, seg: Reg::RDX, flot: None, sp: Reg::RSP, enlace: None,
    volatiles: &VOL_X86, guardados: &[Reg::RBX, Reg::RBP, Reg::RSI, Reg::RDI],
    ret_pila: 4, pila0: 4, hueco: 4, comunes: false, al: false, var_pila: true, canario: Some((Reg::GS, 0x14)), go: None,
};
pub static AAPCS64: Convenio = Convenio {
    arq: Arq::Arm64, ptr: 64,
    // X8 lleva la dirección del resultado cuando es una estructura grande.
    enteros: &seguidos::<9>(64, 1), fijos: 8, flotantes: &seguidos::<8>(96, 2),
    ent: Reg(64), seg: Reg(65), flot: Some(Reg(96)), sp: Reg::SP, enlace: Some(Reg(94)),
    volatiles: &VOL_ARM, guardados: &GUARDA_ARM,
    ret_pila: 0, pila0: 0, hueco: 8, comunes: false, al: false, var_pila: false, canario: Some((Reg::TPIDR, 0x28)), go: None,
};
/// X18 no se toca (es de la plataforma) y los argumentos variables van en la pila.
pub static APPLE64: Convenio = Convenio { volatiles: &VOL_ARM_WIN, var_pila: true, canario: None, ..AAPCS64 };
pub static ARM64_WIN: Convenio = Convenio { volatiles: &VOL_ARM_WIN, canario: None, ..AAPCS64 };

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
    /// ¿Es uno de los de Go, y de esta clase?
    pub fn es_go(&self, c: ClaseGo) -> bool {
        self.go.as_ref().is_some_and(|g| g.clase == c)
    }
    /// Registros de los `e` primeros resultados enteros y los `f` primeros de coma flotante.
    pub fn resultados(&self, (e, f): (u8, u8)) -> impl Iterator<Item = Reg> + '_ {
        let (a, b) = self.go.as_ref().map_or((&[][..], &[][..]), |g| (g.ent, g.flot));
        a.iter().take(e as usize).chain(b.iter().take(f as usize)).copied()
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
            (Ret::ParFlot, Some(f), [a, b, ..]) if f == *a && !self.comunes => *b,
            _ => self.seg,
        }
    }
    /// ¿Se devuelven valores por la pila de la x87? Los `long double` de System V y todo flotante en 32 bits.
    pub fn x87(&self) -> bool {
        matches!(self.arq, Arq::X64 | Arq::X86) && !self.comunes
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
        match self.arq { Arq::X64 | Arq::X86 => (32..64).contains(&r.0), Arq::Arm64 => (96..160).contains(&r.0) }
    }
}

/// Instrucción descodificada.
#[derive(Clone, Copy, Debug)]
pub enum Instr {
    X86(Instruction),
    /// Dirección, palabra y bytes que ocupa.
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
            Instr::Fija(_, p, _) => *p == 0xd503_201f,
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
            let ps = crate::x86::traducir_ampliado(g, &i);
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
    }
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
        for (k, c) in [&SYSV, &WIN64, &X86, &AAPCS64, &APPLE64, &ARM64_WIN, &GO_X64, &GO_X64_PILA, &GO_X64_BARRERA, &GO_ARM64, &GO_ARM64_PILA, &GO_ARM64_BARRERA].into_iter().enumerate() {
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
