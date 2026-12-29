//! Modelo de un ejecutable cargado. Todas las direcciones son las de enlace (sin reubicar la base).

use crate::depuracion::Depuracion;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Formato {
    #[default]
    Elf,
    Pe,
    MachO,
    /// Objeto COFF suelto (`.obj`).
    Coff,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Clase {
    #[default]
    Ejecutable,
    Biblioteca,
    Objeto,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Arquitectura {
    #[default]
    X86_64,
    X86,
    Arm64,
    Riscv64,
    Riscv32,
    /// A32 y Thumb: el bit 0 de una dirección de función dice cuál.
    Arm32,
    Mips32,
    Mips64,
    Ppc32,
    Ppc64,
    Sparc32,
    Sparc64,
    M68k,
}

impl Arquitectura {
    /// Las instrucciones empiezan siempre en múltiplos de estos bytes.
    pub fn alineacion(self) -> u64 {
        match self {
            Self::X86_64 | Self::X86 => 1,
            Self::Arm64 | Self::Mips32 | Self::Mips64 | Self::Ppc32 | Self::Ppc64 | Self::Sparc32 | Self::Sparc64 => 4,
            Self::Riscv64 | Self::Riscv32 | Self::Arm32 | Self::M68k => 2,
        }
    }
    pub(crate) fn es_x86(self) -> bool {
        matches!(self, Self::X86_64 | Self::X86)
    }
    pub(crate) fn es_mips(self) -> bool {
        matches!(self, Self::Mips32 | Self::Mips64)
    }
    pub(crate) fn es_ppc(self) -> bool {
        matches!(self, Self::Ppc32 | Self::Ppc64)
    }
    pub(crate) fn es_sparc(self) -> bool {
        matches!(self, Self::Sparc32 | Self::Sparc64)
    }
    pub fn bytes_puntero(self) -> usize {
        if matches!(self, Self::X86 | Self::Riscv32 | Self::Arm32 | Self::Mips32 | Self::Ppc32 | Self::Sparc32 | Self::M68k) { 4 } else { 8 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Abi {
    /// System V AMD64.
    #[default]
    SysV,
    /// Windows x64.
    Win64,
    /// System V i386 (todo en la pila).
    SysV32,
    /// Windows de 32 bits (cdecl, stdcall, fastcall y thiscall conviven).
    Win32,
    Aapcs64,
    /// Windows sobre ARM64: AAPCS64 salvo las variádicas.
    WinArm64,
    /// Apple sobre ARM64: las variádicas viajan siempre en la pila.
    AppleArm64,
    /// RISC-V de 64 bits con los `double` en registros de coma flotante.
    Lp64d,
    /// RISC-V de 64 bits sin registros de coma flotante para los argumentos.
    Lp64,
    /// RISC-V de 32 bits, con y sin argumentos en coma flotante.
    Ilp32d,
    Ilp32,
    /// AAPCS de 32 bits con los reales en registros de VFP (`hf`).
    Aapcs32,
    /// AAPCS de 32 bits con los reales en registros enteros.
    Aapcs32Suave,
    /// MIPS: o32 con 32 bits y n64 con 64.
    Mips(Mips),
    /// PowerPC de 32 bits, System V.
    Ppc32,
    /// PowerPC de 64 bits, ELFv2.
    Ppc64 { mayor: bool },
    /// SPARC V8, System V.
    Sparc32,
    /// SPARC V9.
    Sparc64,
    /// Motorola 68000, System V con los punteros devueltos en a0 y en d0.
    M68k,
}
/// Variantes del convenio de MIPS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mips {
    pub x64: bool,
    pub mayor: bool,
    /// Los reales viajan en registros enteros.
    pub suave: bool,
    /// Registros reales de 64 bits (siempre en n64).
    pub fr: bool,
    /// Conversiones a entero y NaN de IEEE 754-2008.
    pub nan2008: bool,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Region {
    pub nombre: String,
    pub dir: u64,
    /// Puede ser más corto que `tam`; el resto vale cero (`.bss`).
    pub datos: Vec<u8>,
    pub tam: u64,
    pub r: bool,
    pub w: bool,
    pub x: bool,
}

impl Region {
    pub fn fin(&self) -> u64 {
        self.dir.saturating_add(self.tam)
    }
    pub fn contiene(&self, dir: u64) -> bool {
        dir >= self.dir && dir < self.fin()
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Importacion {
    /// Nombre legible; el original queda en `original`.
    pub nombre: String,
    pub original: String,
    /// Vacía si el formato no la indica (ELF sin versión de símbolo).
    pub biblioteca: String,
    /// Dirección de la entrada de IAT o GOT que recibirá la dirección real.
    pub ranura: Option<u64>,
    /// Código local que solo salta a la ranura (PLT, `__stubs`, thunk de la IAT).
    pub trampolin: Option<u64>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Simbolo {
    pub nombre: String,
    pub original: String,
    pub dir: u64,
    pub tam: u64,
    pub es_funcion: bool,
    pub exportado: bool,
}

/// De dónde sale el inicio de una función, de más a menos fiable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Origen {
    Simbolo,
    Depuracion,
    Pclntab,
    /// `.pdata`.
    Pdata,
    EhFrame,
    FunctionStarts,
    Exportacion,
    Entrada,
    /// `.init_array`, `.fini_array`, `DT_INIT`, retrollamadas TLS y resolutores IFUNC.
    Inicializador,
    /// Rutina de personalidad o manejador citado por los datos de excepciones.
    Excepciones,
    /// Destino de un CALL directo alcanzado desde código seguro.
    Llamada,
    /// Dirección que la función de entrada entrega al cargador de C (`main`).
    ArgumentoDeEntrada,
    /// Destino de un CALL hallado en código que no se alcanzó con seguridad.
    LlamadaDudosa,
    /// Destino de un salto que abandona su función.
    SaltoDeCola,
    /// Dirección de código guardada en datos.
    PunteroEnDatos,
    /// Dirección de código que calcula una instrucción.
    PunteroEnCodigo,
    /// Código coherente en un hueco que nadie cita.
    Hueco,
}

impl Origen {
    /// Verdadero si basta por sí solo para afirmar que ahí empieza una función.
    pub fn es_seguro(self) -> bool {
        self <= Self::ArgumentoDeEntrada
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Confianza {
    Segura,
    Probable,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Candidata {
    pub dir: u64,
    /// Primer byte tras la función: el declarado por el formato o, si no lo hay, el alcanzado al recorrerla.
    pub fin: Option<u64>,
    pub nombre: Option<String>,
    pub origen: Origen,
    pub confianza: Confianza,
    /// Verdadero si se demostró que no vuelve a quien la llama.
    pub no_retorna: bool,
}

/// Trozo separado del cuerpo de una función (`.cold`, `.pdata` encadenada): no es una función.
#[derive(Clone, Debug, PartialEq)]
pub struct Fragmento {
    pub dir: u64,
    pub fin: Option<u64>,
    pub padre: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaseCadena {
    /// Terminada en cero.
    C,
    Utf16,
    /// Con longitud aparte, citada por un par (puntero, longitud) como en Rust y Go.
    ConLongitud,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Cadena {
    pub dir: u64,
    pub texto: String,
    pub clase: ClaseCadena,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReferenciaPdb {
    pub ruta: String,
    pub guid: [u8; 16],
    pub edad: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Binario {
    pub formato: Formato,
    pub clase: Clase,
    pub arquitectura: Arquitectura,
    pub abi: Abi,
    /// Orden de bytes de los datos: verdadero si va primero el de más peso.
    pub mayor: bool,
    /// Valor del registro de datos globales (`gp`), fijo en todo el programa.
    pub gp: Option<u64>,
    /// Trae datos propios de cada hilo (`PT_TLS`).
    pub hilo: bool,
    pub base: u64,
    pub entrada: Option<u64>,
    /// Ordenadas por dirección y sin solaparse.
    pub regiones: Vec<Region>,
    pub importaciones: Vec<Importacion>,
    pub simbolos: Vec<Simbolo>,
    /// Ordenadas por dirección.
    pub funciones: Vec<Candidata>,
    pub fragmentos: Vec<Fragmento>,
    /// Trampolines (entradas de la PLT) que llevan a una función del propio programa, y a cuál. Ordenados.
    pub enlaces: Vec<(u64, u64)>,
    /// Entradas de código a mitad de función: bloques `catch` y de limpieza.
    pub aterrizajes: Vec<u64>,
    pub cadenas: Vec<Cadena>,
    pub depuracion: Option<Depuracion>,
    pub pdb: Option<ReferenciaPdb>,
    /// Versión de la pclntab, si es un programa de Go.
    pub go: Option<String>,
    /// Lo que no se pudo leer, dicho con claridad.
    pub notas: Vec<String>,
}

impl Binario {
    pub fn region(&self, dir: u64) -> Option<&Region> {
        region_en(&self.regiones, dir)
    }

    /// Bytes presentes en el archivo desde `dir` hasta el final de su región.
    pub fn desde(&self, dir: u64) -> Option<&[u8]> {
        let r = self.region(dir)?;
        r.datos.get((dir - r.dir) as usize..)
    }

    /// `n` bytes desde `dir`; la parte no inicializada vale cero.
    pub fn leer<const N: usize>(&self, dir: u64) -> Option<[u8; N]> {
        let r = self.region(dir)?;
        if r.fin() - dir < N as u64 {
            return None;
        }
        let mut b = [0; N];
        if let Some(d) = r.datos.get((dir - r.dir) as usize..) {
            let n = d.len().min(N);
            b[..n].copy_from_slice(&d[..n]);
        }
        Some(b)
    }
    /// Orden de los bytes en memoria.
    pub fn orden(&self) -> crate::lectura::Orden {
        crate::lectura::Orden { mayor: self.mayor }
    }
    pub fn u32(&self, dir: u64) -> Option<u32> {
        self.leer(dir).map(if self.mayor { u32::from_be_bytes } else { u32::from_le_bytes })
    }
    pub fn u16(&self, dir: u64) -> Option<u16> {
        self.leer(dir).map(if self.mayor { u16::from_be_bytes } else { u16::from_le_bytes })
    }
    pub fn u64(&self, dir: u64) -> Option<u64> {
        self.leer(dir).map(if self.mayor { u64::from_be_bytes } else { u64::from_le_bytes })
    }
    pub fn puntero(&self, dir: u64) -> Option<u64> {
        if self.arquitectura.bytes_puntero() == 4 { self.u32(dir).map(u64::from) } else { self.u64(dir) }
    }
    pub fn es_codigo(&self, dir: u64) -> bool {
        self.region(dir).is_some_and(|r| r.x && dir - r.dir < r.datos.len() as u64)
    }
    /// Registros generales que siempre valen lo mismo al entrar en la función de `dir`.
    pub fn valores_de_entrada(&self, dir: u64) -> Vec<(u8, u64)> {
        if self.arquitectura == Arquitectura::Ppc64 {
            // r2 es la base de la TOC, y r12 trae la dirección de la función que la calcula con ella.
            let calcula = crate::ppc::global(self, dir.wrapping_add(8)) == dir;
            return self.gp.map(|v| (2, v)).into_iter().chain(calcula.then_some((12, dir))).collect();
        }
        if self.arquitectura == Arquitectura::Ppc32 {
            return self.gp.filter(|_| crate::ppc::plt_con_base(self, dir)).map(|v| (30, v)).into_iter().collect();
        }
        // En RISC-V, `gp` es x3. En MIPS es x28, y el código independiente de la posición lo calcula con t9 (x25), que por
        // convenio trae la dirección de la función.
        let gp = if self.arquitectura.es_mips() { 28 } else { 3 };
        self.gp.map(|v| (gp, v)).into_iter().chain(self.arquitectura.es_mips().then_some((25, dir))).collect()
    }
    pub fn funcion(&self, dir: u64) -> Option<&Candidata> {
        self.funciones.binary_search_by_key(&dir, |f| f.dir).ok().map(|i| &self.funciones[i])
    }
}

pub(crate) fn region_en(regiones: &[Region], dir: u64) -> Option<&Region> {
    let i = regiones.partition_point(|r| r.dir <= dir);
    regiones[..i].last().filter(|r| r.contiene(dir))
}
