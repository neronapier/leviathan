//! Programas de Go: con qué convenio se llama a cada función, qué devuelve y qué rutinas del runtime son especiales.
use lev_binario::go_meta::{self, AbiGo, Go};
use lev_binario::{Arquitectura, Binario};
use lev_nucleo::convenio::*;
use lev_nucleo::func::{Firma, Lugar, Ret};
use rustc_hash::{FxHashMap, FxHashSet};

pub(crate) struct Programa {
    pub(crate) datos: Go,
    /// El convenio de registros, que es el de cualquier llamada por puntero.
    pub(crate) interna: &'static Convenio,
    pila: &'static Convenio,
    barrera: &'static Convenio,
    /// Rutinas que amplían la pila y vuelven a empezar la función.
    pub(crate) amplia: FxHashSet<u64>,
    /// Funciones cuya dirección está guardada en los datos: se las puede llamar por puntero.
    pub(crate) citadas: FxHashSet<u64>,
    /// Rutinas del runtime cuya firma no se ve en su código.
    fijas: FxHashMap<u64, Firma>,
}

const SIN_CONVENIO: &str = "Go: rutina de ensamblador que no dice con qué convenio se la llama";
const FUERA: &str = "Go: rutina del runtime que lee o cambia el estado de la gorrutina fuera de todo convenio";

/// Rutinas que no vuelven a quien las llama y no lo muestran en su código.
const SIN_VUELTA: &[&str] = &["runtime.panicBounds", "runtime.gogo", "runtime.goexit", "runtime.abort", "runtime.exit", "runtime.gopanic", "runtime.throw", "runtime.fatal", "runtime.fatalthrow", "runtime.fatalpanic"];
/// Cambian de pila o de gorrutina: su efecto no es el de una función.
const FUERA_DE_CONVENIO: &[&str] = &["runtime.gogo", "runtime.mcall", "runtime.systemstack", "runtime.morestack", "runtime.morestack_noctxt", "runtime.asmcgocall", "runtime.cgocallback", "runtime.goexit", "runtime.rt0_go", "runtime.mstart", "runtime.sigreturn__sigaction", "runtime.asyncPreempt", "runtime.debugCallV2", "runtime.panicBounds", "runtime.sigtramp", "runtime.sigreturn"];

/// Registros de argumentos y de resultados de las rutinas de ensamblador que el runtime declara en Go.
const DECLARADAS: &[(&str, u8, u8)] = &[
    ("internal/runtime/syscall/linux.Syscall6", 7, 3), ("internal/runtime/maps.memHashAES", 3, 1), ("internal/runtime/maps.memHash32AES", 2, 1),
    ("internal/runtime/maps.memHash64AES", 2, 1), ("runtime.memhash", 3, 1), ("runtime.memhash32", 2, 1), ("runtime.memhash64", 2, 1), ("runtime.strhash", 2, 1),
    ("runtime.memequal", 3, 1), ("runtime.memequal_varlen", 2, 1), ("internal/bytealg.Compare", 6, 1), ("runtime.cmpstring", 4, 1),
    ("internal/bytealg.IndexByte", 4, 1), ("internal/bytealg.IndexByteString", 3, 1), ("internal/bytealg.Count", 4, 1), ("internal/bytealg.CountString", 3, 1),
    ("internal/bytealg.Index", 6, 1), ("internal/bytealg.IndexString", 4, 1), ("runtime.memmove", 3, 0), ("runtime.memclrNoHeapPointers", 2, 0),
    ("internal/chacha8rand.block", 3, 0), ("runtime.vgetrandom1", 5, 1), ("time.now", 0, 3), ("runtime.getfp", 0, 1), ("runtime.publicationBarrier", 0, 0),
    ("runtime.mcall", 1, 0), ("runtime.switchToCrashStack0", 1, 0), ("runtime.mapinitnoop", 0, 0),
];

impl Programa {
    pub(crate) fn nuevo(bin: &Binario) -> Option<Self> {
        let (interna, pila, barrera) = match bin.arquitectura {
            Arquitectura::X86_64 => (&GO_X64, &GO_X64_PILA, &GO_X64_BARRERA),
            Arquitectura::Arm64 => (&GO_ARM64, &GO_ARM64_PILA, &GO_ARM64_BARRERA),
            _ => return None,
        };
        let datos = go_meta::leer(bin)?;
        let con = |ns: &[&str]| -> FxHashSet<u64> { datos.funciones.iter().filter(|f| ns.contains(&f.1.nombre.as_str())).map(|f| *f.0).collect() };
        let amplia = con(&["runtime.morestack", "runtime.morestack_noctxt", "runtime.morestackc"]);
        let fijas = con(&["runtime.panicBounds"]).into_iter().map(|d| (d, Firma { nombre: String::new(), params: vec![], ret: Ret::Nada, variadica: false, no_vuelve: true, modifica: None, limpia: 0 })).collect();
        let citadas = bin.regiones.iter().filter(|r| !r.x).flat_map(|r| {
            let salto = r.dir.next_multiple_of(8) - r.dir;
            r.datos.get(salto as usize..).unwrap_or_default().chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        }).filter(|d| datos.funciones.contains_key(d)).collect();
        Some(Self { interna, pila, barrera, amplia, citadas, fijas, datos })
    }
    pub(crate) fn convenio(&self, d: u64) -> &'static Convenio {
        match self.datos.funciones.get(&d).map(|f| f.abi) {
            Some(AbiGo::Pila) => self.pila,
            Some(AbiGo::Barrera) => self.barrera,
            _ => self.interna,
        }
    }
    pub(crate) fn firma(&self, d: u64) -> Option<Firma> {
        self.fijas.get(&d).cloned()
    }
    /// Firma de una función cuyo código no se sabe traducir. Con ABI0 no hay duda: recibe la dirección de sus argumentos.
    /// De las rutinas de ensamblador con argumentos en registros se conoce la que declara el runtime.
    pub(crate) fn respaldo(&self, d: u64) -> Option<Firma> {
        let f = self.datos.funciones.get(&d)?;
        let (n, ret) = match f.abi {
            AbiGo::Pila => (1, Ret::Nada),
            AbiGo::Interna => match DECLARADAS.iter().find(|x| x.0 == f.nombre) {
                Some(x) => (x.1, Ret::de_cuenta((x.2, 0))),
                None if self.no_vuelve(d) => (0, Ret::Nada),
                None => return None,
            },
            _ => return None,
        };
        Some(Firma { nombre: String::new(), params: (0..n).map(|k| (Lugar::Entero(k), 64)).collect(), ret, variadica: false, no_vuelve: self.no_vuelve(d), modifica: None, limpia: 0 })
    }
    pub(crate) fn no_vuelve(&self, d: u64) -> bool {
        self.datos.funciones.get(&d).is_some_and(|f| SIN_VUELTA.contains(&f.nombre.as_str()))
    }
    pub(crate) fn resultados(&self, d: u64) -> Option<(u8, u8)> {
        let f = self.datos.funciones.get(&d)?;
        match f.abi { AbiGo::Interna => f.firma.as_ref().map(|f| f.resultados), AbiGo::Pila => Some((0, 0)), _ => None }
    }
    /// Registros de argumentos que recibe como mucho. Los que guarda al ampliar la pila son exactos; el número de valores
    /// que da la tabla es un tope para cada clase.
    pub(crate) fn entradas(&self, d: u64, guarda: Option<(u8, u8)>) -> Option<(u8, u8)> {
        let f = self.datos.funciones.get(&d).filter(|f| !f.ensamblador)?;
        guarda.or(f.componentes.map(|n| (n, n)))
    }
    pub(crate) fn duda(&self, d: u64) -> Option<&'static str> {
        let Some(f) = self.datos.funciones.get(&d) else { return Some(SIN_CONVENIO) };
        if FUERA_DE_CONVENIO.contains(&f.nombre.as_str()) { return Some(FUERA) }
        (f.abi == AbiGo::Desconocida).then_some(SIN_CONVENIO)
    }
    /// Lo que el binario dice de la función, y lo que se deduce, cada cosa por su nombre.
    pub(crate) fn comentario(&self, d: u64) -> Option<String> {
        let f = self.datos.funciones.get(&d)?;
        // Un nombre no puede cerrar el comentario.
        let limpio = |s: &str| s.replace("*/", "* /").replace("/*", "/ *");
        let mut v = vec![format!("Go: {}", limpio(&f.nombre))];
        if let Some(a) = &f.archivo {
            v.push(format!("{}{} [hecho: pclntab]", limpio(a), f.linea.map_or(String::new(), |l| format!(":{l}"))));
        }
        if let Some(s) = &f.firma { v.push(format!("{} [hecho: tipos]", limpio(&s.texto))) }
        let c = match f.abi {
            AbiGo::Interna => "argumentos en registros (ABIInternal)",
            AbiGo::Pila => "argumentos y resultados en la pila (ABI0)",
            AbiGo::Barrera => "barrera de escritura: solo cambia el registro en que devuelve",
            AbiGo::Desconocida => "convenio desconocido",
        };
        v.push(if f.abi == AbiGo::Desconocida { c.into() } else { format!("{c} [{}]", if f.abi_hecho { "hecho" } else { "deducido" }) });
        Some(format!("/* {} */\n", v.join("\n * ")))
    }
}
