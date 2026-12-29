//! Plugins de terceros: módulos de WebAssembly que añaden formatos sin recompilar Leviathan.
//!
//! Un plugin no puede tocar el sistema: no se le ofrece ninguna función, y un módulo que importe algo se rechaza.
//! Solo recibe los bytes del archivo y devuelve texto. Memoria y trabajo están acotados, y cada llamada empieza de
//! cero, así que el resultado depende solo de la entrada. La interfaz se describe en `plugins/LEEME.md`.
#![forbid(unsafe_code)]

use lev_comun::{Archivo, Salida};
use serde::Deserialize;
use std::path::{Path, PathBuf};
use wasmi::{AsContextMut, Config, Engine, Instance, Linker, Memory, Module, Store, StoreLimits, StoreLimitsBuilder, WasmParams, WasmResults};

/// Versión de la interfaz que entiende este programa.
pub const INTERFAZ: i32 = 1;
/// Lo que ve un plugin al reconocer: basta para cualquier cabecera.
pub const PRINCIPIO: usize = 64 << 10;
const MAX_MODULO: u64 = 64 << 20;
const MAX_MEMORIA: usize = 2 << 30;
const MAX_FICHA: usize = 64 << 10;
const MAX_SALIDA: usize = 512 << 20;
/// Pasos del intérprete. Son un límite de trabajo y no de reloj: el resultado no depende de la carga de la máquina.
const PASOS_RECONOCER: u64 = 20_000_000;
const PASOS_DECOMPILAR: u64 = 20_000_000_000;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ficha {
    pub nombre: String,
    /// Lenguaje en que se escribió el programa.
    pub lenguaje: String,
    #[serde(default)]
    pub compilador: String,
    /// Lenguaje del código que entrega.
    pub salida: String,
    /// Nombres de los formatos que reconoce.
    pub formatos: Vec<String>,
}

#[derive(Deserialize)]
struct Fuente {
    ruta: String,
    texto: String,
}
#[derive(Deserialize)]
struct Respuesta {
    #[serde(default)]
    archivos: Vec<Fuente>,
    #[serde(default)]
    notas: Vec<String>,
    error: Option<String>,
}

pub struct Plugin {
    pub ficha: Ficha,
    pub origen: PathBuf,
    modulo: Module,
}

struct Sesion {
    s: Store<StoreLimits>,
    i: Instance,
    m: Memory,
}
fn e(que: &str) -> impl Fn(wasmi::Error) -> String + '_ {
    move |x| match x.as_trap_code() {
        Some(wasmi::TrapCode::OutOfFuel) => format!("{que}: ha superado el límite de trabajo"),
        _ => format!("{que}: {x}"),
    }
}

impl Sesion {
    fn nueva(modulo: &Module, pasos: u64) -> Result<Self, String> {
        let limites = StoreLimitsBuilder::new().memory_size(MAX_MEMORIA).table_elements(1 << 20).instances(1).memories(1).tables(8).build();
        let mut s = Store::new(modulo.engine(), limites);
        s.limiter(|l| l);
        s.set_fuel(pasos).map_err(e("límite de trabajo"))?;
        let i = Linker::new(modulo.engine()).instantiate_and_start(&mut s, modulo).map_err(e("no arranca"))?;
        let m = i.get_memory(&s, "memory").ok_or("no exporta su memoria («memory»)")?;
        Ok(Sesion { s, i, m })
    }
    fn llamar<P: WasmParams, R: WasmResults>(&mut self, f: &str, p: P) -> Result<R, String> {
        let g = self.i.get_typed_func::<P, R>(&self.s, f).map_err(e(f))?;
        g.call(self.s.as_context_mut(), p).map_err(e(f))
    }
    /// Copia `b` en la memoria del plugin.
    fn dejar(&mut self, b: &[u8]) -> Result<(i32, i32), String> {
        let n = i32::try_from(b.len()).map_err(|_| "el archivo es demasiado grande para un plugin")?;
        let p: i32 = self.llamar("lev_reservar", n)?;
        let i = p as u32 as usize;
        self.m.data_mut(&mut self.s).get_mut(i..i + b.len()).ok_or("lev_reservar: devuelve una zona fuera de su memoria")?.copy_from_slice(b);
        Ok((p, n))
    }
    /// Texto que devuelve una función: dirección en los 32 bits altos y longitud en los bajos.
    fn texto(&self, v: i64, max: usize) -> Result<&str, String> {
        let (i, n) = ((v as u64 >> 32) as usize, v as u32 as usize);
        if n > max {
            return Err("devuelve demasiados datos".into());
        }
        std::str::from_utf8(self.m.data(&self.s).get(i..i + n).ok_or("devuelve una zona fuera de su memoria")?).map_err(|_| "devuelve texto que no es UTF-8".into())
    }
}

impl Plugin {
    pub fn cargar(origen: &Path) -> Result<Self, String> {
        let n = std::fs::metadata(origen).map_err(|x| x.to_string())?.len();
        if n > MAX_MODULO {
            return Err("el módulo es demasiado grande".into());
        }
        Self::de_bytes(&std::fs::read(origen).map_err(|x| x.to_string())?, origen)
    }
    pub fn de_bytes(b: &[u8], origen: &Path) -> Result<Self, String> {
        let mut c = Config::default();
        c.consume_fuel(true);
        let modulo = Module::new(&Engine::new(&c), b).map_err(e("módulo no válido"))?;
        if let Some(i) = modulo.imports().next() {
            return Err(format!("importa «{}.{}», y un plugin no puede usar nada de fuera", i.module(), i.name()));
        }
        let mut s = Sesion::nueva(&modulo, PASOS_RECONOCER)?;
        let v: i32 = s.llamar("lev_interfaz", ())?;
        if v != INTERFAZ {
            return Err(format!("usa la versión {v} de la interfaz, y aquí se entiende la {INTERFAZ}"));
        }
        let f: i64 = s.llamar("lev_ficha", ())?;
        let ficha: Ficha = serde_json::from_str(s.texto(f, MAX_FICHA)?).map_err(|x| format!("ficha no válida: {x}"))?;
        if ficha.nombre.trim().is_empty() || ficha.formatos.is_empty() || ficha.formatos.iter().any(|f| f.trim().is_empty()) {
            return Err("la ficha no dice su nombre o sus formatos".into());
        }
        if !ficha.salida.chars().any(char::is_alphanumeric) {
            return Err("la ficha no dice el lenguaje de salida".into());
        }
        Ok(Plugin { ficha, origen: origen.into(), modulo })
    }
    /// Posición en `ficha.formatos`. Un plugin que falla no reconoce nada.
    pub fn reconocer(&self, b: &[u8]) -> Option<usize> {
        let mut s = Sesion::nueva(&self.modulo, PASOS_RECONOCER).ok()?;
        let (p, n) = s.dejar(&b[..b.len().min(PRINCIPIO)]).ok()?;
        let r: i32 = s.llamar("lev_reconocer", (p, n, b.len() as i64)).ok()?;
        usize::try_from(r).ok()?.checked_sub(1).filter(|k| *k < self.ficha.formatos.len())
    }
    /// `lenguaje` de la salida queda vacío: lo pone quien conoce la ficha.
    pub fn decompilar(&self, b: &[u8]) -> Result<Salida, String> {
        let mut s = Sesion::nueva(&self.modulo, PASOS_DECOMPILAR)?;
        let (p, n) = s.dejar(b)?;
        let v: i64 = s.llamar("lev_decompilar", (p, n))?;
        let r: Respuesta = serde_json::from_str(s.texto(v, MAX_SALIDA)?).map_err(|x| format!("respuesta no válida: {x}"))?;
        if let Some(x) = r.error {
            return Err(x);
        }
        Ok(Salida { lenguaje: "", archivos: r.archivos.into_iter().map(|a| Archivo { ruta: a.ruta, texto: a.texto }).collect(), notas: r.notas, ..Default::default() })
    }
}

/// Carga los `.wasm` de una carpeta, por orden de nombre. Los que no sirven se devuelven aparte, con el motivo.
pub fn cargar_carpeta(d: &Path) -> (Vec<Plugin>, Vec<(PathBuf, String)>) {
    let mut v: Vec<PathBuf> = std::fs::read_dir(d).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "wasm")).collect();
    v.sort();
    let (mut bien, mut mal) = (vec![], vec![]);
    for p in v {
        match Plugin::cargar(&p) {
            Ok(x) => bien.push(x),
            Err(x) => mal.push((p, x)),
        }
    }
    (bien, mal)
}
