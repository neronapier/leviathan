//! Lo que un programa de Go lleva consigo aunque se le quiten los símbolos: por cada función, archivo, línea y si es
//! ensamblador (`pclntab`), y los tipos que el programa usa al ejecutarse, con sus métodos y sus itabs.
//!
//! La `pclntab` no dice con qué convenio se llama a cada función. Se sabe por el símbolo, por la pareja que forman una
//! función y su envoltorio, o por el nombre; si nada lo dice, queda como desconocido.

use crate::depuracion::*;
use crate::lectura::{cadena, u16, u32, u64};
use crate::modelo::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiGo {
    /// Argumentos y resultados en registros.
    Interna,
    /// ABI0: argumentos y resultados en la pila.
    Pila,
    /// `gcWriteBarrier`: solo cambia el registro en que devuelve.
    Barrera,
    /// Una rutina de ensamblador que no dice cómo se la llama.
    Desconocida,
}
#[derive(Clone, Debug)]
pub struct FuncionGo {
    pub nombre: String,
    pub ensamblador: bool,
    /// Código generado por el compilador para adaptar un convenio o un receptor.
    pub envoltorio: bool,
    pub archivo: Option<String>,
    pub linea: Option<u32>,
    pub abi: AbiGo,
    /// El convenio lo dice el binario; si no, se deduce.
    pub abi_hecho: bool,
    /// Bytes de argumentos y resultados en la pila, incluido el sitio para guardar los registros.
    pub args: Option<u32>,
    /// Valores sueltos en que se descomponen los argumentos, si la tabla los da todos: ocupan como mucho esos registros.
    pub componentes: Option<u8>,
    pub firma: Option<FirmaGo>,
}
/// Firma que consta en los tipos de los métodos.
#[derive(Clone, Debug, PartialEq)]
pub struct FirmaGo {
    /// Como se escribe en Go, con el receptor.
    pub texto: String,
    /// Registros enteros y de coma flotante que ocupan los resultados.
    pub resultados: (u8, u8),
    /// Algún resultado va en la pila.
    pub en_pila: bool,
    /// Registros que ocupan los argumentos, si se conocen todos sus tipos.
    pub entradas: Option<(u8, u8)>,
    /// Cada argumento: nombre, tipo, y su primer registro entero y cuántos ocupa si solo va en enteros.
    pub argumentos: Vec<(String, String, Option<(u8, u8)>)>,
    /// De dónde sale: `tipos` o `DWARF`.
    pub fuente: &'static str,
}
#[derive(Clone, Debug)]
pub struct TipoGo {
    pub nombre: String,
    pub tam: u64,
    pub clase: ClaseTipoGo,
}
#[derive(Clone, Debug, PartialEq)]
pub enum ClaseTipoGo {
    Entero(u8),
    Flotante(u8),
    Complejo(u8),
    Puntero(u64),
    Vector(u64, u64),
    /// Una palabra: canal, mapa, función o `unsafe.Pointer`.
    Palabra,
    Cadena,
    Rebanada(u64),
    Interfaz(Vec<(String, u64)>),
    Estructura(Vec<(String, u64, u64)>),
}
/// Tabla de métodos con que un tipo concreto cumple una interfaz.
#[derive(Clone, Debug, PartialEq)]
pub struct Itab {
    pub dir: u64,
    pub interfaz: u64,
    pub tipo: u64,
    /// Dirección de cada método, en el orden de la interfaz.
    pub metodos: Vec<u64>,
}
#[derive(Clone, Debug, Default)]
pub struct Go {
    /// `go1.27.4`, de la información de compilación.
    pub version: Option<String>,
    pub funciones: FxHashMap<u64, FuncionGo>,
    /// Por la dirección de su descriptor.
    pub tipos: FxHashMap<u64, TipoGo>,
    pub itabs: Vec<Itab>,
    /// Lo que no se pudo aprovechar, y por qué.
    pub notas: Vec<String>,
}

/// Rutinas de ensamblador escritas para recibir los argumentos en registros (`<ABIInternal>`), según las fuentes de Go
/// 1.27. No son las mismas en cada arquitectura: `IndexByte` va por la pila en x86-64 y en registros en ARM64.
const INTERNAS: &[&str] = &[
    "internal/bytealg.Compare", "internal/chacha8rand.block", "internal/runtime/maps.memHash32AES", "internal/runtime/maps.memHash64AES",
    "internal/runtime/maps.memHashAES", "internal/runtime/syscall/windows.StdCall", "runtime.cmpstring", "runtime.debugCallV2", "runtime.getfp",
    "runtime.mapinitnoop", "runtime.mcall", "runtime.memclrNoHeapPointers", "runtime.memequal", "runtime.memequal_varlen", "runtime.memmove",
    "runtime.panicBounds", "runtime.raceread", "runtime.racereadrange", "runtime.racewrite", "runtime.racewriterange", "runtime.rt0_lib_go",
    "runtime.switchToCrashStack0", "runtime.vgetrandom1",
];
const INTERNAS_X64: &[&str] = &["internal/runtime/maps.checkMasksAndShiftsAlignment", "internal/runtime/syscall/linux.Syscall6", "runtime.publicationBarrier", "time.now"];
const INTERNAS_ARM64: &[&str] = &[
    "internal/bytealg.Count", "internal/bytealg.CountString", "internal/bytealg.Index", "internal/bytealg.IndexByte", "internal/bytealg.IndexByteString",
    "internal/bytealg.IndexString", "runtime.racefuncenter", "runtime.racefuncexit",
];

/// Tipos que se recorren como mucho para repartir un valor: con más, no cabe en registros.
const GAS: u32 = 200;
/// Tamaño del descriptor de un mapa.
const MAPA: usize = 136;

struct Modulo<'a> {
    bin: &'a Binario,
    /// Direcciones de `types` y del código.
    tipos: u64,
    texto: u64,
    cadenas: FxHashMap<u64, TipoGo>,
}

pub fn leer(bin: &Binario) -> Option<Go> {
    bin.go.as_ref()?;
    let ancho = bin.arquitectura.bytes_puntero();
    let (dir, pcln) = bin.regiones.iter().filter(|r| !r.x).find_map(|r| {
        (0..r.datos.len()).step_by(4).find(|p| matches!(u32(&r.datos, *p), Some(0xffff_fff0 | 0xffff_fff1)) && r.datos.get(p + 7) == Some(&(ancho as u8)) && r.datos.get(p + 4..p + 6) == Some(&[0, 0])).map(|p| (r.dir + p as u64, &r.datos[p..]))
    })?;
    let mut g = Go { version: version(bin), ..Default::default() };
    let menor: Option<u32> = g.version.as_ref().and_then(|v| v.strip_prefix("go1.")?.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok());
    let infos = funciones(bin, dir, pcln, ancho, &mut g)?;
    if let Some(dep) = &bin.depuracion {
        de_depuracion(bin, dep, &mut g);
    }
    // Los campos de `moduledata` cambian de una versión a otra: solo se leen los comprobados.
    let campo = moduledata(bin, dir, ancho)?;
    if menor == Some(27) && ancho == 8 {
        let datos = campo(43)?;
        for (d, x) in infos {
            let n = match x { None => Some(0), Some(x) => bin.desde(datos.checked_add(x as u64)?).and_then(componentes) };
            if let Some(f) = g.funciones.get_mut(&d) {
                // La función genérica recibe antes un diccionario que la tabla no cuenta.
                f.componentes = n.map(|n| n.saturating_add(f.nombre.contains('[') as u8));
            }
        }
        let (ini, largo, fin) = (campo(37)?, campo(38)?, campo(39)?);
        if ini < fin && bin.region(ini).is_some() && largo <= fin - ini {
            let mut md = Modulo { bin, tipos: ini, texto: campo(22)?, cadenas: FxHashMap::default() };
            md.recorre(ini.saturating_add(8), ini + largo, &mut g);
            md.itabs(ini.wrapping_add(campo(40)?), campo(41)?, &mut g);
            g.tipos = md.cadenas;
        }
    } else {
        g.notas.push(format!("Go: no se leen los tipos en tiempo de ejecución de esta versión ({})", g.version.as_deref().unwrap_or("desconocida")));
    }
    Some(g)
}

/// Nombre de un tipo de la información de depuración, como se escribe en Go.
fn nombre_dep(dep: &Depuracion, t: Option<IdTipo>, prof: u32) -> String {
    let Some(x) = t.and_then(|t| dep.tipos.get(t as usize)).filter(|_| prof < 16) else { return "unsafe.Pointer".into() };
    match x {
        // Un tipo repetido en otra unidad queda como un alias sin nombre del primero.
        Tipo::Alias { nombre, tipo } if nombre.is_empty() => nombre_dep(dep, *tipo, prof + 1),
        Tipo::Base { nombre, .. } | Tipo::Agregado { nombre, .. } | Tipo::Enumeracion { nombre, .. } | Tipo::Alias { nombre, .. } => nombre.clone(),
        Tipo::Puntero(None) => "unsafe.Pointer".into(),
        Tipo::Puntero(x) => match x.and_then(|x| dep.tipos.get(x as usize)) {
            Some(Tipo::Funcion { .. }) => "func".into(),
            _ => format!("*{}", nombre_dep(dep, *x, prof + 1)),
        },
        Tipo::Arreglo { elemento, dimensiones } => format!("[{}]{}", dimensiones.first().copied().flatten().unwrap_or(0), nombre_dep(dep, *elemento, prof + 1)),
        _ => "?".into(),
    }
}
/// Reparte un valor entre registros según el convenio interno. `None`: no se conoce el tipo; `Some(false)`: va en la pila.
fn reparte_dep(dep: &Depuracion, t: Option<IdTipo>, r: &mut (usize, usize), gas: &mut u32) -> Option<bool> {
    // Un tipo que se contiene a sí mismo solo aparece en un archivo dañado.
    *gas = gas.checked_sub(1)?;
    match dep.tipos.get(t? as usize)? {
        Tipo::Base { tam, codificacion, .. } => match codificacion {
            Codificacion::Flotante => r.1 += 1,
            Codificacion::Complejo => r.1 += 2,
            _ if *tam <= 8 => r.0 += 1,
            _ => return None,
        },
        Tipo::Puntero(_) | Tipo::Enumeracion { .. } | Tipo::Funcion { .. } => r.0 += 1,
        Tipo::Alias { tipo, .. } | Tipo::Constante(tipo) | Tipo::Volatil(tipo) => return reparte_dep(dep, *tipo, r, gas),
        Tipo::Agregado { miembros, declaracion: false, .. } => {
            for m in miembros {
                if !reparte_dep(dep, m.tipo, r, gas)? { return Some(false) }
            }
        }
        Tipo::Arreglo { elemento, dimensiones } => match dimensiones[..] {
            [Some(0)] => {}
            [Some(1)] => return reparte_dep(dep, *elemento, r, gas),
            [Some(_)] => return Some(false),
            _ => return None,
        },
        _ => return None,
    }
    Some(true)
}
/// Firmas completas, con sus nombres, cuando el programa conserva la información de depuración.
fn de_depuracion(bin: &Binario, dep: &Depuracion, g: &mut Go) {
    let tope = if bin.arquitectura == Arquitectura::Arm64 { (16, 16) } else { (9, 15) };
    for (d, f) in g.funciones.iter_mut().filter(|f| f.1.abi == AbiGo::Interna && !f.1.ensamblador) {
        let Some(x) = dep.funciones.binary_search_by_key(d, |f| f.dir).ok().map(|k| &dep.funciones[k]) else { continue };
        let reparto = |vs: &[Variable]| -> Option<((u8, u8), bool, Vec<Option<(u8, u8)>>)> {
            let (mut r, mut en_pila, mut donde) = ((0, 0), false, vec![]);
            for v in vs {
                let antes = r;
                if !reparte_dep(dep, v.tipo, &mut r, &mut GAS.clone())? || r.0 > tope.0 || r.1 > tope.1 { (r, en_pila) = (antes, true) }
                donde.push((r.0 > antes.0 && r.1 == antes.1).then_some((antes.0 as u8, (r.0 - antes.0) as u8)));
            }
            Some(((r.0 as u8, r.1 as u8), en_pila, donde))
        };
        let (ent, sal) = x.parametros.split_at(x.parametros.len() - (x.salidas as usize).min(x.parametros.len()));
        let (Some((entradas, _, donde)), Some((resultados, en_pila, _))) = (reparto(ent), reparto(sal)) else { continue };
        let nombre = |v: &Variable| if v.nombre.starts_with('~') || v.nombre.is_empty() { nombre_dep(dep, v.tipo, 0) } else { format!("{} {}", v.nombre, nombre_dep(dep, v.tipo, 0)) };
        let de = |v: &[Variable]| v.iter().map(nombre).collect::<Vec<_>>().join(", ");
        let s = match sal { [] => String::new(), [v] if v.nombre.starts_with('~') => format!(" {}", nombre(v)), v => format!(" ({})", de(v)) };
        let argumentos = ent.iter().zip(donde).map(|(v, d)| (v.nombre.clone(), nombre_dep(dep, v.tipo, 0), d)).collect();
        // Una función genérica recibe además un diccionario.
        let entradas = Some(entradas).filter(|_| !f.nombre.contains('['));
        f.firma = Some(FirmaGo { texto: format!("func {}({}){s}", f.nombre, de(ent)), resultados, en_pila, entradas, argumentos, fuente: "DWARF" });
    }
}

/// Cuenta los valores de una descripción de argumentos; `None` si está recortada.
fn componentes(b: &[u8]) -> Option<u8> {
    let (mut p, mut n) = (0, 0u8);
    loop {
        match *b.get(p)? {
            0xff => return Some(n),
            0xfe | 0xfd => p += 1,
            0xfc => return None,
            0xfb => (p, n) = (p + 1, n.checked_add(1)?),
            _ => (p, n) = (p + 2, n.checked_add(1)?),
        }
    }
}

/// Versión del compilador, de la cabecera que deja `cmd/link`.
fn version(bin: &Binario) -> Option<String> {
    let marca = b"\xff Go buildinf:";
    bin.regiones.iter().filter(|r| !r.x).find_map(|r| {
        let p = (0..r.datos.len()).step_by(16).find(|p| r.datos[*p..].starts_with(marca))?;
        let d = &r.datos[p..];
        if d.get(15)? & 2 == 0 {
            return None;
        }
        let n = *d.get(32)? as usize;
        String::from_utf8(d.get(33..33 + n)?.to_vec()).ok().filter(|v| v.starts_with("go"))
    })
}

/// `moduledata`: su primer campo apunta a la pclntab. Devuelve cómo leer cada palabra.
fn moduledata(bin: &Binario, tabla: u64, ancho: usize) -> Option<impl Fn(usize) -> Option<u64> + '_> {
    let aguja = &tabla.to_le_bytes()[..ancho];
    let dir = bin.regiones.iter().filter(|r| !r.x).find_map(|r| {
        r.datos.chunks_exact(ancho).enumerate().filter(|(_, x)| *x == aguja).map(|(i, _)| r.dir + (i * ancho) as u64).find(|d| {
            let c = |k: usize| bin.puntero(d.wrapping_add((k * ancho) as u64));
            matches!((c(20), c(21), c(22), c(23)), (Some(a), Some(b), Some(t), Some(e)) if t <= a && a < b && b <= e && bin.es_codigo(a))
        })
    })?;
    Some(move |k: usize| bin.puntero(dir + (k * ancho) as u64))
}

fn funciones(bin: &Binario, dir: u64, t: &[u8], ancho: usize, g: &mut Go) -> Option<Vec<(u64, Option<u32>)>> {
    let mut infos = vec![];
    let campo = |i: usize| if ancho == 8 { u64(t, 8 + i * 8) } else { u32(t, 8 + i * 4).map(u64::from) };
    let nuevo = u32(t, 0)? == 0xffff_fff1;
    let n = campo(0)? as usize;
    let (nombres, cus, archivos, pcs, tabla) = (campo(3)? as usize, campo(4)? as usize, campo(5)? as usize, campo(6)? as usize, campo(7)? as usize);
    let texto = moduledata(bin, dir, ancho).and_then(|c| c(22)).or_else(|| bin.regiones.iter().find(|r| r.x && matches!(r.nombre.as_str(), ".text" | "__text")).map(|r| r.dir))?;
    let suelta: FxHashSet<u64> = bin.simbolos.iter().filter(|s| s.es_funcion).map(|s| s.dir).collect();
    let de_pila: FxHashSet<u64> = bin.simbolos.iter().filter(|s| s.original.ends_with(".abi0")).map(|s| s.dir).collect();
    let mut por_nombre: FxHashMap<String, Vec<u64>> = FxHashMap::default();
    for i in 0..n {
        let Some((e, q)) = u32(t, tabla + 8 * i).zip(u32(t, tabla + 8 * i + 4)) else { break };
        let q = tabla + q as usize;
        let Some(nombre) = u32(t, q + 4).and_then(|x| cadena(t, nombres + x as usize)) else { continue };
        let extra = if nuevo { 4 } else { 0 };
        let marcas = t.get(q + 37 + extra).copied().unwrap_or(0);
        let args = u32(t, q + 8).filter(|a| *a < 1 << 30);
        // Primer valor de la tabla de archivos: el de la primera instrucción.
        let archivo = u32(t, q + 20).filter(|p| *p != 0).and_then(|p| {
            let (mut x, mut k) = (0u64, pcs + p as usize);
            crate::lectura::uleb(t, &mut k).map(|v| x = v)?;
            let k = if x & 1 == 1 { -((x >> 1) as i64) - 1 } else { (x >> 1) as i64 } - 1;
            let cu = u32(t, q + 32)?;
            let d = u32(t, cus + 4 * (cu as usize + usize::try_from(k).ok()?))?;
            (d != u32::MAX).then(|| cadena(t, archivos + d as usize)).flatten()
        });
        let linea = if nuevo { u32(t, q + 36).filter(|l| *l > 0 && *l < 1 << 28) } else { None };
        let d = texto.wrapping_add(e as u64);
        let ensamblador = marcas & 4 != 0;
        let envoltorio = archivo.as_deref() == Some("<autogenerated>");
        por_nombre.entry(nombre.clone()).or_default().push(d);
        g.funciones.insert(d, FuncionGo { nombre, ensamblador, envoltorio, archivo, linea, abi: AbiGo::Desconocida, abi_hecho: false, args, componentes: None, firma: None });
        // Dónde está la descripción de los argumentos: hace falta saber dónde empiezan los datos de función.
        if nuevo && !ensamblador {
            let (np, nd) = (u32(t, q + 28).unwrap_or(0) as usize, t.get(q + 43).copied().unwrap_or(0));
            infos.push((d, if nd > 5 { np.checked_mul(4).and_then(|x| u32(t, q + 64 + x)) } else { None }.filter(|x| *x != u32::MAX)));
        }
    }
    // Con qué convenio se llama a cada una.
    let regs = bin.arquitectura != Arquitectura::X86;
    let propias = if bin.arquitectura == Arquitectura::Arm64 { INTERNAS_ARM64 } else { INTERNAS_X64 };
    let conocidas = g.version.as_deref().is_some_and(|v| v.starts_with("go1.27"));
    let info: FxHashMap<u64, (bool, bool)> = g.funciones.iter().map(|(d, f)| (*d, (f.ensamblador, f.envoltorio))).collect();
    for (d, f) in &mut g.funciones {
        let otras: Vec<(bool, bool)> = por_nombre[&f.nombre].iter().filter(|x| *x != d).map(|x| info[x]).collect();
        let corto = f.nombre.rsplit('.').next().unwrap_or_default();
        (f.abi, f.abi_hecho) = if !regs {
            (AbiGo::Pila, true)
        } else if corto == "gcWriteBarrier" || corto.strip_prefix("gcWriteBarrier").is_some_and(|n| n.parse::<u8>().is_ok()) {
            (AbiGo::Barrera, true)
        } else if de_pila.contains(d) {
            (AbiGo::Pila, true)
        } else if f.ensamblador {
            if (INTERNAS.contains(&f.nombre.as_str()) || propias.contains(&f.nombre.as_str())) && otras.is_empty() { (AbiGo::Interna, true) }
            // Su pareja es el envoltorio que la hace accesible desde Go.
            else if otras.iter().any(|x| !x.0) { (AbiGo::Pila, true) }
            // Sin pareja nadie la llama desde Go. Solo el runtime puede pedir registros, y de Go 1.27 se conocen todas.
            else if f.nombre.contains('.') && (f.args.is_some() || conocidas) { (AbiGo::Pila, false) }
            else { (AbiGo::Desconocida, false) }
        } else if otras.is_empty() || suelta.contains(d) || otras.iter().any(|x| x.0) {
            (AbiGo::Interna, true)
        } else {
            // De dos con el mismo nombre, el envoltorio es el que deja llamarla desde ensamblador.
            match (f.envoltorio, otras.iter().all(|x| x.1)) {
                (true, false) => (AbiGo::Pila, false),
                (false, true) => (AbiGo::Interna, false),
                _ => (AbiGo::Desconocida, false),
            }
        };
    }
    Some(infos)
}

impl Modulo<'_> {
    fn nombre(&self, off: u32) -> Option<String> {
        self.nombre_en(self.tipos.checked_add(off as u64)?)
    }
    fn nombre_en(&self, d: u64) -> Option<String> {
        let b = self.bin.desde(d)?;
        let mut p = 1;
        let n = crate::lectura::uleb(b, &mut p)? as usize;
        String::from_utf8(b.get(p..p.checked_add(n)?)?.to_vec()).ok()
    }
    /// Tamaño de la parte propia de cada clase de tipo y de lo que la sigue.
    fn partes(&self, b: &[u8]) -> Option<(usize, usize)> {
        Some(match b.get(23)? {
            17 => (72, 0),
            18 => (64, 0),
            19 => (56, 8 * (u16(b, 48)? as usize + (u16(b, 50)? & 0x7fff) as usize)),
            20 => (80, (u64(b, 64)? as usize).checked_mul(8)?),
            21 => (MAPA, 0),
            22 | 23 => (56, 0),
            25 => (80, (u64(b, 64)? as usize).checked_mul(24)?),
            1..=16 | 24 | 26 => (48, 0),
            _ => return None,
        })
    }
    fn tipo(&mut self, d: u64) -> Option<TipoGo> {
        if let Some(t) = self.cadenas.get(&d) {
            return Some(t.clone());
        }
        let b = self.bin.desde(d)?;
        let (tam, marcas, clase) = (u64(b, 0)?, *b.get(20)?, *b.get(23)?);
        let n = self.nombre(u32(b, 40)?)?;
        let nombre = if marcas & 2 != 0 { n.strip_prefix('*').unwrap_or(&n).to_string() } else { n };
        let w = (tam * 8).min(64) as u8;
        let clase = match clase {
            1..=12 => ClaseTipoGo::Entero(w),
            13 | 14 => ClaseTipoGo::Flotante(w),
            15 | 16 => ClaseTipoGo::Complejo(w / if tam > 8 { 1 } else { 2 }),
            17 => ClaseTipoGo::Vector(u64(b, 48)?, u64(b, 64)?),
            18 | 19 | 21 | 26 => ClaseTipoGo::Palabra,
            20 => {
                let (p, k) = (u64(b, 56)?, u64(b, 64)?);
                let v = (0..k.min(4096)).filter_map(|i| { let m = self.bin.desde(p.checked_add(8 * i)?)?; Some((self.nombre(u32(m, 0)?)?, self.tipos.wrapping_add(u32(m, 4)? as u64))) }).collect();
                ClaseTipoGo::Interfaz(v)
            }
            22 => ClaseTipoGo::Puntero(u64(b, 48)?),
            23 => ClaseTipoGo::Rebanada(u64(b, 48)?),
            24 => ClaseTipoGo::Cadena,
            25 => {
                let (p, k) = (u64(b, 56)?, u64(b, 64)?);
                ClaseTipoGo::Estructura((0..k.min(4096)).filter_map(|i| { let m = self.bin.desde(p.checked_add(24 * i)?)?; Some((self.nombre_en(u64(m, 0)?)?, u64(m, 8)?, u64(m, 16)?)) }).collect())
            }
            _ => return None,
        };
        let t = TipoGo { nombre, tam, clase };
        self.cadenas.insert(d, t.clone());
        Some(t)
    }
    /// Reparte un valor entre registros. `false` si no cabe entero o lleva dentro un vector: entonces va en la pila.
    fn reparte(&mut self, d: u64, r: &mut (usize, usize), gas: &mut u32) -> bool {
        let Some(t) = self.tipo(d) else { return false };
        if *gas == 0 { return false }
        *gas -= 1;
        match t.clase {
            ClaseTipoGo::Entero(_) | ClaseTipoGo::Puntero(_) | ClaseTipoGo::Palabra => r.0 += 1,
            ClaseTipoGo::Flotante(_) => r.1 += 1,
            ClaseTipoGo::Complejo(_) => r.1 += 2,
            ClaseTipoGo::Cadena | ClaseTipoGo::Interfaz(_) => r.0 += 2,
            ClaseTipoGo::Rebanada(_) => r.0 += 3,
            ClaseTipoGo::Vector(_, 0) => {}
            ClaseTipoGo::Vector(e, 1) => return self.reparte(e, r, gas),
            ClaseTipoGo::Vector(..) => return false,
            ClaseTipoGo::Estructura(c) => return c.iter().all(|c| self.reparte(c.1, r, gas)),
        }
        true
    }
    /// Firma de un tipo de función: parámetros y resultados.
    fn firma(&mut self, d: u64) -> Option<FirmaGo> {
        let b = self.bin.desde(d)?;
        if *b.get(23)? != 19 { return None }
        let (ne, ns, variadica) = (u16(b, 48)? as usize, (u16(b, 50)? & 0x7fff) as usize, u16(b, 50)? >> 15 == 1);
        let ini = 56 + if b.get(20)? & 1 == 1 { 16 } else { 0 };
        let ts: Option<Vec<u64>> = (0..ne + ns).map(|k| u64(b, ini + 8 * k)).collect();
        let ts = ts?;
        let nombres: Option<Vec<String>> = ts.iter().map(|t| Some(self.tipo(*t)?.nombre)).collect();
        let mut nombres = nombres?;
        if variadica && ne > 0 { nombres[ne - 1] = nombres[ne - 1].replacen("[]", "...", 1) }
        let (max_e, max_f) = if self.bin.arquitectura == Arquitectura::Arm64 { (16, 16) } else { (9, 15) };
        let (mut r, mut en_pila) = ((0, 0), false);
        for t in &ts[ne..] {
            let antes = r;
            if !self.reparte(*t, &mut r, &mut GAS.clone()) || r.0 > max_e || r.1 > max_f {
                // Un valor sin tamaño no ocupa nada; los demás pasan a la pila.
                en_pila |= self.tipo(*t).is_none_or(|t| t.tam > 0);
                r = antes;
            }
        }
        let s = nombres[ne..].join(", ");
        let s = match ns { 0 => String::new(), 1 => format!(" {s}"), _ => format!(" ({s})") };
        Some(FirmaGo { texto: format!("({}){s}", nombres[..ne].join(", ")), resultados: (r.0 as u8, r.1 as u8), en_pila, entradas: None, argumentos: vec![], fuente: "tipos" })
    }
    /// Recorre los descriptores, que van uno detrás de otro, y anota las firmas de los métodos.
    fn recorre(&mut self, mut d: u64, fin: u64, g: &mut Go) {
        while d < fin {
            let Some(x) = d.checked_next_multiple_of(8) else { break };
            d = x;
            let Some(b) = self.bin.desde(d) else { break };
            let Some((propio, sigue)) = self.partes(b) else {
                g.notas.push(format!("Go: descriptor de tipo que no se entiende en 0x{d:x}; se dejan de leer los siguientes"));
                break;
            };
            let Some(t) = self.tipo(d) else { break };
            let (mut tam, mut metodos) = (propio.saturating_add(sigue), 0);
            if b.get(20).is_some_and(|m| m & 1 == 1) {
                let u = propio;
                metodos = u16(b, u + 4).unwrap_or(0) as usize;
                let off = u32(b, u + 8).unwrap_or(0) as usize;
                tam = tam.saturating_add(16);
                for k in 0..metodos {
                    let m = u + off + 16 * k;
                    let (Some(n), Some(mt), Some(i), Some(f)) = (u32(b, m), u32(b, m + 4), u32(b, m + 8), u32(b, m + 12)) else { break };
                    // Los métodos que el enlazador descartó quedan a cero.
                    if mt == 0 || mt == u32::MAX { continue }
                    let (Some(n), Some(s)) = (self.nombre(n), self.firma(self.tipos.wrapping_add(mt as u64))) else { continue };
                    for x in [i, f] {
                        if x == 0 || x == u32::MAX { continue }
                        if let Some(f) = g.funciones.get_mut(&self.texto.wrapping_add(x as u64)) {
                            f.firma.get_or_insert_with(|| FirmaGo { texto: format!("func ({}) {n}{}", t.nombre, s.texto), ..s.clone() });
                        }
                    }
                }
            }
            d = d.saturating_add((tam as u64).saturating_add(16 * metodos as u64));
        }
    }
    fn itabs(&mut self, ini: u64, largo: u64, g: &mut Go) {
        let (mut d, fin) = (ini, ini.saturating_add(largo));
        while d.saturating_add(24) < fin {
            let (Some(i), Some(t)) = (self.bin.u64(d), self.bin.u64(d + 8)) else { break };
            let (Some(TipoGo { clase: ClaseTipoGo::Interfaz(m), .. }), Some(_)) = (self.tipo(i), self.tipo(t)) else { break };
            let metodos: Vec<u64> = (0..m.len() as u64).filter_map(|k| self.bin.u64(d + 24 + 8 * k)).collect();
            // Un método que se llama por la itab tiene la firma que dice la interfaz.
            for (x, (n, mt)) in metodos.iter().zip(&m) {
                if g.funciones.get(x).is_some_and(|f| f.firma.is_none()) && let (Some(s), Some(t)) = (self.firma(*mt), self.tipo(t)) {
                    if let Some(f) = g.funciones.get_mut(x) { f.firma = Some(FirmaGo { texto: format!("func ({}) {n}{}", t.nombre, s.texto), ..s }) }
                }
            }
            g.itabs.push(Itab { dir: d, interfaz: i, tipo: t, metodos });
            d += 24 + 8 * m.len().max(1) as u64;
        }
    }
}
