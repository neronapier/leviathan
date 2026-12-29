//! Recorrido del código de una función: bloques, llamadas, saltos, tablas de salto y direcciones citadas.

use crate::modelo::*;
use crate::valores::Registros;
use iced_x86::{Code, ConditionCode, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use yaxpeax_arch::{Decoder as _, U8Reader};
use yaxpeax_arm::armv8::a64::{InstDecoder, Instruction as InsArm, Opcode, Operand, ShiftStyle};

/// Lo que el recorrido necesita saber del resto del programa.
pub struct Contexto<'a> {
    pub bin: &'a Binario,
    pub got: Option<u64>,
    /// Ranuras de importación; verdadero si la función no vuelve.
    pub ranuras: &'a FxHashMap<u64, bool>,
    /// Funciones propias o trampolines que no vuelven.
    pub no_retornan: &'a FxHashSet<u64>,
    /// Direcciones de datos que cita alguna instrucción, en orden: ninguna tabla se extiende más allá de la siguiente.
    pub datos_citados: &'a [u64],
}

#[derive(Clone, Debug, Default)]
pub struct Analisis {
    /// Tramos recorridos, ordenados y fundidos.
    pub bloques: Vec<(u64, u64)>,
    pub llamadas: Vec<u64>,
    /// Llamadas vistas en código al que no lleva ningún camino.
    pub dudosas: Vec<u64>,
    /// Saltos fuera del rango: (destino, con marco). Con el marco aún montado el destino no puede ser otra función.
    pub saltos: Vec<(u64, bool)>,
    /// Libera más pila de la que reservó: no empieza donde empieza una función.
    pub descuadre: bool,
    /// Direcciones de código que calcula alguna instrucción.
    pub citas: Vec<u64>,
    /// Tablas de salto: (dirección, bytes).
    pub tablas: Vec<(u64, u64)>,
    pub retorna: bool,
    /// Termina en un salto indirecto o hacia una importación: puede volver.
    pub indirecto: bool,
    /// Funciones propias que tienen que volver para que esta vuelva por el camino que menos necesita.
    pub vuelta: Option<Vec<u64>>,
    /// Se topó con bytes que no son código corriente.
    pub invalido: bool,
    pub instrucciones: u32,
    /// El código continúa más allá del límite sin salto ni llamada de por medio.
    pub desborda: bool,
    /// Primera instrucción: salto a esta ranura de importación.
    pub trampolin: Option<u64>,
}

impl Analisis {
    pub fn fin(&self) -> Option<u64> {
        self.bloques.last().map(|b| b.1)
    }
    /// Final del tramo contiguo que empieza en `dir`.
    pub fn fin_contiguo(&self, dir: u64) -> u64 {
        self.bloques.iter().find(|b| b.0 <= dir && dir < b.1).map_or(dir, |b| b.1)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) enum Flujo {
    #[default]
    Sigue,
    Salto(u64),
    Condicional(u64),
    Llamada(u64),
    LlamadaRanura(u64),
    SaltoRanura(u64),
    SaltoIndirecto,
    Retorno,
    /// Trampa o instrucción que no continúa.
    Fin,
    Invalida,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Tabla {
    /// Puntero completo en cada entrada.
    Absoluta { dir: u64, limite: Option<u32> },
    /// Entero de `ancho` bytes, desplazado y sumado a `base`.
    Relativa { dir: u64, ancho: u8, signo: bool, desp: u8, base: u64, limite: Option<u32> },
    /// Un salto de cuatro bytes por caso, en el propio código.
    Codigo { dir: u64, limite: Option<u32> },
}

impl Tabla {
    fn dir(&self) -> u64 {
        match *self {
            Tabla::Absoluta { dir, .. } | Tabla::Relativa { dir, .. } | Tabla::Codigo { dir, .. } => dir,
        }
    }
}

#[derive(Default)]
pub(crate) struct Paso {
    pub largo: u32,
    pub flujo: Flujo,
    pub cita: Option<u64>,
    pub pila: Pila,
    pub rara: bool,
    /// Puede no hacerse: lleva una condición que no es la de un salto.
    pub quiza: bool,
    /// Vuelve si se cumple una condición; si no, sigue.
    pub retorna: bool,
    /// Llamada que no vuelve.
    pub muere: bool,
    /// Salto que deja preparado lo que solo necesita la entrada de una función: es de cola.
    pub cola: bool,
    /// Dato entre el código que lee: (dirección, bytes).
    pub dato: Option<(u64, u64)>,
}

/// Efecto sobre el puntero de pila.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) enum Pila {
    #[default]
    Igual,
    /// Bytes que se reservan (positivo) o se liberan.
    Mueve(i64),
    /// Queda como al entrar (`leave`, con el marco clásico).
    Cierra,
    Desconocida,
}

/// Instrucciones que se miran para decidir si un salto es de cola.
const SONDEO: u32 = 300;
const TOPE_INSTRUCCIONES: u32 = 4_000_000;

/// Mapa de bits que crece según hasta dónde se llega.
#[derive(Default)]
struct Bits(Vec<u64>);
impl Bits {
    fn poner(&mut self, i: u64) -> bool {
        let (p, m) = ((i / 64) as usize, 1u64 << (i % 64));
        if p >= self.0.len() {
            self.0.resize((p + 1).max(self.0.len() * 2), 0);
        }
        let nuevo = self.0[p] & m == 0;
        self.0[p] |= m;
        nuevo
    }
    fn tiene(&self, i: u64) -> bool {
        self.0.get((i / 64) as usize).is_some_and(|w| w >> (i % 64) & 1 != 0)
    }
}

#[allow(clippy::large_enum_variant)] // Hay una por análisis, en la pila.
enum Maquina<'a> {
    X86 { d: Decoder<'a>, i: Instruction, bits64: bool, e: Box<Estado> },
    Arm { r: Box<[Option<Valor>; 32]>, cmp: Option<u32>, b: &'a [u8], ini: u64, pos: usize },
    Otra { r: Box<Registros>, b: &'a [u8], ini: u64, thumb: bool },
}

/// Lo que se recuerda en x86 para reconocer las tablas de salto.
#[derive(Default)]
struct Estado {
    /// Dirección calculada con LEA en cada registro, en el camino actual.
    lea: [Option<u64>; 16],
    /// Todas las de la función: el compilador puede sacar el LEA del bucle o guardarlo en la pila.
    historia: Vec<(u8, u64)>,
    /// Última comparación con una constante.
    cmp: Option<u32>,
    /// Entradas que deja pasar la última comprobación de límites, e instrucciones que sigue siendo válida.
    cota: Option<(u32, u8)>,
    /// Registros que en algún punto reciben la dirección de la GOT (32 bits).
    con_got: u16,
}

fn numero(r: Register) -> Option<u8> {
    let f = r.full_register();
    f.is_gpr64().then(|| f as u8 - Register::RAX as u8)
}

#[derive(Clone, Copy, Debug)]
enum Valor {
    Const(u64),
    Carga { tabla: u64, ancho: u8, signo: bool },
    Destino { tabla: u64, ancho: u8, signo: bool, desp: u8, base: u64 },
}

/// Destinos de `lea reg, [rip+desp]` fuera del código, buscados por sus bytes en todo el programa.
pub fn datos_citados(bin: &Binario, got: Option<u64>) -> Vec<u64> {
    if let (true, Some(got)) = (bin.arquitectura.es_mips(), got) {
        return crate::mips::datos_citados(bin, got);
    }
    if bin.arquitectura != Arquitectura::X86_64 {
        return vec![];
    }
    let mut v: Vec<u64> = bin
        .regiones
        .par_iter()
        .filter(|r| r.x)
        .flat_map(|r| {
            let n = r.datos.len();
            (0..n.div_ceil(1 << 20)).into_par_iter().flat_map_iter(move |k| {
                let ini = k << 20;
                let b = &r.datos[ini..(ini + (1 << 20) + 6).min(n)];
                b.windows(7).enumerate().filter(|(_, w)| w[1] == 0x8d && w[0] & 0xfb == 0x48 && w[2] & 0xc7 == 5).map(move |(i, w)| {
                    (r.dir + (ini + i) as u64 + 7).wrapping_add(i32::from_le_bytes([w[3], w[4], w[5], w[6]]) as u64)
                })
            })
        })
        .filter(|d| d.is_multiple_of(4) && bin.region(*d).is_some_and(|r| !r.x))
        .collect();
    v.par_sort_unstable();
    v.dedup();
    v
}

/// Recorre la función que empieza en `ini` sin salir de `[ini, tope)`. Si `cerrado`, el rango es el declarado y también
/// se repasan los huecos a los que no lleva ningún camino. `raices` son entradas adicionales (bloques `catch`).
pub fn analizar(cx: &Contexto, ini: u64, tope: u64, cerrado: bool, raices: &[u64], maximo: u32) -> Analisis {
    let mut a = Analisis::default();
    // En ARM el modo es el bit 0 de la dirección; dentro de la función no cambia y se trabaja sin él.
    let bit = u64::from(cx.bin.arquitectura == Arquitectura::Arm32);
    let modo = ini & bit;
    let (ini, tope) = (ini & !bit, tope & !bit);
    let Some(r) = cx.bin.region(ini) else { return a };
    let tope = tope.min(r.dir + r.datos.len() as u64);
    if ini >= tope {
        return a;
    }
    let bytes = &r.datos[(ini - r.dir) as usize..(tope - r.dir) as usize];
    let mut m = Maquina::nueva(cx.bin, bytes, ini, modo == 1);
    let mut vistos = Bits::default();
    // Cada entrada lleva los bytes de pila ocupados al llegar, si se conocen.
    let mut pendientes: Vec<(u64, Option<i64>, u32)> = raices.iter().filter(|d| **d > ini && **d < tope).rev().map(|d| (*d, None, 0)).collect();
    pendientes.push((ini, Some(0), 0));
    // Llamadas cruzadas en cada camino: (función, anterior, cuántas).
    let mut cruces: Vec<(u64, u32, u32)> = vec![(0, 0, 0)];
    // El mejor camino de vuelta: último cruce y función a la que salta al final.
    let mut vuelta: Option<(u32, u32, Option<u64>)> = None;
    let llamada_limpia = cx.bin.abi == Abi::Win32;
    let mut tablas: Vec<Tabla> = vec![];
    let mut resueltas = 0;
    let (mut hay_indirecto, mut con_tabla) = (false, false);
    let mut indirecto_en = 0;
    // Bytes de pila ocupados en los saltos indirectos, si son los mismos en todos.
    let mut alturas: Option<i64> = None;
    let maximo = maximo.min(TOPE_INSTRUCCIONES);
    loop {
        while let Some((dir, mut altura, mut cruce)) = pendientes.pop() {
            if vistos.tiene(dir - ini) || !m.situar(dir) {
                continue;
            }
            let mut p = dir;
            let mut tras_llamada = false;
            loop {
                a.desborda |= p >= tope && p > dir && !tras_llamada;
                if p >= tope || !vistos.poner(p - ini) {
                    break;
                }
                if a.instrucciones >= maximo {
                    a.invalido |= maximo == TOPE_INSTRUCCIONES;
                    pendientes.clear();
                    break;
                }
                let x = m.paso(cx, p, &mut tablas);
                let sig = p + u64::from(x.largo);
                a.desborda |= sig > tope && x.flujo != Flujo::Invalida;
                // El relleno tras una llamada que no vuelve tampoco demuestra nada.
                tras_llamada = matches!(x.flujo, Flujo::Llamada(_) | Flujo::LlamadaRanura(_)) || (tras_llamada && saltar_relleno(cx.bin, p) >= sig);
                if x.flujo == Flujo::Invalida || sig > tope {
                    a.invalido = true;
                    break;
                }
                a.instrucciones += 1;
                a.invalido |= x.rara;
                if let Some(d) = x.cita {
                    a.citas.push(d);
                }
                altura = match x.pila {
                    Pila::Igual => altura,
                    Pila::Mueve(n) => altura.map(|a| a + n),
                    Pila::Cierra => Some(0),
                    Pila::Desconocida => None,
                };
                a.descuadre |= altura.is_some_and(|a| a < 0);
                let con_marco = altura.is_some_and(|a| a != 0);
                let dentro = |d: u64| d & bit == modo && d & !bit >= ini && d & !bit < tope;
                a.tablas.extend(x.dato.map(|(d, n)| (d, d + n)).filter(|d| d.0 >= ini && d.0 < tope));
                let mut acaba = true;
                let mut vuelve = |cruce: u32, a: Option<u64>| {
                    let n = cruces[cruce as usize].2 + u32::from(a.is_some());
                    if vuelta.is_none_or(|v| n < v.0) {
                        vuelta = Some((n, cruce, a));
                    }
                };
                if x.retorna {
                    a.retorna = true;
                    vuelve(cruce, None);
                }
                match x.flujo {
                    Flujo::Sigue => acaba = false,
                    Flujo::Llamada(d) => {
                        if d == sig && cx.bin.arquitectura != Arquitectura::Arm32 {
                            // `call $+5`: solo deja en la pila la dirección actual.
                            altura = altura.map(|a| a + cx.bin.arquitectura.bytes_puntero() as i64);
                            acaba = false;
                        } else {
                            a.llamadas.push(d);
                            // Con `stdcall` es la llamada quien retira los argumentos.
                            if llamada_limpia {
                                altura = None;
                            }
                            acaba = x.muere || cx.no_retornan.contains(&d);
                            if !acaba {
                                let n = cruces[cruce as usize].2 + 1;
                                cruces.push((d, cruce, n));
                                cruce = cruces.len() as u32 - 1;
                            }
                        }
                    }
                    Flujo::LlamadaRanura(d) => acaba = cx.ranuras.get(&d) == Some(&true) || cx.no_retornan.contains(&d),
                    Flujo::Condicional(d) => {
                        acaba = false;
                        if dentro(d) { pendientes.push((d & !bit, altura, cruce)) } else { a.saltos.push((d, con_marco)); vuelve(cruce, Some(d)); }
                    }
                    Flujo::Salto(d) if x.cola && !con_marco && d != ini => {
                        a.llamadas.push(d);
                        a.saltos.push((d, false));
                        vuelve(cruce, Some(d));
                    }
                    Flujo::Salto(d) => {
                        let cola = !cerrado && !con_marco && dentro(d) && d & !bit > p && maximo > SONDEO && parece_cola(cx, ini, d, tope);
                        if dentro(d) && !cola { pendientes.push((d & !bit, altura, cruce)) } else { a.saltos.push((d, con_marco)); vuelve(cruce, Some(d)); }
                    }
                    Flujo::SaltoRanura(d) => {
                        let forma = match cx.bin.arquitectura {
                            Arquitectura::X86_64 | Arquitectura::X86 => a.instrucciones <= 2,
                            Arquitectura::Arm64 => trampolin_arm(cx.bin, ini) == Some(d),
                            Arquitectura::Riscv64 | Arquitectura::Riscv32 => a.instrucciones == 3 && crate::riscv::es_plt(cx.bin, ini),
                            Arquitectura::Arm32 => a.instrucciones <= 4 && modo == 0 && crate::arm32::es_plt(cx.bin, ini),
                            Arquitectura::Mips32 | Arquitectura::Mips64 => a.instrucciones <= 4 && crate::mips::es_plt(cx.bin, ini),
                            Arquitectura::Ppc32 | Arquitectura::Ppc64 => a.instrucciones <= 5 && crate::ppc::es_plt(cx.bin, ini),
                            Arquitectura::Sparc32 | Arquitectura::Sparc64 => false,
                            Arquitectura::M68k => a.instrucciones == 1 && crate::m68k::es_plt(cx.bin, ini),
                        };
                        if forma {
                            a.trampolin = cx.ranuras.contains_key(&d).then_some(d);
                        }
                        if cx.ranuras.get(&d) != Some(&true) {
                            a.indirecto = true;
                            vuelve(cruce, None);
                        }
                    }
                    Flujo::SaltoIndirecto => {
                        alturas = if hay_indirecto && alturas != altura { None } else { altura };
                        hay_indirecto = true;
                        indirecto_en = cruce;
                    }
                    // Con pila de más no se descarta nada: suele ser que una llamada anterior no volvía.
                    Flujo::Retorno => {
                        a.retorna = true;
                        vuelve(cruce, None);
                    }
                    Flujo::Fin | Flujo::Invalida => {}
                }
                p = sig;
                acaba &= !x.quiza;
                if acaba {
                    break;
                }
            }
            if p > dir {
                a.bloques.push((dir, p));
            }
        }
        if hay_indirecto && resueltas < tablas.len() && a.instrucciones < maximo {
            let mut limites: Vec<u64> = tablas.iter().map(Tabla::dir).collect();
            if let Maquina::X86 { e, .. } = &m {
                limites.extend(e.historia.iter().map(|h| h.1));
            }
            limites.sort_unstable();
            limites.dedup();
            let nuevas: Vec<Tabla> = tablas[resueltas..].to_vec();
            resueltas = tablas.len();
            for t in nuevas {
                let antes = pendientes.len() + a.tablas.len();
                leer_tabla(cx, t, ini, tope, cerrado, &limites, indirecto_en, &mut pendientes, &mut a);
                if matches!(m, Maquina::Otra { .. }) {
                    pendientes.iter_mut().for_each(|p| p.1 = p.1.or(alturas));
                }
                con_tabla |= pendientes.len() + a.tablas.len() > antes;
            }
            if !pendientes.is_empty() {
                continue;
            }
        }
        break;
    }
    fundir(&mut a.bloques);
    fundir(&mut a.tablas);
    if cerrado && a.instrucciones < maximo {
        barrer_huecos(cx, &mut m, &mut a, ini, tope, maximo);
        fundir(&mut a.bloques);
    }
    // Un salto indirecto sin tabla puede ser de cola.
    if hay_indirecto && !con_tabla {
        a.indirecto = true;
        let n = cruces[indirecto_en as usize].2;
        if vuelta.is_none_or(|v| n < v.0) {
            vuelta = Some((n, indirecto_en, None));
        }
    }
    a.vuelta = vuelta.map(|(_, mut c, d)| {
        let mut v: Vec<u64> = d.into_iter().collect();
        while c != 0 {
            v.push(cruces[c as usize].0);
            c = cruces[c as usize].1;
        }
        v.sort_unstable();
        v.dedup();
        v
    });
    for v in [&mut a.llamadas, &mut a.dudosas, &mut a.citas] {
        v.sort_unstable();
        v.dedup();
    }
    a.saltos.sort_unstable();
    a.saltos.dedup();
    a
}

/// Rango declarado: lo que ningún camino alcanza (casos de un `switch` sin resolver, código muerto) se repasa de corrido.
/// Las llamadas que aparezcan ahí son menos fiables.
fn barrer_huecos(cx: &Contexto, m: &mut Maquina, a: &mut Analisis, ini: u64, tope: u64, maximo: u32) {
    let mut ocupado = a.bloques.clone();
    ocupado.extend_from_slice(&a.tablas);
    // Las tablas pueden estar fuera, en los datos: lo que hay hasta ellas no es de esta función.
    ocupado.retain(|o| o.0 >= ini && o.0 < tope);
    fundir(&mut ocupado);
    ocupado.push((tope, tope));
    let paso = cx.bin.arquitectura.alineacion();
    let mut p = ini;
    let mut sin_uso = vec![];
    for (z, sig) in ocupado {
        p = saltar_relleno(cx.bin, p);
        let mut desde = p;
        while p < z && a.instrucciones < maximo {
            if !m.situar(p) {
                break;
            }
            while p < z && a.instrucciones < maximo {
                let x = m.paso(cx, p, &mut sin_uso);
                sin_uso.clear();
                a.instrucciones += 1;
                if x.flujo == Flujo::Invalida || p + u64::from(x.largo) > z {
                    break;
                }
                if let Flujo::Llamada(d) = x.flujo {
                    a.dudosas.push(d);
                }
                p += u64::from(x.largo);
            }
            if p < z {
                if p > desde {
                    a.bloques.push((desde, p));
                }
                p += paso;
                desde = p;
            }
        }
        if p > desde {
            a.bloques.push((desde, p.min(z)));
        }
        p = sig.max(p);
    }
}

/// Decide si un salto hacia delante, con la pila como al entrar, abandona la función: el destino parece un inicio y nada de
/// lo que sigue vuelve a la zona intermedia, como haría el cuerpo de un bucle.
fn parece_cola(cx: &Contexto, ini: u64, destino: u64, tope: u64) -> bool {
    if !parece_inicio(cx.bin, destino) {
        return false;
    }
    let a = analizar(cx, destino, tope, false, &[], SONDEO);
    !a.invalido && !a.descuadre && !a.saltos.iter().any(|s| s.0 > ini && s.0 < destino)
}

/// Alineada, o precedida de relleno o de una instrucción que no continúa.
pub fn parece_inicio(bin: &Binario, dir: u64) -> bool {
    if bin.arquitectura == Arquitectura::Arm32 {
        // Ninguna función empieza con una instrucción condicional, y en A32 casi cualquier dato lo parece.
        return if dir & 1 == 1 { bin.u16(dir & !1).is_some_and(|h| h != 0 && h >> 8 != 0xbf) } else { dir.is_multiple_of(4) && bin.u32(dir).is_some_and(|w| w >> 28 == 14) };
    }
    if bin.arquitectura == Arquitectura::M68k {
        return crate::m68k::parece_inicio(bin, dir);
    }
    if !bin.arquitectura.es_x86() {
        return dir.is_multiple_of(bin.arquitectura.alineacion());
    }
    dir.is_multiple_of(16)
        || bin.region(dir).is_some_and(|r| r.dir == dir)
        || matches!(bin.leer::<1>(dir.wrapping_sub(1)), Some([0xc3 | 0xcc | 0x90 | 0]))
        || bin.leer::<3>(dir.wrapping_sub(3)).is_some_and(|b| b[0] == 0xc2)
        || bin.leer::<5>(dir.wrapping_sub(5)).is_some_and(|b| b[0] == 0xe9)
        || bin.leer::<2>(dir.wrapping_sub(2)).is_some_and(|b| b[0] == 0xeb)
}

pub fn fundir(v: &mut Vec<(u64, u64)>) {
    v.sort_unstable();
    let mut n = 0;
    for i in 0..v.len() {
        if n > 0 && v[i].0 <= v[n - 1].1 {
            v[n - 1].1 = v[n - 1].1.max(v[i].1);
        } else {
            v[n] = v[i];
            n += 1;
        }
    }
    v.truncate(n);
}

/// Final del tramo que contiene `d`, en una lista ordenada y sin solapes.
pub fn tramo(v: &[(u64, u64)], d: u64) -> Option<u64> {
    let i = v.partition_point(|t| t.0 <= d);
    v[..i].last().filter(|t| d < t.1).map(|t| t.1)
}

#[allow(clippy::too_many_arguments)]
fn leer_tabla(cx: &Contexto, t: Tabla, ini: u64, tope: u64, cerrado: bool, limites: &[u64], cruce: u32, destinos: &mut Vec<(u64, Option<i64>, u32)>, a: &mut Analisis) {
    let dir = t.dir();
    // Sin final declarado no se acepta un destino muy lejano: sería otra función.
    let tope = if cerrado { tope } else { tope.min(ini + (1 << 20)) };
    let siguiente = |l: &[u64]| l.get(l.partition_point(|l| *l <= dir)).copied().unwrap_or(u64::MAX);
    let sig = siguiente(limites).min(siguiente(cx.datos_citados));
    let ancho = match t {
        Tabla::Absoluta { .. } => cx.bin.arquitectura.bytes_puntero() as u64,
        Tabla::Codigo { limite, .. } => {
            let n = u64::from(limite.unwrap_or(0).min(1 << 12)) + 1;
            destinos.extend((0..n).map(|k| dir + 4 * k).take_while(|d| *d < tope).map(|d| (d, None, cruce)));
            return;
        }
        Tabla::Relativa { ancho, .. } => ancho.into(),
    };
    let fija = cx.bin.arquitectura.alineacion();
    let pegada = matches!(t, Tabla::Relativa { base, .. } if base == dir) && cx.bin.arquitectura == Arquitectura::Arm32;
    let maximo = match t {
        // Tabla de ARM en el propio código: acaba donde empieza el primero de sus casos. La comprobación de límites puede
        // ser sobre otro valor.
        Tabla::Relativa { ancho: 2 | 4, .. } if pegada => 1 << 16,
        // En x86 la cota se deduce de instrucciones cercanas: con el final declarado no hace falta arriesgarse.
        Tabla::Absoluta { limite: Some(n), .. } | Tabla::Relativa { limite: Some(n), .. } if fija > 1 || !cerrado => n.min(1 << 16),
        Tabla::Relativa { .. } if pegada => 1 << 16,
        // Con entradas de uno o dos bytes casi cualquier valor parece válido.
        Tabla::Relativa { ancho: 1 | 2, .. } => return,
        _ => 1 << 16,
    };
    let antes = destinos.len();
    // Una tabla de punteros completos no necesita cota: cada entrada se valida sola.
    let acotada = !cerrado && (maximo < 1 << 16 || matches!(t, Tabla::Absoluta { .. }));
    let mut fuera = vec![];
    let mut p = dir;
    for _ in 0..maximo {
        if p >= sig || pegada && destinos[antes..].iter().any(|d| d.0 >= dir && d.0 <= p) {
            break;
        }
        let d = match t {
            Tabla::Absoluta { .. } => cx.bin.puntero(p),
            Tabla::Codigo { .. } => None,
            Tabla::Relativa { ancho, signo, desp, base, .. } => {
                let v = match ancho {
                    1 => cx.bin.leer::<1>(p).map(|b| if signo { b[0] as i8 as u64 } else { b[0].into() }),
                    2 => cx.bin.u16(p).map(|v| if signo { v as i16 as u64 } else { v.into() }),
                    8 => cx.bin.u64(p),
                    _ => cx.bin.u32(p).map(|v| if signo { v as i32 as u64 } else { v.into() }),
                };
                v.map(|v| base.wrapping_add(v << desp) & if cx.bin.arquitectura.bytes_puntero() == 4 { 0xffff_ffff } else { u64::MAX })
            }
        };
        match d.map(|d| if cx.bin.arquitectura == Arquitectura::Arm32 { d & !1 } else { d }) {
            Some(d) if d >= ini && d < tope && d.is_multiple_of(fija) => destinos.push((d, None, cruce)),
            // Con el número de casos conocido, un destino algo más allá del límite delata que el límite es falso.
            Some(d) if acotada && d > ini && d - ini < 1 << 16 && cx.bin.es_codigo(d) => fuera.push(d),
            _ => break,
        }
        p += ancho;
    }
    if let (true, Tabla::Relativa { limite: Some(n), .. }) = (pegada, t) {
        // Si no acaba justo donde empieza un caso, es que se ha leído de más.
        let primero = destinos[antes..].iter().map(|d| d.0).filter(|d| *d > dir).min();
        if primero.is_none_or(|d| d < p || d > p + 3) && destinos.len() - antes > n as usize {
            destinos.truncate(antes + n as usize);
            p = dir + u64::from(n) * ancho;
        }
    }
    if destinos.len() - antes + fuera.len() < 2 {
        destinos.truncate(antes);
    } else {
        a.saltos.extend(fuera.into_iter().map(|d| (d, true)));
        destinos[antes..].sort_unstable();
        a.tablas.push((dir, p));
    }
}

impl<'a> Maquina<'a> {
    fn nueva(bin: &Binario, b: &'a [u8], ini: u64, thumb: bool) -> Self {
        match bin.arquitectura {
            Arquitectura::Arm64 => Maquina::Arm { r: Box::new([None; 32]), cmp: None, b, ini, pos: 0 },
            a if !a.es_x86() => {
                let mut r = Registros::nuevo(8 * a.bytes_puntero() as u8);
                bin.valores_de_entrada(ini).into_iter().filter(|_| a.es_mips() || a.es_ppc()).for_each(|(n, v)| r.trae(n.into(), v));
                Maquina::Otra { r: Box::new(r), b, ini, thumb }
            }
            a => {
                let bits64 = a == Arquitectura::X86_64;
                Maquina::X86 { d: Decoder::with_ip(if bits64 { 64 } else { 32 }, b, ini, DecoderOptions::NONE), i: Instruction::default(), bits64, e: Box::default() }
            }
        }
    }

    fn situar(&mut self, dir: u64) -> bool {
        match self {
            Maquina::X86 { d, e, .. } => {
                e.lea = [None; 16];
                (e.cmp, e.cota) = (None, None);
                let ini = d.ip() - d.position() as u64;
                let ok = d.set_position((dir - ini) as usize).is_ok();
                d.set_ip(dir);
                ok
            }
            Maquina::Arm { r, cmp, ini, pos, .. } => {
                **r = [None; 32];
                *cmp = None;
                *pos = (dir - *ini) as usize;
                dir.is_multiple_of(4)
            }
            Maquina::Otra { r, .. } => {
                r.llega(dir);
                true
            }
        }
    }

    fn paso(&mut self, cx: &Contexto, dir: u64, tablas: &mut Vec<Tabla>) -> Paso {
        match self {
            Maquina::X86 { d, i, bits64, e } => {
                if d.position() + 1 < d.max_position() && cx.bin.leer::<4>(dir) == Some([0; 4]) {
                    return Paso { largo: 1, flujo: Flujo::Invalida, cita: None, pila: Pila::Igual, rara: false, ..Default::default() };
                }
                d.decode_out(i);
                paso_x86(cx, i, *bits64, e, tablas)
            }
            Maquina::Arm { r, cmp, b, pos, .. } => {
                let w = crate::lectura::u32(b, *pos);
                *pos += 4;
                match w {
                    Some(w) => paso_arm(w, dir, r, cmp, tablas),
                    None => Paso { largo: 4, flujo: Flujo::Invalida, cita: None, pila: Pila::Igual, rara: false, ..Default::default() },
                }
            }
            Maquina::Otra { r, b, ini, thumb } => {
                let b = b.get((dir - *ini) as usize..).unwrap_or(&[]);
                if cx.bin.arquitectura == Arquitectura::Arm32 {
                    return crate::arm32::paso(cx, b, dir, *thumb, r, tablas);
                }
                if cx.bin.arquitectura.es_mips() {
                    return crate::mips::paso(cx, dir, r, tablas);
                }
                if cx.bin.arquitectura.es_ppc() {
                    return crate::ppc::paso(cx, dir, r, tablas);
                }
                if cx.bin.arquitectura.es_sparc() {
                    return crate::sparc::paso(cx, dir, r, tablas);
                }
                if cx.bin.arquitectura == Arquitectura::M68k {
                    return crate::m68k::paso(cx, b, dir, r, tablas);
                }
                crate::riscv::paso(cx, b, dir, cx.bin.arquitectura == Arquitectura::Riscv64, r, tablas)
            }
        }
    }
}

/// Salta NOP de cualquier longitud, INT3 y ceros.
pub fn saltar_relleno(bin: &Binario, dir: u64) -> u64 {
    let Some(b) = bin.desde(dir) else { return dir };
    let mut p = 0;
    if bin.arquitectura == Arquitectura::Arm32 {
        loop {
            match crate::arm32::relleno(b.get(p..).unwrap_or(&[]), dir + p as u64) {
                0 => return dir + p as u64,
                n => p += n,
            }
        }
    }
    if matches!(bin.arquitectura, Arquitectura::Riscv64 | Arquitectura::Riscv32) {
        // `nop`, comprimido o no, y ceros.
        loop {
            match (crate::lectura::u16(b, p), crate::lectura::u32(b, p)) {
                (Some(0 | 1), _) => p += 2,
                (_, Some(0x13)) => p += 4,
                _ => return dir + p as u64,
            }
        }
    }
    if bin.arquitectura.es_mips() {
        // `nop` es la palabra nula.
        while crate::lectura::u32(b, p) == Some(0) {
            p += 4;
        }
        return dir + p as u64;
    }
    if bin.arquitectura.es_sparc() || bin.arquitectura == Arquitectura::M68k {
        let relleno = if bin.arquitectura == Arquitectura::M68k { crate::m68k::relleno } else { crate::sparc::relleno };
        loop {
            match relleno(b.get(p..).unwrap_or(&[])) {
                0 => return dir + p as u64,
                n => p += n,
            }
        }
    }
    if bin.arquitectura.es_ppc() {
        while let Some(0x6000_0000 | 0) = bin.orden().u32(b, p) {
            p += 4;
        }
        return dir + p as u64;
    }
    if bin.arquitectura == Arquitectura::Arm64 {
        while let Some(0xd503_201f | 0 | 0xd43e_0000) = crate::lectura::u32(b, p) {
            p += 4;
        }
        return dir + p as u64;
    }
    // Prefijos 66 y CS repetidos delante del NOP largo, o formas equivalentes con LEA y XCHG.
    loop {
        let t = &b[p..];
        let q = t.iter().take(12).take_while(|c| matches!(c, 0x66 | 0x2e)).count();
        let n = match &t[q..] {
            [0x90, ..] => 1,
            [0xcc, ..] if q == 0 => 1,
            [0, ..] if q == 0 => 1,
            [0x0f, 0x1f, m, r @ ..] if m & 0x38 == 0 => match (m >> 6, m & 7) {
                (3, _) => 3,
                (0, 5) => 7,
                (k, 4) => 4 + match k { 1 => 1, 2 => 4, _ if r.first().is_some_and(|s| s & 7 == 5) => 4, _ => 0 },
                (k, _) => 3 + match k { 1 => 1, 2 => 4, _ => 0 },
            },
            // LEA de un registro sobre sí mismo, relleno clásico de 32 bits.
            [0x8d, 0x76, 0, ..] | [0x8d, 0x7f, 0, ..] => 3,
            [0x8d, 0x74, 0x26, 0, ..] | [0x8d, 0x7c, 0x27, 0, ..] => 4,
            [0x8d, 0xb6, 0, 0, 0, 0, ..] | [0x8d, 0xbf, 0, 0, 0, 0, ..] => 6,
            [0x8d, 0xb4, 0x26, 0, 0, 0, 0, ..] | [0x8d, 0xbc, 0x27, 0, 0, 0, 0, ..] => 7,
            [0x89, 0xf6, ..] | [0x8b, 0xff, ..] if bin.arquitectura == Arquitectura::X86 && p > 0 => 2,
            _ => break,
        };
        if p + q + n > b.len() {
            break;
        }
        p += q + n;
    }
    dir + p as u64
}

fn paso_x86(cx: &Contexto, i: &Instruction, bits64: bool, e: &mut Estado, tablas: &mut Vec<Tabla>) -> Paso {
    let mut x = Paso { largo: i.len() as u32, flujo: Flujo::Sigue, cita: None, pila: Pila::Igual, rara: false, ..Default::default() };
    if i.is_invalid() {
        x.flujo = Flujo::Invalida;
        return x;
    }
    e.cota = e.cota.and_then(|c| Some((c.0, c.1.checked_sub(1)?)));
    let absoluta = |i: &Instruction| i.is_ip_rel_memory_operand() || (i.memory_base() == Register::None && i.memory_index() == Register::None && i.memory_segment() != Register::FS && i.memory_segment() != Register::GS);
    // `call $+5; pop reg; add reg, X`, o lo mismo a través de una función auxiliar. Por convenio, EBX la tiene al llamar.
    if !bits64 && let Some(g) = cx.got {
        e.con_got |= 1 << 3;
        let suma = |k: u64| i.ip().wrapping_sub(k).wrapping_add(i.immediate(1)) & 0xffff_ffff == g;
        if (i.mnemonic() == Mnemonic::Add && i.op0_kind() == OpKind::Register && matches!(i.op1_kind(), OpKind::Immediate32 | OpKind::Immediate8to32) && (suma(0) || suma(1)))
            || (i.code() == Code::Mov_r32_rm32 && i.op1_kind() == OpKind::Register && numero(i.op1_register()).is_some_and(|n| e.con_got >> n & 1 != 0))
        {
            e.con_got |= numero(i.op0_register()).map_or(0, |n| 1 << n);
        }
    }
    let con_got = e.con_got;
    // `[ebx+desp]` con la GOT en el registro, propio del código independiente de la posición de 32 bits.
    let por_got = |i: &Instruction| (!bits64 && numero(i.memory_base()).is_some_and(|n| con_got >> n & 1 != 0) && i.memory_index() == Register::None).then(|| cx.got.map(|g| (g + i.memory_displacement64()) & 0xffff_ffff)).flatten();
    let ranura = |i: &Instruction| {
        if absoluta(i) { Some(i.memory_displacement64()) } else { por_got(i).filter(|r| cx.ranuras.contains_key(r)) }
    };
    match i.flow_control() {
        FlowControl::Next => {}
        FlowControl::UnconditionalBranch => {
            x.flujo = if i.op0_kind() == OpKind::FarBranch32 || i.op0_kind() == OpKind::FarBranch16 { Flujo::Invalida } else { Flujo::Salto(i.near_branch_target()) };
        }
        FlowControl::ConditionalBranch => {
            x.flujo = Flujo::Condicional(i.near_branch_target());
            match (i.condition_code(), e.cmp) {
                (ConditionCode::a, Some(n)) => e.cota = n.checked_add(1).map(|n| (n, 12)),
                (ConditionCode::ae, Some(n)) => e.cota = Some((n, 12)),
                _ => {}
            }
        }
        FlowControl::XbeginXabortXend => {}
        FlowControl::Return => {
            x.flujo = Flujo::Retorno;
            x.rara = !matches!(i.mnemonic(), Mnemonic::Ret);
        }
        FlowControl::Call => match i.code() {
            Code::Call_rel32_64 | Code::Call_rel32_32 | Code::Call_rel16 => x.flujo = Flujo::Llamada(i.near_branch_target()),
            _ => x.rara = !matches!(i.mnemonic(), Mnemonic::Syscall | Mnemonic::Sysenter),
        },
        FlowControl::IndirectCall => {
            if i.op0_kind() == OpKind::Memory
                && let Some(d) = ranura(i)
            {
                x.flujo = Flujo::LlamadaRanura(d);
            }
        }
        FlowControl::IndirectBranch => {
            x.flujo = Flujo::SaltoIndirecto;
            if i.op0_kind() == OpKind::Memory {
                if let Some(d) = ranura(i) {
                    x.flujo = Flujo::SaltoRanura(d);
                } else {
                    tabla_x86(cx, i, bits64, e, tablas);
                }
            }
        }
        FlowControl::Interrupt => {
            // INT 29h es `__fastfail`; INT 80h y 2Eh son llamadas al sistema.
            if i.mnemonic() == Mnemonic::Int3 || (i.mnemonic() == Mnemonic::Int && i.immediate8() == 0x29) {
                x.flujo = Flujo::Fin;
            } else {
                x.rara = !matches!((i.mnemonic(), i.immediate8()), (Mnemonic::Int, 0x80 | 0x2e | 0x2c));
            }
        }
        FlowControl::Exception => x.flujo = Flujo::Fin,
    }
    if x.flujo != Flujo::Sigue {
        return x;
    }
    if i.mnemonic() == Mnemonic::Cmp {
        e.cmp = (i.op_count() == 2 && !matches!(i.op1_kind(), OpKind::Register | OpKind::Memory)).then(|| i.immediate(1) as u32);
    }
    let en_sp = matches!(i.op0_register(), Register::RSP | Register::ESP);
    match i.mnemonic() {
        Mnemonic::Hlt => x.flujo = Flujo::Fin,
        Mnemonic::In | Mnemonic::Out | Mnemonic::Insb | Mnemonic::Insd | Mnemonic::Insw | Mnemonic::Outsb | Mnemonic::Outsd | Mnemonic::Outsw
        | Mnemonic::Cli | Mnemonic::Sti | Mnemonic::Arpl | Mnemonic::Bound | Mnemonic::Into | Mnemonic::Les | Mnemonic::Lds | Mnemonic::Aaa
        | Mnemonic::Aad | Mnemonic::Aam | Mnemonic::Aas | Mnemonic::Daa | Mnemonic::Das | Mnemonic::Salc => x.rara = true,
        Mnemonic::Leave => x.pila = Pila::Cierra,
        Mnemonic::Enter => x.pila = Pila::Desconocida,
        Mnemonic::Pop if en_sp => x.pila = Pila::Desconocida,
        Mnemonic::Call | Mnemonic::Syscall | Mnemonic::Int => {}
        _ if i.stack_pointer_increment() != 0 => x.pila = Pila::Mueve(-i64::from(i.stack_pointer_increment())),
        Mnemonic::Add | Mnemonic::Sub if en_sp && i.op1_kind() != OpKind::Register && i.op1_kind() != OpKind::Memory => {
            let n = i.immediate(1) as i64;
            let n = if bits64 { n } else { (n as i32).into() };
            x.pila = Pila::Mueve(if i.mnemonic() == Mnemonic::Sub { n } else { -n });
        }
        Mnemonic::Lea if en_sp && i.memory_base() == i.op0_register() && i.memory_index() == Register::None => x.pila = Pila::Mueve(-(i.memory_displacement64() as i64)),
        Mnemonic::Cmp | Mnemonic::Test => {}
        _ if en_sp => x.pila = Pila::Desconocida,
        _ => {}
    }
    let mut previa = None;
    // Escribir en un registro borra la dirección que tuviera.
    if i.op0_kind() == OpKind::Register && !matches!(i.mnemonic(), Mnemonic::Cmp | Mnemonic::Test | Mnemonic::Push)
        && let Some(n) = numero(i.op0_register())
    {
        previa = e.lea[n as usize].take().map(|d| (n, d));
    }
    if i.mnemonic() == Mnemonic::Lea {
        let d = if absoluta(i) { Some(i.memory_displacement64()) } else { por_got(i) };
        if let Some(d) = d {
            if cx.bin.es_codigo(d) {
                x.cita = Some(d);
            }
            if cx.bin.region(d).is_some()
                && let Some(n) = numero(i.op0_register())
            {
                e.lea[n as usize] = Some(d);
                if !e.historia.contains(&(n, d)) && e.historia.len() < 4096 {
                    e.historia.push((n, d));
                }
            }
        }
    } else if i.memory_index() != Register::None {
        // `movsxd rax, [rax+rcx*4]`: la base se lee antes de pisarla.
        if let Some((n, d)) = previa {
            e.lea[n as usize] = Some(d);
        }
        tabla_x86(cx, i, bits64, e, tablas);
        if let Some((n, _)) = previa {
            e.lea[n as usize] = None;
        }
    }
    // Direcciones como inmediato: solo con base fija, donde no se confunden con números pequeños.
    if cx.bin.base >= 0x10000 {
        for k in 0..i.op_count() {
            let v = match i.op_kind(k) {
                OpKind::Immediate32 => u64::from(i.immediate32()),
                OpKind::Immediate32to64 | OpKind::Immediate64 => i.immediate(k),
                _ => continue,
            };
            if v >= cx.bin.base && cx.bin.es_codigo(v) {
                x.cita = Some(v);
            }
        }
    }
    x
}

fn tabla_x86(cx: &Contexto, i: &Instruction, bits64: bool, e: &Estado, tablas: &mut Vec<Tabla>) {
    let ancho = if bits64 { 8 } else { 4 };
    let escala = i.memory_index_scale();
    if i.memory_index() == Register::None || (escala != 4 && escala != 8) {
        return;
    }
    let limite = e.cota.map(|c| c.0);
    let desp = i.memory_displacement64();
    if i.memory_base() == Register::None {
        if escala == ancho && cx.bin.region(desp).is_some() {
            tablas.push(Tabla::Absoluta { dir: desp, limite });
        }
    } else if escala == 4 && desp > 0xfff {
        if bits64 && cx.bin.formato == Formato::Pe && desp < 1 << 31 {
            // MSVC: entero relativo a la base de la imagen.
            let base = cx.bin.base;
            tablas.push(Tabla::Relativa { dir: base.wrapping_add(desp), ancho: 4, signo: false, desp: 0, base, limite });
        } else if let (false, Some(g)) = (bits64, cx.got) {
            tablas.push(Tabla::Absoluta { dir: g.wrapping_add(desp) & 0xffff_ffff, limite });
            tablas.push(Tabla::Relativa { dir: g.wrapping_add(desp) & 0xffff_ffff, ancho: 4, signo: true, desp: 0, base: g, limite });
        }
    } else if desp == 0 && (!bits64 || escala == 8 || i.mnemonic() == Mnemonic::Movsxd) {
        // Base calculada antes con LEA: la del camino actual, las que tuvo ese registro o, si no, cualquiera de la función.
        let Some(n) = numero(i.memory_base()) else { return };
        let mut poner = |dir| tablas.push(if escala == ancho { Tabla::Absoluta { dir, limite } } else { Tabla::Relativa { dir, ancho: 4, signo: true, desp: 0, base: dir, limite } });
        if let Some(d) = e.lea[n as usize] {
            return poner(d);
        }
        let propias = e.historia.iter().any(|h| h.0 == n);
        e.historia.iter().filter(|h| h.0 == n || !propias).take(64).for_each(|h| poner(h.1));
    }
}

fn paso_arm(w: u32, dir: u64, r: &mut [Option<Valor>; 32], cmp: &mut Option<u32>, tablas: &mut Vec<Tabla>) -> Paso {
    let mut x = Paso { largo: 4, flujo: Flujo::Sigue, cita: None, pila: Pila::Igual, rara: false, ..Default::default() };
    let mut i = InsArm::default();
    if InstDecoder::default().decode_into(&mut i, &mut U8Reader::new(&w.to_le_bytes())).is_err() {
        // El decodificador no cubre todas las extensiones: solo es inválido lo que la arquitectura no asigna.
        if w >> 25 & 15 == 0 || w >> 25 & 13 == 1 {
            x.flujo = Flujo::Invalida;
        }
        *r = [None; 32];
        return x;
    }
    let destino = i.operands.iter().find_map(|o| if let Operand::PCOffset(d) = o { Some(dir.wrapping_add(*d as u64)) } else { None });
    let reg = |o: &Operand| match o {
        Operand::Register(_, n) if *n < 31 => Some(*n as usize),
        Operand::RegisterOrSP(_, n) if *n < 31 => Some(*n as usize),
        _ => None,
    };
    let val = |r: &[Option<Valor>; 32], o: &Operand| reg(o).and_then(|n| r[n]);
    let mut nuevo = None;
    match i.opcode {
        Opcode::UDF | Opcode::Invalid => x.flujo = Flujo::Invalida,
        Opcode::B => x.flujo = Flujo::Salto(destino.unwrap_or(dir)),
        Opcode::BL => {
            x.flujo = Flujo::Llamada(destino.unwrap_or(dir));
            // Una llamada pisa los registros temporales.
            r[..19].fill(None);
        }
        Opcode::Bcc(c) => x.flujo = if c >= 14 { Flujo::Salto(destino.unwrap_or(dir)) } else { Flujo::Condicional(destino.unwrap_or(dir)) },
        Opcode::BCcc(_) | Opcode::CBZ | Opcode::CBNZ | Opcode::TBZ | Opcode::TBNZ => x.flujo = Flujo::Condicional(destino.unwrap_or(dir)),
        Opcode::RET | Opcode::RETAA | Opcode::RETAB => x.flujo = Flujo::Retorno,
        Opcode::ERET | Opcode::ERETAA | Opcode::ERETAB => (x.flujo, x.rara) = (Flujo::Retorno, true),
        Opcode::BRK | Opcode::HLT => x.flujo = Flujo::Fin,
        Opcode::BLR | Opcode::BLRAA | Opcode::BLRAB | Opcode::BLRAAZ | Opcode::BLRABZ => r[..19].fill(None),
        Opcode::BR | Opcode::BRAA | Opcode::BRAB | Opcode::BRAAZ | Opcode::BRABZ => {
            x.flujo = Flujo::SaltoIndirecto;
            match val(r, &i.operands[0]) {
                Some(Valor::Destino { tabla, ancho, signo, desp, base }) => {
                    tablas.push(Tabla::Relativa { dir: tabla, ancho, signo, desp, base, limite: cmp.map(|c| c.saturating_add(1)) });
                }
                // Ranura leída con LDR: trampolín o llamada de cola a una importación.
                Some(Valor::Carga { tabla, ancho: 8, .. }) => x.flujo = Flujo::SaltoRanura(tabla),
                _ => {}
            }
        }
        Opcode::ADRP => nuevo = destino.map(|d| Valor::Const(d & !0xfff)),
        Opcode::ADR => {
            nuevo = destino.map(Valor::Const);
            x.cita = destino;
        }
        Opcode::ADD => match (&i.operands[1], &i.operands[2]) {
            (a, Operand::Immediate(n)) => {
                if let Some(Valor::Const(v)) = val(r, a) {
                    let v = v.wrapping_add((*n).into());
                    nuevo = Some(Valor::Const(v));
                    x.cita = Some(v);
                }
            }
            (a, Operand::RegShift(estilo, n, _, m)) => {
                let (va, vb) = (val(r, a), r.get(*m as usize).copied().flatten());
                let signo_ext = matches!(estilo, ShiftStyle::SXTB | ShiftStyle::SXTH | ShiftStyle::SXTW | ShiftStyle::SXTX);
                nuevo = match (va, vb) {
                    (Some(Valor::Const(base)), Some(Valor::Carga { tabla, ancho, signo })) => Some(Valor::Destino { tabla, ancho, signo: signo || signo_ext, desp: *n, base }),
                    (Some(Valor::Carga { tabla, ancho, signo }), Some(Valor::Const(base))) if *n == 0 => Some(Valor::Destino { tabla, ancho, signo, desp: 0, base }),
                    _ => None,
                };
            }
            _ => {}
        },
        Opcode::LDR | Opcode::LDRB | Opcode::LDRH | Opcode::LDRSW | Opcode::LDRSB | Opcode::LDRSH => {
            let signo = matches!(i.opcode, Opcode::LDRSW | Opcode::LDRSB | Opcode::LDRSH);
            let ancho = match i.opcode {
                Opcode::LDRB | Opcode::LDRSB => 1,
                Opcode::LDRH | Opcode::LDRSH => 2,
                Opcode::LDRSW => 4,
                _ if w >> 30 == 3 => 8,
                _ => 4,
            };
            match i.operands[1] {
                Operand::RegRegOffset(b, ..) => {
                    if let Some(Some(Valor::Const(t))) = r.get(b as usize) {
                        if ancho == 8 {
                            tablas.push(Tabla::Absoluta { dir: *t, limite: None });
                        } else {
                            nuevo = Some(Valor::Carga { tabla: *t, ancho, signo });
                        }
                    }
                }
                Operand::RegPreIndex(b, n, false) => {
                    if let Some(Some(Valor::Const(t))) = r.get(b as usize) {
                        nuevo = Some(Valor::Carga { tabla: t.wrapping_add(n as u64), ancho, signo });
                    }
                }
                _ => {}
            }
        }
        Opcode::SUBS => {
            if let (Operand::Register(_, 31), Operand::Immediate(n)) = (&i.operands[0], &i.operands[2]) {
                *cmp = Some(*n);
            }
        }
        _ => {}
    }
    x.pila = match (&i.operands[0], &i.operands[1], &i.operands[2]) {
        (Operand::RegisterOrSP(_, 31), Operand::RegisterOrSP(_, 31), n) => {
            let n = match n {
                Operand::Immediate(n) => Some(i64::from(*n)),
                Operand::ImmShift(n, d) => Some(i64::from(*n) << d),
                _ => None,
            };
            match (i.opcode, n) {
                (Opcode::SUB, Some(n)) => Pila::Mueve(n),
                (Opcode::ADD, Some(n)) => Pila::Mueve(-n),
                _ => Pila::Desconocida,
            }
        }
        (Operand::RegisterOrSP(_, 31), ..) => Pila::Desconocida,
        _ => i
            .operands
            .iter()
            .find_map(|o| match o {
                Operand::RegPreIndex(31, n, true) | Operand::RegPostIndex(31, n) => Some(Pila::Mueve(-i64::from(*n))),
                _ => None,
            })
            .unwrap_or(Pila::Igual),
    };
    if x.flujo == Flujo::Sigue {
        let guarda = matches!(i.opcode, Opcode::STR | Opcode::STRB | Opcode::STRH | Opcode::STP);
        if !guarda {
            if let Some(n) = reg(&i.operands[0]) {
                r[n] = nuevo;
            }
            if matches!(i.opcode, Opcode::LDP)
                && let Some(n) = reg(&i.operands[1])
            {
                r[n] = None;
            }
        }
    }
    x
}

/// Ranura a la que salta un trampolín de importación de ARM64 (PLT, `__stubs`, `__auth_stubs` o la IAT). Se exige la forma
/// que escriben los enlazadores, con x16 y x17, que solo ellos usan así: una función corta que termina en un salto
/// calculado no lo es.
///
/// `[bti c] adrp A; {ldr B, [A, #n] | add A, A, #n}; [autia1716]; br B | braa B, A | braaz B`, o con `ldr B, literal`.
fn trampolin_arm(bin: &Binario, dir: u64) -> Option<u64> {
    let b = bin.desde(dir)?;
    let w = |k: usize| crate::lectura::u32(b, 4 * k);
    let enlace = |r: u32| matches!(r, 16 | 17);
    let mut k = usize::from(w(0)? == 0xd503_245f);
    let pc = dir + 4 * k as u64;
    let p = w(k)?;
    let (mut base, ra) = (None, p & 31);
    let mut leida: Option<(u32, u64)> = None;
    if p & 0x9f00_0000 == 0x9000_0000 && enlace(ra) {
        let n = (i64::from((p >> 5 & 0x7_ffff) << 2 | p >> 29 & 3) << 43 >> 31) as u64;
        base = Some((pc & !0xfff).wrapping_add(n));
        k += 1;
    }
    for _ in 0..2 {
        let p = w(k)?;
        let (rd, rn, n) = (p & 31, p >> 5 & 31, u64::from(p >> 10 & 0xfff));
        match base {
            // ldr B, [A, #n]
            Some(b) if p & 0xffc0_0000 == 0xf940_0000 && rn == ra && enlace(rd) && leida.is_none() => leida = Some((rd, b.wrapping_add(n * 8))),
            // add A, A, #n
            Some(b) if p & 0xffc0_0000 == 0x9100_0000 && rd == ra && rn == ra && leida.is_none_or(|l| l.0 != ra) => base = Some(b.wrapping_add(n)),
            // ldr B, literal
            None if p & 0xff00_0000 == 0x5800_0000 && enlace(rd) && leida.is_none() => {
                leida = Some((rd, (dir + 4 * k as u64).wrapping_add((i64::from(p >> 5 & 0x7_ffff) << 45 >> 43) as u64)));
            }
            _ => break,
        }
        k += 1;
    }
    let (rb, ranura) = leida?;
    if w(k)? == 0xd503_219f && rb == 17 {
        k += 1;
    }
    let p = w(k)?;
    let salta = p == 0xd61f_0000 | rb << 5 || p == 0xd61f_081f | rb << 5 || p & 0xffff_ffe0 == 0xd71f_0800 | rb << 5 && enlace(p & 31);
    salta.then_some(ranura)
}

/// Texto de una instrucción de ARM64.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TextoArm64 {
    pub nemonico: String,
    pub operandos: String,
    /// Destino de un salto o una llamada directos.
    pub destino: Option<u64>,
    /// Salto o retorno: la siguiente empieza bloque.
    pub termina_bloque: bool,
}
/// Desensambla una instrucción de ARM64; lo que no se reconoce queda como `.word`.
pub fn desensamblar_arm64(dir: u64, palabra: u32) -> TextoArm64 {
    let Ok(i) = InstDecoder::default().decode(&mut U8Reader::new(&palabra.to_le_bytes())) else {
        return TextoArm64 { nemonico: ".WORD".into(), operandos: format!("0x{palabra:08x}"), ..Default::default() };
    };
    let t = i.to_string();
    let (n, o) = t.split_once(' ').unwrap_or((&t, ""));
    let salto = i.operands.iter().find_map(|x| if let Operand::PCOffset(k) = x { Some(*k) } else { None });
    let es_salto = matches!(i.opcode, Opcode::B | Opcode::Bcc(_) | Opcode::CBZ | Opcode::CBNZ | Opcode::TBZ | Opcode::TBNZ | Opcode::BL);
    let abs = salto.map(|k| if i.opcode == Opcode::ADRP { (dir & !0xfff).wrapping_add_signed(k) } else { dir.wrapping_add_signed(k) });
    let mut operandos = o.trim().to_string();
    if let Some(a) = abs {
        // La biblioteca los escribe relativos (`$+0x10`): son siempre el último operando.
        let k = operandos.rfind('$').unwrap_or(operandos.len());
        operandos.truncate(k);
        operandos += &format!("0x{a:x}");
    }
    TextoArm64 {
        nemonico: n.to_uppercase(),
        operandos,
        destino: abs.filter(|_| es_salto),
        termina_bloque: es_salto && i.opcode != Opcode::BL || matches!(i.opcode, Opcode::BR | Opcode::RET),
    }
}
#[cfg(test)]
mod pruebas_texto {
    #[test]
    fn texto_de_arm64() {
        let t = |p| { let t = super::desensamblar_arm64(0x1010, p); (format!("{} {}", t.nemonico, t.operandos), t.destino, t.termina_bloque) };
        assert_eq!(t(0x9400_0004), ("BL 0x1020".into(), Some(0x1020), false));
        assert_eq!(t(0x54ff_ffe0), ("B.EQ 0x100c".into(), Some(0x100c), true));
        assert_eq!(t(0xb000_0008), ("ADRP x8, 0x2000".into(), None, false));
        assert_eq!(t(0xb400_0040), ("CBZ x0, 0x1018".into(), Some(0x1018), true));
        assert_eq!(t(0xd65f_03c0).2, true);
        assert_eq!(t(0xffff_ffff).0, ".WORD 0xffffffff");
    }
}
