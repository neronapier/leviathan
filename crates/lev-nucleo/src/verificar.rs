//! Compara el C generado con el código máquina ejecutando ambos con las mismas entradas.
//!
//! El original se interpreta con la semántica de `x86`, `arm64`... (comprobada aparte contra un emulador ajeno y
//! contra el procesador); nunca se ejecuta el programa analizado.
//!
//! Las entradas no son solo al azar. Mientras corre el original se anota de qué dato de entrada sale
//! cada valor; así, ante una condición sin explorar, se despeja qué entrada la haría cambiar. Lo
//! despejado es solo una propuesta: la cobertura cuenta lo que se ejecuta y se compara de verdad.
//! Todo depende únicamente del programa y de la semilla: repetir da el mismo resultado.
use crate::c::*;
use crate::emular::{self, dividir, Memoria};
use crate::f80::X;
use crate::func::*;
use crate::ir::*;
use crate::convenio::{traducir, Arq, Convenio, Corto, Instr};
use iced_x86::ConditionCode;
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};
use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// Programa cargado: lo que necesita el verificador además de lo que pide `func`.
pub trait Imagen: Entorno + Sync {
    /// Contenido inicial de la memoria del programa.
    fn byte(&self, dir: u64) -> Option<u8>;
    /// ¿Es una ranura de importación (GOT, IAT)?
    fn es_ranura(&self, dir: u64) -> bool;
    /// ¿Se declara en el C la base del bloque del hilo (`FuncionC::base_hilo`)?
    fn hilo_en_c(&self) -> bool {
        false
    }
}
/// Registro cuyo contenido no significa nada; si el original lo pasa como argumento no hay nada que comparar.
const BASURA: u64 = 0xa5a5_a5a5_a5a5_a5a5;
/// Pila propia de la función: por debajo de su cima al entrar.
const PILA_TAM: u64 = 0x100_0000;
/// Zona de argumentos en la pila que se da por propia de la función llamada.
const PILA_ARGS: u64 = 0x200;
/// Dónde se colocan las importaciones, la pila, los datos inventados y el bloque del hilo (con el
/// canario, que nadie cambia), según el ancho de un puntero.
struct Mapa {
    importadas: u64,
    pila: u64,
    monton: u64,
    hilo: u64,
    w: u8,
    /// Hasta dónde llega, desde la pila al entrar, lo que se da por propio.
    techo: u64,
}
static MAPA64: Mapa = Mapa { importadas: 0x7e00_0000_0000, pila: 0x7ffd_0000_1000, monton: 0x5100_0000_0000, hilo: 0x7100_0000_0000, w: 64, techo: PILA_ARGS };
/// Go: los argumentos y resultados de la pila son de quien llama, y lo que se escriba en ellos se compara.
static MAPA_GO: Mapa = Mapa { importadas: 0x7e00_0000_0000, pila: 0x7ffd_0000_1000, monton: 0x5100_0000_0000, hilo: 0x7100_0000_0000, w: 64, techo: 8 };
/// Con la dirección de retorno en la pila, los argumentos empiezan detrás, alineados a 16 como pide el convenio de x86: así
/// el primero no comparte palabra con ella y se puede seguir de dónde sale cada valor.
static MAPA32_RETORNO: Mapa = Mapa { importadas: 0xe000_0000, pila: 0xbf00_100c, monton: 0x5100_0000, hilo: 0x7100_0000, w: 32, techo: PILA_ARGS };
static MAPA32: Mapa = Mapa { importadas: 0xe000_0000, pila: 0xbf00_1000, monton: 0x5100_0000, hilo: 0x7100_0000, w: 32, techo: PILA_ARGS };
impl Mapa {
    fn de(conv: &Convenio) -> &'static Mapa {
        if conv.ptr == 32 && conv.ret_pila > 0 { &MAPA32_RETORNO } else if conv.ptr == 32 { &MAPA32 } else { &MAPA64 }
    }
    /// Ranura de la que sale una dirección de importación.
    fn ranura(&self, d: u64) -> u64 {
        d.wrapping_sub(self.importadas) & masc(self.w)
    }
    fn propia(&self, d: u64) -> bool {
        (self.pila - PILA_TAM..self.pila + self.techo).contains(&d)
    }
    /// Puntero a los datos inventados.
    fn puntero(&self, z: u64) -> u64 {
        self.monton + (z & 0xfff8)
    }
}
/// Valores de todos los registros.
type Banco = [u64; Reg::TOTAL];
/// Instrucciones del original por ejecución; al superarlas, el caso no prueba nada.
const LIMITE: u32 = 6_000;
/// Nodos que se recalculan como mucho para despejar entradas tras cada ejecución.
const DESPEJE: u64 = 300_000;

fn mez(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
struct Azar(u64);
impl Azar {
    fn sig(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        mez(self.0)
    }
    fn uno<T: Copy>(&mut self, v: &[T]) -> T {
        v[(self.sig() % v.len() as u64) as usize]
    }
}

// ---- Entradas ----

/// Cada dato que la función recibe de fuera y que se puede elegir.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
enum Celda {
    Reg(u8),
    /// Palabra de memoria alineada a 8.
    Mem(u64),
    /// Resultado de la n-ésima llamada: RAX, XMM0 o RDX.
    Resp(u32, u8),
    /// Palabra que la n-ésima llamada deja escrita en memoria.
    Deja(u32, u8),
}
/// Una semilla, que da valor a todo, y los datos fijados a propósito.
#[derive(Clone, Default)]
struct Entrada {
    s: u64,
    fijas: Vec<(Celda, u64)>,
}
/// La misma entrada con todo lo que puede ser un puntero de 32 bits en la mitad alta de la memoria: ahí se nota si el C lo
/// extiende con signo o sin él.
fn voltea(e: &Entrada, celdas: &[(Celda, u64, u8)]) -> Option<Entrada> {
    let sube = |v: u64| if (0x1_0000..1 << 31).contains(&v) { v | 1 << 31 } else { v };
    let nuevas: Vec<_> = celdas.iter().filter(|c| c.2 == 0).filter_map(|(c, v, _)| {
        let x = if matches!(c, Celda::Mem(_)) { sube(v & masc(32)) | sube(v >> 32) << 32 } else { sube(*v) };
        (x != *v).then_some((*c, x))
    }).collect();
    (!nuevas.is_empty()).then(|| e.con(&nuevas))
}
impl Entrada {
    fn con(&self, nuevas: &[(Celda, u64)]) -> Entrada {
        let mut e = self.clone();
        for (c, v) in nuevas {
            match e.fijas.iter_mut().find(|x| x.0 == *c) {
                Some(x) => x.1 = *v,
                None => e.fijas.push((*c, *v)),
            }
        }
        e.fijas.sort_unstable_by_key(|x| x.0);
        e
    }
    /// Palabras de memoria fijadas.
    fn memoria(&self) -> FxHashMap<u64, u64> {
        self.fijas.iter().filter_map(|(c, v)| if let Celda::Mem(d) = c { Some((*d, *v)) } else { None }).collect()
    }
    fn huella(&self) -> u64 {
        let mut h = FxHasher::default();
        (self.s, &self.fijas).hash(&mut h);
        h.finish()
    }
    fn regs(&self, conv: &Convenio) -> Banco {
        let mapa = Mapa::de(conv);
        let x86 = conv.arq.es_x86();
        let mut regs = [0u64; Reg::TOTAL];
        for (k, r) in regs.iter_mut().enumerate() {
            let z = mez(self.s ^ (k as u64) << 40);
            let q = Reg(k as u8);
            let st = conv.st();
            *r = if conv.es_vectorial(q) || x86 && (64..96).contains(&k) {
                flotante(z)
            } else if conv.es_general(q) {
                masc(conv.ptr) & match z % 6 { 0 => z >> 8 & 0xf, 1 => (z >> 8 & 0xff).wrapping_neg(), 2 => mez(z), 3 => z >> 8 & 0xffff_ffff, _ => mapa.puntero(z >> 8) }
            } else if st && (160..168).contains(&k) {
                // x87: significando normalizado y, después, signo y exponente de un número corriente.
                1 << 63 | z
            } else if st && (168..176).contains(&k) {
                0x3ff8 + (z & 0xf) | (z >> 8 & 1) << 15
            } else if st && (186..190).contains(&k) {
                z & 1
            } else {
                0
            };
        }
        for (c, v) in &self.fijas {
            if let Celda::Reg(r) = c {
                regs[*r as usize] = *v & masc(if conv.es_general(Reg(*r)) { conv.ptr } else { Reg(*r).ancho() });
            }
        }
        if conv.st() {
            // Al entrar, la pila de la x87 está vacía y la palabra de control es la de siempre.
            (0..8).for_each(|n| regs[Reg::vacio(n).0 as usize] = 1);
            regs[Reg::CW.0 as usize] = 0x37f;
        }
        regs[conv.sp.0 as usize] = mapa.pila;
        if let Some(g) = &conv.go {
            g.ceros.iter().for_each(|r| regs[r.0 as usize] = 0);
            regs[Reg::MARCO.0 as usize] = mapa.pila.wrapping_add_signed(g.desp);
        }
        for r in [Some(Reg::FS), Some(Reg::GS), Some(Reg::TPIDR), conv.hilo].into_iter().flatten() {
            regs[r.0 as usize] = mapa.hilo;
        }
        regs
    }
}
/// Doble, o pareja de `float`, corriente las más de las veces y límite algunas.
fn flotante(z: u64) -> u64 {
    match z % 16 {
        0 => especial(z >> 8, 64),
        1 => especial(z >> 8, 32) | especial(z >> 16, 32) << 32,
        2..5 => ((z >> 8) as i16 as f32 / 8.0).to_bits() as u64 | (((z >> 24) as i16 as f32 / 8.0).to_bits() as u64) << 32,
        _ => ((z >> 8) as i16 as f64 / 8.0).to_bits(),
    }
}
/// Valores límite de coma flotante.
fn especial(z: u64, w: u8) -> u64 {
    const D: [f64; 16] = [0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, 2.5, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 2147483647.0, -2147483648.0, 9.3e18, 1e300, 5e-324];
    let k = (z % 18) as usize;
    let x = match k { 16 => 1.0f64.next_up(), 17 => 1.0f64.next_down(), _ => D[k] };
    if w == 32 { match k { 14 => f32::MAX, 15 => f32::from_bits(1), 16 => 1.0f32.next_up(), 17 => 1.0f32.next_down(), _ => x as f32 }.to_bits() as u64 } else { x.to_bits() }
}

// ---- Procedencia de los valores ----

/// Operando: número de nodo (0 si no depende de la entrada) y valor concreto.
type Oper = (u32, u64);
#[derive(Clone, Copy)]
enum So {
    Celda(Celda),
    Un(U, Oper),
    Bin(B, Oper, Oper),
    Si(Oper, Oper, Oper),
    /// Parte de un valor: desplazamiento en bits.
    Parte(u32, u8),
}
#[derive(Clone, Copy)]
struct Sn {
    op: So,
    /// Ancho del operando y del resultado.
    wa: u8,
    w: u8,
    v: u64,
    /// De qué instrucción sale y qué cálculo suyo es.
    de: (u64, u16),
}
#[derive(Default)]
struct Origen {
    /// Palabra de memoria que contiene el canario del hilo.
    canario: u64,
    de: (u64, u16),
    /// Nodos que llegan a verse: lo que se escribe, se pasa a una llamada, se devuelve o decide un salto.
    raices: Vec<u32>,
    n: Vec<Sn>,
    celdas: FxHashMap<Celda, u32>,
    orden: Vec<(Celda, u64)>,
    /// Celdas usadas como coma flotante, y con qué ancho.
    flot: FxHashMap<Celda, u8>,
    /// Accesos a memoria con dirección variable: nodo, dirección y si escribe.
    accesos: Vec<(u32, u64, bool)>,
    /// Los primeros accesos tal como ocurren, para saber qué solapes cambiarían su orden.
    seguidos: Vec<(u32, u64, bool)>,
    /// Valor de cada nodo con los cambios que se están tanteando.
    cur: Vec<u64>,
    toca: Vec<bool>,
    /// Nodos de `cur` o `toca` que ya no están como al empezar a tantear.
    sucios: Vec<u32>,
    /// Operandos de cada nodo (0 si no hay), aparte para recorrerlos deprisa.
    de_que: Vec<[u32; 3]>,
    /// Nodos que aún se pueden recalcular: en total y tras esta ejecución.
    queda: u64,
    queda_ahora: u64,
    /// Nodos visitados en el despeje en curso. Bajar por los dos lados de cada condición, con nodos compartidos, crece
    /// exponencialmente.
    visitas: std::cell::Cell<u32>,
}
impl Origen {
    fn vaciar(&mut self) {
        self.n.clear();
        // El nodo 0 significa «no depende de la entrada».
        self.raices.clear();
        self.n.push(Sn { op: So::Parte(0, 0), wa: 64, w: 64, v: 0, de: (0, 0) });
        self.de_que.clear();
        self.de_que.push([0; 3]);
        self.cur.clear();
        self.toca.clear();
        self.sucios.clear();
        self.celdas.clear();
        self.orden.clear();
        self.flot.clear();
        self.accesos.clear();
        self.seguidos.clear();
    }
    /// De dónde sale una dirección, quitados los desplazamientos fijos.
    fn puntero(&self, mut k: u32) -> u32 {
        for _ in 0..64 {
            k = match self.n[k as usize].op {
                So::Parte(a, 0) if a != 0 => a,
                So::Un(U::Zext | U::Sext | U::Trunc, a) if a.0 != 0 => a.0,
                So::Bin(B::Add | B::Sub, a, (0, _)) if a.0 != 0 => a.0,
                So::Bin(B::Add, (0, _), b) if b.0 != 0 => b.0,
                _ => break,
            };
        }
        k
    }
    /// Solapes que harían notar el orden de dos accesos cercanos, por punteros distintos y al menos uno de escritura:
    /// nodo de una dirección y valor que la lleva a la otra. Primero, los que afectan a más parejas.
    fn solapes(&self) -> Vec<(u32, u64)> {
        let v: Vec<_> = self.seguidos.iter().map(|a| (if a.0 == 0 { 0 } else { self.puntero(a.0) }, *a)).collect();
        let mut hay: Vec<((u32, u32, u64), u32, (u32, u64))> = vec![];
        for (i, (p, a)) in v.iter().enumerate() {
            for (q, b) in v[i + 1..].iter().take(4).filter(|(q, b)| q != p && (a.2 || b.2)) {
                // La misma distancia entre los mismos punteros, en el orden que sea.
                let c = if p < q { (*p, *q, a.1.wrapping_sub(b.1)) } else { (*q, *p, b.1.wrapping_sub(a.1)) };
                // Se mueve el que depende de la entrada: el otro puede ser un dato global.
                let x = if p < q { (b.0, a.1) } else { (a.0, b.1) };
                match hay.iter_mut().find(|h| h.0 == c) { Some(h) => h.1 += 1, None => hay.push((c, 1, x)) }
            }
        }
        hay.sort_by_key(|h| std::cmp::Reverse(h.1));
        hay.into_iter().map(|h| h.2).collect()
    }
    fn acceso(&mut self, k: u32, d: u64, esc: bool) {
        // Al canario no apunta ningún programa.
        if self.seguidos.len() < 96 && d & !7 != self.canario & !7 { self.seguidos.push((k, d, esc)) }
        if k != 0 && self.accesos.len() < 16 && !self.accesos.iter().any(|a| a.1 == d) {
            self.accesos.push((k, d, esc));
        }
    }
    /// Comparaciones cuyo resultado se nota fuera sin pasar por un salto propio (SETcc, máscaras, SIMD).
    fn sin_salto(&self) -> Vec<u32> {
        let mut vivo = vec![false; self.n.len()];
        self.raices.iter().for_each(|k| vivo[*k as usize] = true);
        let mut v = vec![];
        for k in (1..self.n.len()).rev().filter(|k| self.n[*k].v < 2 || !matches!(self.n[*k].op, So::Celda(_))) {
            if !vivo[k] {
                continue;
            }
            match self.n[k].op {
                So::Celda(_) => {}
                So::Parte(a, _) => vivo[a as usize] = true,
                So::Un(_, a) => vivo[a.0 as usize] = true,
                So::Bin(op, a, b) => {
                    (vivo[a.0 as usize], vivo[b.0 as usize]) = (true, true);
                    if self.n[k].w == 1 && self.n[k].wa > 1 && matches!(op, B::Ult | B::Slt | B::Eq | B::FLt | B::FEq | B::FDesord) || matches!(op, B::FMin | B::FMax) {
                        v.push(k as u32);
                    }
                }
                So::Si(a, b, c) => (vivo[a.0 as usize], vivo[b.0 as usize], vivo[c.0 as usize]) = (true, true, true),
            }
        }
        v.reverse();
        v
    }
    /// ¿Compara el canario guardado con el del hilo? No cambian durante la función.
    fn es_canario(&self, mut k: u32) -> bool {
        for _ in 0..8 {
            match self.n[k as usize].op {
                So::Bin(_, a, b) if a.0 != 0 && b.0 != 0 => return [a, b].iter().all(|x| {
                    let mut k = x.0 as usize;
                    if let So::Parte(q, _) = self.n[k].op {
                        k = q as usize;
                    }
                    matches!(self.n[k].op, So::Celda(Celda::Mem(d)) if d == self.canario)
                }),
                So::Bin(_, a, b) => k = a.0 | b.0,
                So::Un(_, a) => k = a.0,
                _ => return false,
            }
        }
        false
    }
    fn nodo(&mut self, op: So, wa: u8, w: u8, v: u64) -> u32 {
        self.n.push(Sn { op, wa, w, v, de: self.de });
        self.de_que.push(match op { So::Celda(_) => [0; 3], So::Parte(a, _) => [a, 0, 0], So::Un(_, a) => [a.0, 0, 0], So::Bin(_, a, b) => [a.0, b.0, 0], So::Si(a, b, c) => [a.0, b.0, c.0] });
        self.n.len() as u32 - 1
    }
    fn celda(&mut self, c: Celda, v: u64) -> u32 {
        if let Some(k) = self.celdas.get(&c) {
            return *k;
        }
        let k = self.nodo(So::Celda(c), 64, 64, v);
        self.celdas.insert(c, k);
        self.orden.push((c, v));
        k
    }
    fn marca_flotante(&mut self, mut k: u32, w: u8) {
        for _ in 0..8 {
            match self.n[k as usize].op {
                So::Celda(c) => { self.flot.insert(c, w); return }
                So::Parte(a, 0) if a != 0 => k = a,
                So::Un(U::Zext | U::Trunc, a) if a.0 != 0 => k = a.0,
                _ => return,
            }
        }
    }

    fn ahora(&self, a: Oper) -> u64 {
        if a.0 == 0 { a.1 } else { self.cur[a.0 as usize] }
    }
    fn partida(&mut self) {
        for k in self.sucios.drain(..) {
            (self.cur[k as usize], self.toca[k as usize]) = (self.n[k as usize].v, false);
        }
        let hay = self.cur.len();
        self.cur.extend(self.n[hay..].iter().map(|n| n.v));
        self.toca.resize(self.n.len(), false);
    }
    fn cambia(&mut self, k: u32, v: u64) {
        (self.cur[k as usize], self.toca[k as usize]) = (v, true);
        self.sucios.push(k);
    }
    /// Recalcula hasta el nodo `fin` lo que cambia al fijar esas celdas.
    fn aplica(&mut self, nuevas: &[(Celda, u64)], fin: u32) {
        let mut ini = u32::MAX;
        for (c, v) in nuevas {
            if let Some(&k) = self.celdas.get(c) {
                self.cambia(k, *v);
                ini = ini.min(k);
            }
        }
        self.propaga(ini, fin);
    }
    /// Recalcula los nodos entre esos dos que dependan de algo cambiado.
    fn propaga(&mut self, ini: u32, fin: u32) {
        for k in ini.saturating_add(1)..fin + 1 {
            // El nodo 0 no se toca nunca.
            let [a, b, c] = self.de_que[k as usize];
            if !(self.toca[a as usize] | self.toca[b as usize] | self.toca[c as usize]) {
                continue;
            }
            let n = &self.n[k as usize];
            let v = match n.op {
                So::Parte(a, o) => self.cur[a as usize] >> o & masc(n.w),
                So::Un(op, a) => emular::un(op, self.ahora(a), n.wa, n.w),
                So::Bin(op, a, b) => emular::bin(op, self.ahora(a), self.ahora(b), n.wa),
                So::Si(a, b, c) => if self.ahora(a) != 0 { self.ahora(b) } else { self.ahora(c) },
                So::Celda(_) => continue,
            };
            self.cambia(k, v);
        }
    }
    /// Una selección entre los dos mismos valores que se comparan (un mínimo, un máximo): si son iguales da lo mismo
    /// cuál se elija, valgan lo que valgan.
    fn da_lo_mismo(&self, c: u32, a: Oper, b: Oper, w: u8) -> bool {
        let base = |mut x: Oper| {
            for _ in 0..12 {
                match self.n[x.0 as usize].op {
                    So::Parte(k, 0) if k != 0 => x.0 = k,
                    So::Un(U::Zext | U::Trunc, k) if k.0 != 0 => x.0 = k.0,
                    _ => break,
                }
            }
            if x.0 == 0 { (0, x.1 & masc(w)) } else { (x.0, 0) }
        };
        // Por encima de los bits comparados no puede haber nada, o ser iguales no bastaría.
        let cabe = |mut x: Oper| {
            for _ in 0..12 {
                let n = &self.n[x.0 as usize];
                if x.0 == 0 { return x.1 <= masc(w) }
                if n.w <= w { return true }
                match n.op {
                    So::Parte(k, 0) => x = (k, 0),
                    So::Un(U::Zext, k) if n.wa <= w || k.0 == 0 => return n.wa <= w,
                    So::Un(U::Zext | U::Trunc, k) => x = k,
                    _ => return false,
                }
            }
            false
        };
        // Comparar con cero una resta es comparar lo que se resta.
        let (a, b) = match self.n[a.0 as usize].op {
            So::Bin(B::Sub, x, y) if a.0 != 0 && b == (0, 0) && self.n[a.0 as usize].wa == w => (x, y),
            _ => (a, b),
        };
        let lados = [base(a), base(b)];
        let mut hay = false;
        for n in self.n[c as usize + 1..].iter().take(200) {
            let So::Si(k, x, y) = n.op else { continue };
            if k.0 == c {
                hay = true;
                let v = [base(x), base(y)];
                if n.w > w && !(cabe(x) && cabe(y)) || !(v == lados || v == [lados[1], lados[0]]) { return false }
            }
        }
        hay
    }
    /// ¿Se notaría fuera que esta comparación diera lo contrario? Sin presupuesto, se da por hecho que sí.
    fn influye(&mut self, k: u32) -> bool {
        let coste = self.n.len() as u64;
        if self.queda < coste || self.queda_ahora < coste {
            return true;
        }
        (self.queda, self.queda_ahora) = (self.queda - coste, self.queda_ahora - coste);
        self.partida();
        self.cambia(k, self.cur[k as usize] ^ 1);
        self.propaga(k, self.n.len() as u32 - 1);
        self.raices.iter().any(|r| self.cur[*r as usize] != self.n[*r as usize].v)
    }
    /// Busca una entrada en la que el nodo `k` valga `t` y las decisiones anteriores no cambien.
    /// Si no lo logra del todo, da la que menos cambia.
    fn alcanzar(&mut self, k: u32, t: u64, previas: &[(u32, bool)], az: &mut Azar, vueltas: u32) -> Vec<(Celda, u64)> {
        let coste = self.n.len() as u64;
        if self.queda < coste || self.queda_ahora < coste {
            return vec![];
        }
        self.partida();
        let mut fallos = 0;
        let t = t & masc(self.n[k as usize].w);
        let mut asig: Vec<(Celda, u64)> = vec![];
        let mut mejor = (usize::MAX, vec![]);
        let (mut out, mut rotas) = (vec![], Vec::<&(u32, bool)>::new());
        for i in 0..vueltas {
            let falta = self.cur[k as usize] != t;
            rotas.clear();
            rotas.extend(previas.iter().filter(|p| self.cur[p.0 as usize] != p.1 as u64));
            if !falta && rotas.len() < mejor.0 {
                mejor = (rotas.len(), asig.clone());
                if rotas.is_empty() {
                    break;
                }
            }
            let (q, v) = if falta && (rotas.is_empty() || az.sig() % 3 != 0) { (k, t) } else { let r = az.uno(&rotas); (r.0, r.1 as u64) };
            out.clear();
            let mut var = if i == 0 { 0 } else { az.sig() as u32 };
            self.visitas.set(0);
            if !self.resolver(q, v, &mut var, &mut out, 0) {
                fallos += 1;
                if fallos > 3 {
                    break;
                }
                continue;
            }
            self.queda = self.queda.saturating_sub(coste);
            self.queda_ahora = self.queda_ahora.saturating_sub(coste);
            if self.queda_ahora == 0 {
                break;
            }
            for (c, v) in &out {
                match asig.iter_mut().find(|x| x.0 == *c) {
                    Some(x) => x.1 = *v,
                    None => asig.push((*c, *v)),
                }
            }
            for i in 0..self.sucios.len() {
                self.toca[self.sucios[i] as usize] = false;
            }
            self.aplica(&out, k);
        }
        mejor.1
    }

    /// Propone valores de entrada con los que el nodo `k` valdría `t`. `var` elige entre alternativas.
    fn resolver(&self, k: u32, t: u64, var: &mut u32, out: &mut Vec<(Celda, u64)>, prof: u32) -> bool {
        self.visitas.set(self.visitas.get() + 1);
        if k == 0 || prof > 120 || self.visitas.get() > 50_000 {
            return false;
        }
        let mut n = self.n[k as usize];
        let t = t & masc(n.w);
        match &mut n.op {
            So::Un(_, a) => a.1 = self.ahora(*a),
            So::Bin(_, a, b) => (a.1, b.1) = (self.ahora(*a), self.ahora(*b)),
            So::Si(a, b, c) => (a.1, b.1, c.1) = (self.ahora(*a), self.ahora(*b), self.ahora(*c)),
            _ => {}
        }
        if self.cur[k as usize] == t && !matches!(n.op, So::Celda(_)) {
            return true;
        }
        let mut elige = |m: u32| { let r = *var % m; *var /= m; r };
        let f = |v: u64, w: u8| if w == 32 { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) };
        let b = |v: f64, w: u8| if w == 32 { (v as f32).to_bits() as u64 } else { v.to_bits() };
        match n.op {
            So::Celda(Celda::Mem(d)) if d == self.canario => false,
            So::Celda(c) => {
                if out.iter().any(|x| x.0 == c && x.1 != t) {
                    return false;
                }
                out.push((c, t));
                true
            }
            So::Parte(a, o) => {
                let x = self.cur[a as usize];
                let m = masc(n.w) << o;
                self.resolver(a, x & !m | t << o & m, var, out, prof + 1)
            }
            So::Un(op, a) => {
                let (wa, w) = (n.wa, n.w);
                let x = match op {
                    U::Not => !t,
                    U::Neg => t.wrapping_neg(),
                    U::Trunc => a.1 & !masc(w) | t,
                    U::Zext => if t > masc(wa) { return false } else { t },
                    U::Sext => if signo(t & masc(wa), wa) as u64 & masc(w) != t { return false } else { t },
                    U::Bswap => t.swap_bytes() >> (64 - w),
                    U::Popcnt => masc(t.min(64) as u8),
                    U::Clz => if t >= wa as u64 { 0 } else { 1 << (wa as u64 - 1 - t) },
                    U::Ctz => if t >= wa as u64 { 0 } else { 1 << t },
                    U::FSqrt => b(f(t, w) * f(t, w), w),
                    U::FConv => b(f(t, w), wa),
                    U::DeInt => f(t, w) as i64 as u64,
                    U::DeNat => f(t, w) as u64,
                    U::FPar | U::FSuelo | U::FTecho | U::FTrunca | U::FLejos => t,
                    U::AInt | U::AIntRedondeo => b(signo(t, w) as f64, wa),
                };
                self.resolver(a.0, x & masc(wa), var, out, prof + 1)
            }
            So::Si(c, a, z) => {
                let (viva, otra, valor_otra) = if c.1 != 0 { (a, z, 0) } else { (z, a, 1) };
                if viva.0 != 0 && (otra.1 != t || elige(2) == 0) {
                    self.resolver(viva.0, t, var, out, prof + 1)
                } else {
                    self.resolver(c.0, valor_otra, var, out, prof + 1) && (otra.1 == t || self.resolver(otra.0, t, var, out, prof + 1))
                }
            }
            So::Bin(op, x, y) => {
                let w = n.wa;
                // `test x, x`.
                if x.0 == y.0 && matches!(op, B::And | B::Or) {
                    return self.resolver(x.0, t, var, out, prof + 1);
                }
                // Conectores entre condiciones.
                if w == 1 && matches!(op, B::And | B::Or) {
                    let todos = (op == B::And) == (t == 1);
                    return if todos {
                        // Los dos a la vez; basta despejar los que no están ya.
                        (x.1 == t || self.resolver(x.0, t, var, out, prof + 1)) && (y.1 == t || self.resolver(y.0, t, var, out, prof + 1))
                    } else {
                        let z = if x.0 != 0 && (y.0 == 0 || elige(2) == 0) { x } else { y };
                        self.resolver(z.0, t, var, out, prof + 1)
                    };
                }
                let izq = x.0 != 0 && (y.0 == 0 || elige(2) == 0);
                let (z, k) = if izq { (x, y.1) } else { (y, x.1) };
                let m = masc(w);
                let nuevo = match op {
                    B::Add => t.wrapping_sub(k),
                    B::Sub => if izq { t.wrapping_add(k) } else { k.wrapping_sub(t) },
                    B::Xor => t ^ k,
                    B::Mul => {
                        if k == 0 { return false }
                        let c = k.trailing_zeros();
                        if t & ((1 << c) - 1) != 0 { return false }
                        // Inverso módulo 2^64 por Newton.
                        let i = k >> c;
                        let mut r = i;
                        for _ in 0..6 { r = r.wrapping_mul(2u64.wrapping_sub(i.wrapping_mul(r))) }
                        (t >> c).wrapping_mul(r) & (m >> c)
                    }
                    B::And => if t & !k != 0 { return false } else { z.1 & !k | t },
                    B::Or => if k & !t != 0 { return false } else { t & !k | z.1 & k },
                    B::Shl if izq && k < w as u64 => if (t >> k) << k != t { return false } else { t >> k | z.1 & !(m >> k) },
                    B::Shr if izq && k < w as u64 => if t > m >> k { return false } else { t << k | z.1 & masc(k as u8) },
                    B::Sar if izq && k < w as u64 => { let r = t << k & m; if (signo(r, w) >> k) as u64 & m != t { return false } r | z.1 & masc(k as u8) }
                    B::Eq => if t == 1 { k } else { match elige(3) { 0 => k.wrapping_add(1), 1 => k.wrapping_sub(1), _ => !k } },
                    B::Ult | B::Slt => {
                        let (min, max): (u64, u64) = if op == B::Ult { (0, m) } else { (1 << (w - 1), m >> 1) };
                        // x < k: menor; x >= k: mayor o igual. Al otro lado, al revés.
                        if izq == (t == 1) {
                            let borde = if izq { min } else { min.wrapping_sub(1) & m };
                            if izq && k == borde { return false }
                            match elige(3) { 0 => if izq { k.wrapping_sub(1) } else { k }, 1 => min, _ => if op == B::Ult { k / 2 } else { (signo(k, w) - 2).max(signo(min, w)) as u64 } }
                        } else {
                            if !izq && k == max { return false }
                            match elige(3) { 0 => if izq { k } else { k.wrapping_add(1) }, 1 => max, _ => k.wrapping_add(if k.wrapping_add(16) & m > k { 16 } else { 1 }) }
                        }
                    }
                    B::FEq | B::FLt | B::FDesord => {
                        let c = f(k, w);
                        let (arriba, abajo) = if w == 32 { ((c as f32).next_up() as f64, (c as f32).next_down() as f64) } else { (c.next_up(), c.next_down()) };
                        b(match (op, t) {
                            (B::FDesord, 1) => f64::NAN,
                            (B::FDesord, _) => match elige(3) { 0 => c, 1 => 1.0, _ => -2.0 },
                            (B::FEq, 1) => c,
                            (B::FEq, _) => match elige(3) { 0 => arriba, 1 => abajo, _ => f64::NAN },
                            _ if izq == (t == 1) => match elige(3) { 0 => if t == 1 { abajo } else { c }, 1 => c - 1.0, _ => f64::NEG_INFINITY },
                            _ => match elige(4) { 0 => if t == 1 { arriba } else { c }, 1 => c + 1.0, 2 => f64::INFINITY, _ => f64::NAN },
                        }, w)
                    }
                    B::FAdd => b(f(t, w) - f(k, w), w),
                    B::FSub => b(if izq { f(t, w) + f(k, w) } else { f(k, w) - f(t, w) }, w),
                    B::FMul => b(f(t, w) / f(k, w), w),
                    B::FDiv => b(if izq { f(t, w) * f(k, w) } else { f(k, w) / f(t, w) }, w),
                    B::FMin | B::FMax => t,
                    _ => return false,
                };
                self.resolver(z.0, nuevo & m, var, out, prof + 1)
            }
        }
    }
    /// ¿Es la cuenta de la bandera de desbordamiento, `(x ^ y) & (x ^ r)`? Su signo no es una comparación del programa, y
    /// casi siempre vale cero: tomarla por una daría por vista la frontera de cualquier comparación con signo.
    fn desborda(&self, k: u32) -> bool {
        let xor = |x: Oper| matches!(self.n[x.0 as usize].op, So::Bin(B::Xor, ..));
        k != 0 && matches!(self.n[k as usize].op, So::Bin(B::And, x, y) if xor(x) && xor(y))
    }
    /// Comparaciones de las que depende una condición: (tipo, un lado, el otro, ancho).
    /// Dirección de los `w` bits de la memoria inicial que son este valor, si no es más que eso.
    fn leido_en(&self, mut k: u32, w: u8, mayor: bool) -> Option<u64> {
        let mut o = 0;
        for _ in 0..12 {
            match self.n.get(k as usize)?.op {
                So::Celda(Celda::Mem(d)) if o + w <= 64 => return Some(d + u64::from(if mayor { 64 - w - o } else { o }) / 8),
                So::Parte(a, n) => (k, o) = (a, o.checked_add(n)?),
                So::Un(U::Zext | U::Sext | U::Trunc, a) => k = a.0,
                _ => return None,
            }
        }
        None
    }
    fn comparaciones(&self, k: u32, out: &mut Vec<(u32, B, Oper, Oper, u8)>) {
        let mut pend = vec![(k, 0)];
        while let Some((k, p)) = pend.pop() {
            if k == 0 || p > 12 || out.len() > 6 {
                continue;
            }
            let n = &self.n[k as usize];
            match n.op {
                So::Bin(B::Slt, a, (0, 0)) if self.desborda(a.0) => {}
                So::Bin(op @ (B::Ult | B::Slt | B::Sub | B::FLt | B::FEq), a, b) => {
                    if !out.iter().any(|o| o.2 == a && o.3 == b) {
                        out.push((k, op, a, b, n.wa));
                    }
                }
                So::Bin(B::Eq, a, b) if n.wa > 1 && ![a, b].iter().any(|x| matches!(self.n[x.0 as usize].op, So::Bin(B::Sub, ..))) => {
                    out.push((k, B::Eq, a, b, n.wa));
                }
                So::Bin(_, a, b) => pend.extend([(b.0, p + 1), (a.0, p + 1)]),
                So::Un(_, a) => pend.push((a.0, p + 1)),
                So::Parte(a, _) => pend.push((a, p + 1)),
                So::Si(a, b, c) => pend.extend([(c.0, p + 1), (b.0, p + 1), (a.0, p + 1)]),
                So::Celda(_) => {}
            }
        }
    }
}

// ---- Traducción de las instrucciones a una lista que se recorre de una vez ----

#[derive(Clone, Copy)]
enum Op {
    K(u64),
    Reg(u8),
    Indef,
    Un(U, u16),
    Bin(B, u16, u16),
    Si(u16, u16, u16),
    #[cfg(feature = "ampliado")]
    Fma(u16, u16, u16),
    #[cfg(feature = "ampliado")]
    Real80(X, u8, [u16; 4]),
}
#[derive(Clone, Copy)]
enum Orden {
    Calcula { op: Op, wa: u8, w: u8, a: u16 },
    Leer { a: u16, w: u8, dir: u16 },
    Escribir { w: u8, dir: u16, val: u16 },
    Dividir { q: u16, r: u16, w: u8, signo: bool, hi: u16, lo: u16, d: u16 },
}
#[derive(Clone, Copy)]
enum FinL {
    Sigue(Destino),
    Rama { c: u16, si: Destino, no: Destino, sitio: u32 },
    Indirecto(u16, u32),
    /// `limpia`: bytes que retira de la pila, si se sabe a quién se llama.
    Llama { a: u16, vuelve: u64, limpia: Option<i64> },
    Retorna(Option<u16>),
    Trampa,
}
struct PasoL {
    o: Vec<Orden>,
    regs: Vec<(u8, u16)>,
    /// Condición de un CMOVcc o SETcc.
    elige: Option<(u16, u32)>,
    fin: FinL,
}
struct Ins {
    pasos: Vec<PasoL>,
    /// No debe tocar la pila convertida en variables.
    vigila: bool,
    propia: bool,
}
/// Punto donde el original decide algo, con lo que ya se ha visto en ejecuciones comparadas.
#[derive(Clone, Copy, Default)]
struct Sitio {
    /// Bits: 1 cumplida, 2 no cumplida.
    visto: u8,
    /// Distancias ya probadas entre lo comparado; el índice, en `DISTANCIAS`.
    borde: u16,
    /// Compara el canario de la pila: la otra salida no se puede alcanzar.
    canario: bool,
    dir: u64,
    /// Tiene una comparación de orden cuyos dos lados se pueden igualar.
    orden: bool,
    /// Cuándo se ha notado fuera que la decisión fuera la contraria.
    nota: u8,
    intentos: u8,
}
impl Sitio {
    /// Se ha visto el límite, pero no que en él importe la decisión.
    fn pendiente(&self) -> bool {
        self.nota != 0 && self.orden && self.nota & NOTA_IGUAL == 0 && self.intentos < INTENTOS
    }
    /// Lo que falta por notar: una decisión cualquiera, en una entrada; una frontera, a cada lado y en el límite.
    fn falta(&self) -> u8 {
        if self.orden { NOTA_TODO & !self.nota } else if self.nota == 0 { NOTA_SI | NOTA_NO } else { 0 }
    }
}
/// Bits de `Sitio::nota`: con la condición cumplida, sin cumplir y con los dos lados iguales.
const NOTA_SI: u8 = 1;
const NOTA_NO: u8 = 2;
const NOTA_IGUAL: u8 = 4;
const NOTA_TODO: u8 = 7;
/// Veces que se fuerza como mucho una decisión.
const INTENTOS: u8 = 60;
/// Distancias entre los dos lados de una comparación: la frontera, sus vecinas y las que solo se
/// notan si se miran todos los bits.
const DISTANCIAS: [u64; 8] = [0, 1, u64::MAX, 1 << 8, 1 << 16, 1 << 31, 1 << 32, 1 << 63];
struct Lineal<'g> {
    g: &'g Grafo,
    pos: FxHashMap<Id, u16>,
    tmps: FxHashMap<u32, u16>,
    o: Vec<Orden>,
    n: u16,
}
impl Lineal<'_> {
    fn nuevo(&mut self) -> u16 {
        self.n += 1;
        self.n - 1
    }
    fn id(&mut self, i: Id) -> u16 {
        if let Some(p) = self.pos.get(&i) {
            return *p;
        }
        let (n, w) = (self.g.n(i), self.g.w(i));
        if let Nodo::Tmp(t) = n {
            if let Some(p) = self.tmps.get(&t) {
                return *p;
            }
        }
        let h: Vec<u16> = hijos(n).into_iter().map(|x| self.id(x)).collect();
        let wa = hijos(n).first().map_or(w, |a| self.g.w(*a));
        let op = match n {
            Nodo::Const(c) => Op::K(c),
            Nodo::Reg(r) => Op::Reg(r.0),
            Nodo::Tmp(_) => Op::K(0),
            Nodo::Phi(_) | Nodo::Indef(_) => Op::Indef,
            Nodo::Un(o, _) => Op::Un(o, h[0]),
            Nodo::Bin(o, ..) => Op::Bin(o, h[0], h[1]),
            Nodo::Si(..) => Op::Si(h[0], h[1], h[2]),
            #[cfg(feature = "ampliado")]
            Nodo::Fma(..) => Op::Fma(h[0], h[1], h[2]),
            #[cfg(feature = "ampliado")]
            Nodo::Real80(o, p, _) => Op::Real80(o, p, [h[0], h[1], h[2], h[3]]),
        };
        let a = self.nuevo();
        self.o.push(Orden::Calcula { op, wa, w, a });
        self.pos.insert(i, a);
        a
    }
    /// Primer nodo de un bit que hay bajando por el valor.
    fn condicion(&mut self, i: Id) -> Option<Id> {
        let mut pend = vec![i];
        while let Some(i) = pend.pop() {
            if self.g.w(i) == 1 {
                return self.g.constante(i).is_none().then_some(i);
            }
            pend.extend(match self.g.n(i) { Nodo::Si(c, ..) => vec![c], n => hijos(n) });
        }
        None
    }
}

// ---- Memoria ----

#[derive(Clone, Copy)]
enum Base {
    /// No cambia durante la ejecución del programa.
    Fija(u64),
    /// Dato escribible del programa: valor inicial, bytes que existen y bytes que no cambian.
    Global(u64, u64, u64),
    Libre,
}
struct Ctx<'a> {
    finales: FxHashSet<u64>,
    conv: &'static Convenio,
    mapa: &'static Mapa,
    /// Llamadas cuyo destino conoce `func`, con los bytes que retiran de la pila.
    fijas: FxHashMap<u64, i64>,
    p: &'a dyn Imagen,
    f: &'a Func,
    base: RefCell<FxHashMap<u64, Base>>,
    /// Lo que ya se ha preguntado al programa sobre las funciones y las ranuras a las que se llama: no cambia mientras se compara.
    firmas: RefCell<FxHashMap<u64, Option<Rc<Firma>>>>,
    importadas: RefCell<FxHashMap<u64, Option<Rc<Firma>>>>,
    /// Bytes de la pila convertidos en variables, desde `prom0`.
    prom: Vec<bool>,
    prom0: i64,
    marco: (i64, i64),
}
impl<'a> Ctx<'a> {
    fn nuevo(p: &'a dyn Imagen, f: &'a Func) -> Self {
        let (min, max) = (f.promovidas.first().copied().unwrap_or(0), f.promovidas.last().copied().unwrap_or(-1));
        let mut prom = vec![false; (max - min + 1) as usize];
        f.promovidas.iter().for_each(|d| prom[(d - min) as usize] = true);
        let marco = f.marco.map_or((0, 0), |(d, n)| (d, d + n as i64));
        let conv = f.conv;
        let ps = f.parametros();
        let mapa = if ps.iter().any(|(l, _)| conv.registro(*l) == Reg::MARCO) { &MAPA_GO } else { Mapa::de(conv) };
        let fijas = f.b.iter().flat_map(|b| &b.ef).filter_map(|(d, e)| match e {
            Ef::Llamar { a: Objetivo::Directo(_) | Objetivo::Importada(_), firma, .. } => Some((*d, firma.as_ref().map_or(0, |f| f.limpia))),
            _ => None,
        }).collect();
        // Saltos por puntero que `func` tomó por llamadas finales: ahí un destino desconocido es otra función.
        let finales = f.b.iter().filter(|b| b.ef.iter().any(|(d, e)| *d == b.fin_dir && matches!(e, Ef::Llamar { .. }))).map(|b| b.fin_dir).collect();
        Ctx { finales, conv, mapa, fijas, p, f, base: RefCell::default(), firmas: RefCell::default(), importadas: RefCell::default(), prom, prom0: min, marco }
    }
    fn firma(&self, d: u64) -> Option<Rc<Firma>> {
        self.firmas.borrow_mut().entry(d).or_insert_with(|| self.p.firma(d).map(Rc::new)).clone()
    }
    fn importada(&self, d: u64) -> Option<Rc<Firma>> {
        self.importadas.borrow_mut().entry(d).or_insert_with(|| self.p.importada(d).map(Rc::new)).clone()
    }
    /// Primer bit, en una palabra de 8 bytes, del dato de `n` que empieza en su byte `o`.
    fn bit(&self, o: u64, n: u64) -> u32 {
        self.conv.bits_en(8, o as i64, n as i64) as u32
    }
    fn base(&self, d: u64) -> Base {
        if let Some(b) = self.base.borrow().get(&d) {
            return *b;
        }
        let (mut v, mut m) = (0u64, 0u64);
        for i in 0..8 {
            if let Some(x) = self.p.byte(d + i) {
                let b = self.bit(i, 1);
                v |= (x as u64) << b;
                m |= 0xff << b;
            }
        }
        let n = self.mapa.w as u64 / 8;
        let mut fija = 0;
        for o in (0..8).step_by(n as usize) {
            let bit = self.bit(o, n);
            let bits = masc(self.mapa.w) << bit;
            if self.p.es_ranura(d + o) {
                v = v & !bits | self.mapa.importadas.wrapping_add(d + o) << bit & bits;
                m |= bits;
                fija |= bits;
            } else if m & bits == bits && (self.p.constante(d + o, self.mapa.w).is_some() || self.p.codigo(d + o).is_some()) {
                fija |= bits;
            } else {
                // Palabra a medias: el final de una zona constante.
                for i in o..o + n {
                    if self.p.constante(d + i, 8).is_some() {
                        fija |= 0xff << self.bit(i, 1);
                    }
                }
            }
        }
        let b = if fija == u64::MAX { Base::Fija(v) } else if m == 0 { Base::Libre } else { Base::Global(v, m, fija) };
        self.base.borrow_mut().insert(d, b);
        b
    }
    /// Convenio con el que se llama a una función: el suyo si se sabe a quién se llama.
    fn convenio_llamada(&self, a: u64, directa: bool) -> &'static Convenio {
        if self.conv.go.is_none() { self.conv } else if directa { self.p.convenio_de(a) } else { self.p.convenio() }
    }
    fn promovida(&self, o: i64) -> bool {
        self.prom.get(o.wrapping_sub(self.prom0) as usize).copied().unwrap_or(false)
    }
    /// ¿Es de una constante o de la tabla de importaciones?
    fn fija(&self, d: u64) -> bool {
        match self.base(d & !7) {
            Base::Fija(_) => true,
            Base::Global(_, _, fija) => fija >> self.bit(d & 7, 1) & 0xff != 0,
            Base::Libre => false,
        }
    }
    /// ¿Se puede elegir el contenido inicial de esta palabra?
    fn elegible(&self, d: u64) -> bool {
        !(self.mapa.hilo..self.mapa.hilo + 0x1000).contains(&d) && !(self.mapa.pila - PILA_TAM..self.mapa.pila + self.conv.ret_pila as u64).contains(&d) && !matches!(self.base(d), Base::Fija(_))
    }
}
#[derive(Clone, Copy)]
struct Pal {
    v: u64,
    /// Bytes escritos.
    esc: u8,
}
#[derive(Clone)]
struct Mem<'c, 'a> {
    cx: &'c Ctx<'a>,
    en: &'c Entrada,
    fijas: &'c FxHashMap<u64, u64>,
    pal: FxHashMap<u64, Pal>,
    /// Resumen de lo escrito fuera de la pila propia.
    huella: u64,
    /// Cambia el contenido de la pila sin inicializar.
    relleno: u64,
}
fn abre(m: u8) -> u64 {
    (0..8).fold(0, |a, i| if m >> i & 1 == 1 { a | 0xff << (8 * i) } else { a })
}
impl Mem<'_, '_> {
    /// Valor de un registro que nadie ha definido; cambia con `relleno`, como la pila sin inicializar.
    fn basura(&self) -> u64 {
        if self.relleno == 0 { BASURA } else { mez(self.relleno) }
    }
    fn inicial(&self, d: u64) -> u64 {
        let s = self.en.s;
        let mapa = self.cx.mapa;
        let b = self.cx.base(d);
        if let Base::Fija(v) = b {
            return v;
        }
        if let Some(v) = self.fijas.get(&d) {
            return if let Base::Global(ini, _, fija) = b { v & !fija | ini & fija } else { *v };
        }
        let propia = (mapa.pila - PILA_TAM..mapa.pila).contains(&d);
        let z = mez(d >> 3 ^ s ^ if propia { self.relleno } else { 0 });
        if propia && self.relleno != 0 {
            // Al repetir, basura sin forma: así no coincide por casualidad con la de la primera vez.
            return mez(z);
        }
        // Según la entrada predominan punteros, texto, números pequeños o coma flotante.
        let v = match (s >> 5) % 8 {
            0 => (0..8).fold(0, |a, i| { let c = z >> (8 * i) & 0xff; a << 8 | if c < 24 { 0 } else { let q = z.rotate_right(8 * i as u32 + 29) & 3; match if s >> 10 & 1 == 0 { s >> 8 & 3 } else { q } { 0 => 48 + c % 10, 1 => 97 + c % 26, 2 => [32, 45, 43, 46, 47, 58, 65, 90][c as usize % 8], _ => 32 + c % 95 } } }),
            1 => z >> 8 & 0x7 | (z >> 16 & 0x7) << 32,
            2 if z % 3 > 0 => flotante(z >> 2),
            // Vectores de enteros: con todos los bits, o pequeños y con signo en carriles de 8, 16 o 32.
            3 if z % 3 > 0 => match s >> 8 & 3 {
                0 | 1 => mez(z),
                k => { let w = 8 << (k - 1 + (s >> 10 & 1)); (0..64 / w).fold(0, |a, i| a | ((mez(z ^ i) as i8 as i64 as u64) & masc(w as u8)) << (w * i)) }
            },
            // Con punteros de 32 bits, cada mitad es un dato.
            _ if mapa.w == 32 => {
                let mitad = |z: u64| match z % 6 { 0 | 4 | 5 => mapa.puntero(z >> 8), 1 => z >> 8 & 0x7f7f_7f7f, 2 => z >> 8 & 0xff, _ => mez(z) & 0x7f_7f7f };
                mitad(z) | mitad(mez(z)) << 32
            }
            _ => match z % 6 { 0 | 4 | 5 => mapa.puntero(z >> 8), 1 => z >> 8 & 0x7f7f_7f7f_7f7f_7f7f, 2 => z >> 8 & 0xff, _ => mez(z) & 0x7f00_7f00_007f_7f7f },
        };
        match b {
            Base::Global(ini, m, fija) => {
                // Unas veces, el programa recién cargado; otras, después de haber funcionado.
                let x = if s >> 3 & 1 == 0 { ini } else { match z >> 60 { 0..5 => ini, 5 => ini.wrapping_add(1), 6 => ini.wrapping_sub(1), 7 => 1, 8 => 0, _ => v } };
                let x = x & !fija | ini & fija;
                x & m | v & !m
            }
            _ => v,
        }
    }
    fn palabra(&mut self, d: u64) -> Pal {
        if let Some(p) = self.pal.get(&d) {
            return *p;
        }
        let p = Pal { v: self.inicial(d), esc: 0 };
        self.pal.insert(d, p);
        p
    }
    fn lee(&mut self, d: u64, n: u8) -> u64 {
        let (a, o) = (d & !7, (d & 7) as u8);
        let (v, m) = (self.palabra(a).v, masc(8 * n));
        if o + n <= 8 {
            return v >> self.cx.bit(o.into(), n.into()) & m;
        }
        let y = self.palabra(a.wrapping_add(8)).v;
        if self.cx.conv.mayor() { (v << (8 * (o + n - 8)) | y >> (8 * (16 - o - n))) & m } else { (v >> (8 * o) | y << (8 * (8 - o))) & m }
    }
    /// Bits ya escritos de lo que se leería ahí.
    fn escrito(&mut self, d: u64, n: u8) -> u64 {
        if !self.cx.conv.mayor() {
            let (a, o) = (d & !7, 8 * (d & 7));
            let x = abre(self.palabra(a).esc) >> o;
            return (if o == 0 { x } else { x | abre(self.palabra(a.wrapping_add(8)).esc) << (64 - o) }) & masc(8 * n);
        }
        (0..n as u64).fold(0, |x, i| {
            let q = d.wrapping_add(i);
            let b = abre(self.palabra(q & !7).esc) >> self.cx.bit(q & 7, 1) & 0xff;
            x | b << self.cx.conv.bits_en(n.into(), i as i64, 1)
        })
    }
    fn pon(&mut self, a: u64, m: u8, v: u64) {
        let p = self.palabra(a);
        let q = Pal { v: p.v & !abre(m) | v & abre(m), esc: p.esc | m };
        if !self.cx.mapa.propia(a) {
            let h = |p: Pal| if p.esc == 0 { 0 } else { mez(mez(a ^ (p.esc as u64) << 56) ^ p.v & abre(p.esc)) };
            self.huella = self.huella.wrapping_sub(h(p)).wrapping_add(h(q));
        }
        self.pal.insert(a, q);
    }
    fn escribe(&mut self, d: u64, n: u8, v: u64) {
        let (a, o) = (d & !7, (d & 7) as u8);
        let m = ((1u16 << n) - 1) as u8;
        if self.cx.conv.mayor() {
            if o + n <= 8 {
                let k = 8 - o - n;
                return self.pon(a, m << k, v << (8 * k));
            }
            let k = o + n - 8;
            self.pon(a, m >> k, (v & masc(8 * n)) >> (8 * k));
            return self.pon(a.wrapping_add(8), 0xff << (8 - k), v << (8 * (8 - k)));
        }
        self.pon(a, m << o, v << (8 * o));
        if o + n > 8 {
            self.pon(a.wrapping_add(8), m >> (8 - o), v >> (8 * (8 - o)));
        }
    }
    /// Lo escrito fuera de la pila propia, en orden.
    fn fuera(&self) -> Vec<(u64, u64, u8)> {
        let mut v: Vec<_> = self.pal.iter().filter(|(d, p)| p.esc != 0 && !self.cx.mapa.propia(**d)).map(|(d, p)| (*d, p.v & abre(p.esc), p.esc)).collect();
        v.sort_unstable();
        v
    }
    /// Contenido del marco propio al que apunta un argumento, hasta donde deja de ser memoria.
    fn apuntado(&mut self, d: u64) -> Option<u64> {
        let o = d.wrapping_sub(self.cx.mapa.pila) as i64;
        if o < self.cx.marco.0 || o >= self.cx.marco.1 {
            return None;
        }
        let mut h = 0;
        for k in 0..64 {
            if o + k >= self.cx.marco.1 || self.cx.promovida(o + k) {
                break;
            }
            h = mez(h ^ self.lee(d + k as u64, 1));
        }
        Some(h)
    }
}

// ---- Llamadas ----

#[derive(Clone)]
struct Registro {
    d: u64,
    /// Registros de argumentos y, tras los ocho flotantes, las primeras palabras de la pila.
    en: Vec<u64>,
    fl: Vec<u64>,
    /// De esas palabras de la pila, los bits que la función había escrito.
    escritos: Vec<u64>,
    /// Argumentos deducidos que en el original son basura: sitio en `en` seguido de `fl`.
    libres: Vec<usize>,
    resp: (u64, u64, u64),
    /// Go: lo que queda en cada registro de resultados.
    varios: Vec<u64>,
    huella: u64,
    /// Qué había en la parte del marco a la que apuntaba cada argumento.
    marco: Vec<(u64, u64)>,
    /// Lo que la llamada deja escrito en memoria.
    deja: Vec<(u64, u64)>,
}

/// Lo que hace una ejecución que se ve desde fuera, en orden. Solo se anota para explicar una diferencia.
#[derive(Clone, Copy, PartialEq)]
enum Suceso {
    /// Escritura de un byte.
    Escribe(u64, u8),
    Llama(u64),
}
/// Cada suceso con la instrucción de la que sale (0 en el C).
type Traza = Vec<(Suceso, u64)>;
fn apunta_escritura(t: &mut Option<Traza>, conv: &Convenio, d: u64, n: u8, v: u64, ip: u64) {
    if let Some(t) = t.as_mut().filter(|t| t.len() < 1 << 20) {
        t.extend((0..n).map(|k| (Suceso::Escribe(d.wrapping_add(k as u64), (v >> conv.bits_en(n.into(), k.into(), 1)) as u8), ip)));
    }
}
/// Primer punto en que se separan las dos trazas.
fn separacion(cx: &Ctx, o: &Traza, c: &Traza) -> String {
    // De la pila propia solo cuenta lo que escriben los dos: el C no guarda registros ni variables muertas.
    let locales = |t: &Traza| -> FxHashSet<u64> {
        t.iter().filter_map(|s| if let Suceso::Escribe(d, _) = s.0 { Some(d) } else { None }).filter(|d| cx.mapa.propia(*d) && !cx.promovida(d.wrapping_sub(cx.mapa.pila) as i64)).collect()
    };
    let (la, lb) = (locales(o), locales(c));
    let quita = |t: &Traza, pila: bool| -> Traza {
        t.iter().filter(|s| match s.0 { Suceso::Escribe(d, _) if cx.mapa.propia(d) => pila && la.contains(&d) && lb.contains(&d), _ => true }).copied().collect()
    };
    let busca = |pila: bool| {
        let (a, b) = (quita(o, pila), quita(c, pila));
        let k = a.iter().zip(&b).take_while(|(x, y)| x.0 == y.0).count();
        (k < a.len() || k < b.len()).then_some((a, b, k))
    };
    // Las variables locales pueden escribirse en otro orden: solo se citan si lo demás coincide.
    let Some((a, b, k)) = busca(false).or_else(|| busca(true)) else {
        return "las escrituras y las llamadas coinciden".into();
    };
    // Escritura completa a la que pertenece el byte, desde su principio.
    let entera = |t: &Traza, k: usize, ini: u64| {
        let v: Vec<u8> = t[k..].iter().enumerate().take(8).map_while(|(i, s)| match s.0 { Suceso::Escribe(d, v) if d == ini.wrapping_add(i as u64) && s.1 == t[k].1 => Some(v), _ => None }).collect();
        v.iter().rev().fold(0u64, |x, b| x << 8 | *b as u64)
    };
    let hace = |t: &Traza, k: usize| match t.get(k) {
        None => "termina sin hacer nada más".to_string(),
        Some((Suceso::Llama(d), _)) => format!("llama a 0x{d:x}"),
        Some((Suceso::Escribe(d, _), ip)) => {
            // Si lo distinto está a mitad de una escritura, se retrocede hasta su primer byte.
            let mut j = k;
            while j > 0 && k - j < 7 && *ip != 0 && t[j - 1].1 == *ip && matches!(t[j - 1].0, Suceso::Escribe(e, _) if e.wrapping_add((k - j + 1) as u64) == *d) {
                j -= 1;
            }
            let ini = d.wrapping_sub((k - j) as u64);
            format!("escribe {:x} en 0x{ini:x}", entera(t, j, ini))
        }
    };
    match (a.get(k), k.checked_sub(1)) {
        (Some(s), _) => {
            // El C se mira desde el mismo byte en que empieza la escritura del original.
            let mut j = k;
            while j > 0 && k - j < 7 && a[j - 1].1 == s.1 && matches!((a[j - 1].0, a[j].0), (Suceso::Escribe(x, _), Suceso::Escribe(y, _)) if x.wrapping_add(1) == y) {
                j -= 1;
            }
            format!("se separan en 0x{:x}: el original {} y el C {}", s.1, hace(&a, k), hace(&b, j))
        }
        (None, Some(u)) => format!("se separan después de 0x{:x}: el original no hace nada más y el C {}", a[u].1, hace(&b, k)),
        (None, None) => format!("el original no escribe ni llama y el C {}", hace(&b, k)),
    }
}

// ---- Ejecución del original ----

#[derive(Clone, Copy, PartialEq, Debug)]
enum Fin1 {
    Vuelve,
    /// Instrucción que detiene el programa a propósito.
    Trampa,
    Falla,
    /// Un salto calculado lleva a una dirección que no es código.
    SinCodigo,
    NoVuelve,
    Limite,
}
#[derive(Clone, Copy)]
struct Paso1 {
    sitio: u32,
    si: bool,
    nodo: u32,
}
const SIN: u32 = u32::MAX;
/// Repetición de una ejecución cambiando una sola decisión, para ver si se nota fuera.
struct Forzada {
    /// Posición en `camino`, o en `saltos` si se cambia el destino de una tabla.
    paso: usize,
    destino: Option<u64>,
    /// Llamadas de la ejecución de partida.
    base: Rc<Vec<Registro>>,
    limite: u32,
    notado: bool,
}
/// Lo que se vio de una ejecución, para compararla con otra en la que se fuerza una decisión.
struct Partida {
    ini: Banco,
    fin: Fin1,
    visto: Vec<u64>,
    huella: u64,
    reg: Rc<Vec<Registro>>,
    pasos: u32,
}
/// Procedencia de los trozos escritos de una palabra. No se solapan, así que son ocho como mucho.
#[derive(Clone, Copy, Default)]
struct Trozos {
    n: u8,
    v: [(u8, u8, u32); 8],
}
impl Trozos {
    fn pon(&mut self, o: u8, n: u8, s: u32) {
        let mut k = 0;
        for i in 0..self.n as usize {
            let e = self.v[i];
            if e.0 >= o + n || o >= e.0 + e.1 {
                self.v[k] = e;
                k += 1;
            }
        }
        self.v[k] = (o, n, s);
        self.n = k as u8 + 1;
    }
}
struct Original<'c, 'a> {
    cx: &'c Ctx<'a>,
    ins: FxHashMap<u64, Option<Ins>>,
    sitios: Vec<Sitio>,
    por_sitio: FxHashMap<(u64, u16, u8), u32>,
    /// Entradas distintas de cada tabla de saltos.
    tablas: FxHashMap<u32, FxHashSet<u64>>,
    /// Destinos vistos de cada tabla: si se ha notado ir a otro, y cuántas veces se ha mirado.
    destinos: FxHashMap<u32, BTreeMap<u64, (bool, u8)>>,
    val: Vec<u64>,
    sim: Vec<u32>,
    or: Origen,
    /// `SIN` si el registro conserva el valor de entrada y nadie lo ha leído aún.
    sregs: [u32; Reg::TOTAL],
    /// Cómo empieza `sregs`.
    sregs0: [u32; Reg::TOTAL],
    /// Procedencia de lo escrito: por palabra, (desplazamiento, bytes, nodo).
    som: FxHashMap<u64, Trozos>,
    leidas: Vec<u64>,
    camino: Vec<Paso1>,
    saltos: Vec<(u32, u64, u32, u8, u64)>,
    pasadas: FxHashSet<u64>,
    reg: Vec<Registro>,
    fuera: bool,
    pasos: u32,
    ip: u64,
    traza: Option<Traza>,
    forzada: Option<Forzada>,
    /// De las llamadas sin firma, qué argumentos les da el C: por instrucción, si es flotante y sus bits.
    pasa: FxHashMap<u64, Vec<(bool, u8)>>,
}
impl<'c, 'a> Original<'c, 'a> {
    fn sitio(&mut self, d: u64, k: u16, clase: u8) -> u32 {
        let n = self.sitios.len() as u32;
        let s = *self.por_sitio.entry((d, k, clase)).or_insert(n);
        if s == n {
            self.sitios.push(Sitio { dir: d, ..Default::default() });
        }
        s
    }
    fn traduce(&mut self, d: u64) -> Option<Ins> {
        let p = self.cx.p;
        let mut g = Grafo::default();
        let (ps, i) = traducir(p, &mut g, d).ok()?;
        let fija = self.cx.fijas.contains_key(&d);
        // CMOVcc y SETcc, CSEL y su familia, y FCSEL.
        let elige = match &i {
            Instr::X86(i) => i.condition_code() != ConditionCode::None && !i.is_jcc_short_or_near() && !i.is_loop() && !i.is_loopcc(),
            Instr::Fija(_, w, n) => match self.cx.conv.arq {
                Arq::Arm64 => w >> 21 & 0xff == 0xd4 || w >> 24 & 0x7f == 0x1e && w >> 21 & 1 == 1 && w >> 10 & 3 == 3,
                // SLT y SLTU, con registro o inmediato; comparaciones y extremos reales, y extremos atómicos.
                Arq::Riscv64 | Arq::Riscv32 => match w & 0x7f {
                    0x13 => matches!(w >> 12 & 7, 2 | 3),
                    0x33 => matches!(w >> 12 & 7, 2 | 3) && w >> 25 == 0,
                    0x53 => matches!(w >> 27, 0x14 | 5),
                    0x2f => w >> 31 == 1,
                    _ => false,
                },
                // Toda instrucción condicional que no salta, los bloques IT, SEL y VSEL.
                Arq::Arm32 if d & 1 == 0 => *w >> 28 < 14 && w >> 25 & 7 != 5 || w & 0x0ff0_00f0 == 0x0680_00b0 || w >> 23 == 0x1fc && w >> 9 & 7 == 5,
                Arq::Arm32 => *w >> 8 == 0xbf || w & 0xfff0_f0f0 == 0xfaa0_f080 || w >> 23 == 0x1fc && w >> 9 & 7 == 5,
                // SLT y sus variantes, MOVZ, MOVN, MOVF y MOVT, y las comparaciones reales; también en la ranura de un salto.
                Arq::Mips(m) => [Some(*w), p.codigo(d).filter(|_| *n == 8).and_then(|c| crate::mips::palabra(c, 4, m))].into_iter().flatten().any(|w| match w >> 26 {
                    0 => matches!(w & 63, 1 | 0x0a | 0x0b | 0x2a | 0x2b),
                    0x0a | 0x0b => true,
                    0x11 => w >> 21 & 31 >= 16 && matches!(w & 63, 17..=19 | 48..),
                    _ => false,
                }),
                // ISEL y FSEL.
                Arq::Ppc(_) => matches!((w >> 26, w >> 1 & 31), (31, 15) | (63, 23)),
                // MOVcc y MOVr, y FMOVcc y FMOVr, que comparten código con las comparaciones reales; también en la ranura de un salto.
                Arq::Sparc(_) => [Some(*w), p.codigo(d).filter(|_| *n >= 8).and_then(|c| crate::sparc::palabra(c, 4))].into_iter().flatten().any(|w| w >> 30 == 2 && matches!(w >> 19 & 63, 0x2c | 0x2f | 0x35)),
                _ => false,
            },
        };
        let pasos = ps.iter().enumerate().map(|(k, q)| {
            let mut l = Lineal { g: &g, pos: FxHashMap::default(), tmps: FxHashMap::default(), o: vec![], n: 0 };
            for e in &q.efectos {
                let o = match *e {
                    Efecto::Leer { t, w, dir } => { let dir = l.id(dir); let a = l.nuevo(); l.tmps.insert(t, a); Orden::Leer { a, w, dir } }
                    Efecto::Escribir { w, dir, val } => Orden::Escribir { w, dir: l.id(dir), val: l.id(val) },
                    Efecto::Dividir { q, r, w, signo, hi, lo, d } => {
                        let (hi, lo, d) = (l.id(hi), l.id(lo), l.id(d));
                        let (a, b) = (l.nuevo(), l.nuevo());
                        l.tmps.insert(q, a);
                        l.tmps.insert(r, b);
                        Orden::Dividir { q: a, r: b, w, signo, hi, lo, d }
                    }
                };
                l.o.push(o);
            }
            let regs = q.regs.iter().map(|(r, v)| (r.0, l.id(*v))).collect();
            let sel = if elige { q.regs.iter().map(|r| r.1).chain(q.efectos.iter().filter_map(|e| if let Efecto::Escribir { val, .. } = e { Some(*val) } else { None })).find_map(|v| l.condicion(v)) } else { None };
            let sel = sel.map(|c| (l.id(c), self.sitio(d, k as u16, 1)));
            let fin = match &q.fin {
                Fin::Sigue(s) => FinL::Sigue(*s),
                Fin::Rama { c, si, no } if si == no => { l.id(*c); FinL::Sigue(*si) }
                // Ampliar la pila y volver a empezar no cambia nada de lo que se compara: se supone que hay sitio.
                Fin::Rama { .. } if let Some(x) = self.cx.f.prologo.get(&d) => FinL::Sigue(*x),
                Fin::Rama { c, si, no } => FinL::Rama { c: l.id(*c), si: *si, no: *no, sitio: self.sitio(d, k as u16, 0) },
                Fin::Indirecto(a) => FinL::Indirecto(l.id(*a), if fija { u32::MAX } else { self.sitio(d, k as u16, 2) }),
                Fin::Llama { a, vuelve } => FinL::Llama { a: l.id(*a), vuelve: *vuelve, limpia: self.cx.fijas.get(&d).copied() },
                Fin::Retorna => FinL::Retorna(None),
                Fin::RetornaA(a) => FinL::Retorna(Some(l.id(*a))),
                _ => FinL::Trampa,
            };
            let n = l.n as usize;
            if self.val.len() < n {
                self.val.resize(n, 0);
                self.sim.resize(n, 0);
            }
            PasoL { o: l.o, regs, elige: sel, fin }
        }).collect();
        // Las instrucciones de pila solo tocan su propia ranura.
        Some(Ins { pasos, vigila: !i.de_pila() && !self.cx.f.directas.contains(&d), propia: self.cx.f.instrucciones.contains_key(&d) })
    }
    fn mira(&mut self, d: u64, n: u8) {
        let o = d.wrapping_sub(self.cx.mapa.pila) as i64;
        if (-(PILA_TAM as i64)..0x1000).contains(&o) {
            self.fuera |= (0..n as i64).any(|k| self.cx.promovida(o + k));
        }
    }
    fn leer(&mut self, m: &mut Mem, d: u64, n: u8) -> (u64, u32) {
        let v = m.lee(d, n);
        let (a, o) = (d & !7, (d & 7) as u8);
        if o + n > 8 {
            return (v, 0);
        }
        let conv = self.cx.conv;
        let parte = |or: &mut Origen, k: u32, o: u8, de: u8| if k == 0 || o == 0 && n == de { k } else { or.nodo(So::Parte(k, conv.bits_en(de.into(), o.into(), n.into()) as u8), 8 * de, 8 * n, v) };
        if let Some(e) = self.som.get(&a) {
            let e = &e.v[..e.n as usize];
            if let Some(e) = e.iter().find(|e| e.0 <= o && o + n <= e.0 + e.1) {
                return (v, parte(&mut self.or, e.2, o - e.0, e.1));
            }
            if e.iter().any(|e| e.0 < o + n && o < e.0 + e.1) {
                return (v, 0);
            }
        }
        if let Some(&k) = self.or.celdas.get(&Celda::Mem(a)) {
            return (v, parte(&mut self.or, k, o, 8));
        }
        if !self.cx.elegible(a) && a != self.or.canario {
            return (v, 0);
        }
        // Bytes que nadie ha escrito: vienen de la entrada.
        let ini = m.inicial(a);
        if !self.cx.mapa.propia(a) && a != self.or.canario {
            self.leidas.push(a);
        }
        let k = self.or.celda(Celda::Mem(a), ini);
        (v, parte(&mut self.or, k, o, 8))
    }
    fn escribir(&mut self, m: &mut Mem, d: u64, n: u8, v: u64, s: u32) {
        apunta_escritura(&mut self.traza, self.cx.conv, d, n, v, self.ip);
        m.escribe(d, n, v);
        if s != 0 && !self.cx.mapa.propia(d) {
            self.or.raices.push(s);
        }
        let (a, o) = (d & !7, (d & 7) as u8);
        let mut pon = |a: u64, o: u8, n: u8, s: u32| {
            let e = self.som.entry(a).or_default();
            e.pon(o, n, s);
        };
        if o + n <= 8 {
            pon(a, o, n, s);
        } else {
            pon(a, o, 8 - o, 0);
            pon(a.wrapping_add(8), 0, o + n - 8, 0);
        }
    }

    fn correr(&mut self, regs: &mut Banco, m: &mut Mem) -> Fin1 {
        self.or.vaciar();
        self.som.clear();
        self.leidas.clear();
        self.camino.clear();
        self.saltos.clear();
        self.pasadas.clear();
        self.reg.clear();
        self.fuera = false;
        self.pasos = 0;
        self.sregs = self.sregs0;
        let conv = self.cx.conv;
        let r = self.bucle(regs, m);
        let f = self.cx.f;
        let fin = match f.ret { Ret::Varios(e, f) => conv.resultados((e, f)).map(Some).collect(), Ret::Entero(w) if w <= conv.ptr => vec![Some(conv.ent)], Ret::Entero(_) | Ret::Par => vec![Some(conv.ent), Some(conv.seg)], Ret::ParFlot => vec![conv.flot, Some(conv.segundo(f.ret))], Ret::Flotante(_) if conv.flot.is_some() => vec![conv.flot], Ret::Flotante(_) | Ret::Real80 => vec![Some(Reg::st(0, false)), Some(Reg::st(0, true))], _ => vec![] };
        let rs = fin.into_iter().flatten().map(|r| self.sregs[r.0 as usize]).filter(|k| *k != SIN).chain(self.camino.iter().map(|p| p.nodo)).filter(|k| *k != 0);
        self.or.raices.extend(rs);
        r
    }
    /// Repite la ejecución dando la vuelta a decisiones de las que aún no se sabe si importan. Deja sin valor lo que
    /// quedara anotado de la última ejecución.
    fn influencias<'m>(&mut self, p: Partida, nueva: &dyn Fn() -> Mem<'m, 'a>, gastado: &mut u64, tope: u64) {
        // De cada sitio, la vez que más enseñaría.
        let mut elegidas: BTreeMap<u32, (u32, usize, u8)> = BTreeMap::new();
        let mut cmps = vec![];
        for (i, q) in self.camino.iter().enumerate().take(2_000) {
            let s = self.sitios[q.sitio as usize];
            let falta = s.falta();
            if falta == 0 || s.canario || s.intentos >= INTENTOS || elegidas.get(&q.sitio).is_some_and(|e| e.0 >= 2) {
                continue;
            }
            let mut da = if q.si { NOTA_SI } else { NOTA_NO };
            if s.orden && q.nodo != 0 {
                cmps.clear();
                self.or.comparaciones(q.nodo, &mut cmps);
                for &(_, _, a, b, w) in cmps.iter().filter(|c| matches!(c.1, B::Ult | B::Slt | B::FLt)) {
                    if (a.1 ^ b.1) & masc(w) == 0 {
                        da |= NOTA_IGUAL;
                        if self.or.da_lo_mismo(q.nodo, a, b, w) { self.sitios[q.sitio as usize].nota |= NOTA_IGUAL }
                    }
                }
            }
            let util = da & falta;
            let vale = (util & NOTA_IGUAL != 0) as u32 * 2 + (util & !NOTA_IGUAL != 0) as u32;
            if vale > elegidas.get(&q.sitio).map_or(0, |e| e.0) {
                elegidas.insert(q.sitio, (vale, i, da));
            }
        }
        for (_, d) in self.saltos.iter().map(|s| (s.0, s.4)).collect::<Vec<_>>().iter().enumerate() {
            self.destinos.entry(d.0).or_default().entry(d.1).or_default();
        }
        let mut otros: Vec<(usize, u32, u64, u64)> = vec![];
        for (i, s) in self.saltos.iter().enumerate().take(200) {
            let t = &self.destinos[&s.0];
            let (notado, n) = t[&s.4];
            if !notado && n < INTENTOS && t.len() > 1 && !otros.iter().any(|o| (o.1, o.2) == (s.0, s.4)) {
                let v: Vec<u64> = t.keys().copied().filter(|d| *d != s.4).collect();
                otros.push((i, s.0, s.4, v[n as usize % v.len()]));
            }
        }
        self.forzada = Some(Forzada { paso: 0, destino: None, base: p.reg, limite: (p.pasos * 4 + 400).min(LIMITE), notado: false });
        let casos = elegidas.into_iter().map(|(s, (_, i, da))| (i, None, s, 0, da)).chain(otros.into_iter().map(|(i, s, d, otro)| (i, Some(otro), s, d, 0)));
        for (paso, destino, s, d, da) in casos.collect::<Vec<_>>() {
            if *gastado >= tope {
                break;
            }
            let Some(z) = &mut self.forzada else { break };
            (z.paso, z.destino, z.notado) = (paso, destino, false);
            let (mut regs, mut m) = (p.ini, nueva());
            let fin = self.correr(&mut regs, &mut m);
            *gastado += self.pasos as u64 + 20;
            // Si no acaba, no se sabe; y si pisa las variables que el C no guarda en memoria, no cuenta.
            let notado = !self.fuera && fin != Fin1::Limite && (self.forzada.as_ref().is_some_and(|z| z.notado) || fin != p.fin || self.reg.len() != self.forzada.as_ref().map_or(0, |z| z.base.len())
                || m.huella != p.huella || fin == Fin1::Vuelve && observable(self.cx.f, self.cx.conv, &regs) != p.visto);
            if destino.is_some() {
                let e = self.destinos.entry(s).or_default().entry(d).or_default();
                *e = (e.0 | notado, e.1 + 1);
            } else {
                let q = &mut self.sitios[s as usize];
                q.intentos += 1;
                if notado { q.nota |= da }
            }
        }
        self.forzada = None;
    }
    /// Procedencia de un registro; su valor de entrada pasa a ser un dato leído.
    fn sreg(&mut self, r: usize, regs: &Banco) -> u32 {
        if self.sregs[r] == SIN {
            self.sregs[r] = self.or.celda(Celda::Reg(r as u8), regs[r]);
        }
        self.sregs[r]
    }
    fn bucle(&mut self, regs: &mut Banco, m: &mut Mem) -> Fin1 {
        let dir = self.cx.f.dir;
        let conv = self.cx.conv;
        let (sp, ptr) = (conv.sp.0 as usize, masc(conv.ptr));
        let vuelta = conv.enlace.map(|r| regs[r.0 as usize]);
        let mut d = Destino(dir, 0);
        let mut antes = dir;
        let mut calculado = false;
        // Última lectura con dirección variable: la de la tabla, si después hay un salto calculado.
        let mut tabla = (0u64, 0u32, 0u8);
        let (mut val, mut sim) = (std::mem::take(&mut self.val), std::mem::take(&mut self.sim));
        let fin = 'todo: loop {
            if self.pasos >= self.forzada.as_ref().map_or(LIMITE, |f| f.limite) {
                break Fin1::Limite;
            }
            // Fuera de la parte de la tabla que se supone, el índice es imposible: que se supone queda dicho aparte.
            if calculado && (self.cx.f.rellenos.contains(&d.0) || self.cx.f.supuestas.get(&antes).is_some_and(|t| !t.contains(&d.0))) {
                break Fin1::SinCodigo;
            }
            // Se saca y se devuelve para poder usar el resto de `self` mientras tanto.
            let mut sacada = self.ins.get_mut(&d.0).map(|i| i.take());
            // Un salto por puntero que es una llamada final lo es también cuando lleva a la propia función.
            // Solo a su entrada: un salto calculado que cae a mitad de la función (divisiones desenrolladas) es un salto.
            let final_ = calculado && self.cx.finales.contains(&antes);
            if final_ && d.0 == dir && d.1 == 0 || self.pasos > 0 && d.0 != dir && d.1 == 0 && !matches!(&sacada, Some(Some(i)) if i.propia) && !self.cx.f.instrucciones.contains_key(&d.0) {
                if let Some(i) = sacada { self.ins.insert(d.0, i); }
                // Fuera de la tabla no hay nada que ejecutar: el programa real se detendría. Si es código, se compara.
                if calculado && !final_ && self.cx.p.codigo(d.0).is_none() {
                    break Fin1::SinCodigo;
                }
                // Llamada final.
                let directa = self.cx.fijas.contains_key(&antes);
                break if self.llamada(d.0, directa, regs[sp].wrapping_add(conv.ret_pila as u64) & ptr, regs, m) { Fin1::Vuelve } else { Fin1::NoVuelve };
            }
            self.pasos += 1;
            self.ip = d.0;
            if sacada.is_none() {
                (self.val, self.sim) = (val, sim);
                sacada = Some(self.traduce(d.0));
                self.ins.insert(d.0, None);
                (val, sim) = (std::mem::take(&mut self.val), std::mem::take(&mut self.sim));
            }
            let Some(ins) = sacada.flatten() else { break Fin1::Falla };
            let q = &ins.pasos[d.1 as usize];
            if ins.propia {
                self.pasadas.insert(d.0);
            }
            let mut salir = None;
            // La selección que toca dar la vuelta, si es en este paso.
            let vuelta_a = q.elige.filter(|_| self.forzada.as_ref().is_some_and(|f| f.destino.is_none() && f.paso == self.camino.len())).map(|x| x.0);
            for o in &q.o {
                match *o {
                    Orden::Calcula { op, wa, w, a } => {
                        self.or.de = (d.0, a | (d.1 as u16) << 12);
                        let e = |x: u16| (sim[x as usize], val[x as usize]);
                        let (v, s) = match op {
                            Op::K(v) => (v, 0),
                            Op::Indef => (m.basura() & masc(w), 0),
                            Op::Reg(r) => {
                                let s = self.sreg(r as usize, regs);
                                let v = regs[r as usize] & masc(w);
                                (v, if s != 0 && self.or.n[s as usize].w != w { self.or.nodo(So::Parte(s, 0), self.or.n[s as usize].w, w, v) } else { s })
                            }
                            Op::Un(o, x) => {
                                let x = e(x);
                                let v = emular::un(o, x.1, wa, w);
                                if x.0 != 0 && matches!(o, U::FSqrt | U::FConv | U::AInt | U::AIntRedondeo) { self.or.marca_flotante(x.0, wa) }
                                (v, if x.0 == 0 { 0 } else { self.or.nodo(So::Un(o, x), wa, w, v) })
                            }
                            Op::Bin(o, x, y) => {
                                let (x, y) = (e(x), e(y));
                                let v = emular::bin(o, x.1, y.1, wa);
                                if matches!(o, B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FEq | B::FLt | B::FDesord) {
                                    if x.0 != 0 { self.or.marca_flotante(x.0, wa) }
                                    if y.0 != 0 { self.or.marca_flotante(y.0, wa) }
                                }
                                (v, if x.0 | y.0 == 0 { 0 } else { self.or.nodo(So::Bin(o, x, y), wa, w, v) })
                            }
                            Op::Si(c, x, y) => {
                                let (c, x, y) = (e(c), e(x), e(y));
                                let z = if c.1 != 0 { x } else { y };
                                (z.1, if c.0 == 0 { z.0 } else { self.or.nodo(So::Si(c, x, y), wa, w, z.1) })
                            }
                            #[cfg(feature = "ampliado")]
                            Op::Fma(x, y, z) => {
                                let (x, y, z) = (e(x), e(y), e(z));
                                let v = emular::fma(x.1, y.1, z.1, w);
                                // Para proponer entradas basta seguirla como un producto y una suma.
                                if x.0 | y.0 | z.0 == 0 {
                                    (v, 0)
                                } else {
                                    let p = emular::bin(B::FMul, x.1, y.1, w);
                                    let n = if x.0 | y.0 == 0 { 0 } else { self.or.nodo(So::Bin(B::FMul, x, y), w, w, p) };
                                    (v, self.or.nodo(So::Bin(B::FAdd, (n, p), z), w, w, v))
                                }
                            }
                            #[cfg(feature = "ampliado")]
                            Op::Real80(o, p, v) => (crate::f80::opera(o, p, v.map(|x| e(x).1), w), 0),
                        };
                        (val[a as usize], sim[a as usize]) = (if vuelta_a == Some(a) { v ^ 1 } else { v }, s);
                    }
                    Orden::Leer { a, w, dir } => {
                        let x = val[dir as usize];
                        if ins.vigila { self.mira(x, w / 8) }
                        if sim[dir as usize] != 0 { tabla = (x, sim[dir as usize], w / 8) }
                        if !self.cx.mapa.propia(x) { self.or.acceso(sim[dir as usize], x, false) }
                        (val[a as usize], sim[a as usize]) = self.leer(m, x, w / 8);
                    }
                    Orden::Escribir { w, dir, val: y } => {
                        let x = val[dir as usize];
                        if ins.vigila { self.mira(x, w / 8) }
                        if !self.cx.mapa.propia(x) { self.or.acceso(sim[dir as usize], x, true) }
                        // Escribir en datos de solo lectura detiene el programa. Y en la tabla de importaciones o en otra cosa
                        // que no cambia no escribe ninguno: el C cuenta con ello, y el caso no prueba nada.
                        let fin = x.wrapping_add(w as u64 / 8 - 1);
                        if [x, fin].iter().any(|d| self.cx.fija(*d)) {
                            salir = Some(Fin1::Falla);
                            break;
                        }
                        self.escribir(m, x, w / 8, val[y as usize], sim[y as usize]);
                    }
                    Orden::Dividir { q, r, w, signo, hi, lo, d } => {
                        let Some((x, y)) = dividir(val[hi as usize], val[lo as usize], val[d as usize], w, signo) else { salir = Some(Fin1::Falla); break };
                        // Se despeja como si el divisor fuera fijo.
                        let (nl, nd) = ((sim[lo as usize], val[lo as usize]), (0, val[d as usize]));
                        let _ = nd;
                        let s = if nl.0 == 0 { 0 } else { self.or.nodo(So::Un(U::Zext, nl), w, w, x) };
                        (val[q as usize], sim[q as usize]) = (x, s);
                        (val[r as usize], sim[r as usize]) = (y, 0);
                    }
                }
            }
            if let Some((c, sitio)) = q.elige {
                self.camino.push(Paso1 { sitio, si: val[c as usize] != 0, nodo: sim[c as usize] });
            }
            let mut sig = None;
            calculado = matches!(q.fin, FinL::Indirecto(..));
            if salir.is_none() {
                let fin = q.fin;
                let destino = match fin {
                    FinL::Indirecto(a, _) | FinL::Llama { a, .. } => val[a as usize],
                    FinL::Retorna(Some(a)) => val[a as usize],
                    _ => 0,
                };
                if !matches!(fin, FinL::Trampa) {
                    for (r, v) in &q.regs {
                        (regs[*r as usize], self.sregs[*r as usize]) = (val[*v as usize], sim[*v as usize]);
                    }
                }
                match fin {
                    FinL::Sigue(x) => sig = Some(x),
                    FinL::Rama { c, si, no, sitio } => {
                        let v = (val[c as usize] != 0) ^ self.forzada.as_ref().is_some_and(|f| f.destino.is_none() && f.paso == self.camino.len());
                        self.camino.push(Paso1 { sitio, si: v, nodo: sim[c as usize] });
                        sig = Some(if v { si } else { no });
                    }
                    FinL::Indirecto(_, sitio) => {
                        let otro = self.forzada.as_ref().filter(|f| sitio != u32::MAX && f.paso == self.saltos.len()).and_then(|f| f.destino);
                        if sitio != u32::MAX { self.saltos.push((sitio, tabla.0, tabla.1, tabla.2, destino)) }
                        sig = Some(Destino(otro.unwrap_or(destino), 0));
                    }
                    // Con la pila agotada (un `alloca` enorme) el programa real se habría detenido aquí.
                    FinL::Llama { .. } if !m.cx.mapa.propia(regs[sp]) => salir = Some(Fin1::Falla),
                    FinL::Llama { vuelve, limpia, .. } => {
                        regs[sp] = regs[sp].wrapping_add(conv.ret_pila as u64) & ptr;
                        // `func` supone que no vuelve la llamada tras la que empieza otra función, y lo anota.
                        let sigue = vuelve == dir || self.cx.f.instrucciones.contains_key(&vuelve);
                        let hay = self.llamada(destino, limpia.is_some(), regs[sp], regs, m);
                        // La dirección de retorno y los argumentos de la pila son de la función llamada, que pudo
                        // pisarlos: al volver queda basura, aunque el compilador los recoja con `pop`.
                        let v = m.basura();
                        if conv.ret_pila > 0 {
                            m.escribe(regs[sp].wrapping_sub(conv.ret_pila as u64) & ptr, conv.ret_pila as u8, v);
                        }
                        if limpia.is_some() {
                            let f = self.cx.firma(destino).or_else(|| self.cx.importada(self.cx.mapa.ranura(destino)));
                            for (l, w) in f.iter().flat_map(|f| &f.params) {
                                let Lugar::Pila(o) = *l else { continue };
                                for k in (0..(*w as i64 / 8).max(conv.hueco)).step_by(conv.hueco as usize) {
                                    m.escribe(regs[sp].wrapping_add_signed(o - conv.ret_pila + k) & ptr, conv.hueco as u8, v);
                                }
                            }
                        }
                        regs[sp] = regs[sp].wrapping_add(self.cx.f.retira.get(&d.0).copied().or(limpia).unwrap_or(0) as u64) & ptr;
                        if hay && sigue { sig = Some(Destino(vuelve, 0)) } else { salir = Some(Fin1::NoVuelve) }
                    }
                    FinL::Retorna(_) => salir = Some(if vuelta.is_none_or(|v| conv.es_vuelta(v, destino)) { Fin1::Vuelve } else { Fin1::Falla }),
                    FinL::Trampa => salir = Some(Fin1::Trampa),
                }
            }
            *self.ins.get_mut(&d.0).unwrap() = Some(ins);
            match (salir, sig) {
                (Some(f), _) => break 'todo f,
                (_, Some(x)) => {
                    antes = d.0;
                    d = x;
                }
                _ => unreachable!(),
            }
        };
        (self.val, self.sim) = (val, sim);
        fin
    }
    /// `sp`: dónde empiezan los argumentos en la pila. Devuelve si la llamada vuelve.
    fn llamada(&mut self, a: u64, directa: bool, sp: u64, regs: &mut Banco, m: &mut Mem) -> bool {
        let cx = self.cx;
        let k = self.reg.len() as u32;
        let mapa = self.cx.mapa;
        // En Go cada función tiene su convenio; por puntero, siempre el de registros.
        let conv = self.cx.convenio_llamada(a, directa);
        for r in conv.enteros.iter().chain(conv.flotantes) {
            let k = self.sregs[r.0 as usize];
            if k != 0 && k != SIN {
                self.or.raices.push(k);
            }
        }
        // Por puntero no se sabe a quién se llama: vale lo que permite el convenio.
        let suya = cx.firma(a);
        let a = cx.p.destino(a);
        let firma = suya.as_ref().filter(|_| directa);
        let importada = cx.importada(mapa.ranura(a));
        let cambia = firma.and_then(|f| f.modifica);
        let en: Vec<u64> = conv.enteros.iter().map(|r| if let (Reg::MARCO, Some(g)) = (*r, &conv.go) { sp.wrapping_add_signed(g.desp - conv.ret_pila) } else { regs[r.0 as usize] }).collect();
        let mut fl: Vec<u64> = conv.flotantes.iter().map(|r| regs[r.0 as usize]).collect();
        let h = conv.hueco as u64;
        fl.extend((0..12).map(|k| m.lee(sp + k * h, h as u8)));
        let escritos: Vec<u64> = (0..12).map(|k| m.escrito(sp + k * h, h as u8)).collect();
        // En 32 bits, sin saber a quién se llama se recogen los dos registros o ST(0) completos.
        let ret = if conv.ptr == 32 || conv.corto == Corto::Signo { firma.or(importada.as_ref()).map(|f| f.ret) } else { suya.as_ref().filter(|f| !f.sucia).map(|f| f.ret) };
        let resp = respuesta(m.en, k, ret, mapa, conv);
        let marco: Vec<(u64, u64)> = en.iter().chain(&fl[conv.flotantes.len()..]).filter_map(|v| m.apuntado(*v).map(|h| (*v, h))).collect();
        // La función llamada puede cambiar la memoria que alcanza: datos del programa, el montón
        // y lo que se le pasa por puntero.
        let mut deja: Vec<(u64, u64)> = vec![];
        let mut z = Azar(m.en.s ^ (k as u64) << 48 ^ 0xdeda);
        // Una importada se reconoce por su dirección, se llegue a ella como se llegue.
        let no_vuelve = firma.or(importada.as_ref()).is_some_and(|f| f.no_vuelve);
        if !no_vuelve && z.sig() % 2 == 0 {
            if !self.leidas.is_empty() {
                for _ in 0..2 {
                    deja.push((z.uno(&self.leidas), 0));
                }
            }
            if let Some(f) = firma.or(importada.as_ref()).filter(|f| !f.variadica) {
                for (l, w) in &f.params {
                    let d = match *l {
                        Lugar::Entero(i) => Some(en[i as usize]),
                        Lugar::Pila(o) => en_pila(conv, &fl, o, conv.ptr),
                        _ => None,
                    };
                    if let Some(d) = d.filter(|_| *w == conv.ptr) {
                        let o = d.wrapping_sub(self.cx.mapa.pila) as i64;
                        // En la zona de argumentos de Go están también los resultados: puede cambiar entera.
                        let n = if matches!(*l, Lugar::Entero(i) if conv.enteros[i as usize] == Reg::MARCO) { 8 } else { 1 };
                        for (d, o) in (0..n).map(|k| (d.wrapping_add(8 * k), o + 8 * k as i64)) {
                            if d & 7 == 0 && o >= self.cx.marco.0 && o + 8 <= self.cx.marco.1 && !(0..8).any(|k| self.cx.promovida(o + k)) {
                                deja.push((d, 0));
                            }
                        }
                    }
                }
            }
            deja.sort_unstable();
            deja.dedup();
        }
        let huella = m.huella;
        if let Some(f) = &mut self.forzada {
            // Si ya se ve la diferencia, no hace falta seguir; si no, la llamada hace lo mismo que la primera vez.
            let esta = Registro { d: a, en: en.clone(), fl: fl.clone(), escritos: vec![], libres: vec![], resp, varios: vec![], huella, marco: marco.clone(), deja: vec![] };
            let igual = f.base.get(k as usize).is_some_and(|b| {
                b.d == a && usados(cx, std::slice::from_ref(b)) == usados(cx, std::slice::from_ref(&esta)) && (suya.is_some() || pasados(conv, self.pasa.get(&self.ip), b) == pasados(conv, self.pasa.get(&self.ip), &esta))
            });
            if !igual {
                f.notado = true;
                self.reg.push(esta);
                return false;
            }
            deja = f.base[k as usize].deja.clone();
        }
        for (i, (d, v)) in deja.iter_mut().enumerate() {
            let c = Celda::Deja(k, i as u8);
            let x = z.sig();
            let ant = m.lee(*d, 8);
            *v = m.en.fijas.iter().find(|x| x.0 == c).map_or_else(|| match x % 5 { 0 => 0, 1 => x >> 8 & 0xff, 2 => ant.wrapping_add(1), 3 => mapa.puntero(x >> 8), _ => mez(x) }, |x| x.1);
            // Lo constante de una palabra a medias tampoco lo cambia la función llamada.
            if let Base::Global(ini, _, fija) = self.cx.base(*d) { *v = *v & !fija | ini & fija }
            let s = self.or.celda(c, *v);
            self.escribir(m, *d, 8, *v, s);
        }
        if let Some(t) = &mut self.traza {
            // Lo que deja escrito la llamada no lo hace la función.
            t.truncate(t.len() - deja.len() * 8);
            t.push((Suceso::Llama(a), self.ip));
        }
        let varios = varios_de_go(m.en, k, ret, conv, resp, mapa);
        self.reg.push(Registro { d: a, en, fl, escritos, libres: vec![], resp, varios: varios.clone(), huella, marco, deja });
        for r in conv.volatiles.iter().filter(|r| cambia.is_none_or(|m| m.tiene(**r))) {
            let w = r.ancho().min(if conv.es_general(*r) { conv.ptr } else { 64 });
            (regs[r.0 as usize], self.sregs[r.0 as usize]) = (m.basura() & masc(w), 0);
        }
        for (i, (r, v)) in conv.resultados((u8::MAX, u8::MAX)).zip(varios).enumerate() {
            (regs[r.0 as usize], self.sregs[r.0 as usize]) = (v, self.or.celda(Celda::Resp(k, i as u8 + 16), v));
        }
        if conv.go.is_some() {
            return !no_vuelve;
        }
        for (i, (r, v)) in [(Some(conv.ent), if conv.ptr == 32 && conv.mayor() && ret == Some(Ret::Entero(64)) { resp.0 >> 32 } else { resp.0 & masc(conv.ptr) }), (conv.flot, resp.1), (Some(conv.segundo(ret.unwrap_or(Ret::Desconocido))), resp.2)].into_iter().enumerate() {
            if let Some(r) = r.filter(|r| cambia.is_none_or(|m| m.tiene(*r))) {
                (regs[r.0 as usize], self.sregs[r.0 as usize]) = (v, self.or.celda(Celda::Resp(k, i as u8), v));
            }
        }
        if let (true, Some(Ret::Flotante(32)), Some(r)) = (conv.real_alto(), ret, conv.flot) {
            let r = r.0 as usize;
            let v = resp.1 << 32;
            (regs[r], self.sregs[r]) = (v | m.basura() & masc(32), self.or.nodo(So::Bin(B::Shl, (self.sregs[r], resp.1), (0, 32)), 64, 64, v));
        }
        if let Some(r) = conv.copia_ent().filter(|r| cambia.is_none_or(|m| m.tiene(*r)) && firma.and_then(|f| f.modifica).is_none_or(|m| !m.tiene(crate::m68k::PROPIO))) {
            (regs[r.0 as usize], self.sregs[r.0 as usize]) = (regs[conv.ent.0 as usize], self.sregs[conv.ent.0 as usize]);
        }
        if conv.deja_st0(firma.or(importada.as_ref()).map(|f| &**f)) {
            let st = ampliado(resp.1, if ret == Some(Ret::Flotante(32)) { 32 } else { 64 });
            for (r, v) in [(Reg::st(0, false), st.0), (Reg::st(0, true), st.1)] {
                (regs[r.0 as usize], self.sregs[r.0 as usize]) = (v, self.or.celda(Celda::Resp(k, 1), resp.1));
            }
            for (r, v) in [(Reg::vacio(0), 0), (Reg::TOPE, if conv.arq.es_x86() { m.basura() & 7 } else { 0 })] {
                (regs[r.0 as usize], self.sregs[r.0 as usize]) = (v, 0);
            }
        }
        !no_vuelve
    }
}
/// Un `float` o `double` como lo guarda la x87: significando, y signo con exponente.
fn ampliado(v: u64, w: u8) -> (u64, u64) {
    let op = if w == 32 { X::DeF32 } else { X::DeF64 };
    [0, 1].map(|p| crate::f80::opera(op, p, [v, 0, 0, 0], 64)).into()
}
/// Valor de un argumento de la pila entre los guardados al llamar: van tras los flotantes.
fn en_pila(c: &Convenio, fl: &[u64], o: i64, w: u8) -> Option<u64> {
    let k = c.flotantes.len() + usize::try_from((o - c.ret_pila) / c.hueco).ok()?;
    let v = *fl.get(k)?;
    if c.hueco == 4 && w > 32 { let y = *fl.get(k + 1)?; Some(if c.mayor() { v << 32 | y & masc(32) } else { v & masc(32) | y << 32 }) } else { Some(v) }
}
/// Lo que deja una llamada de Go en cada registro de resultados: enteros y, detrás, de coma flotante.
fn varios_de_go(en: &Entrada, k: u32, ret: Option<Ret>, conv: &Convenio, resp: (u64, u64, u64), mapa: &Mapa) -> Vec<u64> {
    let ne = conv.go.as_ref().map_or(0, |g| g.ent.len());
    conv.resultados((u8::MAX, u8::MAX)).enumerate().map(|(i, _)| {
        let z = mez(en.s ^ (k as u64) << 50 ^ (i as u64) << 40 ^ 0x61);
        let v = match i {
            0 if ne > 0 => resp.0,
            _ if i == ne => resp.1,
            _ if i > ne => flotante(z >> 7),
            // Tras un puntero suele ir una longitud, y tras ella otra mayor o un error.
            _ => match z % 6 { 0 | 1 => 0, 2 | 3 => z >> 8 & 0xff, 4 => mapa.puntero(z >> 8), _ => z },
        };
        let v = en.fijas.iter().find(|x| x.0 == Celda::Resp(k, i as u8 + 16)).map_or(v, |x| x.1);
        match ret {
            Some(Ret::Entero(32)) if i == 0 => v & masc(32),
            Some(Ret::Flotante(32)) if i == ne => v & masc(32),
            _ => v,
        }
    }).collect()
}
fn respuesta(en: &Entrada, k: u32, ret: Option<Ret>, mapa: &Mapa, conv: &Convenio) -> (u64, u64, u64) {
    let z = mez(en.s ^ (k as u64) << 50 ^ 0x11);
    let fija = |i: u8, v: u64| en.fijas.iter().find(|x| x.0 == Celda::Resp(k, i)).map_or(v, |x| x.1);
    let e = fija(0, match z % 6 { 0 | 4 => 0, 1 => z >> 8 & 0xff, 2 | 5 => mapa.puntero(z >> 8), _ => z });
    let f = fija(1, flotante(z >> 7));
    let s = fija(2, if z >> 60 & 1 == 0 { z >> 20 & 0xff } else { mapa.puntero(z >> 12) });
    if mapa.w == 32 {
        // Las dos mitades de un resultado de 64 bits.
        let (e, s) = (e & masc(32), s & masc(32));
        let junto = if !conv.mayor() { e | s << 32 } else if ret == Some(Ret::Entero(64)) { e << 32 | s } else { e };
        return (if ret == Some(Ret::Entero(32)) { e } else { junto }, if ret == Some(Ret::Flotante(32)) { f as u32 as u64 } else { f }, s);
    }
    // Una función que devuelve 32 bits deja a cero la mitad alta, o la llena como diga el convenio.
    match ret {
        Some(Ret::Entero(32)) if conv.corto == Corto::Signo => (e as i32 as u64, f, s),
        Some(Ret::Entero(32)) => (e as u32 as u64, f, s),
        Some(Ret::Flotante(32)) if conv.encajado => (e, f | 0xffff_ffff << 32, s),
        Some(Ret::Flotante(32)) => (e, f as u32 as u64, s),
        _ => (e, f, s),
    }
}

// ---- Ejecución del C ----

struct Copia<'r, 'c, 'a> {
    m: Mem<'c, 'a>,
    contra: &'r [Registro],
    k: usize,
    mal: Option<String>,
    /// Llamada y sitio del argumento deducido que no coincide.
    culpa: Option<(usize, usize)>,
    traza: Option<Traza>,
}
impl Memoria for Copia<'_, '_, '_> {
    fn leer(&mut self, d: u64, n: u8) -> Option<u64> {
        Some(self.m.lee(d, n))
    }
    fn escribir(&mut self, d: u64, n: u8, v: u64) -> Option<()> {
        apunta_escritura(&mut self.traza, self.m.cx.conv, d, n, v, 0);
        self.m.escribe(d, n, v);
        Some(())
    }
}
impl Copia<'_, '_, '_> {
    fn no_vuelve(&self, a: &Dest, d: u64) -> bool {
        let cx = self.m.cx;
        let f = if matches!(a, Dest::Puntero(_)) { None } else { cx.firma(d) };
        f.or_else(|| cx.importada(self.m.cx.mapa.ranura(d))).is_some_and(|f| f.no_vuelve)
    }
    fn compara(&mut self, a: &Dest, libre: bool, d: u64, args: &[(u64, Ty)]) -> Result<(), String> {
        let (k, d) = (self.k, self.m.cx.p.destino(d));
        let r = self.contra.get(k).ok_or_else(|| format!("llamada de más a 0x{d:x}"))?;
        if r.d != d {
            return Err(format!("llamada {k}: a 0x{d:x} en vez de 0x{:x}", r.d));
        }
        let puntero = matches!(a, Dest::Puntero(_));
        let cx = self.m.cx;
        let f = if puntero { None } else { cx.firma(d) }.or_else(|| cx.importada(self.m.cx.mapa.ranura(d)));
        let conv = self.m.cx.convenio_llamada(d, !puntero);
        // Con prototipo, cada parámetro tiene su sitio.
        let fijos = f.as_ref().filter(|_| !puntero).map_or(&[][..], |f| &f.params);
        if args.len() < fijos.len() || f.as_ref().is_some_and(|f| !f.variadica && !puntero) && args.len() != fijos.len() {
            return Err(format!("llamada {k} a 0x{d:x}: {} argumentos en vez de {}", args.len(), fijos.len()));
        }
        for (n, ((l, w), (v, t))) in fijos.iter().zip(args).enumerate() {
            let real = match *l {
                Lugar::Entero(i) => r.en[i as usize],
                Lugar::Flotante(i) => r.fl[i as usize],
                Lugar::Pila(o) => match en_pila(conv, &r.fl, o, t.bits()) { Some(x) => x, None => continue },
            };
            if conv.encajado && *w == 32 && matches!(l, Lugar::Flotante(_)) && real >> 32 != 0xffff_ffff {
                return Err(format!("llamada {k} a 0x{d:x}: argumento {n} ({l:?}) = {real:x} no es un `float`"));
            }
            // Lo que recibe el parámetro tras la conversión que hace C al llamar: un flotante que va a un entero
            // llega convertido en número, no con sus bits.
            let (es, va) = (matches!(t, Ty::F(_)), matches!(l, Lugar::Flotante(_)));
            let (v, m) = if libre || f.as_ref().is_some_and(|f| f.variadica) {
                // Se llama sin prototipo: solo hay promociones, y cada valor va al banco de su clase.
                if es != va && *w != 0 && !matches!(l, Lugar::Pila(_)) {
                    return Err(format!("llamada {k} a 0x{d:x}: argumento {n} ({l:?}) de tipo {} pasado sin convertir", t.nombre()));
                }
                // Con algún `float` se escriben los tipos de todos y no se promociona.
                let como = match t { Ty::F(_) if libre => *t, Ty::F(_) => Ty::F(64), _ => Ty::N(64) };
                if (if es { como.bits() } else { t.bits().max(32) }) < *w {
                    return Err(format!("llamada {k} a 0x{d:x}: argumento {n} ({l:?}): un {} no llena los {w} bits que se miran", t.nombre()));
                }
                (convierte(*v, *t, como), masc(if es { como.bits() } else { (*w).max(t.bits()) }))
            } else if va {
                (convierte(*v, *t, Ty::F(*w)), masc(*w))
            } else if es {
                let a = Ty::N((*w).max(8));
                if *w != 0 && !definida(*v, *t, a) {
                    return Err(format!("llamada {k} a 0x{d:x}: argumento {n} ({l:?}): un {} que no cabe en {}", t.nombre(), a.nombre()));
                }
                (convierte(*v, *t, a), masc(*w))
            } else {
                (convierte(*v, *t, Ty::N(64)), masc((*w).max(t.bits())))
            };
            if *w != 0 && real != BASURA & masc(conv.ptr) && (real ^ v) & m != 0 {
                return Err(format!("llamada {k} a 0x{d:x}: argumento {n} ({l:?}) = {v:x} y era {real:x}"));
            }
        }
        // Los demás, sin prototipo: cada uno va, según su tipo, al siguiente registro libre de su clase y después a la pila.
        let variadica = !puntero && f.as_ref().is_some_and(|f| f.variadica);
        let en_registro = |l: &Lugar| !matches!(l, Lugar::Pila(_));
        // Con flotantes, la llamada por puntero se escribe con todos sus tipos: no hay promociones.
        let exacto = puntero && args.iter().any(|a| matches!(a.1, Ty::F(_)));
        let (mut i, mut j) = (fijos.iter().filter(|p| matches!(p.0, Lugar::Entero(_))).count(), fijos.iter().filter(|p| matches!(p.0, Lugar::Flotante(_))).count());
        let mut pila = conv.pila0 + fijos.iter().filter(|p| !en_registro(&p.0)).map(|p| (p.1 as i64 / 8).max(conv.hueco)).sum::<i64>();
        for (n, (v, t)) in args.iter().enumerate().skip(fijos.len()) {
            // Sin prototipo, C promociona `float` a `double`. De un entero corto el original solo fija esos bits.
            let flot = matches!(t, Ty::F(_));
            let (v, bits) = match *t {
                Ty::F(32) if !exacto => (emular::un(U::FConv, *v, 32, 64), 64),
                Ty::F(w) => (*v, w),
                t => (*v, t.bits()),
            };
            let de_pila = conv.var_pila && (variadica || conv.fijos == 0);
            let mut escritos = u64::MAX;
            let ne = r.en.len();
            // Y en la pila, la suya queda libre aunque el valor vaya en un registro.
            if conv.comunes && n >= conv.fijos { pila = conv.pila0 + conv.hueco * (n - conv.fijos) as i64 }
            let (sitio, real) = if conv.comunes && n < conv.fijos {
                // La posición es común a los dos bancos; una función variádica lee siempre el registro entero.
                if flot && !variadica { (ne + n, Some(r.fl[n])) } else { (n, Some(r.en[n])) }
            } else if conv.comunes && flot && !variadica && n < conv.flotantes.len() {
                (ne + n, Some(r.fl[n]))
            } else if !conv.comunes && !de_pila && flot && j < conv.flotantes.len() {
                j += 1;
                (ne + j - 1, Some(r.fl[j - 1]))
            } else if !conv.comunes && !de_pila && !flot && i < conv.fijos {
                i += 1;
                (i - 1, Some(r.en[i - 1]))
            } else {
                let o = pila;
                pila += (bits as i64 / 8).max(conv.hueco);
                let k = conv.flotantes.len() + ((o - conv.pila0) / conv.hueco + (conv.pila0 - conv.ret_pila) / conv.hueco) as usize;
                // De la pila solo cuentan los bytes que la función llegó a escribir: el resto es basura.
                escritos = r.escritos.get(k - conv.flotantes.len()).map_or(0, |e| e | r.escritos.get(k + 1 - conv.flotantes.len()).filter(|_| conv.hueco == 4 && bits > 32).map_or(0, |e| e << 32));
                (ne + k, en_pila(conv, &r.fl, o, bits))
            };
            if let Some(x) = real.filter(|x| (x ^ v) & masc(bits) & escritos != 0 && !r.libres.contains(&sitio)) {
                self.culpa = Some((k, sitio));
                return Err(format!("llamada {k} a 0x{d:x}: argumento {n} ({t:?}) = {v:x} y era {x:x}"));
            }
        }
        if self.m.huella != r.huella {
            return Err(format!("llamada {k} a 0x{d:x}: la memoria no es la misma en ese momento"));
        }
        for (v, _) in args {
            if let Some((_, h)) = r.marco.iter().find(|x| x.0 == *v) {
                if self.m.apuntado(*v) != Some(*h) {
                    return Err(format!("llamada {k} a 0x{d:x}: distinto contenido en la variable local 0x{v:x}"));
                }
            }
        }
        Ok(())
    }
}
impl Mundo for Copia<'_, '_, '_> {
    fn base_marco(&self) -> u64 {
        self.m.cx.mapa.pila
    }
    fn puntero(&self) -> u8 {
        self.m.cx.conv.ptr / 8
    }
    fn llamar(&mut self, a: &Dest, libre: bool, d: u64, args: &[(u64, Ty)]) -> Option<Option<(u64, u64, u64)>> {
        if let Some(t) = &mut self.traza {
            t.push((Suceso::Llama(self.m.cx.p.destino(d)), 0));
        }
        if let Err(e) = self.compara(a, libre, d, args) {
            self.mal = Some(e);
            return None;
        }
        let r = &self.contra[self.k];
        self.k += 1;
        for (d, v) in &r.deja {
            self.m.escribe(*d, 8, *v);
        }
        let resp = match r.varios[..] {
            [] => r.resp,
            // Con un solo resultado, el primero de su clase.
            _ => { let ne = self.m.cx.convenio_llamada(d, !matches!(a, Dest::Puntero(_))).go.as_ref().map_or(0, |g| g.ent.len()); (r.varios[0], r.varios.get(ne).copied().unwrap_or(0), 0) }
        };
        Some(if self.no_vuelve(a, d) { None } else { Some(resp) })
    }
    fn resultado(&self, k: usize) -> u64 {
        self.contra[self.k - 1].varios.get(k).copied().unwrap_or(0)
    }
}

// ---- Comparación ----

/// Resultado de comparar el C de una función con su código máquina.
#[derive(Default, Clone, Debug)]
pub struct Resultado {
    /// Entradas comparadas de principio a fin.
    pub validas: u32,
    /// Casos en que el original depende de memoria sin inicializar.
    pub indefinidos: u32,
    /// Entradas descartadas porque el original salta, por un cálculo, a algo que no es código.
    pub sin_codigo: u32,
    /// Entradas en que el original no terminó a tiempo: no prueban nada.
    pub inacabadas: u32,
    /// Primera diferencia encontrada, con la entrada que la provoca.
    pub dif: Option<String>,
    pub dudas: Vec<String>,
    /// Parte de las instrucciones del original recorrida por entradas válidas.
    pub cobertura: f64,
    /// Parte de las decisiones (saltos, selecciones y casos de tabla) vistas en los dos sentidos.
    pub decisiones: f64,
    /// Comparaciones de orden cuya frontera (los dos lados iguales) no se llegó a probar.
    pub sin_frontera: u32,
    /// Instrucciones del original ejecutadas en total.
    pub trabajo: u64,
    /// Decisiones de las que falta ver una salida: dirección y salida (`true`: la condición cumplida).
    pub sin_ver: Vec<(u64, bool)>,
    /// Lo único sin recorrer es el aviso de pila desbordada, que el C no reproduce.
    pub solo_canario: bool,
    /// Decisiones que, vistas en los dos sentidos, no se ha comprobado que importen: dirección y qué falta.
    pub sin_efecto: Vec<(u64, SinEfecto)>,
    /// Instrucciones del original ejecutadas para comprobarlo.
    pub trabajo_forzado: u64,
    /// Registros que no son parámetros y de los que depende lo que hace el C: ahí son variables sin iniciar.
    pub sin_valor: Vec<Reg>,
}
/// Lo que ninguna entrada ha dejado ver de una decisión.
#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum SinEfecto {
    /// Tomar la otra salida no cambia el resultado, la memoria ni las llamadas.
    Ninguno,
    /// Lo cambia, pero no a cada lado de la comparación y también cuando los dos valores son iguales.
    Frontera,
}
/// Las dudas de la función. De los saltos sin recuperar se dice cuáles son: ahí el C se detiene con una trampa.
fn dudas(f: &Func) -> Vec<String> {
    let donde = |x: &dyn Fn(&FinB) -> bool| {
        let mut v: Vec<u64> = f.b.iter().filter(|b| x(&b.fin)).map(|b| b.fin_dir).collect();
        v.sort_unstable();
        v.dedup();
        v.iter().map(|d| format!("0x{d:x}")).collect::<Vec<_>>().join(", ")
    };
    let abiertos = donde(&|x| matches!(x, FinB::Indirecto { .. }));
    let mut v: Vec<String> = f.dudas.iter().filter(|x| *x != SALTO_ABIERTO).map(|x| {
        if x == TABLA_ABIERTA { format!("{x} (salto de {})", donde(&|x| matches!(x, FinB::Salto { otro: None, .. }))) } else { x.clone() }
    }).collect();
    // Se mira el propio código, no solo la duda anotada: un salto sin recuperar nunca pasa en silencio.
    if !abiertos.is_empty() || f.dudas.contains(SALTO_ABIERTO) {
        v.push(format!("{SALTO_ABIERTO} en {abiertos}: el C se detiene ahí"));
    }
    v
}
/// Con esto empiezan los motivos que son un fallo de Leviathan: ni una demostración los borra.
pub const ERROR_INTERNO: &str = "error interno";
/// Errores de tipos en el C: impiden certificar aunque ninguna entrada los note.
pub fn incoherencias(f: &Func, c: &FuncionC) -> Vec<String> {
    let mut v = crate::maquina::incoherencias(c);
    // Lo mismo con el resultado: el prototipo dice en qué registro se recoge.
    let clase = match f.ret { Ret::Flotante(_) => Some(true), Ret::Entero(_) => Some(false), _ => None };
    if let (Some(k), Some(t)) = (clase, c.ret) && k != matches!(t, Ty::F(_)) {
        v.push(format!("se declara que devuelve {} y el original devuelve {:?}", t.nombre(), f.ret));
    }
    // Quien llama ve en el prototipo un flotante solo en los registros de flotantes.
    for ((n, t), (l, w)) in c.params.iter().zip(f.parametros()) {
        if w != 0 && matches!(t, Ty::F(_)) != matches!(l, Lugar::Flotante(_)) {
            v.push(format!("{n} se declara {} y llega en {l:?}", t.nombre()));
        }
    }
    v.truncate(4);
    v.into_iter().map(|x| format!("{ERROR_INTERNO}, tipos del C incoherentes: {x}")).collect()
}
/// Motivos por los que lo observado no basta para certificar la función.
pub fn limitaciones(r: &Resultado, min_validas: u32, min_cobertura: f64) -> Vec<String> {
    let mut v = r.dudas.clone();
    if r.validas < min_validas {
        v.push(format!("solo {} entradas válidas de {min_validas} necesarias", r.validas));
    }
    if r.solo_canario {
        v.push("solo falta recorrer el aviso de pila desbordada (canario), que el C no reproduce".into());
    } else if r.cobertura < min_cobertura {
        v.push(format!("las entradas recorren el {:.0} % de las instrucciones", (r.cobertura * 100.0).floor()));
    }
    if r.decisiones < min_cobertura && !r.solo_canario {
        v.push(format!("las entradas prueban el {:.0} % de las decisiones", (r.decisiones * 100.0).floor()));
    }
    if r.sin_frontera > 0 {
        v.push(format!("{} comparaciones sin probar en el valor límite", r.sin_frontera));
    }
    for (que, texto) in [(SinEfecto::Ninguno, "no se ha visto que importe lo que se decide en "), (SinEfecto::Frontera, "no se ha visto que importe a los dos lados y en el valor límite la comparación de ")] {
        let d: Vec<String> = r.sin_efecto.iter().filter(|x| x.1 == que).map(|x| format!("0x{:x}", x.0)).collect();
        if !d.is_empty() {
            let resto = if d.len() > 6 { format!(" y {} más", d.len() - 6) } else { String::new() };
            v.push(format!("{texto}{}{resto}", d[..d.len().min(6)].join(", ")));
        }
    }
    if !r.sin_valor.is_empty() {
        let l: Vec<String> = r.sin_valor.iter().map(|r| r.0.to_string()).collect();
        v.push(format!("el C depende de lo que hubiera al entrar en registros que no son parámetros ({})", l.join(", ")));
    }
    if r.indefinidos > 0 {
        v.push(format!("{} entradas dependen de memoria sin inicializar", r.indefinidos));
    }
    if r.sin_codigo > 0 {
        v.push(format!("{} entradas descartadas: un salto calculado lleva a una dirección que no es código", r.sin_codigo));
    }
    v
}
/// Cuánto se busca. Es trabajo, no tiempo: el resultado no depende de la carga del equipo.
#[derive(Clone, Copy)]
pub struct Esfuerzo {
    /// Entradas válidas con las que basta si ya no queda nada por explorar.
    pub casos: u64,
    /// Instrucciones del original que se ejecutan como mucho.
    pub trabajo: u64,
    pub semilla: u64,
}
/// Ejecuta el original y el C con las mismas entradas y compara resultado, memoria y llamadas.
pub fn comparar<'a>(p: &'a dyn Imagen, dir: u64, f: &'a Func, c: &FuncionC, casos: u64) -> Resultado {
    comparar_con(p, dir, f, c, Esfuerzo { casos, trabajo: casos * 5_000, semilla: 0 })
}
pub fn comparar_con<'a>(p: &'a dyn Imagen, _dir: u64, f: &'a Func, c: &FuncionC, esf: Esfuerzo) -> Resultado {
    en_los_dos_modos(p, f, c, esf, &mut None)
}
fn en_los_dos_modos<'a>(p: &'a dyn Imagen, f: &'a Func, c: &FuncionC, esf: Esfuerzo, graba: &mut Option<Grabacion>) -> Resultado {
    // Si el original pasa por encima de una variable y aun así todo coincide, la entrada vale. Pero en
    // cuanto una de ellas no coincide, ninguna de esa clase cuenta.
    intentar(p, f, c, esf, false, graba).or_else(|| intentar(p, f, c, esf, true, graba)).expect("el modo estricto siempre termina")
}

// ---- Repetición con otro C de la misma función ----

/// Lo que hizo el original en cada caso comparado. Las entradas que se prueban dependen del original y, del C, solo de si
/// coincide y de qué argumentos da a las llamadas sin firma: otro C que se porte igual caso por caso tendría el mismo
/// resultado, sin buscar entradas ni ejecutar el original otra vez.
pub struct Grabacion {
    casos: Vec<Caso>,
    pasa: FxHashMap<u64, Vec<(bool, u8)>>,
    resultado: Resultado,
    esf: Esfuerzo,
    /// Lo que ocupa, más o menos; si es demasiado, se deja de grabar y no vale para repetir.
    bytes: usize,
}
struct Caso {
    en: Entrada,
    args: Vec<u64>,
    canario: u64,
    fin: Fin1,
    pasos: u32,
    huella: u64,
    /// Los registros de `de_salida`.
    regs: Vec<u64>,
    reg: Rc<Vec<Registro>>,
    /// Argumentos que no coincidieron: llamada, sitio, si resultó ser un resto y los pasos con que se fijó el tope del C.
    culpas: Vec<(usize, usize, bool, u32)>,
    /// Tras descartar los restos, pasos con que se vio que ya no quedaba ninguno.
    limpio: Option<u32>,
    mal: bool,
}
const MAX_GRABADO: usize = 12 << 20;
impl Grabacion {
    fn anade(&mut self, c: Caso) {
        self.bytes += size_of::<Caso>() + 8 * (c.args.len() + c.regs.len()) + 24 * c.en.fijas.len()
            + c.reg.iter().map(|r| size_of::<Registro>() + 8 * (r.en.len() + r.fl.len() + r.escritos.len() + r.varios.len()) + 16 * (r.marco.len() + r.deja.len())).sum::<usize>();
        if self.bytes > MAX_GRABADO { self.casos = vec![] } else { self.casos.push(c) }
    }
}
/// Como `comparar`, y guarda lo necesario para comprobar después otro C de la misma función.
pub fn comparar_grabando<'a>(p: &'a dyn Imagen, f: &'a Func, c: &FuncionC, casos: u64) -> (Resultado, Grabacion) {
    let esf = Esfuerzo { casos, trabajo: casos * 5_000, semilla: 0 };
    let mut g = Some(Grabacion { casos: vec![], pasa: pasa(c), resultado: Resultado::default(), esf, bytes: 0 });
    let r = en_los_dos_modos(p, f, c, esf, &mut g);
    let mut g = g.expect("solo se rellena");
    g.resultado = r.clone();
    (r, g)
}
/// Lo mismo que daría `comparar` con este C.
pub fn comparar_otro<'a>(p: &'a dyn Imagen, f: &'a Func, c: &FuncionC, g: &Grabacion) -> Resultado {
    repetir(p, f, c, g).unwrap_or_else(|| en_los_dos_modos(p, f, c, g.esf, &mut None))
}
/// `None` si en algún caso no se porta como el C con el que se grabó.
fn repetir<'a>(p: &'a dyn Imagen, f: &'a Func, c: &FuncionC, g: &Grabacion) -> Option<Resultado> {
    if g.bytes > MAX_GRABADO || g.resultado.dif.is_some() || pasa(c) != g.pasa {
        return None;
    }
    let cx = Ctx::nuevo(p, f);
    let ps = f.parametros();
    let salida = de_salida(f, cx.conv);
    let (sueltos, mut sin_valor) = (sueltos(p, cx.conv, c), vec![]);
    for x in &g.casos {
        let ini = iniciales(&x.en, f, cx.conv, &ps);
        let fijas = x.en.memoria();
        let nueva = || Mem { cx: &cx, en: &x.en, fijas: &fijas, pal: FxHashMap::default(), huella: 0, relleno: 0 };
        let corre = |reg: &[Registro], pasos: u32| correr_c(c, &x.args, &ini, x.canario, nueva(), reg, pasos);
        let mut regs = [0; Reg::TOTAL];
        salida.iter().zip(&x.regs).for_each(|(r, v)| regs[r.0 as usize] = *v);
        // Los restos se van descartando en el mismo orden.
        let mut propio;
        let mut reg: &[Registro] = &x.reg;
        if !x.culpas.is_empty() {
            propio = x.reg.to_vec();
            propio.iter_mut().for_each(|r| r.libres.clear());
            for (k, sitio, resto, pasos) in &x.culpas {
                if corre(&propio, *pasos).culpa != Some((*k, *sitio)) { return None }
                if *resto { propio[*k].libres.push(*sitio) }
            }
            reg = &propio;
        }
        if x.limpio.is_some_and(|n| corre(reg, n).culpa.is_some()) { return None }
        let h = corre(reg, x.pasos);
        if x.culpas.last().is_none_or(|c| c.2) && h.culpa.is_some() { return None }
        if (difiere(f, cx.conv, x.fin, &regs, &h, reg.len()).is_some() || h.m.huella != x.huella) != x.mal { return None }
        if !x.mal {
            notados(cx.conv, &ini, &sueltos, &mut sin_valor, &|otro| {
                let h = correr_c(c, &x.args, otro, x.canario, nueva(), reg, x.pasos);
                difiere(f, cx.conv, x.fin, &regs, &h, reg.len()).is_none() && h.m.huella == x.huella
            });
        }
    }
    let mut r = Resultado { dudas: dudas(f), sin_valor, ..g.resultado.clone() };
    r.dudas.extend(incoherencias(f, c));
    Some(r)
}
/// Registros del original que mira `difiere`.
fn de_salida(f: &Func, conv: &Convenio) -> Vec<Reg> {
    let mut v = vec![conv.ent, conv.seg, conv.segundo(f.ret), Reg::st(0, false), Reg::st(0, true)];
    v.extend(conv.flot);
    if let Ret::Varios(e, f) = f.ret { v.extend(conv.resultados((e, f))) }
    v
}
/// Registros al empezar.
fn iniciales(en: &Entrada, f: &Func, conv: &Convenio, ps: &[(Lugar, u8)]) -> Banco {
    let mut ini = en.regs(conv);
    f.valores.iter().for_each(|(r, v)| ini[r.0 as usize] = *v);
    // En SPARC y PowerPC un `unsigned` llega con ceros encima; en MIPS y RISC-V, también copia del signo.
    for r in &f.extendidos {
        let x = &mut ini[r.0 as usize];
        let ceros = matches!(conv.arq, Arq::Sparc(_) | Arq::Ppc(_)) && *x >> 32 & 1 == 0;
        *x = if ceros { *x & masc(32) } else { *x as i32 as u64 };
    }
    if conv.encajado {
        // Un `float` llega con los 32 bits altos a uno.
        ps.iter().filter(|p| p.1 == 32 && matches!(p.0, Lugar::Flotante(_))).for_each(|p| ini[conv.registro(p.0).0 as usize] |= 0xffff_ffff << 32);
    }
    ini
}
/// Una ejecución del C, y cómo quedó todo.
struct Corrida<'c, 'a> {
    fin: FinC,
    mal: Option<String>,
    culpa: Option<(usize, usize)>,
    llamadas: usize,
    m: Mem<'c, 'a>,
}
fn correr_c<'c, 'a>(c: &FuncionC, args: &[u64], ini: &Banco, canario: u64, m: Mem<'c, 'a>, reg: &[Registro], pasos: u32) -> Corrida<'c, 'a> {
    let mut m2 = Copia { m, contra: reg, k: 0, mal: None, culpa: None, traza: None };
    let fin = ejecutar(c, args, &|q| if q == Reg::CANARIO { canario } else { ini[q.0 as usize] }, &mut m2, 100 * pasos as u64 + 10_000);
    Corrida { fin, mal: m2.mal, culpa: m2.culpa, llamadas: m2.k, m: m2.m }
}
/// Registros que el C lee sin que nadie les haya dado un valor.
fn sueltos(p: &dyn Imagen, conv: &Convenio, c: &FuncionC) -> Vec<Reg> {
    c.registros.iter().map(|r| r.1).filter(|r| *r != Reg::CANARIO && !(p.hilo_en_c() && *r == conv.base_hilo()) && !(c.variadica && r.0 == 0)).collect()
}
/// De cuáles de `rs` depende un caso en que el C coincide con el original. `corre` dice si aún coincide con esos registros.
fn notados(conv: &Convenio, ini: &Banco, rs: &[Reg], ya: &mut Vec<Reg>, corre: &dyn Fn(&Banco) -> bool) {
    let quedan: Vec<Reg> = rs.iter().copied().filter(|r| !ya.contains(r)).collect();
    let con = |rs: &[Reg]| {
        let mut otro = *ini;
        for r in rs {
            let w = if conv.es_general(*r) { conv.ptr } else { r.ancho() };
            otro[r.0 as usize] ^= (mez(ini[r.0 as usize] ^ (r.0 as u64) << 40) | 1) & masc(w);
        }
        corre(&otro)
    };
    if quedan.is_empty() || con(&quedan) {
        return;
    }
    let solos: Vec<Reg> = quedan.iter().copied().filter(|r| !con(&[*r])).collect();
    // Si ninguno basta por sí solo, son todos a la vez.
    ya.extend(if solos.is_empty() { quedan } else { solos });
    ya.sort_unstable();
}
/// En qué no coinciden, aparte de la memoria.
fn difiere(f: &Func, conv: &Convenio, fin1: Fin1, regs: &Banco, h: &Corrida, llamadas: usize) -> Option<String> {
    let flot = conv.flot.map_or(0, |r| r.0 as usize);
    let mut mal = h.mal.clone();
    let fin2 = &h.fin;
    if mal.is_none() {
        mal = match (fin1, fin2) {
            (Fin1::Vuelve, FinC::Retorna(v)) => match (f.ret, v) {
                (Ret::Entero(w), Some(v)) if *v != devuelto(conv, regs, w) => Some(format!("devuelve {v:x} y era {:x}", devuelto(conv, regs, w))),
                (Ret::Flotante(w), Some(v)) if conv.flot.is_none() => {
                    let (st, va) = ((regs[Reg::st(0, false).0 as usize], regs[Reg::st(0, true).0 as usize]), ampliado(*v, w));
                    (st != va).then(|| format!("devuelve {va:x?} y era {st:x?}"))
                }
                (Ret::Flotante(w), Some(v)) if *v != real(conv, regs[flot], w) => Some(format!("devuelve {v:x} y era {:x}", real(conv, regs[flot], w))),
                (Ret::Entero(32), _) if conv.corto == Corto::Signo && regs[conv.ent.0 as usize] as i32 as u64 != regs[conv.ent.0 as usize] => Some(format!("devuelve {:x}, que no cabe en 32 bits con signo", regs[conv.ent.0 as usize])),
                (Ret::Flotante(32), _) if conv.encajado && regs[flot] >> 32 != 0xffff_ffff => Some(format!("devuelve {:x}, que no es un `float`", regs[flot])),
                (Ret::Entero(_) | Ret::Flotante(_) | Ret::Par | Ret::ParFlot | Ret::Real80 | Ret::Varios(..), None) => Some("no devuelve nada".into()),
                _ => None,
            },
            (Fin1::Vuelve, FinC::RetornaPar(a, b)) if [*a, *b][..] == observable(f, conv, regs) => None,
            (Fin1::Vuelve, FinC::RetornaVarios(v)) if *v == observable(f, conv, regs) => None,
            (Fin1::Vuelve, FinC::RetornaVarios(v)) => Some(format!("devuelve {v:x?} y era {:x?}", observable(f, conv, regs))),
            (Fin1::Vuelve, FinC::RetornaPar(a, b)) => Some(format!("devuelve {a:x}:{b:x} y era {:x?}", observable(f, conv, regs))),
            (Fin1::NoVuelve | Fin1::Trampa, FinC::Trampa) => None,
            (_, FinC::Indefinido) => Some("el C hace algo que el lenguaje no define (una conversión que no cabe, una división o un desplazamiento)".into()),
            (_, FinC::Trampa) => Some("el C se detiene en una trampa y el original sigue".into()),
            _ => Some(format!("termina de otra forma: {fin2:?}")),
        };
    }
    if mal.is_none() && h.llamadas != llamadas {
        mal = Some(format!("{} llamadas en vez de {}", h.llamadas, llamadas));
    }
    mal
}
fn intentar<'a>(p: &'a dyn Imagen, f: &'a Func, c: &FuncionC, esf: Esfuerzo, estricto: bool, graba: &mut Option<Grabacion>) -> Option<Resultado> {
    let cx = Ctx::nuevo(p, f);
    let (conv, mapa) = (cx.conv, cx.mapa);
    let ps = f.parametros();
    let sregs0 = std::array::from_fn(|k| {
        let r = Reg(k as u8);
        if (conv.es_general(r) || conv.es_vectorial(r) || conv.arq == Arq::M68k && (160..176).contains(&k)) && r != conv.sp && Some(r) != conv.enlace && Some(r) != conv.hilo && !f.valores.iter().any(|x| x.0 == r) { SIN } else { 0 }
    });
    let mut o = Original {
        cx: &cx, ins: FxHashMap::default(), sitios: vec![], por_sitio: FxHashMap::default(), tablas: FxHashMap::default(), destinos: FxHashMap::default(), val: vec![], sim: vec![], or: Origen::default(), sregs: [0; Reg::TOTAL], sregs0,
        som: FxHashMap::default(), leidas: vec![], camino: vec![], saltos: vec![], pasadas: FxHashSet::default(), reg: vec![], fuera: false, pasos: 0, ip: 0, traza: None, forzada: None, pasa: pasa(c),
    };
    // Dirección del canario y palabra en la que está.
    let canario = conv.canario.map(|(_, d)| mapa.hilo.wrapping_add(d) & masc(conv.ptr)).or_else(|| p.canario_global().map(|c| match c { Canario::Dato(d) => d, Canario::Ranura(r) => mapa.importadas.wrapping_add(r) & masc(conv.ptr) }));
    o.or.canario = canario.unwrap_or(0) & !7;
    let mut r = Resultado { dudas: dudas(f), ..Default::default() };
    r.dudas.extend(incoherencias(f, c));
    // Todas las decisiones de la función, se lleguen a ver o no.
    for d in f.instrucciones.keys() {
        let i = o.traduce(*d);
        o.ins.insert(*d, i);
    }
    let sueltos = sueltos(p, conv, c);
    let propios = o.sitios.len();
    let mut casos_tabla: FxHashMap<u32, usize> = FxHashMap::default();
    for b in &f.b {
        if let (FinB::Salto { casos, .. }, Some(s)) = (&b.fin, o.por_sitio.get(&(b.fin_dir, 0, 2))) {
            casos_tabla.insert(*s, casos.len());
        }
    }
    o.or.queda = DESPEJE * 100;
    let conserva: Vec<usize> = conv.guardados.iter().filter(|r| Some(**r) != conv.enlace).map(|r| r.0 as usize).collect();
    let mut busca = Busca::nueva(p, f, esf.semilla, mapa);
    let mut vistas: FxHashSet<u64> = FxHashSet::default();
    let mut corridas = 0u64;
    loop {
        let pendiente = busca.pend.iter().any(|c| !c.is_empty());
        // Los solapes no quitan sitio a las demás entradas.
        let casos = esf.casos + busca.solapadas;
        let bastante = if pendiente { casos * 2 } else { casos };
        // Comparaciones cuyo resultado no se ha notado nunca en alguno de los dos sentidos: se insiste.
        let bastante = if r.validas as u64 >= bastante && (r.validas as u64) < casos * 5 && o.por_sitio.iter().any(|(k, s)| { let s = &o.sitios[*s as usize]; k.2 == 8 && s.visto != 3 || k.2 < 2 && s.visto == 3 && !s.canario && s.falta() != 0 && s.intentos < INTENTOS }) { casos * 5 } else { bastante };
        if r.validas as u64 >= bastante && (r.trabajo >= casos * 250 || r.validas as u64 >= casos * 5) || corridas >= casos * 10 || r.trabajo >= esf.trabajo {
            break;
        }
        let en = busca.siguiente(&o.sitios);
        corridas += !busca.aparte as u64;
        let ini = iniciales(&en, f, conv, &ps);
        let fijas = en.memoria();
        let nueva = || Mem { cx: &cx, en: &en, fijas: &fijas, pal: FxHashMap::default(), huella: 0, relleno: 0 };
        let mut m1 = nueva();
        let args: Vec<u64> = ps.iter().map(|(l, w)| match *l {
            // En el orden mayor, un parámetro de un solo hueco no está al principio de los 8 bytes.
            Lugar::Pila(d) => m1.lee(mapa.pila.wrapping_add_signed(d), if conv.mayor() && *w <= 32 { conv.hueco as u8 } else { 8 }),
            l => ini[conv.registro(l).0 as usize],
        }).collect();
        let mut regs = ini;
        let fin1 = o.correr(&mut regs, &mut m1);
        r.trabajo += o.pasos as u64 + 20;
        r.inacabadas += (fin1 == Fin1::Limite) as u32;
        r.sin_codigo += (fin1 == Fin1::SinCodigo) as u32;
        let fuera = o.fuera;
        let valida = !(fuera && estricto) && !matches!(fin1, Fin1::Limite | Fin1::Falla | Fin1::SinCodigo);
        // Un canario que es un dato corriente, o la ranura que lleva a él, puede quedar al alcance de un puntero, pero
        // ningún programa los cambia.
        let guardados = [p.canario_global().and(canario), match p.canario_global() { Some(Canario::Ranura(r)) => Some(r), _ => None }];
        let valida = valida && guardados.into_iter().flatten().all(|d| m1.lee(d, conv.ptr / 8) == nueva().lee(d, conv.ptr / 8));
        if !valida && busca.aparte { continue }
        if !valida {
            busca.aprender(&en, &mut o, fin1, false);
            continue;
        }
        let mut reg1 = std::mem::take(&mut o.reg);
        let canario = canario.map_or(0, |d| m1.lee(d, conv.ptr / 8));
        // Un argumento deducido puede ser un resto. Si el original, con otra basura en la pila, pasa ahí otra cosa,
        // ese dato no significa nada y no se compara; si pasa lo mismo, la diferencia es de verdad.
        let (mut culpas, mut limpio) = (vec![], None);
        let corre = |reg: &[Registro], pasos: u32| correr_c(c, &args, &ini, canario, nueva(), reg, pasos);
        let mut m2 = corre(&reg1, o.pasos);
        while let (Some((k, sitio)), true) = (m2.culpa, culpas.len() < 8) {
            let valor = |r: &Registro| r.en.iter().chain(&r.fl).nth(sitio).copied();
            let era = valor(&reg1[k]);
            let pasos = o.pasos;
            let resto = (1..=3u64).any(|n| {
                let (mut otra, mut regs_o) = (nueva(), ini);
                otra.relleno = 0x5bd1_e995 * n;
                o.correr(&mut regs_o, &mut otra);
                o.reg.get(k).is_some_and(|r| r.d == reg1[k].d && valor(r) != era)
            });
            culpas.push((k, sitio, resto, pasos));
            if !resto {
                break;
            }
            reg1[k].libres.push(sitio);
            if culpas.len() < 8 {
                m2 = corre(&reg1, o.pasos);
                if m2.culpa.is_none() { limpio = Some(o.pasos) }
            }
        }
        if !culpas.is_empty() {
            // La búsqueda aprende de la ejecución de verdad, no de las repetidas.
            o.correr(&mut ini.clone(), &mut nueva());
            m2 = corre(&reg1, o.pasos);
        }
        let reg1 = Rc::new(reg1);
        let mut mal = difiere(f, conv, fin1, &regs, &m2, reg1.len());
        if mal.is_none() && m1.huella != m2.m.huella {
            let (a, b) = (m1.fuera(), m2.m.fuera());
            mal = Some(format!("memoria distinta: {:x?}", a.iter().filter(|x| !b.contains(x)).chain(b.iter().filter(|x| !a.contains(x))).take(4).collect::<Vec<_>>()));
        }
        if let Some(g) = graba.as_mut().filter(|g| g.bytes <= MAX_GRABADO) {
            g.anade(Caso { en: en.clone(), args: args.clone(), canario, fin: fin1, pasos: o.pasos, huella: m1.huella, regs: de_salida(f, conv).iter().map(|r| regs[r.0 as usize]).collect(), reg: reg1.clone(), culpas, limpio, mal: mal.is_some() });
        }
        if mal.is_none() {
            notados(conv, &ini, &sueltos, &mut r.sin_valor, &|otro| {
                let h = correr_c(c, &args, otro, canario, nueva(), &reg1, o.pasos);
                difiere(f, conv, fin1, &regs, &h, reg1.len()).is_none() && h.m.huella == m1.huella
            });
        }
        if let Some(x) = mal {
            if fuera {
                return None;
            }
            // Si el propio original cambia con otra basura en la pila, el caso no prueba nada.
            let (visto, usa) = (observable(f, conv, &regs), usados(&cx, &reg1));
            let huella = m1.huella;
            let depende = (1..=16u64).any(|n| {
                let (mut otra, mut regs_o) = (nueva(), ini);
                otra.relleno = 0x5bd1_e995 * n;
                let fin3 = o.correr(&mut regs_o, &mut otra);
                fin3 != fin1 || observable(f, conv, &regs_o) != visto || otra.huella != huella || usados(&cx, &o.reg) != usa
            });
            if depende {
                r.indefinidos += 1;
                continue;
            }
            // Se repite el caso anotando lo que hace cada uno, para señalar dónde empieza la diferencia.
            let (mut m3, mut regs_o) = (nueva(), ini);
            o.traza = Some(vec![]);
            o.correr(&mut regs_o, &mut m3);
            let t1 = o.traza.take().unwrap_or_default();
            let mut m4 = Copia { m: nueva(), contra: &reg1, k: 0, mal: None, culpa: None, traza: Some(vec![]) };
            ejecutar(c, &args, &|q| if q == Reg::CANARIO { canario } else { ini[q.0 as usize] }, &mut m4, 100 * o.pasos as u64 + 10_000);
            let donde = separacion(&cx, &t1, &m4.traza.unwrap_or_default());
            r.dif = Some(format!("{x}; {donde} (entrada {corridas}, rdi={:x} rsi={:x} rdx={:x}; fijadas {:x?})", ini[7], ini[6], ini[2], en.fijas.iter().take(8).collect::<Vec<_>>()));
            break;
        }
        if busca.aparte { continue }
        // Si no devuelve intactos los registros que debe, se ha pisado su propia pila: no prueba nada.
        if fin1 == Fin1::Vuelve && conserva.iter().any(|k| regs[*k] != ini[*k]) {
            busca.aprender(&en, &mut o, fin1, false);
            continue;
        }
        r.validas += 1;
        vistas.extend(&o.pasadas);
        busca.aprender(&en, &mut o, fin1, true);
        if matches!(conv.arq, Arq::Sparc(_) | Arq::M68k) { busca.vecinos(&en, &mut o, &mut nueva()) }
        let partida = Partida { ini, fin: fin1, visto: observable(f, conv, &regs), huella: m1.huella, reg: reg1, pasos: o.pasos };
        o.influencias(partida, &nueva, &mut r.trabajo_forzado, esf.casos * 1_000);
    }
    r.cobertura = vistas.len() as f64 / f.instrucciones.len().max(1) as f64;
    let indirectos: FxHashSet<u32> = o.por_sitio.iter().filter(|x| x.0.2 == 2).map(|x| *x.1).collect();
    let (mut hay, mut total) = (0, 0);
    for (k, s) in o.sitios[..propios].iter().enumerate() {
        match casos_tabla.get(&(k as u32)) {
            Some(n) => { total += n; hay += o.tablas.get(&(k as u32)).map_or(0, |t| t.len()).min(*n) }
            None if indirectos.contains(&(k as u32)) => {}
            None => { total += 2; hay += s.visto.count_ones() as usize }
        }
        r.sin_frontera += (s.orden && s.borde & 1 == 0) as u32;
    }
    r.decisiones = if total == 0 { 1.0 } else { hay as f64 / total as f64 };
    for (k, s) in o.sitios[..propios].iter().enumerate() {
        if indirectos.contains(&(k as u32)) {
            if o.destinos.get(&(k as u32)).is_some_and(|t| t.len() > 1 && t.values().any(|n| !n.0)) {
                r.sin_efecto.push((s.dir, SinEfecto::Ninguno));
            }
        } else if s.visto == 3 && !s.canario {
            if s.nota & (NOTA_SI | NOTA_NO) == 0 {
                r.sin_efecto.push((s.dir, SinEfecto::Ninguno));
            } else if s.falta() != 0 {
                r.sin_efecto.push((s.dir, SinEfecto::Frontera));
            }
        }
    }
    for s in o.sitios[..propios].iter().filter(|s| s.visto != 0 && s.visto != 3) {
        r.sin_ver.push((s.dir, s.visto == 2));
    }
    r.solo_canario = solo_canario(&o, propios, &vistas, &casos_tabla);
    Some(r)
}
/// ¿Falta solo la salida de las comprobaciones del canario, que lleva a una llamada que no vuelve?
fn solo_canario(o: &Original, propios: usize, vistas: &FxHashSet<u64>, tablas: &FxHashMap<u32, usize>) -> bool {
    let ss = &o.sitios[..propios];
    let tabla = |k: usize| tablas.get(&(k as u32)).is_none_or(|n| o.tablas.get(&(k as u32)).map_or(0, |t| t.len()) >= *n);
    let indirecto: FxHashSet<u32> = o.por_sitio.iter().filter(|x| x.0.2 == 2).map(|x| *x.1).collect();
    if !ss.iter().any(|s| s.canario) || !(0..propios).all(|k| if indirecto.contains(&(k as u32)) { tabla(k) } else { ss[k].visto == 3 || ss[k].canario }) {
        return false;
    }
    let mut aviso: FxHashSet<u64> = FxHashSet::default();
    for s in ss.iter().filter(|s| s.canario) {
        let Some(Some(i)) = o.ins.get(&s.dir) else { return false };
        let Some(FinL::Rama { si, no, .. }) = i.pasos.last().map(|q| q.fin) else { return false };
        let mut d = if s.visto == 2 { si.0 } else { no.0 };
        for _ in 0..4 {
            let Some(Some(i)) = o.ins.get(&d) else { return false };
            aviso.insert(d);
            match i.pasos[0].fin {
                FinL::Sigue(x) if x.1 == 0 => d = x.0,
                _ => break,
            }
        }
    }
    o.cx.f.instrucciones.keys().all(|d| vistas.contains(d) || aviso.contains(d))
}
/// Argumentos que el C da a cada llamada, por instrucción.
fn pasa(c: &FuncionC) -> FxHashMap<u64, Vec<(bool, u8)>> {
    let mut r = FxHashMap::default();
    let mut pend: Vec<&S> = c.cuerpo.iter().collect();
    while let Some(s) = pend.pop() {
        match s {
            S::Llama { args, dir, .. } => { r.insert(*dir, args.iter().map(|a| { let t = tipo(a); (matches!(t, Ty::F(_)), t.bits()) }).collect()); }
            S::Si(_, a, b) => pend.extend(a.iter().chain(b)),
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) | S::Para(_, _, _, a) => pend.extend(a),
            S::Conmuta(_, cs, d) => pend.extend(cs.iter().flat_map(|c| &c.1).chain(d)),
            _ => {}
        }
    }
    r
}
/// Valores de los argumentos que van en registros a una función sin firma.
fn pasados(conv: &Convenio, args: Option<&Vec<(bool, u8)>>, r: &Registro) -> Vec<u64> {
    let (mut i, mut j) = (0, 0);
    args.into_iter().flatten().enumerate().filter_map(|(n, (flot, w))| {
        let k = if conv.comunes { n } else if *flot { j += 1; j - 1 } else { i += 1; i - 1 };
        let v = if *flot { r.fl.get(k).filter(|_| k < conv.flotantes.len()) } else { r.en.get(k).filter(|_| k < conv.fijos) };
        v.map(|v| v & masc(*w))
    }).collect()
}
/// Resultado entero completo.
fn devuelto(conv: &Convenio, r: &Banco, w: u8) -> u64 {
    let (e, s) = (r[conv.ent.0 as usize], r[conv.seg.0 as usize]);
    let v = if conv.ptr != 32 { e } else if conv.mayor() && w > 32 { e << 32 | s & masc(32) } else { e & masc(32) | s << 32 };
    v & masc(w)
}
/// Resultado real de `w` bits, según lo que hay en su registro.
fn real(conv: &Convenio, v: u64, w: u8) -> u64 {
    if w == 32 && conv.real_alto() { v >> 32 } else { v & masc(w) }
}
fn observable(f: &Func, conv: &Convenio, r: &Banco) -> Vec<u64> {
    let (a, b) = match f.ret {
        Ret::Varios(e, f) => return conv.resultados((e, f)).map(|q| r[q.0 as usize]).collect(),
        Ret::Entero(w) => (devuelto(conv, r, w), 0),
        Ret::Par => (r[conv.ent.0 as usize], r[conv.seg.0 as usize]),
        Ret::ParFlot => (r[conv.flot.unwrap_or(conv.ent).0 as usize], r[conv.segundo(f.ret).0 as usize]),
        Ret::Real80 => (r[Reg::st(0, false).0 as usize], r[Reg::st(0, true).0 as usize]),
        Ret::Flotante(_) if conv.flot.is_none() => (r[Reg::st(0, false).0 as usize], r[Reg::st(0, true).0 as usize]),
        Ret::Flotante(w) => (real(conv, conv.flot.map_or(0, |q| r[q.0 as usize]), w), 0),
        _ => (0, 0),
    };
    vec![a, b]
}
fn usados(cx: &Ctx, r: &[Registro]) -> Vec<(u64, u64, Option<Vec<u64>>)> {
    r.iter().map(|c| (c.d, c.huella, cx.firma(c.d).map(|f| f.params.iter().filter(|q| q.1 > 0).map(|(l, w)| masc(*w) & match *l {
        Lugar::Entero(i) => c.en[i as usize],
        Lugar::Flotante(i) => c.fl[i as usize],
        Lugar::Pila(o) => en_pila(cx.p.convenio_de(c.d), &c.fl, o, *w).unwrap_or(0),
    }).chain(c.marco.iter().map(|x| x.1)).collect()))).collect()
}

// ---- Búsqueda de entradas ----

/// Lo que persigue una entrada propuesta: un sitio y, en él, una salida (0 y 1), una distancia entre
/// lo comparado (2 en adelante) o nada en particular.
type Meta = (u32, u8);
const OTRA: Meta = (u32::MAX, 0);
struct Busca {
    mapa: &'static Mapa,
    semilla: u64,
    n: u64,
    /// Propuestas por orden de interés: decisiones sin ver, bucles que no acaban, fronteras.
    pend: [VecDeque<(Meta, Entrada)>; 3],
    /// Solapes entre punteros, aparte para que las demás no los dejen fuera: primero, el más importante de cada camino.
    solapes: [VecDeque<Entrada>; 8],
    /// Cuántos se han probado.
    solapadas: u64,
    /// Propuestas hechas con el vecino de un elemento comparado.
    vecinas: u8,
    /// Por meta: propuestas en espera y propuestas ya gastadas.
    cuenta: FxHashMap<Meta, (u8, u8)>,
    hechas: FxHashSet<u64>,
    /// Entradas válidas y las celdas que leyó cada una.
    buenas: Vec<Vec<(Entrada, Vec<(Celda, u64, u8)>)>>,
    /// Entradas con los punteros en la otra mitad de la memoria, una por camino. Van aparte: ni cuentan ni se aprende de ellas.
    volteadas: VecDeque<Entrada>,
    aparte: bool,
    /// Camino recorrido (qué decisiones y en qué sentido) y su sitio en `buenas`.
    caminos: FxHashMap<u64, usize>,
    dic: Vec<u64>,
    azar: Azar,
}
impl Busca {
    fn nueva(p: &dyn Imagen, f: &Func, semilla: u64, mapa: &'static Mapa) -> Busca {
        let mut dic: Vec<u64> = f.instrucciones.values().flat_map(|i| match i {
            Instr::Fija(d, _, n) if f.conv.arq == Arq::M68k => p.codigo(*d).map_or(vec![], |b| crate::m68k::constantes(b, *n)),
            _ => constantes(i, f.conv.arq),
        }).collect();
        dic.sort_unstable();
        dic.dedup();
        dic.truncate(256);
        dic.extend([0, 1, u64::MAX, 0x7fff_ffff, 0x8000_0000, 1 << 63, 0xffff_ffff]);
        Busca { mapa, semilla, n: 0, pend: Default::default(), solapes: Default::default(), solapadas: 0, vecinas: 0, cuenta: FxHashMap::default(), hechas: FxHashSet::default(), buenas: vec![], volteadas: Default::default(), aparte: false, caminos: FxHashMap::default(), dic, azar: Azar(mez(f.dir ^ semilla << 32)) }
    }
    fn cabe(&self, m: Meta, max: u8) -> bool {
        self.cuenta.get(&m).is_none_or(|c| c.0 < 3 && c.0 + c.1 < max)
    }
    /// Saca la propuesta cuya meta se ha intentado menos; las ya cumplidas se tiran.
    fn saca(&mut self, sitios: &[Sitio]) -> Option<Entrada> {
        for (i, c) in self.pend.iter_mut().enumerate() {
            c.retain(|(m, _)| {
                let hecha = *m != OTRA && sitios.get(m.0 as usize).is_some_and(|s| if m.1 < 2 { s.visto >> m.1 & 1 == 1 } else { s.borde >> (m.1 - 2) & 1 == 1 && !(m.1 == 2 && s.pendiente()) });
                if hecha {
                    self.cuenta.entry(*m).or_default().0 -= 1;
                }
                !hecha
            });
            // En igualdad, la última de las decisiones, que suele estar más adentro.
            let k = (0..c.len()).min_by_key(|k| (self.cuenta.get(&c[*k].0).map_or(0, |c| c.1), if i == 0 { c.len() - k } else { *k }));
            if let Some((m, e)) = k.and_then(|k| c.remove(k)) {
                if m != OTRA {
                    let c = self.cuenta.entry(m).or_default();
                    *c = (c.0 - 1, c.1 + 1);
                }
                return Some(e);
            }
        }
        None
    }
    fn siguiente(&mut self, sitios: &[Sitio]) -> Entrada {
        let volteada = self.volteadas.pop_front();
        self.aparte = volteada.is_some();
        if let Some(e) = volteada { return e }
        self.n += 1;
        if self.n > 6 && self.n % 4 == 1 && let Some(e) = self.solapes.iter_mut().find_map(|c| c.pop_front()) {
            self.solapadas += 1;
            return e;
        }
        // Una de cada tres es nueva, para no quedarse alrededor de las primeras.
        if self.n > 6 && self.n % 3 != 0 {
            if let Some(e) = self.saca(sitios) {
                return e;
            }
        }
        if self.n > 6 && !self.buenas.is_empty() && self.n % 9 != 0 {
            return self.variar();
        }
        Entrada { s: mez(self.n ^ self.semilla << 40).wrapping_mul(2) & !0x8 | (self.n & 1) << 3, fijas: vec![] }
    }
    /// Cambia algunos de los datos que una entrada válida llegó a leer.
    fn variar(&mut self) -> Entrada {
        let k = (self.azar.sig() % self.buenas.len() as u64) as usize;
        // Primero el camino y después la entrada, para no olvidar los poco frecuentes.
        let n = (self.azar.sig() % self.buenas[k].len() as u64) as usize;
        let (e, celdas) = &self.buenas[k][n];
        let mut nuevas = vec![];
        if self.azar.sig() % 4 == 0 {
            // Los mismos argumentos, y lo que ya estaba fijado, con el resto de la memoria renovada.
            nuevas.extend(celdas.iter().filter(|c| matches!(c.0, Celda::Reg(_))).map(|(c, v, _)| (*c, *v)));
            let mut n = e.con(&nuevas);
            n.s = self.azar.sig().wrapping_mul(2) & !0x8 | e.s & 0x8;
            return n;
        }
        if self.azar.sig() % 3 == 0 {
            // Cadenas: se cambia un solo carácter por otro de los que busca el código, o por uno vecino.
            if let Some((c, v, _)) = celdas.iter().filter(|c| matches!(c.0, Celda::Mem(_))).nth(self.azar.sig() as usize % 8) {
                let (z, x) = (self.azar.sig(), self.azar.uno(&self.dic));
                let o = 8 * (z & 7);
                if z >> 24 & 1 == 1 {
                    // El principio se conserva y lo que sigue es texto nuevo.
                    let mut w = *v & masc(o as u8);
                    for i in o / 8..8 {
                        let y = self.azar.sig();
                        let b = match y & 3 { 0 => self.azar.uno(&self.dic) & 0xff, 1 => 97 + (y >> 8) % 26, _ => 48 + (y >> 8) % 10 };
                        w |= b << (8 * i);
                    }
                    return e.con(&[(*c, if o == 0 { w } else { v & masc(o as u8) | w })]);
                }
                let b = match z >> 8 & 3 { 0 | 1 => x, 2 => v >> o ^ 1 << (z >> 16 & 7), _ => (z >> 16) % 10 + 48 };
                return e.con(&[(*c, v & !(0xff << o) | (b & 0xff) << o)]);
            }
        }
        if !celdas.is_empty() {
            for _ in 0..1 + self.azar.sig() % 3 {
                let (c, v, fl) = self.azar.uno(celdas);
                let z = self.azar.sig();
                let mapa = self.mapa;
                let puntero = |v: u64| (mapa.monton..mapa.monton + 0x2_0000).contains(&v);
                // Con punteros de 32 bits, una palabra de memoria son dos datos: se cambia uno.
                let mitad = (mapa.w == 32 && fl != 64 && matches!(c, Celda::Mem(_))).then_some(32 * (self.azar.sig() & 1));
                let entera = v;
                let v = mitad.map_or(v, |o| v >> o & masc(32));
                let x = if fl > 0 && z % 4 != 0 {
                    if z % 2 == 0 { especial(z >> 8, fl) } else if fl == 32 { ((z >> 8) as i16 as f32 / 16.0).to_bits() as u64 } else { ((z >> 8) as i32 as f64 / 256.0).to_bits() }
                } else if puntero(v) && z % 8 != 0 {
                    // Sigue siendo un puntero; a veces, a lo mismo que otro.
                    match z >> 8 & 3 { 0 => self.azar.uno(celdas).1, 1 => v.wrapping_add_signed((z >> 16 & 7) as i64 * 8 - 24), _ => mapa.puntero(z >> 16) }
                } else {
                    match z >> 8 & 7 {
                        0 => self.azar.uno(&self.dic),
                        1 => v.wrapping_add(1),
                        2 => v.wrapping_sub(1),
                        3 => v ^ 1 << (z >> 16 & 63),
                        4 => (z >> 16 & 0x1f).wrapping_sub(8),
                        5 => self.azar.uno(celdas).1,
                        6 => if z >> 16 & 1 == 0 { v & !0xffff_ffff | z >> 32 } else { v & 0xff | z & !0xff },
                        _ => z,
                    }
                };
                nuevas.push((c, mitad.map_or(x, |o| entera & !(masc(32) << o) | (x & masc(32)) << o)));
            }
        }
        e.con(&nuevas)
    }
    fn proponer(&mut self, cola: usize, m: Meta, e: &Entrada, nuevas: &[(Celda, u64)]) {
        if nuevas.is_empty() || e.fijas.len() > 400 || self.pend[cola].len() > 400 {
            return;
        }
        let e = e.con(nuevas);
        if self.hechas.insert(e.huella()) {
            self.pend[cola].push_back((m, e));
            if m != OTRA {
                self.cuenta.entry(m).or_default().0 += 1;
            }
        }
    }
    /// Propone entradas que igualen, o casi, los dos lados de cada comparación.
    fn fronteras(&mut self, e: &Entrada, o: &mut Original, sitio: u32, cmps: &[(u32, B, Oper, Oper, u8)], previas: &[(u32, bool)], valida: bool) {
        for &(_, op, a, b, w) in cmps {
            let dif = a.1.wrapping_sub(b.1) & masc(w);
            let flot = matches!(op, B::FLt | B::FEq);
            let s = &mut o.sitios[sitio as usize];
            if matches!(op, B::Ult | B::Slt | B::FLt) { s.orden = true }
            for (k, d) in DISTANCIAS.iter().enumerate() {
                if d & masc(w) == 0 && *d != 0 || flot && k > 0 {
                    s.borde |= 1 << k;
                } else if valida && dif == d & masc(w) {
                    s.borde |= 1 << k;
                }
                if s.borde >> k & 1 == 1 && !(k == 0 && s.pendiente()) || !self.cabe((sitio, 2 + k as u8), if k == 0 { 24 } else { 4 }) {
                    continue;
                }
                for (z, t) in [(a, b.1.wrapping_add(*d)), (b, a.1.wrapping_sub(*d))] {
                    if z.0 != 0 {
                        let x = o.or.alcanzar(z.0, t & masc(w), previas, &mut self.azar, 8);
                        self.proponer(2, (sitio, 2 + k as u8), e, &x);
                    }
                }
            }
        }
    }
    /// Buscar un valor en una tabla: que sea el elemento anterior al primero que se lee o el siguiente al último, que es lo
    /// único que delata una vuelta de más.
    fn vecinos(&mut self, e: &Entrada, o: &mut Original, m: &mut Mem) {
        let ultimas: FxHashMap<u32, u32> = o.camino.iter().filter(|p| p.nodo != 0).map(|p| (p.sitio, p.nodo)).collect();
        let mut primeras: FxHashSet<u32> = FxHashSet::default();
        let casos: Vec<(u32, bool)> = o.camino.iter().filter(|p| p.nodo != 0).filter_map(|p| {
            let (ini, fin) = (primeras.insert(p.sitio), ultimas[&p.sitio] == p.nodo);
            // Una sola vuelta no es una búsqueda.
            (ini != fin).then_some((p.nodo, fin))
        }).collect();
        let mut cmps = vec![];
        for (nodo, fin) in casos {
            cmps.clear();
            o.or.comparaciones(nodo, &mut cmps);
            for &(_, op, a, b, w) in &cmps {
                if !matches!(op, B::Eq | B::Sub) || !matches!(w, 8 | 16 | 32 | 64) { continue }
                for (x, y) in [(a, b), (b, a)] {
                    let (Some(d), true) = (o.or.leido_en(x.0, w, o.cx.conv.mayor()), y.0 != 0 && self.vecinas < 24) else { continue };
                    let n = w / 8;
                    let v = m.lee(if fin { d.wrapping_add(n.into()) } else { d.wrapping_sub(n.into()) }, n);
                    let q = o.or.alcanzar(y.0, v, &[], &mut self.azar, 4);
                    self.vecinas += !q.is_empty() as u8;
                    self.proponer(2, OTRA, e, &q);
                }
            }
        }
    }
    /// Anota lo que ha enseñado una ejecución y propone entradas que vayan por donde aún no se ha ido.
    fn aprender(&mut self, e: &Entrada, o: &mut Original, fin: Fin1, valida: bool) {
        o.or.queda_ahora = DESPEJE;
        let mut cmps = vec![];
        let mut previas: Vec<(u32, bool)> = vec![];
        if valida {
            for p in &o.camino {
                let s = &mut o.sitios[p.sitio as usize];
                s.visto |= if p.si { 1 } else { 2 };
            }
            for (s, d, ..) in &o.saltos {
                o.tablas.entry(*s).or_default().insert(*d);
            }
        }
        let mut veces: FxHashMap<u32, u32> = FxHashMap::default();
        let camino = std::mem::take(&mut o.camino);
        // También la última vuelta de cada bucle: el último elemento de una tabla solo se ve ahí.
        let ultimas: FxHashMap<u32, usize> = camino.iter().enumerate().map(|(i, p)| (p.sitio, i)).collect();
        for (i, p) in camino.iter().enumerate() {
            let n = veces.entry(p.sitio).or_default();
            *n += 1;
            let n = *n;
            if p.nodo == 0 {
                continue;
            }
            previas.push((p.nodo, p.si));
            let ultima = n > 4 && ultimas.get(&p.sitio) == Some(&i) && !o.sitios[p.sitio as usize].orden;
            if n > 4 && !ultima {
                continue;
            }
            let previas = &previas[..previas.len() - 1];
            let previas = &previas[previas.len().saturating_sub(200)..];
            if ultima {
                // Con cuenta propia: haberla igualado en otra vuelta no dice nada de esta.
                let s = &o.sitios[p.sitio as usize];
                let s = o.sitio(s.dir, p.sitio as u16, 12);
                cmps.clear();
                o.or.comparaciones(p.nodo, &mut cmps);
                self.fronteras(e, o, s, &cmps, previas, valida);
                continue;
            }
            // Salida 0: que se cumpla; 1: que no.
            let otra = (p.sitio, p.si as u8);
            if o.sitios[p.sitio as usize].visto != 3 && o.or.es_canario(p.nodo) {
                o.sitios[p.sitio as usize].canario = true;
            }
            let s = o.sitios[p.sitio as usize];
            // La otra salida, si nunca se ha visto en una ejecución comparada.
            if !s.canario && s.visto & (if p.si { 2 } else { 1 }) == 0 {
                for _ in 0..2 {
                    if !self.cabe(otra, 40) {
                        break;
                    }
                    let x = o.or.alcanzar(p.nodo, !p.si as u64, previas, &mut self.azar, 24);
                    self.proponer(0, otra, e, &x);
                }
            }
            // Fronteras: los dos lados de la comparación iguales, o a uno de distancia.
            if (s.borde != 0xff || s.pendiente()) && !s.canario {
                cmps.clear();
                o.or.comparaciones(p.nodo, &mut cmps);
                self.fronteras(e, o, p.sitio, &cmps, previas, valida);
            }
            // Bucle que no acaba: salir en una de las primeras vueltas.
            if fin == Fin1::Limite {
                for _ in 0..2 {
                    let x = o.or.alcanzar(p.nodo, !p.si as u64, previas, &mut self.azar, 8);
                    self.proponer(1, OTRA, e, &x);
                }
            }
        }
        o.camino = camino;
        // Primera vez que se pasa por cada decisión: un bucle de cero vueltas es otro camino.
        let mut primera: FxHashSet<u32> = FxHashSet::default();
        for i in 0..o.camino.len().min(400) {
            let p = o.camino[i];
            if p.nodo == 0 || !primera.insert(p.sitio) || o.sitios[p.sitio as usize].canario {
                continue;
            }
            let (d, k) = (o.sitios[p.sitio as usize].dir, p.sitio as u16);
            let s = o.sitio(d, k, 4);
            if valida {
                o.sitios[s as usize].visto |= if p.si { 1 } else { 2 };
            }
            let otra = (s, p.si as u8);
            if o.sitios[s as usize].visto >> otra.1 & 1 == 0 && self.cabe(otra, 6) {
                let previas: Vec<_> = o.camino[..i].iter().filter(|p| p.nodo != 0).map(|p| (p.nodo, p.si)).collect();
                let x = o.or.alcanzar(p.nodo, !p.si as u64, &previas, &mut self.azar, 16);
                self.proponer(2, otra, e, &x);
            }
        }
        // Cada decisión según lo que se decidió justo antes: el signo seguido de un dígito, por ejemplo.
        let mut hechos: FxHashSet<u32> = FxHashSet::default();
        for i in 1..o.camino.len().min(200) {
            let (a, p) = (o.camino[i - 1], o.camino[i]);
            if p.nodo == 0 || a.sitio == p.sitio || o.sitios[p.sitio as usize].canario {
                continue;
            }
            let s = o.sitio(o.sitios[p.sitio as usize].dir ^ mez((a.sitio as u64) << 1 | a.si as u64), p.sitio as u16, 6);
            if valida {
                o.sitios[s as usize].visto |= if p.si { 1 } else { 2 };
            }
            let otra = (s, p.si as u8);
            if hechos.insert(s) && o.sitios[s as usize].visto >> otra.1 & 1 == 0 && self.cabe(otra, 4) {
                let previas: Vec<_> = o.camino[..i].iter().filter(|p| p.nodo != 0).map(|p| (p.nodo, p.si)).collect();
                let x = o.or.alcanzar(p.nodo, !p.si as u64, &previas, &mut self.azar, 12);
                self.proponer(2, otra, e, &x);
            }
        }
        // Comparaciones que no deciden un salto: también se quieren ver sus dos resultados y su frontera.
        let mut veces: FxHashMap<u32, u32> = FxHashMap::default();
        for k in o.or.sin_salto() {
            let n = o.or.n[k as usize];
            let So::Bin(op, a, b) = n.op else { continue };
            let s = o.sitio(n.de.0, n.de.1, 3);
            let c = veces.entry(s).or_default();
            *c += 1;
            if *c > 3 {
                continue;
            }
            if n.w == 1 {
                if valida {
                    o.sitios[s as usize].visto |= if n.v == 1 { 1 } else { 2 };
                }
                let otra = (s, n.v as u8);
                if o.sitios[s as usize].visto >> otra.1 & 1 == 0 && self.cabe(otra, 12) {
                    let x = o.or.alcanzar(k, n.v ^ 1, &previas, &mut self.azar, 12);
                    self.proponer(2, otra, e, &x);
                }
            }
            // En PowerPC cargar y guardar un `float` conserva el signo y la carga de un NaN, y el C lo escribe bit a bit.
            if op == B::FDesord && n.wa == 64 && a.0 == b.0 && a.0 != 0 && matches!(o.cx.conv.arq, Arq::Ppc(_)) {
                for (i, t) in [u64::MAX, 0x7ff0_0000_2000_0000, 0xfff5_5555_5555_5555].into_iter().enumerate() {
                    let meta = (o.sitio(n.de.0, n.de.1, 9 + i as u8), 0);
                    if valida && a.1 == t && o.or.influye(k) {
                        o.sitios[meta.0 as usize].visto |= 1;
                    }
                    if o.sitios[meta.0 as usize].visto == 0 && self.cabe(meta, 16) {
                        let x = o.or.alcanzar(a.0, t, &previas, &mut self.azar, 8);
                        self.proponer(2, meta, e, &x);
                    }
                }
            }
            // No basta con verla en los dos sentidos: su resultado tiene que llegar a notarse. En un máximo
            // hecho por carriles solo se nota el carril que gana.
            if n.w == 1 && matches!(op, B::Ult | B::Slt | B::Eq) {
                let q = o.sitio(n.de.0, n.de.1, 8);
                let lado = (n.v == 0) as u8;
                if o.sitios[q as usize].visto >> lado & 1 == 0 {
                    if valida && o.or.influye(k) {
                        o.sitios[q as usize].visto |= 1 << lado;
                    }
                }
                for (x, lado) in [(a, 0u8), (b, 1)] {
                    if x.0 != 0 && o.sitios[q as usize].visto != 3 && self.cabe((q, lado), 10) {
                        // Un valor extremo en un operando es el que más lejos llega.
                        let z = self.azar.sig();
                        let m = masc(n.wa) >> (op == B::Slt) as u8;
                        let t = if z & 1 == 0 { m - (z >> 8 & m) / 64 } else { (m - (z >> 8 & m) / 64) ^ masc(n.wa) };
                        let x = o.or.alcanzar(x.0, t, &previas, &mut self.azar, 8);
                        self.proponer(2, (q, lado), e, &x);
                    }
                }
            }
            if *c == 1 && (a.0 == 0 || b.0 == 0) && n.w == 1 {
                // Contra el valor inicial de un máximo, un mínimo o un acumulador: solo en la primera pasada.
                let q = o.sitio(n.de.0, n.de.1, 7);
                self.fronteras(e, o, q, &[(k, op, a, b, n.wa)], &previas, valida);
            }
            if o.sitios[s as usize].borde != 0xff && op != B::FDesord {
                let op = if n.w == 1 { op } else { B::FLt };
                self.fronteras(e, o, s, &[(k, op, a, b, n.wa)], &previas, valida);
            }
        }
        // Dos igualdades a la vez, como el mínimo entre -1 en una división: al azar no coinciden nunca.
        let mut veces: FxHashMap<u32, u32> = FxHashMap::default();
        for k in 1..o.or.n.len() {
            let n = o.or.n[k];
            let So::Bin(B::And, a, b) = n.op else { continue };
            if n.w != 1 || ![a, b].iter().all(|x| matches!(o.or.n[x.0 as usize].op, So::Bin(B::Eq, ..)) && x.0 != 0) {
                continue;
            }
            let s = o.sitio(n.de.0, n.de.1, 9);
            if valida && n.v == 1 {
                o.sitios[s as usize].visto |= 1;
            }
            let c = veces.entry(s).or_default();
            *c += 1;
            if *c <= 2 && o.sitios[s as usize].visto & 1 == 0 && self.cabe((s, 0), 12) {
                let x = o.or.alcanzar(k as u32, 1, &previas, &mut self.azar, 16);
                self.proponer(1, (s, 0), e, &x);
            }
        }
        // Divisiones por constante hechas multiplicando: dividendos en los que el cociente está a punto de cambiar.
        let mut veces: FxHashMap<u32, u32> = FxHashMap::default();
        for k in 1..o.or.n.len() {
            let n = o.or.n[k];
            let So::Bin(op @ (B::Mul | B::MulHU | B::MulHS), a, b) = n.op else { continue };
            let (x, m) = if b.0 == 0 { (a.0, b.1) } else if a.0 == 0 { (b.0, a.1) } else { continue };
            if x == 0 || m.count_ones() < 3 {
                continue;
            }
            let baja = o.or.n[k + 1..].iter().take(80).filter_map(|s| match s.op {
                // Desplazarlo casi todo es sacar el signo; un bit menos, calcular el acarreo.
                So::Bin(B::Shr | B::Sar, y, (0, d)) if y.0 == k as u32 && d + 2 < s.wa as u64 => Some(d as u32),
                _ => None,
            }).max();
            let alta = if op == B::Mul { 0 } else { n.wa as u32 };
            if alta == 0 && baja.is_none() {
                continue;
            }
            let s = o.sitio(n.de.0, n.de.1, 5);
            let c = veces.entry(s).or_default();
            *c += 1;
            if *c > 2 {
                continue;
            }
            let d = alta + baja.unwrap_or(0);
            let max = (masc(n.wa) >> (op == B::MulHS) as u8) as u128;
            let max = if alta == 0 { max.min(masc(n.w) as u128 / m as u128) } else { max };
            let m = (m & masc(n.wa)) as u128;
            // Un multiplicador con el bit alto puesto es, en la forma con signo, m - 2^w más una suma: vale igual para la frontera.
            let tope = (max * m) >> d.min(127);
            for lado in 0..2u8 {
                if tope == 0 || !self.cabe((s, 2 + lado), 6) {
                    continue;
                }
                let z = self.azar.sig();
                // Cocientes grandes las más de las veces: ahí se nota un multiplicador inexacto.
                let q = 1 + (z >> 8) as u128 % tope;
                let q = if z & 3 == 0 { 1 + (q >> (z >> 2 & 31)) } else { q };
                let justo = (q << d.min(127)).div_ceil(m);
                let v = if lado == 0 { justo } else { justo - 1 } as u64;
                let x = o.or.alcanzar(x, v, &previas, &mut self.azar, 8);
                self.proponer(2, (s, 2 + lado), e, &x);
            }
        }
        // Casos de una tabla de saltos: las entradas vecinas a las ya vistas.
        for k in 0..o.saltos.len().min(8) {
            let (s, d, nodo, n, _) = o.saltos[k];
            for x in [d.wrapping_add(n as u64), d.wrapping_sub(n as u64)] {
                if o.tablas.get(&s).is_some_and(|t| t.contains(&x)) {
                    continue;
                }
                if nodo != 0 {
                    let x = o.or.alcanzar(nodo, x, &previas, &mut self.azar, 12);
                    self.proponer(0, OTRA, e, &x);
                }
            }
        }
        if !valida {
            return;
        }
        let mut h: Vec<_> = o.camino.iter().map(|p| (p.sitio, p.si)).collect();
        h.sort_unstable();
        h.dedup();
        let mut z = FxHasher::default();
        h.hash(&mut z);
        // En SPARC, la ventana de quien llama: `save` la guarda entera, y probar valores en ella no enseña nada.
        let sparc = matches!(o.cx.conv.arq, Arq::Sparc(_));
        let ajeno = |c: &Celda| sparc && matches!(c, Celda::Reg(80..96));
        let k = *self.caminos.entry(z.finish()).or_insert(self.buenas.len());
        if k == self.buenas.len() {
            if k >= 256 {
                return;
            }
            self.buenas.push(vec![]);
            // Cada argumento, en sus valores más señalados.
            if k == 0 {
                let regs: Vec<_> = o.or.orden.iter().filter(|c| matches!(c.0, Celda::Reg(_)) && !ajeno(&c.0)).take(6).copied().collect();
                for (c, v) in regs {
                    for x in [0, 1, u64::MAX] {
                        if x != v { self.proponer(2, OTRA, e, &[(c, x)]) }
                    }
                }
            }
            // Punteros distintos que apuntan a lo mismo, o casi.
            let ac = std::mem::take(&mut o.or.accesos);
            // Aparte, los que cambian el orden de accesos seguidos: con otra memoria también, que con una sola puede no notarse.
            let regs: Vec<_> = o.or.orden.iter().filter(|c| matches!(c.0, Celda::Reg(_))).copied().collect();
            for (n, (q, d)) in o.or.solapes().into_iter().take(6).enumerate() {
                let x = o.or.alcanzar(q, d, &previas, &mut self.azar, 6);
                if x.is_empty() { continue }
                let igual = e.con(&x);
                let mut otra = e.con(&regs).con(&x);
                otra.s = self.azar.sig().wrapping_mul(2) & !0x8 | e.s & 0x8;
                for (m, e) in [igual, otra].into_iter().enumerate() {
                    if self.hechas.insert(e.huella()) { self.solapes[n + 2 * m].push_back(e) }
                }
            }
            for (i, a) in ac.iter().enumerate() {
                for b in ac.iter().skip(i + 1).filter(|b| (a.2 || b.2) && a.0 != b.0) {
                    for d in [0u64, 1, u64::MAX, 4] {
                        let x = o.or.alcanzar(b.0, a.1.wrapping_add(d), &[], &mut self.azar, 2);
                        self.proponer(2, OTRA, e, &x);
                    }
                }
            }
        }
        if self.buenas[k].len() < 8 {
            let c: Vec<_> = o.or.orden.iter().filter(|c| c.0 != Celda::Mem(o.or.canario) && !ajeno(&c.0)).take(64).map(|(c, v)| (*c, *v, o.or.flot.get(c).copied().unwrap_or(0))).collect();
            if self.mapa.w == 32 && self.buenas[k].is_empty() && k < 64 { self.volteadas.extend(voltea(e, &c)) }
            self.buenas[k].push((e.clone(), c));
        }
    }
}
/// Constantes del código máquina: inmediatos y desplazamientos, y sus vecinas.
fn constantes(i: &Instr, arq: Arq) -> Vec<u64> {
    use iced_x86::OpKind as K;
    let mut v = vec![];
    let mut pon = |x: u64| v.extend([x, x.wrapping_add(1), x.wrapping_sub(1)]);
    match i {
        Instr::X86(i) => for k in 0..i.op_count() {
            if matches!(i.op_kind(k), K::Immediate8 | K::Immediate16 | K::Immediate32 | K::Immediate64 | K::Immediate8to16 | K::Immediate8to32 | K::Immediate8to64 | K::Immediate32to64) {
                pon(i.immediate(k));
            }
        },
        // ARM64: suma, resta y comparación con inmediato, y MOVZ, MOVN o MOVK.
        Instr::Fija(_, w, n) if matches!(arq, Arq::Riscv64 | Arq::Riscv32) => {
            // Los inmediatos de 12 bits y el de LUI.
            let w = if *n == 4 { Some(*w) } else { crate::riscv::expande(*w, arq == Arq::Riscv64) };
            match w.map(|w| (w & 0x7f, w)) {
                Some((0x13 | 0x1b, w)) => pon((w as i32 >> 20) as u64),
                Some((0x37, w)) => pon((w & 0xffff_f000) as i32 as u64),
                _ => {}
            }
        }
        // Inmediatos de las operaciones con datos y MOVW.
        Instr::Fija(d, w, 4) if arq == Arq::Arm32 && d & 1 == 0 => {
            if w >> 25 & 7 == 1 { pon(if w >> 23 & 3 == 2 && w >> 20 & 1 == 0 { (w >> 4 & 0xf000 | w & 0xfff) as u64 } else { (w & 0xff).rotate_right(2 * (w >> 8 & 15)) as u64 }) }
        }
        Instr::Fija(_, w, n) if arq == Arq::Arm32 => match (n, w >> 27) {
            (2, 4..=7) => pon((w & 0xff) as u64),
            (2, 3) if w >> 10 & 1 == 1 => pon((w >> 6 & 7) as u64),
            (4, 0x1e) if w >> 15 & 1 == 0 => {
                let i = w >> 15 & 0x800 | w >> 4 & 0x700 | w & 0xff;
                pon(if w >> 25 & 1 == 1 { if w >> 22 & 1 == 1 { (w >> 4 & 0xf000 | i) as u64 } else { i as u64 } } else { crate::arm32::expande(i) as u64 });
            }
            _ => {}
        },
        // Inmediatos de las operaciones enteras y LUI.
        Instr::Fija(_, w, _) if matches!(arq, Arq::Mips(_)) => match w >> 26 {
            8..=11 | 0x18 | 0x19 => pon(*w as i16 as u64),
            12..=14 => pon((w & 0xffff) as u64),
            15 => pon((w << 16) as i32 as u64),
            _ => {}
        },
        // ADDI, ADDIS, comparaciones, y operaciones lógicas y aritméticas con inmediato.
        Instr::Fija(_, w, _) if matches!(arq, Arq::Ppc(_)) => match w >> 26 {
            7 | 8 | 11..=14 => pon(*w as i16 as u64),
            10 | 24 | 26 | 28 => pon((w & 0xffff) as u64),
            15 => pon((w << 16) as i32 as u64),
            _ => {}
        },
        // SETHI y los inmediatos de 13 bits.
        Instr::Fija(_, w, _) if matches!(arq, Arq::Sparc(_)) => match w >> 30 {
            0 if w >> 22 & 7 == 4 => pon((w << 10) as u64),
            2 if w >> 13 & 1 == 1 => pon(signo((w & 0x1fff) as u64, 13) as u64),
            _ => {}
        },
        Instr::Fija(_, w, 4) if arq == Arq::Arm64 => {
            if w >> 23 & 0x3f == 0x22 { pon((w >> 10 & 0xfff) as u64) }
            if w >> 23 & 0x3f == 0x25 { pon((w >> 5 & 0xffff) as u64) }
        }
        _ => {}
    }
    v
}
#[cfg(test)]
mod pruebas {
    use super::*;
    use crate::convenio::*;
    /// Lo que se deduce de una palabra de 8 bytes vale para toda ella: ninguna puede tener a la vez un argumento y la
    /// dirección de retorno, que no se elige.
    #[test]
    fn el_primer_argumento_no_comparte_palabra_con_la_direccion_de_retorno() {
        for c in [&SYSV, &WIN64, &X86, &AAPCS64, &APPLE64, &ARM64_WIN, &LP64D, &LP64, &ILP32D, &ILP32, &AAPCS32, &AAPCS32_SUAVE, &PPC32, &PPC64LE, &PPC64, &SPARC32, &SPARC64, &M68K] {
            assert_eq!((Mapa::de(c).pila + c.ret_pila as u64) % 8, 0, "{:?}", c.arq);
        }
        // Al llamar, x86 alinea la pila a 16 antes de guardar la dirección de retorno.
        assert_eq!((Mapa::de(&X86).pila + 4) % 16, 0);
    }
}
