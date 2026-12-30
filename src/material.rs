//! Lleva lo que sabe el decompilador nativo al modelo de `lev-proyecto`, y da nombre y contenido a los
//! datos globales.
//!
//! Los datos de una región del original se agrupan en una sola estructura que conserva cada
//! desplazamiento. Sin símbolos no se puede demostrar dónde acaba un objeto y empieza el siguiente (un
//! puntero al final de una tabla es igual que uno al principio de lo que le sigue): separarlos podría
//! cambiar el programa.
use crate::modelo::sanear;
use crate::nativo::{literal, Prog};
use iced_x86::{Decoder, DecoderOptions, Instruction, OpKind};
use lev_binario::{Clase, Formato, Origen, Region};
use lev_nucleo::convenio::Instr;
use lev_nucleo::func::{pila, Ef, Entorno, FinB, Func, Objetivo, Ret};
use lev_nucleo::generar::Nombres;
use lev_nucleo::ir::{masc, Id, Nodo, Reg, B, U};
use lev_proyecto::material as m;
use lev_proyecto::material::{Naturaleza, OrigenValor, Valor};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Bytes con valor que se escriben como mucho por región: más allá el C no se podría ni abrir.
const TOPE: usize = 8 << 20;

/// Lo que guarda una palabra de datos.
#[derive(Clone, Debug, PartialEq)]
enum Apunta {
    /// Dentro de la imagen.
    A(u64),
    /// Símbolo importado más un desplazamiento.
    Fuera(String, u64),
}
/// Datos del programa, comunes a todas las funciones.
pub(crate) struct Datos {
    /// Palabra -> dirección que contiene.
    punteros: BTreeMap<u64, Apunta>,
    /// Variables de una biblioteca copiadas en el programa (`stdout`): dirección -> (tamaño, nombre).
    copias: BTreeMap<u64, (u64, String)>,
    nombres: FxHashMap<u64, String>,
    /// Direcciones que cita el código o algún puntero.
    citadas: BTreeSet<u64>,
    /// Bibliotecas que el archivo pide cargar.
    bibliotecas: Vec<String>,
    /// Las direcciones son números corrientes: aparecen como inmediatos.
    absoluto: bool,
    /// Importaciones que pueden faltar: entonces valen cero.
    debiles: FxHashSet<String>,
}

fn de_datos(r: &Region) -> bool {
    !r.x && r.r
}

impl Datos {
    pub(crate) fn nuevo(p: &Prog, b: &[u8]) -> Self {
        let bin = &p.bin;
        let (mut punteros, mut copias) = (BTreeMap::new(), BTreeMap::new());
        let mut precisos = false;
        let mut absoluto = false;
        let mut debiles = FxHashSet::default();
        let mut bibliotecas = vec![];
        if let (Formato::Elf, Ok(e)) = (bin.formato, goblin::elf::Elf::parse(b)) {
            absoluto = e.header.e_type == goblin::elf::header::ET_EXEC;
            bibliotecas.extend(e.libraries.iter().map(|s| s.to_string()));
            precisos = matches!(e.header.e_type, goblin::elf::header::ET_DYN);
            debiles.extend(e.dynsyms.iter().filter(|s| s.st_shndx == 0 && s.st_bind() == goblin::elf::sym::STB_WEAK).filter_map(|s| e.dynstrtab.get_at(s.st_name)).map(String::from));
            for r in e.dynrelas.iter().chain(e.dynrels.iter()).chain(e.pltrelocs.iter()) {
                let s = e.dynsyms.get(r.r_sym).filter(|_| r.r_sym != 0);
                // Una importación se cita siempre con el nombre con el que está declarada.
                let n = || p.ranuras.get(&r.r_offset).map(|k| p.importadas[*k].clone()).or_else(|| s.as_ref().and_then(|s| e.dynstrtab.get_at(s.st_name)).map(sanear)).unwrap_or_default();
                match (r.r_type, &s) {
                    (8 | 37, _) => { bin.u64(r.r_offset).into_iter().for_each(|v| { punteros.insert(r.r_offset, Apunta::A(v)); }); }
                    (5, Some(s)) => { copias.insert(r.r_offset, (s.st_size.max(1), n())); }
                    (1 | 6 | 7, Some(s)) if s.st_shndx != 0 => { bin.u64(r.r_offset).into_iter().for_each(|v| { punteros.insert(r.r_offset, Apunta::A(v)); }); }
                    (1 | 6 | 7, Some(_)) => { punteros.insert(r.r_offset, Apunta::Fuera(n(), if r.r_type == 1 { r.r_addend.unwrap_or(0) as u64 } else { 0 })); }
                    _ => {}
                }
            }
            relr(bin, &e, |d| { bin.u64(d).into_iter().for_each(|v| { punteros.insert(d, Apunta::A(v)); }); });
        }
        for (r, k) in &p.ranuras {
            punteros.entry(*r).or_insert_with(|| Apunta::Fuera(p.importadas[*k].clone(), 0));
        }
        if !precisos {
            // Sin reubicaciones, una palabra alineada que vale lo que una dirección lo es: las bases son altas.
            for r in bin.regiones.iter().filter(|r| de_datos(r)) {
                let ini = (8 - r.dir % 8) % 8;
                for (k, w) in r.datos.get(ini as usize..).unwrap_or_default().chunks_exact(8).enumerate() {
                    let w = w.try_into().unwrap_or_default();
                    let v = if bin.mayor { u64::from_be_bytes(w) } else { u64::from_le_bytes(w) };
                    if v >= 0x10000 && (p.es_funcion(v) || bin.region(v).is_some_and(de_datos)) {
                        punteros.entry(r.dir + ini + 8 * k as u64).or_insert(Apunta::A(v));
                    }
                }
            }
        }
        let mut usados: FxHashSet<&str> = p.nombres.values().chain(&p.importadas).map(|s| s.as_str()).collect();
        usados.extend(copias.values().map(|c| c.1.as_str()));
        let mut nombres = FxHashMap::default();
        for s in bin.simbolos.iter().filter(|s| !s.es_funcion && s.tam > 0 && !copias.contains_key(&s.dir) && bin.region(s.dir).is_some_and(de_datos)) {
            let n = sanear(&s.nombre);
            if usados.contains(n.as_str()) || crate::gui::reservada(&n) || lev_nucleo::c::en_preludio(&n) || n.starts_with("datos_") {
                continue;
            }
            // Un nombre muy corto o numerado podría coincidir con una variable del código generado.
            let n = if n.len() < 4 || n.ends_with(|c: char| c.is_ascii_digit()) || n == "marco" { format!("{n}_{:x}", s.dir) } else { n };
            nombres.entry(s.dir).or_insert(n);
        }
        // Dos variables privadas pueden llamarse igual.
        let mut veces: FxHashMap<String, u32> = FxHashMap::default();
        nombres.values().for_each(|n| *veces.entry(n.clone()).or_default() += 1);
        nombres.iter_mut().filter(|n| veces[n.1] > 1).for_each(|(d, n)| *n = format!("{n}_{d:x}"));

        let mut citadas: BTreeSet<u64> = punteros.values().filter_map(|a| if let Apunta::A(v) = a { Some(*v) } else { None }).collect();
        for (k, f) in bin.funciones.iter().enumerate() {
            let Some(c) = p.codigo(f.dir) else { continue };
            let sig = bin.funciones.get(k + 1).map_or(u64::MAX, |x| x.dir);
            let n = f.fin.unwrap_or(sig).min(sig).saturating_sub(f.dir).min(c.len() as u64) as usize;
            for i in Decoder::with_ip(64, &c[..n], f.dir, DecoderOptions::NONE) {
                let (rip, inm) = operandos(&i);
                citadas.extend(rip);
                if absoluto { citadas.extend(inm); }
            }
        }
        citadas.retain(|d| bin.region(*d).is_some_and(de_datos));
        Datos { punteros, copias, nombres, citadas, bibliotecas, absoluto, debiles }
    }
    pub(crate) fn nombre(&self, d: u64) -> String {
        self.nombres.get(&d).cloned().unwrap_or_else(|| format!("dato_{d:x}"))
    }
    fn copia(&self, d: u64) -> Option<(&str, u64)> {
        self.copias.range(..=d).next_back().filter(|(a, (n, _))| d - **a < *n).map(|(a, (_, s))| (s.as_str(), d - a))
    }
    /// Una cadena se escribe donde se usa solo si es el objeto entero: tras ella no puede haber nada
    /// que el código alcance avanzando desde su principio.
    fn literal(&self, p: &Prog, d: u64) -> Option<String> {
        let c = &p.bin.cadenas[*p.cadenas.get(&d)?];
        if !p.fija(d) || c.texto.len() > 400 {
            return None;
        }
        let e = d + c.texto.len() as u64 + 1;
        let r = p.bin.region(d)?;
        let sig = self.citadas.range(d + 1..).next().copied().unwrap_or(u64::MAX).min(r.dir + r.datos.len() as u64);
        let resto = r.datos.get((e - r.dir) as usize..(sig.max(e) - r.dir) as usize)?;
        (sig >= e && resto.len() < 64 && resto.iter().all(|b| *b == 0)).then(|| literal(&c.texto))
    }
}

fn relr(bin: &lev_binario::Binario, e: &goblin::elf::Elf, mut f: impl FnMut(u64)) {
    let Some(d) = &e.dynamic else { return };
    let v = |t: u64| d.dyns.iter().find(|x| x.d_tag == t).map_or(0, |x| x.d_val);
    let (mut dir, fin) = (v(36), v(36).saturating_add(v(35)));
    let mut p = 0u64;
    while dir != 0 && dir < fin {
        let Some(w) = bin.u64(dir) else { return };
        if w & 1 == 0 {
            f(w);
            p = w.wrapping_add(8);
        } else {
            (0..63).filter(|i| w >> (i + 1) & 1 == 1).for_each(|i| f(p.wrapping_add(8 * i)));
            p = p.wrapping_add(8 * 63);
        }
        dir += 8;
    }
}

/// Dirección relativa a la instrucción que cita, e inmediatos y desplazamientos absolutos.
fn operandos(i: &Instruction) -> (Option<u64>, Vec<u64>) {
    let rip = i.is_ip_rel_memory_operand().then(|| i.ip_rel_memory_address());
    let mut v = vec![];
    for k in 0..i.op_count() {
        match i.op_kind(k) {
            OpKind::Immediate8 | OpKind::Immediate16 | OpKind::Immediate32 | OpKind::Immediate64 | OpKind::Immediate8to16 | OpKind::Immediate8to32 | OpKind::Immediate8to64 | OpKind::Immediate32to64 => v.push(i.immediate(k)),
            OpKind::Memory if rip.is_none() => v.push(i.memory_displacement64()),
            _ => {}
        }
    }
    (rip, v)
}

/// Cómo ve una función los datos: distingue direcciones de números que valen lo mismo.
pub(crate) struct Vista<'a> {
    p: &'a Prog,
    d: &'a Datos,
    rip: BTreeSet<u64>,
    numeros: FxHashSet<u64>,
    /// Las que se comparan con otro valor, se restan o son del mismo texto.
    comparadas: FxHashSet<u64>,
    /// Direcciones que se han citado por su nombre.
    pub citados: RefCell<BTreeSet<u64>>,
}
impl<'a> Vista<'a> {
    pub(crate) fn nueva(p: &'a Prog, d: &'a Datos, f: &Func) -> Self {
        let (mut rip, mut numeros) = (BTreeSet::new(), FxHashSet::default());
        for i in f.instrucciones.values() {
            let Instr::X86(i) = i else { continue };
            let (r, v) = operandos(i);
            rip.extend(r);
            for x in v {
                numeros.extend([x, x.wrapping_neg(), x as u32 as u64, (x as u32).wrapping_neg() as u64]);
            }
        }
        if !f.conv.arq.es_x86() {
            // Las direcciones se calculan siempre a partir de la de la instrucción (ADRP y ADR, o AUIPC) o de `gp`.
            rip.extend((0..f.g.tam() as u32).map(Id).filter(|i| f.g.w(*i) == 64).filter_map(|i| f.g.constante(i)).filter(|c| p.bin.region(*c).is_some()));
        }
        let resta = |i: Id| matches!(f.g.n(i), Nodo::Un(U::Neg, _));
        let mut pend: Vec<Id> = (0..f.g.tam() as u32).map(Id).filter_map(|i| match f.g.n(i) {
            Nodo::Bin(B::Eq | B::Ult | B::Sub, a, b) => Some([a, b]),
            Nodo::Bin(B::Add, a, b) if resta(a) || resta(b) => Some([a, b]),
            _ => None,
        }).flatten().collect();
        let (mut visto, mut comparadas) = (FxHashSet::default(), FxHashSet::default());
        while let Some(i) = pend.pop() {
            match f.g.n(i) {
                Nodo::Const(c) if f.g.w(i) >= 32 => { comparadas.insert(c); }
                Nodo::Phi(q) if visto.insert(i) => pend.extend(f.phis.get(&q).into_iter().flat_map(|x| &x.args)),
                // La resta de dos punteros se guarda a menudo en 32 bits.
                Nodo::Un(U::Trunc | U::Neg, x) => pend.push(x),
                _ => {}
            }
        }
        // Si se usa también una dirección de dentro de un texto, los dos punteros tienen que ser del mismo.
        let usadas: BTreeSet<u64> = (0..f.g.tam() as u32).map(Id).filter(|i| f.g.w(*i) == 64).filter_map(|i| f.g.constante(i)).filter(|c| *c >= 0x100).collect();
        for c in &usadas {
            let Some(k) = p.cadenas.get(c) else { continue };
            let mut dentro = usadas.range(c + 1..=c + p.bin.cadenas[*k].texto.len() as u64).copied().peekable();
            if dentro.peek().is_some() { comparadas.insert(*c); }
            comparadas.extend(dentro);
        }
        // El final de un texto es también el principio del que le sigue. Si se guardan los dos punteros, su distancia puede
        // importar a otra función (así empieza zstd una ventana vacía).
        let guardadas: BTreeSet<u64> = f.b.iter().flat_map(|b| &b.ef).filter_map(|e| if let Ef::Escribir { val, .. } = e.1 { f.g.constante(val) } else { None }).filter(|c| *c >= 0x100).collect();
        for c in &guardadas {
            let Some(r) = p.bin.region(*c).filter(|r| de_datos(r)) else { continue };
            let datos = r.datos.get((c - r.dir) as usize..).unwrap_or_default();
            let Some(n) = datos.iter().take(400).position(|x| *x == 0) else { continue };
            if guardadas.contains(&(c + n as u64 + 1)) { comparadas.extend([*c, c + n as u64 + 1]); }
        }
        Vista { p, d, rip, numeros, comparadas, citados: RefCell::default() }
    }
    fn es_direccion(&self, c: u64) -> bool {
        if c < 0x100 {
            return false;
        }
        let r = self.p.bin.region(c).filter(|r| de_datos(r));
        if self.rip.contains(&c) || self.d.absoluto && (r.is_some() || self.p.es_funcion(c)) {
            return r.is_some() || self.p.es_funcion(c);
        }
        if self.numeros.contains(&c) && self.p.bin.base < 0x10000 {
            return false;
        }
        // Calculada a partir de otra, o leída de un puntero que no cambia.
        self.d.citadas.contains(&c) || self.p.bin.base >= 0x10000 && (r.is_some() || self.p.es_funcion(c))
            || r.is_some_and(|r| self.rip.range(c.saturating_sub(1 << 16).max(r.dir)..c.saturating_add(1 << 16).min(r.fin())).next().is_some()
                || self.d.citadas.range(c.saturating_sub(4096).max(r.dir)..=c).next_back().is_some_and(|a| self.rip.contains(a)))
    }
    fn valor(&self, c: u64) -> Valor {
        if !self.es_direccion(c) { Valor::Numero(c) } else if self.p.es_funcion(c) { Valor::Funcion(c) } else { Valor::Dato(c) }
    }
}
impl Nombres for Vista<'_> {
    fn funcion(&self, d: u64) -> String {
        self.p.funcion(d)
    }
    fn importada(&self, r: u64) -> String {
        Nombres::importada(self.p, r)
    }
    fn dato_en_memoria(&self, c: u64) -> Option<String> {
        // El resto de un puntero ya sumado (`p[1]` con `p` conocido) no aparece en ninguna instrucción.
        if c >= 0x100 && !self.es_direccion(c) && self.p.bin.region(c).is_some_and(de_datos) {
            self.citados.borrow_mut().insert(c);
            return Some(format!("&{}", self.d.nombre(c)));
        }
        self.dato(c)
    }
    fn dato_corto(&self, c: u64) -> Option<String> {
        // Un entero de 32 bits es dirección solo si la instrucción que la calcula lo dice.
        let clara = self.rip.contains(&c) && !self.numeros.contains(&c) || self.d.absoluto && self.p.bin.base >= 0x10000 && self.es_direccion(c);
        if clara && !(self.p.es_funcion(c) && self.p.codigo(c).is_none()) { self.dato(c) } else { None }
    }
    fn dato(&self, c: u64) -> Option<String> {
        if !self.es_direccion(c) {
            // Justo antes o después de una región: base desplazada de una tabla que se recorre con índice.
            if !self.rip.contains(&c) || self.p.bin.region(c).is_some() {
                return None;
            }
            let rs = &self.p.bin.regiones;
            let k = rs.partition_point(|r| r.dir <= c);
            let cerca = |r: &&Region| de_datos(r);
            let (d, dif) = match (rs.get(k).filter(cerca).filter(|r| r.dir - c <= 4096), k.checked_sub(1).and_then(|k| rs.get(k)).filter(cerca).filter(|r| c - r.dir < r.tam + 4096)) {
                (Some(r), _) => (r.dir, format!("- {}", r.dir - c)),
                (_, Some(r)) => (r.dir, format!("+ {}", c - r.dir)),
                _ => return None,
            };
            self.citados.borrow_mut().insert(d);
            return Some(format!("((uint8_t *)&{} {dif})", self.d.nombre(d)));
        }
        if self.p.es_funcion(c) {
            return Some(self.p.funcion(c));
        }
        if let Some((n, k)) = self.d.copia(c) {
            return Some(if k == 0 { format!("&{n}") } else { format!("&{n}[{k}]") });
        }
        // Si se compara con un puntero o se resta importa dónde está, no lo que dice: otra copia del texto no serviría.
        if let Some(l) = self.d.literal(self.p, c).filter(|_| !self.comparadas.contains(&c)) {
            return Some(l);
        }
        self.citados.borrow_mut().insert(c);
        Some(format!("&{}", self.d.nombre(c)))
    }
}

// ---- Del grafo al material ----

struct Extractor<'a, 'b> {
    f: &'a Func,
    v: &'a Vista<'b>,
    leidos: FxHashMap<u32, (Id, u8)>,
    resultados: FxHashMap<u32, u32>,
    params: FxHashMap<Reg, u16>,
    memo: FxHashMap<Id, u32>,
    pilas: FxHashMap<i64, u32>,
    vals: Vec<OrigenValor>,
}
/// Dirección descompuesta: valor de partida (con su desplazamiento) y paso del índice.
type Descompuesta = (Valor, Option<u32>);

impl Extractor<'_, '_> {
    fn paso(&self, x: Id) -> Option<u32> {
        let g = &self.f.g;
        match g.n(x) {
            Nodo::Bin(B::Shl, _, k) => g.constante(k).filter(|k| *k < 16).map(|k| 1 << k),
            Nodo::Bin(B::Mul, _, k) => g.constante(k).and_then(|k| u32::try_from(k).ok()).filter(|k| *k > 0 && *k < 1 << 24),
            Nodo::Bin(B::Add | B::Sub, a, b) => self.paso(a).filter(|_| g.constante(b).is_some() || self.paso(b).is_some()).or(None),
            Nodo::Un(U::Sext | U::Zext, y) if g.w(y) < 64 => Some(self.paso(y).unwrap_or(1)),
            _ => None,
        }
    }
    fn direccion(&mut self, id: Id, prof: u32) -> Descompuesta {
        let g = &self.f.g;
        if let Some(o) = pila(g, id) {
            let n = self.vals.len() as u32;
            let v = *self.pilas.entry(o).or_insert(n);
            if v == n { self.vals.push(OrigenValor::Pila(o)) }
            return (Valor::Local { v, desp: 0 }, None);
        }
        match g.n(id) {
            Nodo::Const(c) => return (self.v.valor(c), None),
            Nodo::Bin(B::Add, a, b) if prof < 64 => {
                if let Some(k) = g.constante(b) {
                    if let Valor::Dato(d) = self.v.valor(k) {
                        // Tabla global más un índice.
                        return (Valor::Dato(d), Some(self.paso(a).unwrap_or(1)));
                    }
                    let (v, e) = self.direccion(a, prof + 1);
                    return (match v {
                        Valor::Local { v, desp } => Valor::Local { v, desp: desp.wrapping_add(k as i64) },
                        Valor::Dato(d) => Valor::Dato(d.wrapping_add(k)),
                        _ => Valor::Desconocido,
                    }, e);
                }
                let (base, p) = match (self.paso(a), self.paso(b)) {
                    (None, Some(p)) => (a, p),
                    (Some(p), None) => (b, p),
                    _ => return (self.valor_nuevo(id, prof), None),
                };
                let (v, e) = self.direccion(base, prof + 1);
                return (v, Some(e.unwrap_or(p).max(p)));
            }
            _ => {}
        }
        (self.valor_nuevo(id, prof), None)
    }
    fn valor_nuevo(&mut self, id: Id, prof: u32) -> Valor {
        if let Some(v) = self.memo.get(&id) {
            return Valor::Local { v: *v, desp: 0 };
        }
        let g = &self.f.g;
        if g.w(id) != 64 {
            return Valor::Desconocido;
        }
        let v = self.vals.len() as u32;
        self.memo.insert(id, v);
        self.vals.push(OrigenValor::Desconocido);
        let o = match g.n(id) {
            Nodo::Reg(r) => self.params.get(&r).map_or(OrigenValor::Desconocido, |p| OrigenValor::Parametro(*p)),
            Nodo::Tmp(t) => match (self.resultados.get(&t), self.leidos.get(&t).copied()) {
                (Some(l), _) => OrigenValor::Retorno(*l),
                (_, Some((dir, 64))) if prof < 64 => match self.direccion(dir, prof + 1) {
                    (Valor::Local { v, desp }, None) if !matches!(self.vals[v as usize], OrigenValor::Pila(_)) => OrigenValor::Carga { v, desp },
                    (Valor::Dato(d), None) => OrigenValor::CargaGlobal(d),
                    _ => OrigenValor::Desconocido,
                },
                _ => OrigenValor::Desconocido,
            },
            Nodo::Phi(p) if prof < 64 => match self.f.phis.get(&p) {
                Some(p) => OrigenValor::Mezcla(self.mezcla(&p.args, v, prof)),
                None => OrigenValor::Desconocido,
            },
            Nodo::Si(_, a, b) if prof < 64 => OrigenValor::Mezcla(self.mezcla(&[a, b], v, prof)),
            _ => OrigenValor::Desconocido,
        };
        self.vals[v as usize] = o;
        Valor::Local { v, desp: 0 }
    }
    fn mezcla(&mut self, ids: &[Id], yo: u32, prof: u32) -> Vec<Valor> {
        let mut r = vec![];
        for a in ids {
            let x = self.valor(*a, prof + 1);
            if x != (Valor::Local { v: yo, desp: 0 }) && !r.contains(&x) { r.push(x) }
        }
        r
    }
    fn valor(&mut self, id: Id, prof: u32) -> Valor {
        if self.f.g.w(id) != 64 {
            return self.f.g.constante(id).map_or(Valor::Desconocido, Valor::Numero);
        }
        match self.direccion(id, prof) {
            (v, None) => v,
            // Un elemento de una tabla es un puntero con su propia historia.
            _ => self.valor_nuevo(id, prof),
        }
    }
}

/// Nodos que llegan a algún efecto, salto o resultado.
fn vivos(f: &Func) -> Vec<Id> {
    let mut visto = vec![false; f.g.tam()];
    let mut v: Vec<Id> = f.b.iter().flat_map(|b| b.ef.iter().flat_map(|e| e.1.usa()).chain(b.fin.usa())).collect();
    let mut r = vec![];
    while let Some(i) = v.pop() {
        if std::mem::replace(&mut visto[i.0 as usize], true) { continue }
        r.push(i);
        let n = f.g.n(i);
        if let Nodo::Phi(p) = n { v.extend(f.phis.get(&p).into_iter().flat_map(|p| &p.args)) }
        v.extend(lev_nucleo::func::hijos(n));
    }
    r.sort();
    r
}

pub(crate) fn funcion(p: &Prog, v: &Vista, f: &Func) -> m::Funcion {
    let g = &f.g;
    let firma = f.parametros();
    let mut x = Extractor { f, v, leidos: FxHashMap::default(), resultados: FxHashMap::default(), params: FxHashMap::default(), memo: FxHashMap::default(), pilas: FxHashMap::default(), vals: vec![] };
    for (k, (l, _)) in firma.iter().enumerate() {
        let r = f.conv.registro(*l);
        x.params.insert(r, k as u16);
    }
    let mut n = 0;
    for (_, e) in f.b.iter().flat_map(|b| &b.ef) {
        match e {
            Ef::Leer { t, w, dir } => { x.leidos.insert(*t, (*dir, *w)); }
            Ef::Llamar { t, .. } => { x.resultados.insert(*t, n); n += 1; }
            _ => {}
        }
    }
    let vivos = vivos(f);
    // Qué hace el código con lo que lee.
    let mut nat: FxHashMap<u32, Naturaleza> = FxHashMap::default();
    let flota = |i: Id| matches!(g.n(i), Nodo::Bin(B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax, ..) | Nodo::Un(U::FSqrt | U::FConv | U::DeInt | U::DeNat, _));
    let mut casos: BTreeMap<(u32, i64), BTreeSet<u64>> = BTreeMap::new();
    let mut comparados: Vec<(Id, u64)> = vec![];
    for i in &vivos {
        let mut pon = |a: Id, q: Naturaleza| if let Nodo::Tmp(t) = g.n(a) { let e = nat.entry(t).or_default(); *e = (*e).max(q) };
        match g.n(*i) {
            Nodo::Un(U::Sext | U::DeInt, a) => pon(a, Naturaleza::ConSigno),
            Nodo::Un(U::Zext, a) if g.w(a) < 32 => pon(a, Naturaleza::SinSigno),
            Nodo::Un(U::FSqrt | U::FConv | U::AInt | U::AIntRedondeo, a) => pon(a, Naturaleza::Flotante),
            Nodo::Bin(B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FEq | B::FLt | B::FDesord, a, b) => { pon(a, Naturaleza::Flotante); pon(b, Naturaleza::Flotante) }
            Nodo::Bin(B::Eq, a, b) => if let Some(k) = g.constante(b) { comparados.push((a, k)) },
            _ => {}
        }
    }
    let mut r = m::Funcion {
        dir: f.dir,
        nombre: p.funcion(f.dir),
        tam: f.instrucciones.values().map(|i| i.len() as u64).sum(),
        parametros: firma.len() as u16,
        devuelve: !matches!(f.ret, Ret::Nada | Ret::Flotante(_)),
        ..Default::default()
    };
    for b in &f.b {
        for (sitio, e) in &b.ef {
            let (dir, w, guarda, q) = match e {
                Ef::Leer { t, w, dir } => (*dir, *w, None, nat.get(t).copied().unwrap_or_default()),
                Ef::Escribir { w, dir, val } => (*dir, *w, Some(*val), if flota(*val) { Naturaleza::Flotante } else { Naturaleza::Desconocida }),
                Ef::Llamar { a, args, .. } => {
                    let a = match a {
                        Objetivo::Directo(d) => p.trampolines.get(d).map_or(m::Destino::Funcion(*d), |k| m::Destino::Importacion(*k as u32)),
                        Objetivo::Importada(d) => p.ranuras.get(d).map_or(m::Destino::Indirecta, |k| m::Destino::Importacion(*k as u32)),
                        Objetivo::Indirecto(_) => m::Destino::Indirecta,
                    };
                    let args = args.iter().map(|i| x.valor(*i, 0)).collect();
                    r.llamadas.push(m::Llamada { sitio: *sitio, a, args });
                    continue;
                }
                Ef::Dividir { .. } => continue,
            };
            let ancho = w / 8;
            let (base, escala) = x.direccion(dir, 0);
            match base {
                Valor::Dato(d) => r.datos.push(m::UsoDato { dir: d, uso: if guarda.is_some() { m::Uso::Escribe } else { m::Uso::Lee }, ancho }),
                Valor::Local { v, desp } if !matches!(x.vals[v as usize], OrigenValor::Pila(_)) => {
                    // Dos punteros copiados de una vez en un programa de 32 bits no son uno.
                    let varios = w > f.conv.ptr;
                    let gv = guarda.map_or(Valor::Desconocido, |i| if varios { Valor::Desconocido } else { x.valor(i, 0) });
                    let q = if varios && q == Naturaleza::Puntero { Naturaleza::Desconocida } else { q };
                    r.accesos.push(m::Acceso { v, desp, ancho, naturaleza: q, escribe: guarda.is_some(), escala, guarda: gv });
                }
                _ => {}
            }
        }
        match &b.fin {
            FinB::Retorna { ent, .. } if r.devuelve => {
                let v = x.valor(*ent, 0);
                if matches!(v, Valor::Local { .. }) && !r.retornos.contains(&v) { r.retornos.push(v) }
            }
            FinB::Salto { v, casos, .. } => comparados.extend(casos.iter().map(|c| (*v, c.0))),
            _ => {}
        }
    }
    for (i, k) in comparados {
        let (mut i, mut k) = (i, k);
        loop {
            match g.n(i) {
                Nodo::Un(U::Zext | U::Sext | U::Trunc, a) => i = a,
                Nodo::Bin(B::Add, a, b) if g.constante(b).is_some() => { k = k.wrapping_sub(g.constante(b).unwrap_or(0)) & masc(g.w(i)); i = a }
                _ => break,
            }
        }
        if let Nodo::Tmp(t) = g.n(i) && let Some((dir, _)) = x.leidos.get(&t).copied() && let (Valor::Local { v, desp }, None) = x.direccion(dir, 0) && !matches!(x.vals[v as usize], OrigenValor::Pila(_)) {
            casos.entry((v, desp)).or_default().insert(k);
        }
    }
    r.casos = casos.into_iter().filter(|c| c.1.len() >= 3).map(|((v, desp), c)| m::Casos { v, desp, constantes: c.into_iter().collect() }).collect();
    let mut citas: BTreeSet<u64> = BTreeSet::new();
    for c in vivos.iter().filter(|i| g.w(**i) == 64).filter_map(|i| g.constante(*i)).filter(|c| v.es_direccion(*c)) {
        citas.insert(c);
    }
    let ya: FxHashSet<u64> = r.datos.iter().map(|d| d.dir).collect();
    for c in citas {
        if p.cadenas.contains_key(&c) && !ya.contains(&c) { r.cadenas.push(c) } else if !ya.contains(&c) && !p.trampolines.contains_key(&c) { r.datos.push(m::UsoDato { dir: c, uso: m::Uso::Direccion, ancho: 0 }) }
    }
    let mut ks = BTreeSet::new();
    for i in f.instrucciones.values() {
        let Instr::X86(i) = i else { continue };
        for k in (0..i.op_count()).filter(|k| matches!(i.op_kind(*k), OpKind::Immediate16 | OpKind::Immediate32 | OpKind::Immediate64 | OpKind::Immediate32to64)) {
            let c = i.immediate(k);
            // De 32 bits con signo, son 32 bits; de 64, pueden ser dos valores juntos.
            let c = if (c as i64) < 0 && i.op_kind(k) != OpKind::Immediate64 { c as u32 as u64 } else { c };
            if c > 255 && !v.es_direccion(c) { ks.insert(c); }
        }
    }
    r.constantes = ks.into_iter().collect();
    r.valores = x.vals;
    r
}

// ---- Datos globales en C ----

/// Nombre de un tipo de acceso y su ancho en bytes.
fn ancho_de(t: &str) -> Option<u64> {
    Some(match t {
        "int8_t" | "uint8_t" => 1,
        "int16_t" | "uint16_t" => 2,
        "int" | "unsigned" | "float" => 4,
        "int64_t" | "uint64_t" | "double" => 8,
        _ => return None,
    })
}
/// `*(T *)&nombre` a partir de `i`: tipo, nombre y dónde acaba.
fn acceso(t: &str, i: usize) -> Option<(&str, &str, usize)> {
    let r = t[i..].strip_prefix("*(")?;
    let k = r.find(" *)&")?;
    let ty = &r[..k];
    ancho_de(ty)?;
    let n = &r[k + 4..];
    let l = n.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(n.len());
    Some((ty, &n[..l], i + 2 + k + 4 + l))
}

struct Miembro {
    dir: u64,
    tam: u64,
    nombre: String,
    /// Elemento y cuántos; 0 si es una variable suelta.
    tipo: &'static str,
    n: u64,
}
#[derive(Default)]
pub(crate) struct Globales {
    /// Tipos, declaraciones y nombres: va antes de las funciones.
    pub declaraciones: String,
    /// Contenido: va en cualquier sitio después de las declaraciones y de los prototipos.
    pub definiciones: String,
    pub datos: Vec<m::Dato>,
    pub notas: Vec<String>,
    /// Variables sueltas -> tipo con el que se declaran.
    sueltas: FxHashMap<String, &'static str>,
    tablas: FxHashMap<String, &'static str>,
    /// Símbolos de fuera de los que se toma la dirección.
    pub ajenos: BTreeSet<String>,
}

const TIPOS: [&str; 10] = ["uint8_t", "uint16_t", "unsigned", "uint64_t", "int8_t", "int16_t", "int", "int64_t", "float", "double"];

/// `citados`: direcciones que el código cita por su nombre. `definidas`: funciones con prototipo.
pub(crate) fn globales(p: &Prog, d: &Datos, citados: &BTreeSet<u64>, textos: &[&str], fs: &[m::Funcion], definidas: &FxHashSet<u64>) -> Globales {
    let bin = &p.bin;
    let mut r = Globales::default();
    // Regiones que hacen falta: las citadas y las que alcanzan sus punteros.
    let region = |a: u64| bin.regiones.partition_point(|r| r.dir <= a).checked_sub(1).filter(|k| bin.regiones[*k].contiene(a) && de_datos(&bin.regiones[*k]));
    let mut dentro: BTreeMap<usize, BTreeSet<u64>> = BTreeMap::new();
    let mut pend: Vec<u64> = citados.iter().copied().collect();
    while let Some(a) = pend.pop() {
        let Some(k) = region(a) else { continue };
        let nueva = !dentro.contains_key(&k);
        dentro.entry(k).or_default().insert(a);
        if nueva {
            let g = &bin.regiones[k];
            pend.extend(d.punteros.range(g.dir..g.fin()).filter_map(|x| if let Apunta::A(v) = x.1 { Some(*v) } else { None }).filter(|v| !p.es_funcion(*v) && d.copia(*v).is_none()));
        }
    }
    // Con qué tipo se lee y se escribe cada nombre, y el paso de las tablas.
    let mut vistos: FxHashMap<&str, BTreeMap<&str, u32>> = FxHashMap::default();
    for t in textos {
        for (i, _) in t.match_indices("*(") {
            if let Some((ty, n, _)) = acceso(t, i) { *vistos.entry(n).or_default().entry(ty).or_default() += 1; }
        }
    }
    let mut elem: FxHashMap<u64, BTreeSet<u8>> = FxHashMap::default();
    fs.iter().flat_map(|f| &f.datos).filter(|u| u.ancho > 0).for_each(|u| { elem.entry(u.dir).or_default().insert(u.ancho); });
    let expr = |a: &Apunta, ajenos: &mut BTreeSet<String>| match a {
        Apunta::Fuera(n, k) if !n.is_empty() => { ajenos.insert(n.clone()); Some(if *k == 0 { format!("(uint64_t)&{n}") } else { format!("(uint64_t)&{n} + {k}") }) }
        Apunta::Fuera(..) => None,
        Apunta::A(v) => {
            if let Some(k) = p.trampolines.get(v) { ajenos.insert(p.importadas[*k].clone()); return Some(format!("(uint64_t)&{}", p.importadas[*k])) }
            if definidas.contains(v) { return Some(format!("(uint64_t)&{}", p.funcion(*v))) }
            if let Some((n, k)) = d.copia(*v) { ajenos.insert(n.into()); return Some(format!("(uint64_t)&{n} + {k}")) }
            region(*v).map(|_| format!("(uint64_t)&{}", d.nombre(*v)))
        }
    };
    let mut sin_destino = 0;
    let mut usados: FxHashSet<String> = p.nombres.values().chain(&p.importadas).cloned().collect();
    // Regiones vecinas con los mismos permisos van juntas: una base desplazada puede caer en la anterior.
    let fijo = |g: &Region| !g.w && !g.nombre.starts_with(".data.rel.ro");
    let mut grupos: Vec<Vec<(usize, BTreeSet<u64>)>> = vec![];
    for (k, marcas) in dentro {
        let g = &bin.regiones[k];
        match grupos.last_mut().filter(|v| v.last().is_some_and(|(j, _)| { let a = &bin.regiones[*j]; fijo(a) == fijo(g) && g.dir - a.fin() < 0x2000 })) {
            Some(v) => v.push((k, marcas)),
            None => grupos.push(vec![(k, marcas)]),
        }
    }
    for grupo in grupos {
        let (primera, ultima) = (&bin.regiones[grupo[0].0], &bin.regiones[grupo[grupo.len() - 1].0]);
        let mut bloque = if grupo.len() == 1 { format!("datos_{}", sanear(&primera.nombre).trim_matches('_')) } else { format!("datos_{}", if fijo(primera) { "constantes" } else { "variables" }) };
        if !usados.insert(bloque.clone()) { bloque = format!("{bloque}_{:x}", primera.dir); usados.insert(bloque.clone()); }
        let ini = primera.dir & !63;
        let (mut tipos, mut macros, mut valores) = (String::new(), String::new(), String::new());
        let mut pos = ini;
        let mut gastado = 0;
        let hueco = |s: &mut String, a: u64, b: u64| if b > a { let _ = writeln!(s, "    uint8_t hueco_{a:x}[{}];", b - a); };
        for (k, mut marcas) in grupo {
        let g = &bin.regiones[k];
        let _ = writeln!(tipos, "    /* {} */", g.nombre.replace("*/", ""));
        marcas.extend(bin.simbolos.iter().filter(|s| !s.es_funcion && s.tam > 0 && s.dir > g.dir && s.dir < g.fin()).flat_map(|s| [s.dir, s.dir.saturating_add(s.tam)]).filter(|x| *x < g.fin()));
        marcas.insert(g.dir);
        let ms: Vec<u64> = marcas.into_iter().collect();
        for (j, a) in ms.iter().copied().enumerate() {
            let fin = ms.get(j + 1).copied().unwrap_or(g.fin());
            // Una palabra con una dirección tiene que ser un elemento entero de 8 bytes.
            let mut trozos: Vec<Miembro> = vec![];
            let sitios: Vec<u64> = d.punteros.range(a..fin).map(|x| *x.0).filter(|s| s + 8 <= fin).collect();
            let nombre = d.nombre(a);
            let tipos_t = vistos.get(nombre.as_str());
            let an: BTreeSet<u64> = tipos_t.into_iter().flatten().filter_map(|t| ancho_de(t.0)).collect();
            if let Some(s0) = sitios.first() {
                let b0 = if a % 8 == 0 { a } else { *s0 };
                if b0 > a { trozos.push(Miembro { dir: a, tam: b0 - a, nombre: nombre.clone(), tipo: "uint8_t", n: b0 - a }) }
                let n = (fin - b0) / 8;
                let suelta = n == 1 && b0 == a;
                trozos.push(Miembro { dir: b0, tam: n * 8, nombre: if b0 == a { nombre } else { format!("dato_{b0:x}") }, tipo: "uint64_t", n: if suelta { 0 } else { n } });
            } else {
                let w = (an.len() == 1).then(|| *an.first().unwrap()).or_else(|| elem.get(&a).filter(|e| e.len() == 1).map(|e| *e.first().unwrap() as u64)).filter(|w| matches!(w, 1 | 2 | 4 | 8) && a % w == 0 && fin - a >= *w).unwrap_or(1);
                // Se declara con el tipo con el que más se usa; a igualdad, el que no lleva signo.
                let t = tipos_t.into_iter().flatten().filter(|t| ancho_de(t.0) == Some(w)).filter_map(|t| Some((*t.1, *TIPOS.iter().find(|x| *x == t.0)?))).max_by_key(|t| (t.0, t.1.starts_with('u'))).map(|t| t.1);
                let t = t.unwrap_or(match w { 1 => "uint8_t", 2 => "uint16_t", 4 => "unsigned", _ => "uint64_t" });
                let n = (fin - a) / w;
                // Relleno hasta una variable alineada: no es una tabla.
                let suelta = n == 1 || w > 1 && fin - a < 2 * w;
                trozos.push(Miembro { dir: a, tam: if suelta { w } else { n * w }, nombre, tipo: t, n: if suelta { 0 } else { n } });
            }
            for t in trozos {
                hueco(&mut tipos, pos, t.dir);
                pos = t.dir + t.tam;
                let dim = if t.n == 0 { String::new() } else { format!("[{}]", t.n) };
                let _ = writeln!(tipos, "    {} m_{}{dim}; /* 0x{:x} */", t.tipo, t.nombre, t.dir);
                let _ = writeln!(macros, "#define {} {bloque}.m_{}", t.nombre, t.nombre);
                if t.n == 0 { r.sueltas.insert(t.nombre.clone(), t.tipo); } else { r.tablas.insert(t.nombre.clone(), t.tipo); }
                let q = (t.dir - g.dir) as usize;
                let b = g.datos.get(q..(q + t.tam as usize).min(g.datos.len())).unwrap_or_default();
                let util = b.iter().rposition(|x| *x != 0).map_or(0, |x| x + 1);
                let hay = d.punteros.range(t.dir..t.dir + t.tam).next().is_some();
                if util > 0 || hay {
                    gastado += util;
                    if gastado > TOPE {
                        r.notas.push(format!("los datos de {} ocupan más de {} MiB: desde 0x{:x} se omiten y valdrían cero", g.nombre, TOPE >> 20, t.dir));
                    } else {
                        let w = ancho_de(t.tipo).unwrap_or(1);
                        let mut ultimo = util.div_ceil(w as usize);
                        if hay { ultimo = ultimo.max(d.punteros.range(t.dir..t.dir + t.tam).next_back().map_or(0, |x| ((x.0 - t.dir) / 8 + 1) as usize)) }
                        let mut es: Vec<String> = Vec::with_capacity(ultimo);
                        for e in 0..ultimo {
                            let da = t.dir + e as u64 * w;
                            let bs = &b[(e * w as usize).min(b.len())..((e + 1) * w as usize).min(b.len())];
                            let v = bs.iter().rev().fold(0u64, |a, x| a << 8 | *x as u64);
                            let ap = if w == 8 { d.punteros.get(&da) } else { None };
                            es.push(match ap.map(|a| expr(a, &mut r.ajenos)) {
                                Some(Some(s)) => s,
                                x => { if x.is_some() && v != 0 { sin_destino += 1 } valor(v, t.tipo) }
                            });
                        }
                        let texto = (t.tipo == "uint8_t" && t.n > 1).then(|| std::str::from_utf8(&b[..util]).ok()).flatten().filter(|s| s.len() > 1 && s.bytes().all(|c| c >= 32 && c != 127 || matches!(c, 9 | 10 | 13)));
                        let v = match texto {
                            Some(s) => s.as_bytes().chunks(4000).map(literal_bytes).collect::<Vec<_>>().join("\n        "),
                            None if t.n == 0 => es.pop().unwrap_or_else(|| "0".into()),
                            None => format!("{{{}}}", es.chunks(if w == 8 && hay { 4 } else { 16 }).map(|c| c.join(", ")).collect::<Vec<_>>().join(",\n        ")),
                        };
                        let _ = writeln!(valores, "    .m_{} = {v},", t.nombre);
                    }
                }
                r.datos.push(m::Dato {
                    dir: t.dir, tam: t.tam, origen_nombre: if d.nombres.contains_key(&t.dir) { m::OrigenNombre::Real } else { m::OrigenNombre::Inventado },
                    nombre: t.nombre, bytes: b[..util].to_vec(), ..Default::default()
                });
            }
        }
        }
        hueco(&mut tipos, pos, ultima.fin());
        let c = if fijo(primera) { "const " } else { "" };
        let _ = write!(r.declaraciones, "\n/* 0x{:x}-0x{:x}: cada dato conserva la posición que tenía. */\nstruct {bloque} {{\n{tipos}}};\nextern {c}struct {bloque} {bloque};\n_Static_assert(sizeof(struct {bloque}) >= {}, \"tamaño\");\n{macros}", primera.dir, ultima.fin(), ultima.fin() - ini);
        let def = format!("_Alignas(64) {c}struct {bloque} {bloque}{};", if valores.is_empty() { String::new() } else { format!(" = {{\n{valores}}}") });
        let _ = write!(r.definiciones, "\n{def}\n");
        // Una biblioteca debe seguir ofreciendo sus datos con el nombre con que otros los piden.
        let mut def = def;
        if bin.formato == Formato::Elf && bin.clase == Clase::Biblioteca {
            for s in bin.simbolos.iter().filter(|s| s.exportado && !s.es_funcion && s.tam > 0 && s.dir >= primera.dir && s.dir < ultima.fin()) {
                let o = s.original.split('@').next().unwrap_or_default();
                if !o.is_empty() && o.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.' | b'$')) {
                    let _ = write!(def, "\n__asm__(\".globl {o}\\n.type {o}, @object\\n.size {o}, {}\\n.set {o}, {bloque} + {}\");", s.tam, s.dir - ini);
                }
            }
        }
        r.datos.push(m::Dato { dir: primera.dir, tam: ultima.fin() - primera.dir, nombre: bloque.clone(), definicion: def, declaracion: format!("{c}struct {bloque} {bloque}"), ..Default::default() });
    }
    if sin_destino > 0 {
        r.notas.push(format!("{sin_destino} punteros guardados en datos llevan a código sin función conocida: conservan el número original y no valen fuera de él"));
    }
    r
}

fn valor(v: u64, t: &str) -> String {
    match t {
        "float" => format!("{}f", flotante(f32::from_bits(v as u32) as f64, format!("{:?}", f32::from_bits(v as u32)))),
        "double" => flotante(f64::from_bits(v), format!("{:?}", f64::from_bits(v))),
        "int8_t" => (v as i8).to_string(),
        "int16_t" => (v as i16).to_string(),
        "int" if v as u32 == 1 << 31 => "INT32_MIN".into(),
        "int" => (v as i32).to_string(),
        "int64_t" if v == 1 << 63 => "INT64_MIN".into(),
        "int64_t" => format!("{}{}", v as i64, if v as i64 as i32 as i64 == v as i64 { "" } else { "LL" }),
        "uint8_t" | "uint16_t" if v < 256 => v.to_string(),
        _ if v > u32::MAX as u64 => format!("0x{v:x}ULL"),
        _ if v > i32::MAX as u64 => format!("0x{v:x}u"),
        _ if v < 65536 => v.to_string(),
        _ => format!("0x{v:x}"),
    }
}
fn flotante(x: f64, s: String) -> String {
    if x.is_finite() { s } else if x.is_nan() { "__builtin_nan(\"\")".into() } else if x > 0.0 { "__builtin_inf()".into() } else { "-__builtin_inf()".into() }
}
fn literal_bytes(b: &[u8]) -> String {
    // Se parte por bytes, así que un trozo puede no ser UTF-8 completo: todo lo que no es ASCII va en octal.
    let mut s = String::from("\"");
    for c in b {
        match c {
            b'"' | b'\\' | b'?' => { s.push('\\'); s.push(*c as char) }
            b'\n' => s.push_str("\\n"),
            32..127 => s.push(*c as char),
            _ => { let _ = write!(s, "\\{c:03o}"); }
        }
    }
    s + "\""
}

/// `*(T *)&x` se escribe `x` cuando `x` se declara con ese tipo.
pub(crate) fn aclarar(t: &str, g: &Globales) -> String {
    let mut s = String::with_capacity(t.len());
    let mut i = 0;
    for (k, _) in t.match_indices("*(") {
        if k < i { continue }
        let Some((ty, n, fin)) = acceso(t, k) else { continue };
        let (de, bajo) = match (g.sueltas.get(n), g.tablas.get(n)) { (Some(d), _) => (*d, n.to_string()), (_, Some(d)) => (*d, format!("{n}[0]")), _ => continue };
        if ancho_de(de) != ancho_de(ty) { continue }
        let inicio = t[..k].rfind('\n').map_or(0, |x| x + 1);
        let destino = t[inicio..k].bytes().all(|c| c == b' ') && t[fin..].starts_with(" = ");
        let real = |t: &str| matches!(t, "float" | "double");
        let nuevo = if de == ty || destino && !real(de) && !real(ty) { bajo } else if !real(de) && !real(ty) { format!("({ty}){bajo}") } else { continue };
        s.push_str(&t[i..k]);
        s.push_str(&nuevo);
        i = fin;
    }
    s.push_str(&t[i..]);
    s
}

// ---- Unidad ----

/// Preludio y declaraciones de lo importado, con el tipo de cada cosa.
pub(crate) fn cabecera(p: &Prog, d: &Datos, g: &Globales, fs: &[m::Funcion]) -> String {
    let elf = p.bin.formato == Formato::Elf;
    let mut s = format!("{}\n/* Importaciones */\n", lev_nucleo::c::PRELUDIO);
    let llamadas: FxHashSet<u32> = fs.iter().flat_map(|f| &f.llamadas).filter_map(|l| if let m::Destino::Importacion(k) = l.a { Some(k) } else { None }).collect();
    let mut vistas: BTreeSet<&str> = BTreeSet::new();
    let ya = |n: &str| lev_nucleo::c::PRELUDIO.contains(&format!(" {n}("));
    // Con adornos (C++), el nombre con el que se enlaza es otro.
    let enlace = |k: usize, n: &str| {
        let o = p.bin.importaciones[k].original.split('@').next().unwrap_or_default();
        let otro = if elf && o != n && !o.is_empty() && !o.contains(['"', '\\', '\n']) { format!(" __asm__(\"{o}\")") } else { String::new() };
        otro + if d.debiles.contains(o) { " __attribute__((weak))" } else { "" }
    };
    // Primero las que se llaman: una misma importación puede figurar varias veces.
    let mut orden: Vec<usize> = (0..p.importadas.len()).collect();
    orden.sort_by_key(|k| !llamadas.contains(&(*k as u32)));
    for k in orden {
        let n = p.importadas[k].as_str();
        let partes = matches!((lev_nucleo::c::en_macro(n), &p.protos[k]), (Some(n), Some(f)) if f.params.len() != n);
        if ya(n) && !partes || !vistas.insert(n) {
            continue;
        }
        let e = enlace(k, n);
        let _ = match &p.protos[k] {
            Some(f) => writeln!(s, "{}{e};", lev_nucleo::func::Firma { nombre: if partes { format!("({n})") } else { n.into() }, ..f.clone() }.declaracion()),
            None if g.ajenos.contains(n) && !llamadas.contains(&(k as u32)) => writeln!(s, "extern uint8_t {n}[]{e};"),
            None => writeln!(s, "uint64_t {n}(){e};"),
        };
    }
    let propias: FxHashSet<&str> = p.nombres.values().map(|n| n.as_str()).collect();
    // Sin esto el enlazador copiaría el dato al ejecutable y la biblioteca seguiría usando el suyo.
    if !d.copias.is_empty() { s.push_str("#if defined(__has_attribute)\n#if __has_attribute(nodirect_extern_access)\n#define DE_FUERA __attribute__((nodirect_extern_access))\n#endif\n#endif\n#ifndef DE_FUERA\n#define DE_FUERA\n#endif\n") }
    for (n, copia) in d.copias.values().map(|c| (&c.1, true)).chain(g.ajenos.iter().filter(|n| !propias.contains(n.as_str())).map(|n| (n, false))) {
        if !n.is_empty() && !ya(n) && vistas.insert(n) { let _ = writeln!(s, "extern uint8_t {n}[]{};", if copia { " DE_FUERA" } else { "" }); }
    }
    s
}

pub(crate) fn unidad(p: &Prog, d: &Datos, nombre: &str, fs: Vec<m::Funcion>, g: &Globales, preludio: String) -> m::Unidad {
    let b = &p.bin;
    let secciones = b.regiones.iter().map(|r| {
        let n = r.nombre.trim_start_matches(['.', '_']);
        let clase = if r.x { m::ClaseSeccion::Codigo } else if n.starts_with("rodata") || n.starts_with("rdata") || n.contains("const") { m::ClaseSeccion::Constantes }
            else if n.starts_with("data") || n.starts_with("bss") || n.starts_with("tbss") || n.starts_with("tdata") || n.starts_with("common") { m::ClaseSeccion::Datos } else { m::ClaseSeccion::Tablas };
        m::Seccion { nombre: r.nombre.clone(), dir: r.dir, tam: r.tam, clase }
    }).collect();
    let citadas: FxHashSet<u64> = fs.iter().flat_map(|f| f.cadenas.iter().copied()).chain(d.citadas.iter().copied()).collect();
    // `main` es lo que el punto de entrada entrega al cargador de C.
    let entregada = b.entrada.and_then(|e| fs.iter().find(|f| f.dir == e)).into_iter().flat_map(|f| &f.llamadas).filter(|l| match l.a { m::Destino::Importacion(k) => p.importadas[k as usize].starts_with("__libc_start_main"), _ => true }).find_map(|l| if let Some(Valor::Funcion(d)) = l.args.first() { Some(*d) } else { None });
    let principal = b.funciones.iter().find(|f| Some(f.dir) == entregada && b.formato == Formato::Elf).or_else(|| b.funciones.iter().find(|f| f.origen == Origen::ArgumentoDeEntrada)).or_else(|| b.funciones.iter().find(|f| f.nombre.as_deref() == Some("main"))).map(|f| f.dir);
    m::Unidad {
        nombre: nombre.into(),
        lenguaje: "c".into(),
        clase: if b.clase == Clase::Biblioteca { m::ClaseUnidad::Biblioteca } else { m::ClaseUnidad::Ejecutable },
        entrada: b.entrada,
        principal,
        cadenas: b.cadenas.iter().filter(|c| citadas.contains(&c.dir)).map(|c| m::Cadena { dir: c.dir, texto: c.texto.clone() }).collect(),
        punteros: d.punteros.iter().filter_map(|x| if let Apunta::A(v) = x.1 { Some((*x.0, *v)) } else { None }).collect(),
        importaciones: b.importaciones.iter().zip(&p.importadas).map(|(i, n)| m::Importacion { nombre: n.clone(), biblioteca: i.biblioteca.clone() }).collect(),
        exportaciones: if b.clase == Clase::Biblioteca { b.simbolos.iter().filter(|s| s.exportado && s.es_funcion && p.nombres.contains_key(&s.dir)).map(|s| m::Exportacion { nombre: sanear(&s.nombre), dir: s.dir }).collect() } else { vec![] },
        enlaza: d.bibliotecas.clone(),
        secciones,
        datos: g.datos.clone(),
        funciones: fs,
        preludio,
        ..Default::default()
    }
}
