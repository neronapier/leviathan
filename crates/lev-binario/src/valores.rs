//! Lo que se recuerda de los registros al recorrer una función de las arquitecturas sin decodificador externo: constantes
//! que forma el código, valores leídos de la GOT y pasos del cálculo de una tabla de salto.

use crate::analisis::{Contexto, Flujo, Tabla};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Valor {
    Const(u64),
    /// Lo que guarda una ranura de importación.
    Ranura(u64),
    /// Página 0 leída de la GOT de MIPS: una dirección, aunque sea cero.
    Pagina0,
    /// Constante más algo que no se conoce: entrada de una tabla.
    Punto(u64),
    Carga { tabla: u64, ancho: u8, signo: bool },
    Destino { tabla: u64, ancho: u8, signo: bool, desp: u8, base: u64 },
}
use Valor::*;

pub const REGISTROS: usize = 32;

pub struct Registros {
    r: [Option<Valor>; REGISTROS],
    /// Última dirección que recibió cada registro: el compilador puede calcular la de la tabla lejos del salto.
    ultima: [Option<Valor>; REGISTROS],
    /// Escritos en el camino actual: su última dirección ya no vale.
    escrito: u32,
    /// Los que traen un valor al entrar: es lo que tienen en un camino que no los ha escrito.
    fijos: u32,
    /// Escritos con la mitad alta de una constante: lo que se forme con ellos no es una dirección (MIPS).
    pub altos: u32,
    /// Entradas que deja pasar la última comprobación de límites.
    pub cota: Option<u32>,
    /// Última comparación con una constante (ARM).
    pub cmp: Option<u32>,
    /// Instrucciones que quedan de un bloque IT (Thumb).
    pub it: u8,
    /// Lo que vale `gp` en código independiente de la posición (MIPS).
    pub gp: Option<u64>,
    /// Dirección de la GOT calculada por la función, en un registro cualquiera (SPARC).
    pub got: Option<u64>,
    /// `gp`, `got` y las páginas de la GOT guardados en el marco; `None` si el hueco también guarda otra cosa.
    marco: Vec<(i64, Option<Valor>)>,
    /// `fp` es una copia de `sp`.
    pub fp: bool,
    /// Lo que valen LR y CTR (PowerPC).
    pub enlace: Option<Valor>,
    pub cuenta: Option<Valor>,
    /// Lo que valen al llegar a cada destino de un salto: lo que tienen en común los saltos ya vistos (m68k).
    llegan: FxHashMap<u64, [Option<Valor>; REGISTROS]>,
    masc: u64,
}

impl Registros {
    pub fn nuevo(bits: u8) -> Self {
        Registros { r: [None; REGISTROS], ultima: [None; REGISTROS], escrito: 0, fijos: 0, altos: 0, cota: None, cmp: None, it: 0, gp: None, got: None, marco: vec![], fp: false, enlace: None, cuenta: None, llegan: FxHashMap::default(), masc: if bits == 32 { 0xffff_ffff } else { u64::MAX } }
    }
    /// Valor que un registro trae al entrar en la función.
    pub fn trae(&mut self, n: usize, v: u64) {
        self.ultima[n] = Some(Const(v));
        self.fijos |= 1 << n;
    }
    /// Empieza un camino nuevo.
    pub fn olvida(&mut self) {
        self.r = [None; REGISTROS];
        self.escrito = 0;
        (self.cota, self.cmp, self.it) = (None, None, 0);
        (self.enlace, self.cuenta) = (None, None);
    }
    /// Anota lo que valen al saltar a `d`; `None`, a los casos de una tabla.
    pub fn anota(&mut self, d: Option<u64>) {
        let r = self.r;
        self.llegan.entry(d.unwrap_or(u64::MAX)).and_modify(|v| v.iter_mut().zip(&r).for_each(|(a, b)| if *a != *b { *a = None })).or_insert(r);
    }
    /// Empieza un camino nuevo en un destino, con lo anotado.
    pub fn llega(&mut self, d: u64) {
        self.olvida();
        if let Some(r) = self.llegan.get(&d).or_else(|| self.llegan.get(&u64::MAX)) { self.r = *r }
    }
    /// Una llamada pisa los registros de la máscara.
    pub fn llamada(&mut self, volatiles: u32) {
        (0..REGISTROS).filter(|n| volatiles >> n & 1 != 0).for_each(|n| self.pon(n, None));
    }
    pub fn val(&self, n: usize) -> Option<Valor> {
        self.r[n].or(if self.escrito >> n & 1 == 0 { self.ultima[n] } else { None })
    }
    pub fn constante(&self, n: usize) -> Option<u64> {
        if let Some(Const(v)) = self.val(n) { Some(v) } else { None }
    }
    pub fn pon(&mut self, n: usize, v: Option<Valor>) {
        self.escrito |= 1 << n;
        self.r[n] = v;
        // Los números pequeños son contadores o tamaños, no direcciones.
        if (matches!(v, Some(Const(v)) if v > 0xfff) || v == Some(Pagina0))
            && self.fijos >> n & 1 == 0
            // Donde estuvo `gp`, es lo que se supone; la mitad alta de una constante no es una dirección.
            && self.altos >> n & 1 == 0
            && (self.gp.is_none() || self.ultima[n] != self.gp.map(Const))
        {
            self.ultima[n] = v;
        }
    }
    /// Guarda un registro en el marco.
    pub fn guarda(&mut self, k: i64, n: usize) {
        let v = self.val(n).filter(|v| matches!(v, Const(x) if self.gp == Some(*x) || self.got == Some(*x) || *x > 0xffff && x & 0xffff == 0) || *v == Pagina0);
        if let Some(m) = self.marco.iter_mut().find(|m| m.0 == k) {
            m.1 = m.1.filter(|x| Some(*x) == v);
        } else if self.marco.len() < 256 {
            self.marco.push((k, v));
        }
    }
    pub fn guardado(&self, k: i64) -> Option<Valor> {
        self.marco.iter().find(|m| m.0 == k)?.1
    }
    pub fn suma(&self, a: Option<Valor>, b: Option<Valor>) -> Option<Valor> {
        let m = |a: u64, b: u64| a.wrapping_add(b) & self.masc;
        match (a, b) {
            (Some(Const(a)), Some(Const(b))) => Some(Const(m(a, b))),
            (Some(Const(t)), None) | (None, Some(Const(t))) if t > 0xfff => Some(Punto(t)),
            (Some(Pagina0), None) | (None, Some(Pagina0)) => Some(Punto(0)),
            (Some(Pagina0), Some(Const(k))) | (Some(Const(k)), Some(Pagina0)) => Some(Const(k)),
            (Some(Punto(t)), Some(Const(k))) | (Some(Const(k)), Some(Punto(t))) => Some(Punto(m(t, k))),
            (Some(Carga { tabla, ancho, signo }), Some(Const(base))) | (Some(Const(base)), Some(Carga { tabla, ancho, signo })) => Some(Destino { tabla, ancho, signo, desp: 0, base }),
            (Some(Destino { tabla, ancho, signo, desp, base }), Some(Const(k))) | (Some(Const(k)), Some(Destino { tabla, ancho, signo, desp, base })) => Some(Destino { tabla, ancho, signo, desp, base: m(base, k) }),
            _ => None,
        }
    }
    pub fn suma_k(&self, a: Option<Valor>, k: i64) -> Option<Valor> {
        if k == 0 { a } else { a.and_then(|a| self.suma(Some(a), Some(Const(k as u64 & self.masc)))) }
    }
    /// Lectura de `ancho` bytes en `a` más un desplazamiento.
    pub fn lee(&self, cx: &Contexto, a: Option<Valor>, k: i64, ancho: u8, signo: bool) -> Option<Valor> {
        match self.suma_k(a, k)? {
            Const(d) if cx.ranuras.contains_key(&d) => Some(Ranura(d)),
            Const(d) if usize::from(ancho) == cx.bin.arquitectura.bytes_puntero() => {
                let fija = cx.bin.region(d).is_some_and(|r| !r.w && !(r.x && cx.bin.arquitectura.es_mips()) || r.nombre.starts_with(".got") || r.nombre.starts_with(".data.rel.ro"));
                match cx.bin.puntero(d).filter(|_| fija)? {
                    0 if cx.bin.arquitectura.es_mips() => Some(Pagina0),
                    0 => None,
                    v => Some(Const(v)),
                }
            }
            Punto(tabla) => Some(Carga { tabla, ancho, signo }),
            _ => None,
        }
    }
    /// Salto al valor de un registro.
    pub fn salta(&self, cx: &Contexto, v: Option<Valor>, tablas: &mut Vec<Tabla>) -> Flujo {
        let limite = self.cota;
        match v {
            Some(Const(d)) if cx.bin.es_codigo(d) => return Flujo::Salto(d),
            Some(Ranura(d)) => return Flujo::SaltoRanura(d),
            Some(Carga { tabla, ancho, .. }) if usize::from(ancho) == cx.bin.arquitectura.bytes_puntero() => tablas.push(Tabla::Absoluta { dir: tabla, limite }),
            Some(Destino { tabla, ancho, signo, desp, base }) => tablas.push(Tabla::Relativa { dir: tabla, ancho, signo, desp, base, limite }),
            _ => {}
        }
        Flujo::SaltoIndirecto
    }
    /// Llamada al valor de un registro. `Sigue` si no se sabe a quién.
    pub fn llama(&self, cx: &Contexto, v: Option<Valor>) -> Flujo {
        match v {
            Some(Const(d)) if cx.bin.es_codigo(d) => Flujo::Llamada(d),
            Some(Ranura(d)) => Flujo::LlamadaRanura(d),
            _ => Flujo::Sigue,
        }
    }
}

/// Texto de una instrucción.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Texto {
    pub nemonico: String,
    pub operandos: String,
    /// Destino de un salto o una llamada directos.
    pub destino: Option<u64>,
    /// Salto o retorno: la siguiente empieza bloque.
    pub termina_bloque: bool,
}
