//! Descripción de tipos (del módulo o de la biblioteca base) y resumen incrustado de la API pública de .NET.
//!
//! El resumen (`datos/api.bin`) lo genera `examples/generar_api.rs` con el lector de este mismo crate a partir de
//! los ensamblados de referencia; aporta lo que un ensamblado no dice de sus dependencias: nombres de enumerados,
//! parámetros `out`/`in`/`params`, métodos de extensión, sobrecargas y jerarquías.

use crate::tipos::{Firma, Nom, Tipo, normal, sin_args};
use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Clase {
    Clase,
    Interfaz,
    Estructura,
    Enum,
    Delegado,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Modo {
    Normal,
    Ref,
    Out,
    In,
    /// `ref readonly`
    RefLectura,
    Params,
}

#[derive(Clone, Debug)]
pub struct InfoMetodo {
    pub nombre: Arc<str>,
    pub firma: Firma,
    pub modos: Vec<Modo>,
    pub opcionales: u32,
    pub extension: bool,
    /// Accesor de propiedad, evento u operador (`specialname`).
    pub especial: bool,
    pub virtual_: bool,
    pub fila: u32,
}

#[derive(Clone, Debug)]
pub struct InfoCampo {
    pub nombre: Arc<str>,
    pub tipo: Tipo,
    pub estatico: bool,
}

#[derive(Clone, Debug)]
pub struct InfoTipo {
    pub nom: Arc<Nom>,
    pub clase: Clase,
    pub n_gen: u32,
    pub estatica: bool,
    pub sellada: bool,
    pub banderas: bool,
    pub por_ref: bool,
    pub base: Option<Tipo>,
    pub interfaces: Vec<Tipo>,
    pub subyacente: Tipo,
    pub valores: Vec<(Arc<str>, i64)>,
    pub metodos: HashMap<Arc<str>, Vec<InfoMetodo>>,
    pub campos: Vec<InfoCampo>,
}

pub struct Api {
    datos: Vec<u8>,
    cadenas: Vec<Arc<str>>,
    noms: Vec<Arc<Nom>>,
    indice: HashMap<String, (usize, OnceLock<Option<Arc<InfoTipo>>>)>,
    /// Tipos públicos por espacio de nombres (nombre con aridad).
    pub por_ns: HashMap<Arc<str>, Vec<Arc<str>>>,
}

static COMPRIMIDO: &[u8] = include_bytes!("../datos/api.bin");

pub fn api() -> &'static Api {
    static A: OnceLock<Api> = OnceLock::new();
    A.get_or_init(|| {
        let d = miniz_oxide::inflate::decompress_to_vec(COMPRIMIDO).unwrap_or_default();
        Api::abrir(d).unwrap_or_else(Api::vacia)
    })
}

struct Lec<'a> {
    d: &'a [u8],
    p: usize,
    cad: &'a [Arc<str>],
    noms: &'a [Arc<Nom>],
}

impl Lec<'_> {
    fn n(&mut self) -> Option<u64> {
        let mut v = 0u64;
        let mut s = 0;
        loop {
            let b = *self.d.get(self.p)?;
            self.p += 1;
            v |= ((b & 0x7f) as u64).checked_shl(s)?;
            if b & 0x80 == 0 {
                return Some(v);
            }
            s += 7;
        }
    }
    fn s(&mut self) -> Option<Arc<str>> {
        let i = self.n()? as usize;
        self.cad.get(i).cloned()
    }
    fn tipo(&mut self, prof: u32) -> Option<Tipo> {
        if prof > 60 {
            return None;
        }
        let c = self.n()?;
        Some(match c {
            0..=17 => PRIM[c as usize].clone(),
            20 | 21 => {
                let n = self.noms.get(self.n()? as usize)?.clone();
                if c == 20 {
                    return Some(normal(n, sin_args()));
                }
                let k = self.n()?;
                let a = (0..k).map(|_| self.tipo(prof + 1)).collect::<Option<Vec<_>>>()?;
                Tipo::N(n, a.into())
            }
            22 => Tipo::Ptr(Arc::new(self.tipo(prof + 1)?)),
            23 => Tipo::Ref(Arc::new(self.tipo(prof + 1)?)),
            24 => {
                let r = self.n()? as u32;
                Tipo::Mat(Arc::new(self.tipo(prof + 1)?), r)
            }
            25 => Tipo::Var(self.n()? as u32),
            26 => Tipo::MVar(self.n()? as u32),
            27 => Tipo::Func(Arc::new(self.firma(prof + 1)?)),
            _ => Tipo::Desconocido,
        })
    }
    fn firma(&mut self, prof: u32) -> Option<Firma> {
        let conv = self.n()? as u8;
        let n_gen = self.n()? as u32;
        let k = self.n()?;
        let ret = self.tipo(prof)?;
        let params = (0..k).map(|_| self.tipo(prof)).collect::<Option<Vec<_>>>()?;
        Some(Firma { conv, n_gen, ret, params, centinela: None })
    }
}

const PRIM: [Tipo; 18] = [
    Tipo::Void,
    Tipo::Bool,
    Tipo::Char,
    Tipo::I1,
    Tipo::U1,
    Tipo::I2,
    Tipo::U2,
    Tipo::I4,
    Tipo::U4,
    Tipo::I8,
    Tipo::U8,
    Tipo::R4,
    Tipo::R8,
    Tipo::IntPtr,
    Tipo::UIntPtr,
    Tipo::Cadena,
    Tipo::Objeto,
    Tipo::RefTipada,
];

impl Api {
    fn vacia() -> Api {
        Api { datos: vec![], cadenas: vec![], noms: vec![], indice: HashMap::new(), por_ns: HashMap::new() }
    }

    fn abrir(datos: Vec<u8>) -> Option<Api> {
        let mut l = Lec { d: &datos, p: 0, cad: &[], noms: &[] };
        let n = l.n()?;
        let mut cadenas: Vec<Arc<str>> = Vec::new();
        for _ in 0..n {
            let k = l.n()? as usize;
            cadenas.push(Arc::from(std::str::from_utf8(datos.get(l.p..l.p + k)?).ok()?));
            l.p += k;
        }
        let mut noms: Vec<Arc<Nom>> = Vec::new();
        for _ in 0..l.n()? {
            let ns = cadenas.get(l.n()? as usize)?.clone();
            let nombre = cadenas.get(l.n()? as usize)?.clone();
            let padre = l.n()? as usize;
            let valor = match l.n()? {
                0 => None,
                1 => Some(false),
                _ => Some(true),
            };
            let ensamblado = cadenas.get(l.n()? as usize)?.clone();
            let padre = if padre == 0 { None } else { Some(noms.get(padre - 1)?.clone()) };
            noms.push(Arc::new(Nom { ns, nombre, padre, def: 0, valor, ensamblado }));
        }
        let mut indice = HashMap::new();
        let mut por_ns: HashMap<Arc<str>, Vec<Arc<str>>> = HashMap::new();
        for _ in 0..l.n()? {
            let k = l.n()? as usize;
            let largo = l.n()? as usize;
            let nom = noms.get(k)?;
            indice.insert(nom.completo(), (l.p, OnceLock::new()));
            if nom.padre.is_none() {
                por_ns.entry(nom.ns.clone()).or_default().push(nom.nombre.clone());
            }
            l.p += largo;
        }
        Some(Api { cadenas, noms, indice, por_ns, datos })
    }

    pub fn buscar(&self, completo: &str) -> Option<Arc<InfoTipo>> {
        let (p, c) = self.indice.get(completo)?;
        c.get_or_init(|| self.leer_info(*p).map(Arc::new)).clone()
    }

    fn leer_info(&self, p: usize) -> Option<InfoTipo> {
        let mut l = Lec { d: &self.datos, p, cad: &self.cadenas, noms: &self.noms };
        let nom = self.noms.get(l.n()? as usize)?.clone();
        let clase = [Clase::Clase, Clase::Interfaz, Clase::Estructura, Clase::Enum, Clase::Delegado][(l.n()? as usize).min(4)];
        let n_gen = l.n()? as u32;
        let f = l.n()?;
        let base = if l.n()? == 1 { Some(l.tipo(0)?) } else { None };
        let k = l.n()?;
        let interfaces = (0..k).map(|_| l.tipo(0)).collect::<Option<Vec<_>>>()?;
        let subyacente = l.tipo(0)?;
        let k = l.n()?;
        let mut valores = Vec::new();
        for _ in 0..k {
            let s = l.s()?;
            valores.push((s, l.n()? as i64));
        }
        let mut metodos: HashMap<Arc<str>, Vec<InfoMetodo>> = HashMap::new();
        for _ in 0..l.n()? {
            let nombre = l.s()?;
            let g = l.n()?;
            let opcionales = l.n()? as u32;
            let firma = l.firma(0)?;
            let modos = (0..firma.params.len())
                .map(|_| Some([Modo::Normal, Modo::Ref, Modo::Out, Modo::In, Modo::RefLectura, Modo::Params][(l.n()? as usize).min(5)]))
                .collect::<Option<Vec<_>>>()?;
            metodos.entry(nombre.clone()).or_default().push(InfoMetodo {
                nombre,
                firma,
                modos,
                opcionales,
                extension: g & 1 != 0,
                especial: g & 2 != 0,
                virtual_: g & 4 != 0,
                fila: 0,
            });
        }
        let mut campos = Vec::new();
        for _ in 0..l.n()? {
            let nombre = l.s()?;
            let estatico = l.n()? == 1;
            campos.push(InfoCampo { nombre, estatico, tipo: l.tipo(0)? });
        }
        Some(InfoTipo {
            nom,
            clase,
            n_gen,
            estatica: f & 1 != 0,
            sellada: f & 2 != 0,
            banderas: f & 4 != 0,
            por_ref: f & 8 != 0,
            base,
            interfaces,
            subyacente,
            valores,
            metodos,
            campos,
        })
    }
}

/// Escritor del resumen; solo lo usa el generador.
#[derive(Default)]
pub struct Escritor {
    cad: HashMap<Arc<str>, usize>,
    lista: Vec<Arc<str>>,
    noms: HashMap<String, usize>,
    lista_noms: Vec<Vec<u8>>,
    cuerpos: Vec<(usize, Vec<u8>)>,
}

fn num(o: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        o.push(v as u8 | 0x80);
        v >>= 7;
    }
    o.push(v as u8);
}

impl Escritor {
    fn s(&mut self, s: &str) -> u64 {
        if let Some(i) = self.cad.get(s) {
            return *i as u64;
        }
        let a: Arc<str> = Arc::from(s);
        self.lista.push(a.clone());
        self.cad.insert(a, self.lista.len() - 1);
        self.lista.len() as u64 - 1
    }
    fn nom(&mut self, n: &Nom, valor: Option<bool>) -> u64 {
        let c = n.completo();
        if let Some(i) = self.noms.get(&c) {
            return *i as u64;
        }
        let padre = n.padre.as_ref().map_or(0, |p| self.nom(p, None) + 1);
        let mut o = Vec::new();
        let (a, b, e) = (self.s(&n.ns), self.s(&n.nombre), self.s(&n.ensamblado));
        num(&mut o, a);
        num(&mut o, b);
        num(&mut o, padre);
        num(&mut o, match valor.or(n.valor) { None => 0, Some(false) => 1, Some(true) => 2 });
        num(&mut o, e);
        self.lista_noms.push(o);
        self.noms.insert(c, self.lista_noms.len() - 1);
        self.lista_noms.len() as u64 - 1
    }
    fn tipo(&mut self, o: &mut Vec<u8>, t: &Tipo) {
        if let Some(i) = PRIM.iter().position(|p| p == t) {
            return num(o, i as u64);
        }
        match t {
            Tipo::N(n, a) => {
                num(o, if a.is_empty() { 20 } else { 21 });
                let k = self.nom(n, None);
                num(o, k);
                if !a.is_empty() {
                    num(o, a.len() as u64);
                    a.iter().for_each(|x| self.tipo(o, x));
                }
            }
            Tipo::Ptr(x) => {
                num(o, 22);
                self.tipo(o, x)
            }
            Tipo::Ref(x) => {
                num(o, 23);
                self.tipo(o, x)
            }
            Tipo::Mat(x, r) => {
                num(o, 24);
                num(o, *r as u64);
                self.tipo(o, x)
            }
            Tipo::Var(i) => {
                num(o, 25);
                num(o, *i as u64)
            }
            Tipo::MVar(i) => {
                num(o, 26);
                num(o, *i as u64)
            }
            Tipo::Func(f) => {
                num(o, 27);
                self.firma(o, f)
            }
            Tipo::Mod(_, _, x) => self.tipo(o, x),
            _ => num(o, 40),
        }
    }
    fn firma(&mut self, o: &mut Vec<u8>, f: &Firma) {
        num(o, f.conv as u64);
        num(o, f.n_gen as u64);
        num(o, f.params.len() as u64);
        self.tipo(o, &f.ret);
        f.params.iter().for_each(|p| self.tipo(o, p));
    }
    /// Hay que registrar todos los nombres antes de agregar ningún tipo.
    pub fn registrar(&mut self, i: &InfoTipo) {
        self.nom(&i.nom, Some(matches!(i.clase, Clase::Estructura | Clase::Enum)));
    }
    pub fn agregar(&mut self, i: &InfoTipo) {
        let k = self.nom(&i.nom, None);
        let mut o = Vec::new();
        num(&mut o, k);
        num(&mut o, i.clase as u64);
        num(&mut o, i.n_gen as u64);
        num(&mut o, i.estatica as u64 | (i.sellada as u64) << 1 | (i.banderas as u64) << 2 | (i.por_ref as u64) << 3);
        num(&mut o, i.base.is_some() as u64);
        if let Some(b) = &i.base {
            self.tipo(&mut o, b);
        }
        num(&mut o, i.interfaces.len() as u64);
        i.interfaces.iter().for_each(|t| self.tipo(&mut o, t));
        self.tipo(&mut o, &i.subyacente);
        num(&mut o, i.valores.len() as u64);
        for (n, v) in &i.valores {
            let s = self.s(n);
            num(&mut o, s);
            num(&mut o, *v as u64);
        }
        let mut ms: Vec<&InfoMetodo> = i.metodos.values().flatten().collect();
        ms.sort_by_key(|m| m.fila);
        num(&mut o, ms.len() as u64);
        for m in ms {
            let s = self.s(&m.nombre);
            num(&mut o, s);
            num(&mut o, m.extension as u64 | (m.especial as u64) << 1 | (m.virtual_ as u64) << 2);
            num(&mut o, m.opcionales as u64);
            self.firma(&mut o, &m.firma);
            m.modos.iter().for_each(|x| num(&mut o, *x as u64));
        }
        num(&mut o, i.campos.len() as u64);
        for c in &i.campos {
            let s = self.s(&c.nombre);
            num(&mut o, s);
            num(&mut o, c.estatico as u64);
            self.tipo(&mut o, &c.tipo);
        }
        self.cuerpos.push((k as usize, o));
    }
    pub fn terminar(self) -> Vec<u8> {
        let mut o = Vec::new();
        num(&mut o, self.lista.len() as u64);
        for s in &self.lista {
            num(&mut o, s.len() as u64);
            o.extend_from_slice(s.as_bytes());
        }
        num(&mut o, self.lista_noms.len() as u64);
        self.lista_noms.iter().for_each(|n| o.extend_from_slice(n));
        num(&mut o, self.cuerpos.len() as u64);
        for (k, c) in &self.cuerpos {
            num(&mut o, *k as u64);
            num(&mut o, c.len() as u64);
            o.extend_from_slice(c);
        }
        miniz_oxide::deflate::compress_to_vec(&o, 10)
    }
}
