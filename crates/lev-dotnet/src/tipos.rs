//! Sistema de tipos y firmas (§II.23.2).

use crate::meta::comprimido;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// Nombre de un tipo definido o referido. `def` es la fila de TypeDef si pertenece al módulo.
#[derive(Debug)]
pub struct Nom {
    pub ns: Arc<str>,
    pub nombre: Arc<str>,
    pub padre: Option<Arc<Nom>>,
    pub def: u32,
    pub valor: Option<bool>,
    pub ensamblado: Arc<str>,
}

impl PartialEq for Nom {
    fn eq(&self, o: &Nom) -> bool {
        if self.def != 0 || o.def != 0 {
            return self.def == o.def;
        }
        std::ptr::eq(self, o) || (self.nombre == o.nombre && self.ns == o.ns && self.padre == o.padre)
    }
}
impl Eq for Nom {}
impl Hash for Nom {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.nombre.hash(h);
    }
}

impl Nom {
    /// Nombre completo con «/» entre tipos anidados.
    pub fn completo(&self) -> String {
        let mut partes = vec![&*self.nombre];
        let mut n = self;
        while let Some(p) = &n.padre {
            n = p;
            partes.push(&n.nombre);
        }
        partes.reverse();
        let s = partes.join("/");
        if n.ns.is_empty() { s } else { format!("{}.{}", n.ns, s) }
    }
    /// Cuántos tipos hay de este al más externo.
    pub fn hondura(&self) -> usize {
        let (mut n, mut k) = (self, 1);
        while let Some(p) = &n.padre {
            n = p;
            k += 1;
        }
        k
    }
    pub fn raiz(&self) -> &Nom {
        let mut n = self;
        while let Some(p) = &n.padre {
            n = p;
        }
        n
    }
    pub fn es(&self, ns: &str, nombre: &str) -> bool {
        self.padre.is_none() && &*self.nombre == nombre && &*self.ns == ns
    }
    /// Cantidad de parámetros genéricos que declara el propio nombre (sufijo «`n»).
    pub fn aridad(&self) -> usize {
        aridad_nombre(&self.nombre)
    }
}

pub fn aridad_nombre(n: &str) -> usize {
    n.rfind('`').and_then(|i| n[i + 1..].parse().ok()).filter(|n| *n < 1000).unwrap_or(0)
}

pub fn sin_aridad(n: &str) -> &str {
    match n.rfind('`') {
        Some(i) if i > 0 && !n[i + 1..].is_empty() && n[i + 1..].bytes().all(|c| c.is_ascii_digit()) => &n[..i],
        _ => n,
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Tipo {
    Void,
    Bool,
    Char,
    I1,
    U1,
    I2,
    U2,
    I4,
    U4,
    I8,
    U8,
    R4,
    R8,
    IntPtr,
    UIntPtr,
    Cadena,
    Objeto,
    RefTipada,
    /// Clase, estructura, interfaz... con sus argumentos genéricos (todos, incluidos los del tipo contenedor).
    N(Arc<Nom>, Arc<[Tipo]>),
    Ptr(Arc<Tipo>),
    Ref(Arc<Tipo>),
    /// Matriz; rango 0 = vector de una dimensión con base cero.
    Mat(Arc<Tipo>, u32),
    /// Parámetro genérico del tipo.
    Var(u32),
    /// Parámetro genérico del método.
    MVar(u32),
    Func(Arc<Firma>),
    /// Modificador personalizado (obligatorio o no) sobre un tipo.
    Mod(bool, Arc<Nom>, Arc<Tipo>),
    /// Tipo del literal `null`.
    Nulo,
    Desconocido,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Firma {
    pub conv: u8,
    pub n_gen: u32,
    pub ret: Tipo,
    pub params: Vec<Tipo>,
    /// Posición del centinela en llamadas vararg.
    pub centinela: Option<usize>,
}

impl Default for Tipo {
    fn default() -> Self {
        Tipo::Desconocido
    }
}

impl Firma {
    pub fn con_this(&self) -> bool {
        self.conv & 0x20 != 0
    }
    pub fn this_explicito(&self) -> bool {
        self.conv & 0x40 != 0
    }
    pub fn sustituir(&self, t: &[Tipo], m: &[Tipo]) -> Firma {
        Firma {
            conv: self.conv,
            n_gen: self.n_gen,
            ret: self.ret.sustituir(t, m),
            params: self.params.iter().map(|p| p.sustituir(t, m)).collect(),
            centinela: self.centinela,
        }
    }
}

pub fn sin_args() -> Arc<[Tipo]> {
    static V: std::sync::OnceLock<Arc<[Tipo]>> = std::sync::OnceLock::new();
    V.get_or_init(|| Arc::from(Vec::new())).clone()
}

impl Tipo {
    pub fn sustituir(&self, t: &[Tipo], m: &[Tipo]) -> Tipo {
        if t.is_empty() && m.is_empty() {
            return self.clone();
        }
        match self {
            Tipo::Var(i) => t.get(*i as usize).cloned().unwrap_or_else(|| self.clone()),
            Tipo::MVar(i) => m.get(*i as usize).cloned().unwrap_or_else(|| self.clone()),
            Tipo::N(n, a) if !a.is_empty() => Tipo::N(n.clone(), a.iter().map(|x| x.sustituir(t, m)).collect()),
            Tipo::Ptr(x) => Tipo::Ptr(Arc::new(x.sustituir(t, m))),
            Tipo::Ref(x) => Tipo::Ref(Arc::new(x.sustituir(t, m))),
            Tipo::Mat(x, r) => Tipo::Mat(Arc::new(x.sustituir(t, m)), *r),
            Tipo::Mod(r, n, x) => Tipo::Mod(*r, n.clone(), Arc::new(x.sustituir(t, m))),
            Tipo::Func(f) => Tipo::Func(Arc::new(f.sustituir(t, m))),
            _ => self.clone(),
        }
    }

    /// Quita modificadores personalizados de los niveles externos.
    pub fn pelado(&self) -> &Tipo {
        let mut t = self;
        while let Tipo::Mod(_, _, x) = t {
            t = x;
        }
        t
    }

    pub fn limpio(&self) -> Tipo {
        match self {
            Tipo::Mod(_, _, x) => x.limpio(),
            Tipo::Ref(x) => Tipo::Ref(Arc::new(x.limpio())),
            Tipo::Ptr(x) => Tipo::Ptr(Arc::new(x.limpio())),
            Tipo::Mat(x, r) => Tipo::Mat(Arc::new(x.limpio()), *r),
            _ => self.clone(),
        }
    }

    pub fn nom(&self) -> Option<&Arc<Nom>> {
        match self {
            Tipo::N(n, _) => Some(n),
            _ => None,
        }
    }
    pub fn args(&self) -> &[Tipo] {
        match self {
            Tipo::N(_, a) => a,
            _ => &[],
        }
    }
    pub fn es(&self, ns: &str, nombre: &str) -> bool {
        matches!(self, Tipo::N(n, _) if n.es(ns, nombre))
    }
    pub fn apuntado(&self) -> Option<&Tipo> {
        match self {
            Tipo::Ref(t) | Tipo::Ptr(t) => Some(t),
            _ => None,
        }
    }
    pub fn es_ref(&self) -> bool {
        matches!(self, Tipo::Ref(_))
    }
    pub fn es_entero32(&self) -> bool {
        matches!(self, Tipo::I1 | Tipo::U1 | Tipo::I2 | Tipo::U2 | Tipo::I4 | Tipo::U4 | Tipo::Char | Tipo::Bool)
    }
    pub fn es_entero(&self) -> bool {
        self.es_entero32() || matches!(self, Tipo::I8 | Tipo::U8 | Tipo::IntPtr | Tipo::UIntPtr)
    }
    pub fn es_flotante(&self) -> bool {
        matches!(self, Tipo::R4 | Tipo::R8)
    }
    pub fn es_numero(&self) -> bool {
        self.es_entero() || self.es_flotante()
    }
    pub fn sin_signo(&self) -> bool {
        matches!(self, Tipo::U1 | Tipo::U2 | Tipo::U4 | Tipo::U8 | Tipo::UIntPtr | Tipo::Char | Tipo::Bool)
    }
    /// Tamaño en bytes de los primitivos.
    pub fn tam(&self) -> Option<u32> {
        Some(match self {
            Tipo::Bool | Tipo::I1 | Tipo::U1 => 1,
            Tipo::Char | Tipo::I2 | Tipo::U2 => 2,
            Tipo::I4 | Tipo::U4 | Tipo::R4 => 4,
            Tipo::I8 | Tipo::U8 | Tipo::R8 => 8,
            _ => return None,
        })
    }
    /// ¿Aparece `f` en algún nivel?
    pub fn alguno(&self, f: &mut dyn FnMut(&Tipo) -> bool) -> bool {
        if f(self) {
            return true;
        }
        match self {
            Tipo::N(_, a) => a.iter().any(|x| x.alguno(f)),
            Tipo::Ptr(x) | Tipo::Ref(x) | Tipo::Mat(x, _) | Tipo::Mod(_, _, x) => x.alguno(f),
            Tipo::Func(s) => s.ret.alguno(f) || s.params.iter().any(|x| x.alguno(f)),
            _ => false,
        }
    }
    pub fn primitivo(nombre: &str) -> Option<Tipo> {
        Some(match nombre {
            "Void" => Tipo::Void,
            "Boolean" => Tipo::Bool,
            "Char" => Tipo::Char,
            "SByte" => Tipo::I1,
            "Byte" => Tipo::U1,
            "Int16" => Tipo::I2,
            "UInt16" => Tipo::U2,
            "Int32" => Tipo::I4,
            "UInt32" => Tipo::U4,
            "Int64" => Tipo::I8,
            "UInt64" => Tipo::U8,
            "Single" => Tipo::R4,
            "Double" => Tipo::R8,
            "IntPtr" => Tipo::IntPtr,
            "UIntPtr" => Tipo::UIntPtr,
            "String" => Tipo::Cadena,
            "Object" => Tipo::Objeto,
            "TypedReference" => Tipo::RefTipada,
            _ => return None,
        })
    }
    pub fn nombre_primitivo(&self) -> Option<&'static str> {
        Some(match self {
            Tipo::Void => "Void",
            Tipo::Bool => "Boolean",
            Tipo::Char => "Char",
            Tipo::I1 => "SByte",
            Tipo::U1 => "Byte",
            Tipo::I2 => "Int16",
            Tipo::U2 => "UInt16",
            Tipo::I4 => "Int32",
            Tipo::U4 => "UInt32",
            Tipo::I8 => "Int64",
            Tipo::U8 => "UInt64",
            Tipo::R4 => "Single",
            Tipo::R8 => "Double",
            Tipo::IntPtr => "IntPtr",
            Tipo::UIntPtr => "UIntPtr",
            Tipo::Cadena => "String",
            Tipo::Objeto => "Object",
            Tipo::RefTipada => "TypedReference",
            _ => return None,
        })
    }
}

/// Quien sabe convertir un token TypeDefOrRef en tipo.
pub trait Resolutor {
    fn nombre_de(&self, tabla: usize, fila: u32, valor: Option<bool>) -> Option<Arc<Nom>>;
    fn tipo_de(&self, tabla: usize, fila: u32, prof: u32) -> Tipo;
}

pub struct LectorFirma<'a> {
    pub d: &'a [u8],
    pub p: usize,
    pub r: &'a dyn Resolutor,
    pub prof: u32,
}

const PROF_MAX: u32 = 60;
/// Nodos que puede tener una firma, contando los TypeSpec que cita. Uno que se cita a sí mismo crecería sin fin.
const NODOS_MAX: u32 = 60_000;
thread_local!(static NODOS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });

impl<'a> LectorFirma<'a> {
    pub fn nuevo(d: &'a [u8], r: &'a dyn Resolutor, prof: u32) -> Self {
        // Las firmas citadas se leen con `prof` mayor que cero, en el mismo hilo y dentro de la que las cita.
        if prof == 0 {
            NODOS.set(0);
        }
        LectorFirma { d, p: 0, r, prof }
    }
    fn byte(&mut self) -> Option<u8> {
        let b = *self.d.get(self.p)?;
        self.p += 1;
        Some(b)
    }
    pub fn num(&mut self) -> Option<u32> {
        let (v, n) = comprimido(self.d, self.p)?;
        self.p += n;
        Some(v)
    }
    fn token(&mut self) -> Option<(usize, u32)> {
        let v = self.num()?;
        Some(([2, 1, 0x1b, 99][(v & 3) as usize], v >> 2))
    }

    pub fn tipo(&mut self) -> Option<Tipo> {
        self.prof += 1;
        NODOS.set(NODOS.get() + 1);
        if self.prof > PROF_MAX || NODOS.get() > NODOS_MAX {
            return None;
        }
        let r = self.tipo_();
        self.prof -= 1;
        r
    }

    fn tipo_(&mut self) -> Option<Tipo> {
        Some(match self.byte()? {
            0x01 => Tipo::Void,
            0x02 => Tipo::Bool,
            0x03 => Tipo::Char,
            0x04 => Tipo::I1,
            0x05 => Tipo::U1,
            0x06 => Tipo::I2,
            0x07 => Tipo::U2,
            0x08 => Tipo::I4,
            0x09 => Tipo::U4,
            0x0a => Tipo::I8,
            0x0b => Tipo::U8,
            0x0c => Tipo::R4,
            0x0d => Tipo::R8,
            0x0e => Tipo::Cadena,
            0x0f => Tipo::Ptr(Arc::new(self.tipo()?)),
            0x10 => Tipo::Ref(Arc::new(self.tipo()?)),
            c @ (0x11 | 0x12) => {
                let (t, f) = self.token()?;
                if t == crate::meta::t::TYPESPEC {
                    self.r.tipo_de(t, f, self.prof)
                } else {
                    let n = self.r.nombre_de(t, f, Some(c == 0x11))?;
                    normal(n, sin_args())
                }
            }
            0x13 => Tipo::Var(self.num()?),
            0x14 => {
                let e = self.tipo()?;
                let rango = self.num()?;
                for _ in 0..2 {
                    let n = self.num()?;
                    for _ in 0..n {
                        self.num()?;
                    }
                }
                if rango == 0 || rango > 32 {
                    return None;
                }
                Tipo::Mat(Arc::new(e), rango)
            }
            0x15 => {
                let c = self.byte()?;
                let (t, f) = self.token()?;
                let nom = self.r.nombre_de(t, f, Some(c == 0x11))?;
                let n = self.num()?;
                if n as usize > self.d.len() - self.p.min(self.d.len()) {
                    return None;
                }
                let mut a = Vec::with_capacity(n as usize);
                for _ in 0..n {
                    a.push(self.tipo()?);
                }
                Tipo::N(nom, a.into())
            }
            0x16 => Tipo::RefTipada,
            0x18 => Tipo::IntPtr,
            0x19 => Tipo::UIntPtr,
            0x1b => Tipo::Func(Arc::new(self.metodo()?)),
            0x1c => Tipo::Objeto,
            0x1d => Tipo::Mat(Arc::new(self.tipo()?), 0),
            0x1e => Tipo::MVar(self.num()?),
            c @ (0x1f | 0x20) => {
                let (t, f) = self.token()?;
                let n = self.r.nombre_de(t, f, None)?;
                Tipo::Mod(c == 0x1f, n, Arc::new(self.tipo()?))
            }
            0x45 => self.tipo()?, // PINNED: lo consulta aparte quien lee las locales.
            _ => return None,
        })
    }

    /// Firma de método, de MemberRef o de puntero a función.
    pub fn metodo(&mut self) -> Option<Firma> {
        let conv = self.byte()?;
        let n_gen = if conv & 0x10 != 0 { self.num()? } else { 0 };
        let n = self.num()? as usize;
        if n > self.d.len() {
            return None;
        }
        let ret = self.tipo()?;
        let mut params = Vec::with_capacity(n);
        let mut centinela = None;
        for i in 0..n {
            if self.d.get(self.p) == Some(&0x41) {
                self.p += 1;
                centinela = Some(i);
            }
            params.push(self.tipo()?);
        }
        Some(Firma { conv, n_gen, ret, params, centinela })
    }
}

/// Reduce `System.Int32` y compañía a su primitivo.
pub fn normal(n: Arc<Nom>, a: Arc<[Tipo]>) -> Tipo {
    if a.is_empty() && n.padre.is_none() && &*n.ns == "System" {
        if let Some(p) = Tipo::primitivo(&n.nombre) {
            return p;
        }
    }
    Tipo::N(n, a)
}
