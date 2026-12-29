//! Tipos de Java, descriptores y firmas genéricas.
use std::sync::Arc;

pub type Nom = Arc<str>;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Tipo {
    Void,
    Bool,
    Byte,
    Char,
    Short,
    Int,
    Long,
    Float,
    Double,
    Clase(Arc<TipoClase>),
    /// Variable de tipo (`T`).
    Var(Nom),
    Arreglo(Arc<Tipo>),
    Comodin,
    Extiende(Arc<Tipo>),
    Super(Arc<Tipo>),
    Nulo,
    /// Desconocido o inferido solo en parte.
    Desc,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TipoClase {
    /// Nombre binario interno: `java/util/Map$Entry`.
    pub nombre: Nom,
    pub args: Vec<Tipo>,
    /// Tipo contenedor cuando está parametrizado: `A<T>.B`.
    pub externo: Option<Tipo>,
}

impl Tipo {
    pub fn clase(n: &str) -> Tipo {
        Tipo::Clase(Arc::new(TipoClase { nombre: n.into(), args: vec![], externo: None }))
    }
    pub fn clase_args(n: &str, args: Vec<Tipo>) -> Tipo {
        Tipo::Clase(Arc::new(TipoClase { nombre: n.into(), args, externo: None }))
    }
    pub fn objeto() -> Tipo {
        Tipo::clase("java/lang/Object")
    }
    pub fn cadena() -> Tipo {
        Tipo::clase("java/lang/String")
    }
    pub fn arreglo(self) -> Tipo {
        Tipo::Arreglo(Arc::new(self))
    }
    pub fn es_prim(&self) -> bool {
        use Tipo::*;
        matches!(self, Bool | Byte | Char | Short | Int | Long | Float | Double)
    }
    pub fn es_ref(&self) -> bool {
        !self.es_prim() && !matches!(self, Tipo::Void)
    }
    /// Enteros que la JVM guarda como `int`.
    pub fn es_int(&self) -> bool {
        use Tipo::*;
        matches!(self, Bool | Byte | Char | Short | Int)
    }
    pub fn es_num(&self) -> bool {
        self.es_prim() && *self != Tipo::Bool
    }
    pub fn ancho(&self) -> bool {
        matches!(self, Tipo::Long | Tipo::Double)
    }
    pub fn nombre_clase(&self) -> Option<&Nom> {
        if let Tipo::Clase(c) = self { Some(&c.nombre) } else { None }
    }
    pub fn es_clase(&self, n: &str) -> bool {
        self.nombre_clase().is_some_and(|c| &**c == n)
    }
    pub fn es_cadena(&self) -> bool {
        self.es_clase("java/lang/String")
    }
    pub fn es_objeto(&self) -> bool {
        self.es_clase("java/lang/Object")
    }
    pub fn elem(&self) -> Option<&Tipo> {
        if let Tipo::Arreglo(e) = self { Some(e) } else { None }
    }
    /// Quita argumentos genéricos (las variables quedan como `Object`; quien conozca el límite debe resolverlas antes).
    pub fn borrado(&self) -> Tipo {
        match self {
            Tipo::Clase(c) if !c.args.is_empty() || c.externo.is_some() => Tipo::clase(&c.nombre),
            Tipo::Arreglo(e) => e.borrado().arreglo(),
            Tipo::Var(_) | Tipo::Comodin | Tipo::Super(_) | Tipo::Desc => Tipo::objeto(),
            Tipo::Extiende(t) => t.borrado(),
            t => t.clone(),
        }
    }
    pub fn tiene_desc(&self) -> bool {
        match self {
            Tipo::Desc => true,
            Tipo::Clase(c) => c.args.iter().any(|a| a.tiene_desc()) || c.externo.as_ref().is_some_and(|e| e.tiene_desc()),
            Tipo::Arreglo(e) | Tipo::Extiende(e) | Tipo::Super(e) => e.tiene_desc(),
            _ => false,
        }
    }
    pub fn tiene_var(&self) -> bool {
        match self {
            Tipo::Var(_) => true,
            Tipo::Clase(c) => c.args.iter().any(|a| a.tiene_var()) || c.externo.as_ref().is_some_and(|e| e.tiene_var()),
            Tipo::Arreglo(e) | Tipo::Extiende(e) | Tipo::Super(e) => e.tiene_var(),
            _ => false,
        }
    }
    pub fn generico(&self) -> bool {
        match self {
            Tipo::Clase(c) => !c.args.is_empty() || c.externo.is_some(),
            Tipo::Arreglo(e) => e.generico(),
            Tipo::Var(_) => true,
            _ => false,
        }
    }
    /// Sustituye variables de tipo.
    /// ¿Alguna variable interior se sustituye por un comodín?
    fn captura(&self, f: &dyn Fn(&str) -> Option<Tipo>) -> bool {
        match self {
            Tipo::Var(v) => matches!(f(v), Some(Tipo::Comodin | Tipo::Extiende(_) | Tipo::Super(_))),
            Tipo::Clase(c) => c.args.iter().chain(&c.externo).any(|a| a.captura(f)),
            Tipo::Arreglo(e) => e.captura(f),
            _ => false,
        }
    }
    pub fn sustituir(&self, f: &dyn Fn(&str) -> Option<Tipo>) -> Tipo {
        match self {
            Tipo::Var(v) => f(v).unwrap_or_else(|| self.clone()),
            Tipo::Clase(c) if !c.args.is_empty() || c.externo.is_some() => Tipo::Clase(Arc::new(TipoClase {
                nombre: c.nombre.clone(),
                args: c
                    .args
                    .iter()
                    .map(|a| {
                        let n = a.sustituir(f);
                        // `Set<Entry<K, V>>` con V = `? extends X` es `Set<? extends Entry<K, ? extends X>>`.
                        if matches!(a, Tipo::Clase(_)) && a.captura(f) { Tipo::Extiende(Arc::new(n)) } else { n }
                    })
                    .collect(),
                externo: c.externo.as_ref().map(|e| e.sustituir(f)),
            })),
            Tipo::Arreglo(e) => match e.sustituir(f) {
                Tipo::Extiende(t) => (*t).clone().arreglo(),
                Tipo::Comodin | Tipo::Super(_) => Tipo::objeto().arreglo(),
                t => t.arreglo(),
            },
            Tipo::Extiende(e) => match e.sustituir(f) {
                t @ (Tipo::Extiende(_) | Tipo::Comodin) => t,
                Tipo::Super(_) => Tipo::Comodin,
                t => Tipo::Extiende(Arc::new(t)),
            },
            Tipo::Super(e) => match e.sustituir(f) {
                t @ (Tipo::Super(_) | Tipo::Comodin) => t,
                Tipo::Extiende(_) => Tipo::Comodin,
                t => Tipo::Super(Arc::new(t)),
            },
            t => t.clone(),
        }
    }
    /// Caja correspondiente a un primitivo.
    pub fn caja(&self) -> Option<&'static str> {
        Some(match self {
            Tipo::Bool => "java/lang/Boolean",
            Tipo::Byte => "java/lang/Byte",
            Tipo::Char => "java/lang/Character",
            Tipo::Short => "java/lang/Short",
            Tipo::Int => "java/lang/Integer",
            Tipo::Long => "java/lang/Long",
            Tipo::Float => "java/lang/Float",
            Tipo::Double => "java/lang/Double",
            _ => return None,
        })
    }
    pub fn desencajar(&self) -> Option<Tipo> {
        Some(match &**self.nombre_clase()? {
            "java/lang/Boolean" => Tipo::Bool,
            "java/lang/Byte" => Tipo::Byte,
            "java/lang/Character" => Tipo::Char,
            "java/lang/Short" => Tipo::Short,
            "java/lang/Integer" => Tipo::Int,
            "java/lang/Long" => Tipo::Long,
            "java/lang/Float" => Tipo::Float,
            "java/lang/Double" => Tipo::Double,
            _ => return None,
        })
    }
    pub fn encajado(&self) -> Tipo {
        self.caja().map(Tipo::clase).unwrap_or_else(|| self.clone())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct ParamTipo {
    pub nombre: Nom,
    pub limites: Vec<Tipo>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DescM {
    pub args: Vec<Tipo>,
    pub ret: Tipo,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct FirmaClase {
    pub params: Vec<ParamTipo>,
    pub superc: Option<Tipo>,
    pub interfaces: Vec<Tipo>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FirmaMetodo {
    pub params: Vec<ParamTipo>,
    pub args: Vec<Tipo>,
    pub ret: Tipo,
    pub lanza: Vec<Tipo>,
}

struct Analizador<'a> {
    b: &'a [u8],
    s: &'a str,
    i: usize,
}

impl<'a> Analizador<'a> {
    fn nuevo(s: &'a str) -> Self {
        Analizador { b: s.as_bytes(), s, i: 0 }
    }
    fn ver(&self) -> u8 {
        self.b.get(self.i).copied().unwrap_or(0)
    }
    fn toma(&mut self, c: u8) -> bool {
        if self.ver() == c && self.i < self.b.len() {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn hasta(&mut self, fin: &[u8]) -> Option<&'a str> {
        let ini = self.i;
        while self.i < self.b.len() && !fin.contains(&self.b[self.i]) {
            self.i += 1;
        }
        if self.i == ini || self.i >= self.b.len() {
            return None;
        }
        self.s.get(ini..self.i)
    }
    fn tipo(&mut self, prof: u32) -> Option<Tipo> {
        if prof > 60 {
            return None;
        }
        let c = self.ver();
        self.i += 1;
        Some(match c {
            b'V' => Tipo::Void,
            b'Z' => Tipo::Bool,
            b'B' => Tipo::Byte,
            b'C' => Tipo::Char,
            b'S' => Tipo::Short,
            b'I' => Tipo::Int,
            b'J' => Tipo::Long,
            b'F' => Tipo::Float,
            b'D' => Tipo::Double,
            b'[' => {
                let mut dims = 1;
                while self.toma(b'[') {
                    dims += 1;
                    if dims > 255 {
                        return None;
                    }
                }
                let mut t = self.tipo(prof + 1)?;
                if t == Tipo::Void {
                    return None;
                }
                for _ in 0..dims {
                    t = t.arreglo();
                }
                t
            }
            b'T' => {
                let n = self.hasta(b";")?;
                self.i += 1;
                Tipo::Var(n.into())
            }
            b'L' => {
                let mut nombre = String::from(self.hasta(b";<")?);
                let mut externo: Option<Tipo> = None;
                loop {
                    let mut args = vec![];
                    if self.toma(b'<') {
                        while !self.toma(b'>') {
                            if self.i >= self.b.len() {
                                return None;
                            }
                            args.push(match self.ver() {
                                b'*' => {
                                    self.i += 1;
                                    Tipo::Comodin
                                }
                                b'+' => {
                                    self.i += 1;
                                    Tipo::Extiende(Arc::new(self.tipo(prof + 1)?))
                                }
                                b'-' => {
                                    self.i += 1;
                                    Tipo::Super(Arc::new(self.tipo(prof + 1)?))
                                }
                                _ => self.tipo(prof + 1)?,
                            });
                        }
                    }
                    let parametrizado = !args.is_empty() || externo.is_some();
                    let t = Tipo::Clase(Arc::new(TipoClase { nombre: nombre.as_str().into(), args, externo: externo.take() }));
                    if self.toma(b';') {
                        break t;
                    }
                    if !self.toma(b'.') {
                        return None;
                    }
                    if parametrizado {
                        externo = Some(t);
                    }
                    nombre.push('$');
                    nombre.push_str(self.hasta(b";<.")?);
                }
            }
            _ => return None,
        })
    }
    fn params(&mut self) -> Option<Vec<ParamTipo>> {
        let mut v = vec![];
        if self.toma(b'<') {
            while !self.toma(b'>') {
                let nombre: Nom = self.hasta(b":")?.into();
                let mut limites = vec![];
                while self.toma(b':') {
                    if self.ver() == b':' {
                        continue;
                    }
                    limites.push(self.tipo(0)?);
                }
                v.push(ParamTipo { nombre, limites });
            }
        }
        Some(v)
    }
}

pub fn tipo_desc(s: &str) -> Option<Tipo> {
    let mut a = Analizador::nuevo(s);
    let t = a.tipo(0)?;
    (a.i == s.len()).then_some(t)
}

pub fn metodo_desc(s: &str) -> Option<DescM> {
    let f = firma_metodo(s)?;
    (f.params.is_empty() && f.lanza.is_empty()).then_some(DescM { args: f.args, ret: f.ret })
}

pub fn firma_metodo(s: &str) -> Option<FirmaMetodo> {
    let mut a = Analizador::nuevo(s);
    let params = a.params()?;
    if !a.toma(b'(') {
        return None;
    }
    let mut args = vec![];
    while !a.toma(b')') {
        let t = a.tipo(0)?;
        if t == Tipo::Void || args.len() > 255 {
            return None;
        }
        args.push(t);
    }
    let ret = a.tipo(0)?;
    let mut lanza = vec![];
    while a.toma(b'^') {
        lanza.push(a.tipo(0)?);
    }
    (a.i == s.len()).then_some(FirmaMetodo { params, args, ret, lanza })
}

pub fn firma_clase(s: &str) -> Option<FirmaClase> {
    let mut a = Analizador::nuevo(s);
    let params = a.params()?;
    let superc = Some(a.tipo(0)?);
    let mut interfaces = vec![];
    while a.i < s.len() {
        interfaces.push(a.tipo(0)?);
    }
    Some(FirmaClase { params, superc, interfaces })
}

/// `Class` de la constante de clase o de `checkcast`: `a/B` o `[La/B;`.
pub fn tipo_de_ref(s: &str) -> Option<Tipo> {
    if s.starts_with('[') { tipo_desc(s) } else if s.is_empty() { None } else { Some(Tipo::clase(s)) }
}

/// Descriptor de un tipo ya borrado.
pub fn a_desc(t: &Tipo, o: &mut String) {
    match t {
        Tipo::Void => o.push('V'),
        Tipo::Bool => o.push('Z'),
        Tipo::Byte => o.push('B'),
        Tipo::Char => o.push('C'),
        Tipo::Short => o.push('S'),
        Tipo::Int => o.push('I'),
        Tipo::Long => o.push('J'),
        Tipo::Float => o.push('F'),
        Tipo::Double => o.push('D'),
        Tipo::Clase(c) => {
            o.push('L');
            o.push_str(&c.nombre);
            o.push(';');
        }
        Tipo::Arreglo(e) => {
            o.push('[');
            a_desc(e, o);
        }
        _ => o.push_str("Ljava/lang/Object;"),
    }
}
