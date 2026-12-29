//! Representación intermedia: expresiones y sentencias.

use std::borrow::Cow;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    I32,
    I64,
    F32,
    F64,
    V128,
    Ref,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum V {
    Local(u32),
    Temp(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bo {
    Mas,
    Menos,
    Por,
    /// División de coma flotante.
    Div,
    DivS,
    DivU,
    RemS,
    RemU,
    Y,
    O,
    X,
    Shl,
    ShrS,
    ShrU,
    Ig,
    Dis,
    MeS,
    MeU,
    MaS,
    MaU,
    MeIS,
    MeIU,
    MaIS,
    MaIU,
}

impl Bo {
    /// Comparación contraria; en coma flotante solo valen `==` y `!=`.
    pub fn contrario(self, flota: bool) -> Option<Bo> {
        Some(match self {
            Bo::Ig => Bo::Dis,
            Bo::Dis => Bo::Ig,
            _ if flota => return None,
            Bo::MeS => Bo::MaIS,
            Bo::MeU => Bo::MaIU,
            Bo::MaS => Bo::MeIS,
            Bo::MaU => Bo::MeIU,
            Bo::MeIS => Bo::MaS,
            Bo::MeIU => Bo::MaU,
            Bo::MaIS => Bo::MeS,
            Bo::MaIU => Bo::MeU,
            _ => return None,
        })
    }
    pub fn compara(self) -> bool {
        self.contrario(false).is_some()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conv {
    /// i64 → i32
    Recorta,
    ExtS,
    ExtU,
    /// Entero (con o sin signo) a coma flotante.
    AFlotaS(Ty),
    AFlotaU(Ty),
    /// Entre f32 y f64.
    Flota(Ty),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ex {
    I32(i32),
    I64(i64),
    F32(u32),
    F64(u64),
    Var(V, Ty),
    Glob(u32, Ty),
    Bin(Bo, Ty, Box<Ex>, Box<Ex>),
    No(Box<Ex>),
    Neg(Box<Ex>),
    Conv(Conv, Box<Ex>),
    /// Función del preludio o instrucción sin operador en C.
    Fn(Cow<'static, str>, Vec<Ex>, Ty),
    Llama(u32, Vec<Ex>, Ty),
    /// tabla, tipo, índice, argumentos
    Indirecta(u32, u32, Box<Ex>, Vec<Ex>, Ty),
    /// macro de acceso, dirección, desplazamiento
    Carga(&'static str, Box<Ex>, u64, Ty),
    Sel(Box<Ex>, Box<Ex>, Box<Ex>),
    YLog(Box<Ex>, Box<Ex>),
    OLog(Box<Ex>, Box<Ex>),
}

impl Ex {
    pub fn ty(&self) -> Ty {
        match self {
            Ex::I32(_) | Ex::No(_) | Ex::YLog(..) | Ex::OLog(..) => Ty::I32,
            Ex::I64(_) => Ty::I64,
            Ex::F32(_) => Ty::F32,
            Ex::F64(_) => Ty::F64,
            Ex::Bin(o, _, ..) if o.compara() => Ty::I32,
            Ex::Var(_, t) | Ex::Glob(_, t) | Ex::Bin(_, t, ..) | Ex::Fn(_, _, t) | Ex::Llama(_, _, t) | Ex::Indirecta(.., t) | Ex::Carga(.., t) => *t,
            Ex::Neg(a) => a.ty(),
            Ex::Conv(c, _) => match c {
                Conv::Recorta => Ty::I32,
                Conv::ExtS | Conv::ExtU => Ty::I64,
                Conv::AFlotaS(t) | Conv::AFlotaU(t) | Conv::Flota(t) => *t,
            },
            Ex::Sel(_, a, _) => a.ty(),
        }
    }

    pub fn hijos(&self) -> Vec<&Ex> {
        match self {
            Ex::I32(_) | Ex::I64(_) | Ex::F32(_) | Ex::F64(_) | Ex::Var(..) | Ex::Glob(..) => vec![],
            Ex::Bin(_, _, a, b) | Ex::YLog(a, b) | Ex::OLog(a, b) => vec![a, b],
            Ex::No(a) | Ex::Neg(a) | Ex::Conv(_, a) | Ex::Carga(_, a, ..) => vec![a],
            Ex::Fn(_, v, _) | Ex::Llama(_, v, _) => v.iter().collect(),
            Ex::Indirecta(_, _, i, v, _) => std::iter::once(&**i).chain(v).collect(),
            Ex::Sel(c, a, b) => vec![c, a, b],
        }
    }

    pub fn hijos_mut(&mut self) -> Vec<&mut Ex> {
        match self {
            Ex::I32(_) | Ex::I64(_) | Ex::F32(_) | Ex::F64(_) | Ex::Var(..) | Ex::Glob(..) => vec![],
            Ex::Bin(_, _, a, b) | Ex::YLog(a, b) | Ex::OLog(a, b) => vec![a, b],
            Ex::No(a) | Ex::Neg(a) | Ex::Conv(_, a) | Ex::Carga(_, a, ..) => vec![a],
            Ex::Fn(_, v, _) | Ex::Llama(_, v, _) => v.iter_mut().collect(),
            Ex::Indirecta(_, _, i, v, _) => std::iter::once(&mut **i).chain(v).collect(),
            Ex::Sel(c, a, b) => vec![c, a, b],
        }
    }

    pub fn nada() -> Ex {
        Ex::I32(0)
    }

    pub fn toma(&mut self) -> Ex {
        std::mem::replace(self, Ex::nada())
    }
}

/// Condición contraria.
pub fn niega(x: Ex) -> Ex {
    match x {
        Ex::No(a) if booleana(&a) => *a,
        Ex::Bin(o, t, a, b) => match o.contrario(matches!(t, Ty::F32 | Ty::F64)) {
            Some(c) => Ex::Bin(c, t, a, b),
            None => Ex::No(Box::new(Ex::Bin(o, t, a, b))),
        },
        Ex::YLog(a, b) => Ex::OLog(Box::new(niega(*a)), Box::new(niega(*b))),
        Ex::OLog(a, b) => Ex::YLog(Box::new(niega(*a)), Box::new(niega(*b))),
        x => Ex::No(Box::new(x)),
    }
}

/// Condición equivalente para un `if`: quita dobles negaciones y `!= 0`.
pub fn condicion(x: Ex) -> Ex {
    match x {
        Ex::No(a) => match *a {
            Ex::No(b) => condicion(*b),
            a if booleana(&a) => niega(condicion(a)),
            a => Ex::No(Box::new(a)),
        },
        Ex::Bin(Bo::Dis, Ty::I32, a, b) if *b == Ex::I32(0) => condicion(*a),
        Ex::YLog(a, b) => Ex::YLog(Box::new(condicion(*a)), Box::new(condicion(*b))),
        Ex::OLog(a, b) => Ex::OLog(Box::new(condicion(*a)), Box::new(condicion(*b))),
        x => x,
    }
}

/// ¿Vale siempre 0 o 1?
pub fn booleana(x: &Ex) -> bool {
    matches!(x, Ex::No(_) | Ex::YLog(..) | Ex::OLog(..)) || matches!(x, Ex::Bin(o, ..) if o.compara())
}

/// Etiqueta de un bloque.
pub type L = u32;

#[derive(Clone, Debug, PartialEq)]
pub struct CasoS {
    pub vals: Vec<u32>,
    pub defecto: bool,
    pub cuerpo: Vec<S>,
    /// Sigue en el caso siguiente.
    pub cae: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum S {
    Pon(V, Ex),
    PonGlob(u32, Ex),
    /// macro, dirección, desplazamiento, valor
    Guarda(&'static str, Ex, u64, Ex),
    Ex(Ex),
    /// Llamada con varios resultados.
    Varios(Vec<(V, Ty)>, Ex, u32),
    Si(Ex, Vec<S>, Vec<S>),
    Bloque(L, Vec<S>),
    /// Bucle de wasm: repite solo al saltar a su etiqueta.
    Bucle(L, Vec<S>),
    Salta(L),
    Conmuta(Ex, Vec<CasoS>),
    Retorna(Vec<Ex>),
    Trampa,
    // Formas de C que produce la limpieza.
    Siempre(Vec<S>),
    Mientras(Ex, Vec<S>),
    Hasta(Vec<S>, Ex),
    Rompe,
    Continua,
    /// Destino de `goto`.
    Etiqueta(L),
}
