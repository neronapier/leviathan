//! Árbol sintáctico de Python que producen las fases de análisis.

use crate::marshal::Valor;
use std::sync::Arc;

pub type N = Arc<str>;
pub type E = Arc<Expr>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpBin {
    Mas,
    Y,
    DivEnt,
    Izq,
    MatMul,
    Por,
    Mod,
    O,
    Pot,
    Der,
    Menos,
    Div,
    Xor,
}

impl OpBin {
    /// En el orden de los índices de `BINARY_OP`.
    pub const TODOS: [OpBin; 13] = [
        OpBin::Mas,
        OpBin::Y,
        OpBin::DivEnt,
        OpBin::Izq,
        OpBin::MatMul,
        OpBin::Por,
        OpBin::Mod,
        OpBin::O,
        OpBin::Pot,
        OpBin::Der,
        OpBin::Menos,
        OpBin::Div,
        OpBin::Xor,
    ];
    pub fn signo(self) -> &'static str {
        ["+", "&", "//", "<<", "@", "*", "%", "|", "**", ">>", "-", "/", "^"][self as usize]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpUn {
    Menos,
    Mas,
    Inv,
    No,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpCmp {
    Me,
    MeI,
    Ig,
    Dis,
    Ma,
    MaI,
    En,
    NoEn,
    Es,
    NoEs,
}

impl OpCmp {
    pub const TODOS: [OpCmp; 10] =
        [OpCmp::Me, OpCmp::MeI, OpCmp::Ig, OpCmp::Dis, OpCmp::Ma, OpCmp::MaI, OpCmp::En, OpCmp::NoEn, OpCmp::Es, OpCmp::NoEs];
    pub fn signo(self) -> &'static str {
        ["<", "<=", "==", "!=", ">", ">=", "in", "not in", "is", "is not"][self as usize]
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Arg {
    Pos(E),
    Estrella(E),
    Clave(N, E),
    Doble(E),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Trozo {
    Texto(E),
    /// Expresión, conversión (`s`, `r`, `a`), formato y texto original (solo t-strings).
    Valor(E, Option<char>, Option<E>, Option<N>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Anot {
    /// Pares nombre → expresión.
    Pares(Vec<(N, E)>),
    /// Función `__annotate__` (3.14).
    Diferida(usize),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Func {
    pub codigo: usize,
    pub defs: Vec<E>,
    pub defs_clave: Vec<(N, E)>,
    pub anot: Option<Anot>,
    /// Parámetros de tipo ya reconstruidos (PEP 695).
    pub tipos: Vec<ParamTipo>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ParamTipo {
    pub nombre: N,
    /// "", "*" o "**".
    pub marca: &'static str,
    pub cota: Option<E>,
    pub defecto: Option<E>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TipoComp {
    Lista,
    Conjunto,
    Dicc,
    Gen,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Bucle {
    pub destino: E,
    pub iter: E,
    pub asinc: bool,
    pub cond: Vec<E>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Const(Valor),
    Nombre(N),
    Attr(E, N),
    Sub(E, E),
    Llamada(E, Vec<Arg>),
    /// El último campo marca una operación «en sitio» (`+=`).
    Bin(OpBin, E, E, bool),
    Un(OpUn, E),
    Cmp(E, Vec<(OpCmp, E)>),
    /// `true` = and.
    Bool(bool, Vec<E>),
    Si(E, E, E),
    Tupla(Vec<E>),
    Lista(Vec<E>),
    Conj(Vec<E>),
    Dicc(Vec<(Option<E>, E)>),
    Estrella(E),
    Rebanada(Option<E>, Option<E>, Option<E>),
    FTexto(Vec<Trozo>),
    TTexto(Vec<Trozo>),
    Formato(E, Option<char>, Option<E>),
    Interpol(E, Option<char>, Option<E>, N),
    Funcion(Box<Func>),
    /// código, nombre, bases y argumentos, parámetros de tipo
    Clase(usize, N, Vec<Arg>, Vec<ParamTipo>),
    /// tipo, elemento, valor (solo diccionarios), bucles
    Comp(TipoComp, E, Option<E>, Vec<Bucle>),
    Yield(Option<E>),
    YieldDe(E),
    Await(E),
    /// Asignación con valor (`:=`), o cadena de asignaciones aún abierta.
    Asigna(Vec<E>, E),
    ErrorAsercion,
    ConstruyeClase,
    /// Llamada a una función de parámetros genéricos (PEP 695).
    Interno(&'static str, Vec<E>),
    // Valores de la pila que no son expresiones del programa.
    Marca(Marca),
}

/// Valores estructurales de la pila.
#[derive(Clone, Debug, PartialEq)]
pub enum Marca {
    Null,
    Iter(E, bool),
    SalidaWith(E, bool),
    ValorWith,
    ResWith,
    Suprime,
    Exc(u8),
    CoincideExc(E, bool),
    ElemFor,
    Guardado(N),
    Hueco(usize, u32),
    Modulo(u32, N, Vec<N>, bool),
    DeModulo(N, bool),
    /// Colección que rellena una comprensión.
    Acum(TipoComp),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Manejador {
    pub tipo: Option<E>,
    pub nombre: Option<E>,
    pub cuerpo: Vec<St>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Patron {
    /// `_`
    Todo,
    Captura(N),
    Valor(E),
    Sec(Vec<Patron>),
    /// `*nombre` o `*_`
    Resto(Option<N>),
    Mapa(Vec<(E, Patron)>, Option<N>),
    Clase(E, Vec<Patron>, Vec<(N, Patron)>),
    O(Vec<Patron>),
    Como(Box<Patron>, N),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Caso {
    pub patron: Patron,
    pub guarda: Option<E>,
    pub cuerpo: Vec<St>,
}

/// Sentencia con su línea de origen (0 si se desconoce).
#[derive(Clone, Debug, PartialEq)]
pub struct St {
    pub l: u32,
    pub s: Sent,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Sent {
    Expr(E),
    Asigna(Vec<E>, E),
    AsignaOp(OpBin, E, E),
    Anota(E, E, Option<E>),
    Borra(Vec<E>),
    Return(Option<E>),
    Raise(Option<E>, Option<E>),
    Assert(E, Option<E>),
    Importa(N, Option<N>),
    ImportaDe(u32, N, Vec<(N, Option<N>)>),
    ImportaTodo(u32, N),
    Break,
    Continue,
    Si(E, Vec<St>, Vec<St>),
    Mientras(E, Vec<St>, Vec<St>),
    Para(bool, E, E, Vec<St>, Vec<St>),
    Intenta { cuerpo: Vec<St>, manejadores: Vec<Manejador>, grupo: bool, sino: Vec<St>, fin: Vec<St> },
    Con(bool, Vec<(E, Option<E>)>, Vec<St>),
    Match(E, Vec<Caso>),
    /// decoradores, función o clase, nombre
    Define(Vec<E>, E, N),
    AliasTipo(N, Vec<ParamTipo>, E),
    // Marcas internas que la estructuración consume.
    DestinoFor(E),
    DestinoWith(E),
    NombreExc(E),
    Agrega(E, Option<E>),
}

pub fn st(l: u32, s: Sent) -> St {
    St { l, s }
}

pub fn e(x: Expr) -> E {
    Arc::new(x)
}

pub fn marca(m: Marca) -> E {
    Arc::new(Expr::Marca(m))
}

pub fn nombre(n: &N) -> E {
    Arc::new(Expr::Nombre(n.clone()))
}

pub fn constante(v: Valor) -> E {
    Arc::new(Expr::Const(v))
}

pub fn niega(x: &E) -> E {
    match &**x {
        Expr::Un(OpUn::No, y) => y.clone(),
        // De Morgan cuando ahorra negaciones: ambas formas generan los mismos saltos.
        Expr::Bool(k, v) if v.len() <= 64 => {
            let dual = e(Expr::Bool(!k, v.iter().map(niega).collect()));
            if coste(&dual) < 1 + coste(x) { dual } else { e(Expr::Un(OpUn::No, x.clone())) }
        }
        _ => e(Expr::Un(OpUn::No, x.clone())),
    }
}

/// Negaciones de una condición. Negar `is` o `in` cuenta más: el compilador cambiaría la comparación.
fn coste(x: &E) -> u32 {
    match &**x {
        Expr::Un(OpUn::No, y) => match &**y {
            Expr::Cmp(_, l) if l.len() == 1 && matches!(l[0].0, OpCmp::En | OpCmp::NoEn | OpCmp::Es | OpCmp::NoEs) => 11,
            _ => 1 + coste(y),
        },
        Expr::Bool(_, v) => v.iter().map(coste).sum(),
        _ => 0,
    }
}

/// Une valores con and/or aplanando el operando izquierdo.
pub fn une(y: bool, a: &E, b: &E) -> E {
    let mut v = match &**a {
        Expr::Bool(k, v) if *k == y => v.clone(),
        _ => vec![a.clone()],
    };
    v.push(b.clone());
    e(Expr::Bool(y, v))
}
