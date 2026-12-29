//! Representación intermedia de Lua.

use std::sync::Arc;

pub type Texto = Arc<[u8]>;
/// Registro al principio; variable una vez resueltas.
pub type V = u32;
pub type L = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bo {
    Mas,
    Menos,
    Por,
    Div,
    DivE,
    Mod,
    Pot,
    Y,
    O,
    X,
    Izq,
    Der,
    /// Desplazamiento con signo de LuaJIT.
    DerS,
    Ig,
    Dis,
    Me,
    MeI,
    Ma,
    MaI,
}

impl Bo {
    pub fn compara(self) -> bool {
        matches!(self, Bo::Ig | Bo::Dis | Bo::Me | Bo::MeI | Bo::Ma | Bo::MaI)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Uo {
    Menos,
    Largo,
    NoBit,
}

/// Lo que captura una función: variable del padre u otro valor superior suyo.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cap {
    Var(V),
    Sup(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    /// Valor posicional; si procede de un registro que aún espera su `SETLIST`, cuál.
    Pos(E, Option<V>),
    Par(E, E),
}

#[derive(Clone, Debug, PartialEq)]
pub enum E {
    Nil,
    Bool(bool),
    Int(i64),
    /// Por bits, para distinguir -0 y comparar NaN.
    Num(u64),
    Cdata(String),
    Str(Texto),
    Var(V),
    Sup(u32),
    Glob(Texto),
    Ind(Box<E>, Box<E>),
    Llama(Box<E>, Vec<E>),
    Met(Box<E>, Texto, Vec<E>),
    /// Todos los valores de una llamada o de `...`.
    Todos(Box<E>),
    Puntos,
    Fn(u32, Vec<Cap>),
    Tab(Vec<Item>),
    Bin(Bo, Box<E>, Box<E>),
    Junta(Vec<E>),
    Un(Uo, Box<E>),
    No(Box<E>),
    Ylog(Box<E>, Box<E>),
    Olog(Box<E>, Box<E>),
    /// Asigna y vale lo asignado. No existe en Lua: se deshace antes de escribir.
    /// Con `Some`, solo asigna si lo que vale es cierto (o falso).
    Asig(V, Box<E>, Option<bool>),
}

impl E {
    pub fn num(x: f64) -> E {
        E::Num(x.to_bits())
    }

    /// Hijos en orden de evaluación.
    pub fn hijos(&self) -> Vec<&E> {
        match self {
            E::Ind(a, b) | E::Bin(_, a, b) | E::Ylog(a, b) | E::Olog(a, b) => vec![a, b],
            E::Llama(f, v) | E::Met(f, _, v) => std::iter::once(&**f).chain(v).collect(),
            E::Todos(a) | E::Un(_, a) | E::No(a) | E::Asig(_, a, _) => vec![a],
            E::Junta(v) => v.iter().collect(),
            E::Tab(v) => v.iter().flat_map(|i| match i {
                Item::Pos(a, _) => vec![a],
                Item::Par(a, b) => vec![a, b],
            }).collect(),
            _ => vec![],
        }
    }

    pub fn hijos_mut(&mut self) -> Vec<&mut E> {
        match self {
            E::Ind(a, b) | E::Bin(_, a, b) | E::Ylog(a, b) | E::Olog(a, b) => vec![a, b],
            E::Llama(f, v) | E::Met(f, _, v) => std::iter::once(&mut **f).chain(v).collect(),
            E::Todos(a) | E::Un(_, a) | E::No(a) | E::Asig(_, a, _) => vec![a],
            E::Junta(v) => v.iter_mut().collect(),
            E::Tab(v) => v.iter_mut().flat_map(|i| match i {
                Item::Pos(a, _) => vec![a],
                Item::Par(a, b) => vec![a, b],
            }).collect(),
            _ => vec![],
        }
    }

    pub fn toma(&mut self) -> E {
        std::mem::replace(self, E::Nil)
    }

    pub fn cte(&self) -> bool {
        matches!(self, E::Nil | E::Bool(_) | E::Int(_) | E::Num(_) | E::Str(_) | E::Cdata(_))
    }

    /// ¿Produce siempre un booleano?
    pub fn booleana(&self) -> bool {
        match self {
            E::Bool(_) | E::No(_) => true,
            E::Bin(o, ..) => o.compara(),
            E::Ylog(a, b) | E::Olog(a, b) => a.booleana() && b.booleana(),
            _ => false,
        }
    }

    pub fn siempre_cierta(&self) -> bool {
        matches!(self, E::Bool(true) | E::Int(_) | E::Num(_) | E::Str(_) | E::Cdata(_) | E::Fn(..) | E::Tab(_))
    }

    /// Puede ejecutar código ajeno, fallar o depender del momento en que se evalúa.
    pub fn impura(&self) -> bool {
        match self {
            E::Llama(..) | E::Met(..) | E::Ind(..) | E::Glob(_) | E::Bin(..) | E::Un(..) | E::Junta(_) | E::Asig(..) | E::Sup(_) => true,
            _ => self.hijos().into_iter().any(E::impura),
        }
    }

    pub fn llama(&self) -> bool {
        matches!(self, E::Llama(..) | E::Met(..)) || self.hijos().into_iter().any(E::llama)
    }

    /// Visita las variables que lee o captura.
    pub fn vars(&self, f: &mut dyn FnMut(V)) {
        match self {
            E::Var(v) => f(*v),
            E::Fn(_, c) => c.iter().for_each(|c| if let Cap::Var(v) = c { f(*v) }),
            _ => self.hijos().into_iter().for_each(|h| h.vars(f)),
        }
    }

    pub fn usa(&self, v: V) -> bool {
        let mut si = false;
        self.vars(&mut |w| si |= w == v);
        si
    }

    pub fn talla(&self) -> usize {
        1 + self.hijos().into_iter().map(E::talla).sum::<usize>()
    }

    /// ¿Tiene menos de `n` nodos? Deja de contar al llegar.
    pub fn cabe(&self, n: usize) -> bool {
        fn f(e: &E, n: &mut usize) -> bool {
            *n = n.saturating_sub(1);
            *n > 0 && match e {
                E::Tab(v) => v.len() < *n && v.iter().all(|i| match i {
                    Item::Pos(a, _) => f(a, n),
                    Item::Par(a, b) => f(a, n) && f(b, n),
                }),
                E::Ind(a, b) | E::Bin(_, a, b) | E::Ylog(a, b) | E::Olog(a, b) => f(a, n) && f(b, n),
                e => e.hijos().into_iter().all(|h| f(h, n)),
            }
        }
        f(self, &mut { n })
    }

    /// Lo primero que se evalúa.
    pub fn primero_mut(&mut self) -> Option<&mut E> {
        match self {
            E::Ind(a, _) | E::Bin(_, a, _) | E::Ylog(a, _) | E::Olog(a, _) | E::Llama(a, _) | E::Met(a, ..) | E::Todos(a) | E::Un(_, a) | E::No(a) | E::Asig(_, a, _) => Some(a),
            E::Junta(v) => v.first_mut(),
            E::Tab(v) => v.first_mut().map(|i| match i {
                Item::Pos(a, _) | Item::Par(a, _) => a,
            }),
            _ => None,
        }
    }
}

pub fn niega(x: E) -> E {
    match x {
        E::No(a) => *a,
        E::Bin(Bo::Ig, a, b) => E::Bin(Bo::Dis, a, b),
        E::Bin(Bo::Dis, a, b) => E::Bin(Bo::Ig, a, b),
        E::Ylog(a, b) => E::Olog(Box::new(niega(*a)), Box::new(niega(*b))),
        E::Olog(a, b) => E::Ylog(Box::new(niega(*a)), Box::new(niega(*b))),
        E::Bool(b) => E::Bool(!b),
        // `<` no tiene contrario: con NaN las dos son falsas.
        x => E::No(Box::new(x)),
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum S {
    /// Asignación; el entero es la instrucción de origen.
    Pon(V, E, u32),
    PonV(Vec<V>, E),
    PonSup(u32, E),
    PonInd(E, E, E, u32),
    PonGlob(Texto, E),
    /// `f, o = obj[k], obj` para llamar a un método.
    Metodo(V, V, E, Texto),
    /// Tabla, índice del primero y valores.
    Lista(V, i64, Vec<E>),
    /// `t[i] = primero`, `t[i + 1] = segundo`… con todos los valores de la expresión.
    Abierta(V, i64, E),
    Haz(E),
    Si(E, Vec<S>, Vec<S>),
    Bloque(L, Vec<S>),
    Bucle(L, Vec<S>),
    /// Etiqueta del final del cuerpo, variable, límites y cuerpo.
    ParaN(L, V, Vec<E>, Vec<S>),
    ParaG(L, Vec<V>, Vec<E>, Vec<S>),
    Salta(L),
    Retorna(Vec<E>),
    /// Registro desde el que se cierran variables.
    Cierra(u32),
    PorCerrar(V),
    /// 5.5: la global no debe existir ya.
    NoDefinida(Texto, E),
    Siempre(Vec<S>),
    Mientras(E, Vec<S>),
    Hasta(Vec<S>, E),
    Rompe,
    Continua,
    Etiqueta(L),
    /// `local a, b`
    Declara(Vec<V>),
    /// `local a, b = …`
    Local(Vec<V>, Vec<E>),
    Ambito(Vec<S>),
}

impl S {
    /// Expresiones propias de la sentencia (no las de sus cuerpos), en orden de evaluación.
    pub fn exs(&self) -> Vec<&E> {
        match self {
            S::Pon(_, x, _) | S::PonV(_, x) | S::PonSup(_, x) | S::PonGlob(_, x) | S::Metodo(_, _, x, _) | S::Haz(x) | S::Abierta(_, _, x) | S::Si(x, ..) | S::Mientras(x, _) | S::Hasta(_, x) | S::NoDefinida(_, x) => vec![x],
            S::PonInd(a, b, c, _) => vec![a, b, c],
            S::Lista(_, _, v) | S::ParaN(_, _, v, _) | S::ParaG(_, _, v, _) | S::Retorna(v) | S::Local(_, v) => v.iter().collect(),
            _ => vec![],
        }
    }

    pub fn exs_mut(&mut self) -> Vec<&mut E> {
        match self {
            S::Pon(_, x, _) | S::PonV(_, x) | S::PonSup(_, x) | S::PonGlob(_, x) | S::Metodo(_, _, x, _) | S::Haz(x) | S::Abierta(_, _, x) | S::Si(x, ..) | S::Mientras(x, _) | S::Hasta(_, x) | S::NoDefinida(_, x) => vec![x],
            S::PonInd(a, b, c, _) => vec![a, b, c],
            S::Lista(_, _, v) | S::ParaN(_, _, v, _) | S::ParaG(_, _, v, _) | S::Retorna(v) | S::Local(_, v) => v.iter_mut().collect(),
            _ => vec![],
        }
    }

    pub fn cuerpos(&self) -> Vec<&Vec<S>> {
        match self {
            S::Si(_, a, b) => vec![a, b],
            S::Bloque(_, a) | S::Bucle(_, a) | S::ParaN(.., a) | S::ParaG(.., a) | S::Siempre(a) | S::Mientras(_, a) | S::Hasta(a, _) | S::Ambito(a) => vec![a],
            _ => vec![],
        }
    }

    pub fn cuerpos_mut(&mut self) -> Vec<&mut Vec<S>> {
        match self {
            S::Si(_, a, b) => vec![a, b],
            S::Bloque(_, a) | S::Bucle(_, a) | S::ParaN(.., a) | S::ParaG(.., a) | S::Siempre(a) | S::Mientras(_, a) | S::Hasta(a, _) | S::Ambito(a) => vec![a],
            _ => vec![],
        }
    }

    /// Variables que asigna directamente.
    pub fn pone(&self) -> Vec<V> {
        match self {
            S::Pon(v, ..) => vec![*v],
            S::PonV(v, _) => v.clone(),
            S::Metodo(a, b, ..) => vec![*a, *b],
            _ => vec![],
        }
    }

    pub fn bucle(&self) -> bool {
        matches!(self, S::ParaN(..) | S::ParaG(..) | S::Siempre(_) | S::Mientras(..) | S::Hasta(..) | S::Bucle(..))
    }

    /// Aplica `f` a cada cuerpo.
    pub fn dentro(mut self, f: &mut dyn FnMut(Vec<S>) -> Vec<S>) -> S {
        for c in self.cuerpos_mut() {
            *c = f(std::mem::take(c));
        }
        self
    }
}
