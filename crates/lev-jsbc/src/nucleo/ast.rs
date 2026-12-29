//! Árbol común: lo producen los lectores de bytecode y lo consumen el pulido y la escritura.
use std::sync::Arc;

pub type Var = u32;
pub type Eti = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Uni { Neg, Mas, No, NoBit, Typeof, Delete }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bin { Suma, Resta, Mul, Div, Mod, Exp, Izq, Der, DerU, Y, O, Xor, Ig, NoIg, IgE, NoIgE, Men, MenIg, May, MayIg, En, InstanceOf }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Log { Y, O, Nulo }

/// Ámbito de cierres al que pertenece una casilla.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ambito {
    /// Creado en esta función.
    Local(u32),
    /// `n` niveles por encima del ámbito con el que se creó la función.
    Padre(u32),
    Ninguno,
}

/// Número que se compara bit a bit: `0` y `-0` no son el mismo valor, y `NaN` sí es él mismo.
#[derive(Clone, Copy, Debug)]
pub struct Real(pub f64);
impl PartialEq for Real { fn eq(&self, o: &Real) -> bool { self.0.to_bits() == o.0.to_bits() } }

#[derive(Clone, Debug, PartialEq)]
pub enum Ex {
    Num(Real),
    Str(Arc<[u16]>),
    /// Texto propio del motor (nombres de ayudantes, propiedades conocidas).
    Lit(&'static str),
    Bool(bool),
    Nulo,
    Indef,
    BigInt(Arc<str>),
    Regex(Arc<[u16]>, Arc<[u16]>),
    /// Valor de una variable aún sin inicializar.
    Vacio,
    Var(Var),
    Casilla(Ambito, u32),
    /// Casilla de un ámbito que aún no se ha resuelto.
    CasillaDe(Box<Ex>, u32),
    AmbitoDe(Box<Ex>, u32),
    Entorno(Ambito),
    ObjGlobal,
    Global(Arc<[u16]>),
    Este,
    Args,
    NewTarget,
    Param(u32),
    /// Resto de parámetros a partir de uno dado.
    Resto(u32),
    Capturada,
    Un(Uni, Box<Ex>),
    Bin(Bin, Box<Ex>, Box<Ex>),
    Log(Log, Box<Ex>, Box<Ex>),
    Cond(Box<Ex>, Box<Ex>, Box<Ex>),
    Prop(Box<Ex>, Box<Ex>),
    /// Llamada: función (si es `Prop`, el objeto es el `this`) y argumentos.
    Llama(Box<Ex>, Vec<Ex>),
    /// Llamada con `this` explícito.
    LlamaCon(Box<Ex>, Box<Ex>, Vec<Ex>),
    Nuevo(Box<Ex>, Vec<Ex>),
    Super(Vec<Ex>),
    SuperProp(Box<Ex>),
    Expande(Box<Ex>),
    Matriz(Vec<Ex>),
    Objeto(Vec<Miembro>),
    Func(u32, Box<Ex>),
    /// Función generadora de dentro de otra: solo su cuerpo.
    Plantilla(Vec<Arc<[u16]>>, Vec<Ex>),
    Asigna(Box<Ex>, Box<Ex>),
    AsignaOp(Bin, Box<Ex>, Box<Ex>),
    /// `++`/`--`: (incremento, prefijo, objetivo).
    Paso(bool, bool, Box<Ex>),
    Ayuda(Ay, Vec<Ex>),
    /// Función interna del motor usada como valor.
    Interna(&'static str),
    Yield(Box<Ex>),
    YieldDe(Box<Ex>),
    Await(Box<Ex>),
    Clase(Box<Clase>),
    Coma(Vec<Ex>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Clase {
    pub nombre: Arc<[u16]>,
    pub base: Option<Ex>,
    pub constructor: Option<Ex>,
    /// `true` si es estático.
    pub miembros: Vec<(bool, Miembro)>,
    /// Funciones que dan valor a los campos de cada objeto y a los de la propia clase.
    pub campos: Option<Ex>,
    pub estaticos: Option<Ex>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Miembro {
    Valor(Ex, Ex),
    Get(Ex, Ex),
    Set(Ex, Ex),
    Expande(Ex),
    /// Campo con la clave calculada: casilla en que la guarda la clase, y la clave.
    Campo(u32, Ex),
}

/// Ayudantes: lo que el bytecode hace en una instrucción y JavaScript no tiene como sintaxis.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Ay {
    Iterador, Siguiente, Vivo, Cierra, Claves, SiguienteClave, Define, DefineOculto, Accesor, AccesorOculto,
    CopiaProps, ExpandeEn, Resto, Construye, ObjetoEs, Metodo, ErrorTipo, ErrorRef, PlantillaDe, Padre, PonPadre,
    Prototipo, CreaCon, LeeCon, PonCon, Generador, Asincrona, IterAsinc, EsperaGen,
    Clase, Privado, PrivTiene, PrivPon, PrivLee, PrivCambia, NombraFn, AClave, NoVacio, NoIndef, SinIniciar,
    ExportaTodo, PonRanura, LeeRanura, ANumero, Mas1, Menos1,
    // Solo V8.
    /// Valor que un guion deja al acabar y que usa quien lo ejecuta (`(function (exports, require…) {…})`).
    Valor, DefClase, PrivPar, PrivGet, PrivSet, IteradorA, SiguienteA, CierraA, RestoIter, DeSinc,
}

#[derive(Clone, Debug, PartialEq)]
pub enum St {
    Ex(Ex),
    /// Punto en que nace un ámbito de cierres.
    Ambito(u32),
    /// Declaración: variable o casilla, con valor opcional; `true` si es constante.
    Decl(bool, Ex, Option<Ex>),
    /// `for (const x of e)` cuando `true`, `in` cuando `false`.
    Cada(Option<Eti>, bool, Ex, Ex, Vec<St>),
    /// `for await`.
    Si(Ex, Vec<St>, Vec<St>),
    Bucle(Option<Eti>, Clase_, Vec<St>),
    Bloque(Eti, Vec<St>),
    Rompe(Option<Eti>),
    Sigue(Option<Eti>),
    Ret(Option<Ex>),
    Lanza(Ex),
    Intenta(Vec<St>, Option<(Option<Var>, Vec<St>)>, Option<Vec<St>>),
    Elige(Option<Eti>, Ex, Vec<(Vec<Option<Ex>>, Vec<St>)>),
    Nota(String),
    Depura,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Clase_ {
    Siempre,
    Mientras(Ex),
    Hasta(Ex),
    /// `for (inicio; condición; paso)`.
    Para(Option<Box<St>>, Option<Ex>, Option<Ex>),
}

pub fn cad(s: &str) -> Arc<[u16]> { s.encode_utf16().collect() }

impl Ex {
    pub fn num(n: f64) -> Ex { Ex::Num(Real(n)) }
    pub fn b(self) -> Box<Ex> { Box::new(self) }
    pub fn prop(self, p: Ex) -> Ex { Ex::Prop(self.b(), p.b()) }
    /// Recorre los hijos directos en orden de evaluación.
    pub fn hijos<'a>(&'a self, f: &mut dyn FnMut(&'a Ex)) {
        use Ex::*;
        match self {
            Num(_) | Str(_) | Lit(_) | Bool(_) | Nulo | Indef | BigInt(_) | Regex(..) | Vacio | Var(_) | Casilla(..) | Entorno(_) | ObjGlobal | Global(_) | Este | Args | NewTarget | Param(_) | Resto(_) | Capturada | Interna(_) => {}
            CasillaDe(a, _) | AmbitoDe(a, _) | Un(_, a) | Expande(a) | Func(_, a) | Yield(a) | YieldDe(a) | Await(a) | Paso(_, _, a) | SuperProp(a) => f(a),
            Bin(_, a, b) | Log(_, a, b) | Prop(a, b) | Asigna(a, b) | AsignaOp(_, a, b) => { f(a); f(b) }
            Cond(a, b, c) => { f(a); f(b); f(c) }
            Llama(a, v) | Nuevo(a, v) => { f(a); v.iter().for_each(f) }
            LlamaCon(a, b, v) => { f(a); f(b); v.iter().for_each(f) }
            Super(v) | Matriz(v) | Plantilla(_, v) | Ayuda(_, v) | Coma(v) => v.iter().for_each(f),
            Objeto(v) => v.iter().for_each(|m| m.hijos(f)),
            Clase(c) => {
                if let Some(b) = &c.base { f(b) }
                if let Some(b) = &c.constructor { f(b) }
                c.miembros.iter().for_each(|m| m.1.hijos(f));
                c.campos.iter().chain(&c.estaticos).for_each(f)
            }
        }
    }
    pub fn hijos_mut(&mut self, f: &mut dyn FnMut(&mut Ex)) {
        use Ex::*;
        match self {
            Num(_) | Str(_) | Lit(_) | Bool(_) | Nulo | Indef | BigInt(_) | Regex(..) | Vacio | Var(_) | Casilla(..) | Entorno(_) | ObjGlobal | Global(_) | Este | Args | NewTarget | Param(_) | Resto(_) | Capturada | Interna(_) => {}
            CasillaDe(a, _) | AmbitoDe(a, _) | Un(_, a) | Expande(a) | Func(_, a) | Yield(a) | YieldDe(a) | Await(a) | Paso(_, _, a) | SuperProp(a) => f(a),
            Bin(_, a, b) | Log(_, a, b) | Prop(a, b) | Asigna(a, b) | AsignaOp(_, a, b) => { f(a); f(b) }
            Cond(a, b, c) => { f(a); f(b); f(c) }
            Llama(a, v) | Nuevo(a, v) => { f(a); v.iter_mut().for_each(f) }
            LlamaCon(a, b, v) => { f(a); f(b); v.iter_mut().for_each(f) }
            Super(v) | Matriz(v) | Plantilla(_, v) | Ayuda(_, v) | Coma(v) => v.iter_mut().for_each(f),
            Objeto(v) => v.iter_mut().for_each(|m| m.hijos_mut(f)),
            Clase(c) => {
                if let Some(b) = &mut c.base { f(b) }
                if let Some(b) = &mut c.constructor { f(b) }
                c.miembros.iter_mut().for_each(|m| m.1.hijos_mut(f));
                c.campos.iter_mut().chain(&mut c.estaticos).for_each(f)
            }
        }
    }
    /// Visita el árbol entero, padres antes que hijos.
    pub fn cada<'a>(&'a self, f: &mut dyn FnMut(&'a Ex)) {
        f(self);
        self.hijos(&mut |h| h.cada(f));
    }
    /// Reescribe el árbol entero, hijos antes que padres.
    pub fn cambia(&mut self, f: &mut dyn FnMut(&mut Ex)) {
        self.hijos_mut(&mut |h| h.cambia(f));
        f(self);
    }
    pub fn toma(&mut self) -> Ex { std::mem::replace(self, Ex::Indef) }
    pub fn usa(&self, v: Var) -> bool {
        let mut si = false;
        self.cada(&mut |e| si |= matches!(e, Ex::Var(x) if *x == v));
        si
    }
    pub fn constante(&self) -> bool {
        matches!(self, Ex::Num(_) | Ex::Str(_) | Ex::Lit(_) | Ex::Bool(_) | Ex::Nulo | Ex::Indef | Ex::BigInt(_) | Ex::Vacio | Ex::Entorno(_) | Ex::ObjGlobal | Ex::Este | Ex::Args | Ex::NewTarget | Ex::Param(_) | Ex::Interna(_))
    }
}

impl Miembro {
    pub fn hijos<'a>(&'a self, f: &mut dyn FnMut(&'a Ex)) {
        match self {
            Miembro::Valor(a, b) | Miembro::Get(a, b) | Miembro::Set(a, b) => { f(a); f(b) }
            Miembro::Expande(a) | Miembro::Campo(_, a) => f(a),
        }
    }
    pub fn hijos_mut(&mut self, f: &mut dyn FnMut(&mut Ex)) {
        match self {
            Miembro::Valor(a, b) | Miembro::Get(a, b) | Miembro::Set(a, b) => { f(a); f(b) }
            Miembro::Expande(a) | Miembro::Campo(_, a) => f(a),
        }
    }
}

impl St {
    /// Expresiones que evalúa la propia sentencia (no las de sus bloques).
    pub fn exprs<'a>(&'a self, f: &mut dyn FnMut(&'a Ex)) {
        match self {
            St::Ex(e) | St::Lanza(e) | St::Ret(Some(e)) | St::Si(e, ..) => f(e),
            St::Decl(_, a, b) => { f(a); if let Some(b) = b { f(b) } }
            St::Cada(_, _, a, b, _) => { f(a); f(b) }
            St::Elige(_, e, c) => { f(e); c.iter().flat_map(|c| c.0.iter().flatten()).for_each(f) }
            St::Bucle(_, c, _) => match c {
                Clase_::Mientras(e) | Clase_::Hasta(e) => f(e),
                Clase_::Para(i, c, p) => { if let Some(i) = i { i.exprs(f) } if let Some(c) = c { f(c) } if let Some(p) = p { f(p) } }
                Clase_::Siempre => {}
            },
            _ => {}
        }
    }
    pub fn exprs_mut(&mut self, f: &mut dyn FnMut(&mut Ex)) {
        match self {
            St::Ex(e) | St::Lanza(e) | St::Ret(Some(e)) | St::Si(e, ..) => f(e),
            St::Decl(_, a, b) => { f(a); if let Some(b) = b { f(b) } }
            St::Cada(_, _, a, b, _) => { f(a); f(b) }
            St::Elige(_, e, c) => { f(e); c.iter_mut().flat_map(|c| c.0.iter_mut().flatten()).for_each(f) }
            St::Bucle(_, c, _) => match c {
                Clase_::Mientras(e) | Clase_::Hasta(e) => f(e),
                Clase_::Para(i, c, p) => { if let Some(i) = i { i.exprs_mut(f) } if let Some(c) = c { f(c) } if let Some(p) = p { f(p) } }
                Clase_::Siempre => {}
            },
            _ => {}
        }
    }
    pub fn listas<'a>(&'a self, f: &mut dyn FnMut(&'a Vec<St>)) {
        match self {
            St::Cada(.., c) | St::Bucle(_, _, c) | St::Bloque(_, c) => f(c),
            St::Si(_, a, b) => { f(a); f(b) }
            St::Intenta(a, b, c) => { f(a); if let Some(b) = b { f(&b.1) } if let Some(c) = c { f(c) } }
            St::Elige(_, _, c) => c.iter().for_each(|c| f(&c.1)),
            _ => {}
        }
    }
    pub fn listas_mut(&mut self, f: &mut dyn FnMut(&mut Vec<St>)) {
        match self {
            St::Cada(.., c) | St::Bucle(_, _, c) | St::Bloque(_, c) => f(c),
            St::Si(_, a, b) => { f(a); f(b) }
            St::Intenta(a, b, c) => { f(a); if let Some(b) = b { f(&mut b.1) } if let Some(c) = c { f(c) } }
            St::Elige(_, _, c) => c.iter_mut().for_each(|c| f(&mut c.1)),
            _ => {}
        }
    }
    /// Todas las expresiones de la sentencia y de sus bloques.
    pub fn todas<'a>(&'a self, f: &mut dyn FnMut(&'a Ex)) {
        self.exprs(&mut |e| e.cada(f));
        self.listas(&mut |l| l.iter().for_each(|s| s.todas(f)));
    }
    pub fn cambia(&mut self, f: &mut dyn FnMut(&mut Ex)) {
        self.exprs_mut(&mut |e| e.cambia(f));
        self.listas_mut(&mut |l| l.iter_mut().for_each(|s| s.cambia(f)));
    }
}
