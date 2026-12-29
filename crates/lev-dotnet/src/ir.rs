//! Representación intermedia tipada: expresiones, sentencias y grafo de flujo.

use crate::modulo::{RefCampo, RefMetodo};
use crate::tipos::{Firma, Tipo};
use std::sync::Arc;

pub type V = u32;
pub type N = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Mas,
    Menos,
    Por,
    Div,
    Resto,
    Y,
    O,
    Xor,
    Izq,
    Der,
    /// Desplazamiento lógico.
    DerU,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmp {
    Igual,
    Dist,
    Menor,
    MenorI,
    Mayor,
    MayorI,
}
impl Cmp {
    pub fn negado(self) -> Cmp {
        match self {
            Cmp::Igual => Cmp::Dist,
            Cmp::Dist => Cmp::Igual,
            Cmp::Menor => Cmp::MayorI,
            Cmp::MenorI => Cmp::Mayor,
            Cmp::Mayor => Cmp::MenorI,
            Cmp::MayorI => Cmp::Menor,
        }
    }
    pub fn volteado(self) -> Cmp {
        match self {
            Cmp::Menor => Cmp::Mayor,
            Cmp::MenorI => Cmp::MayorI,
            Cmp::Mayor => Cmp::Menor,
            Cmp::MayorI => Cmp::MenorI,
            x => x,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub k: K,
    pub t: Tipo,
}

type C = Box<Expr>;

#[derive(Clone, Debug)]
pub struct Lambda {
    pub params: Vec<V>,
    /// Escribir los tipos de los parámetros (falso si alguno es anónimo).
    pub cuerpo: Vec<Sent>,
    pub asinc: bool,
    pub estatica: bool,
    pub modos: Vec<crate::api::Modo>,
    pub ret: Tipo,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Trozo {
    Lit(Arc<[u16]>),
    Val(Expr, Option<Expr>, Option<Arc<[u16]>>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ini {
    /// `Miembro = valor`
    Campo(Arc<str>, Expr),
    /// `[i] = valor`
    Indice(Vec<Expr>, Expr),
    /// Elemento de colección (uno o varios argumentos de `Add`).
    Add(Vec<Expr>),
    /// `Miembro = { ... }`
    Anidado(Arc<str>, Vec<Ini>),
}

#[derive(Clone, Debug)]
pub enum K {
    Nulo,
    Int(i64),
    R4(f32),
    R8(f64),
    Cad(Arc<[u16]>),
    Var(V),
    DirVar(V),
    Campo(Option<C>, Arc<RefCampo>),
    DirCampo(Option<C>, Arc<RefCampo>),
    Elem(C, Vec<Expr>),
    DirElem(C, Vec<Expr>),
    Deref(C),
    /// Dirección de una copia temporal del valor.
    DirTemp(C),
    /// `forma`: 1 = como método de extensión, 2 = sin escribir los argumentos de tipo.
    Llamar { m: Arc<RefMetodo>, virt: bool, constr: Option<Tipo>, args: Vec<Expr>, forma: u8 },
    LlamarPtr(Arc<Firma>, C, Vec<Expr>),
    /// Propiedad o indizador como lugar: `m` es cualquiera de sus accesores.
    Prop { nombre: Arc<str>, m: Arc<RefMetodo>, virt: bool, constr: Option<Tipo>, args: Vec<Expr> },
    Nuevo(Arc<RefMetodo>, Vec<Expr>),
    /// `new T[n, ...]`; el tipo de la expresión es la matriz.
    NuevaMat(Vec<Expr>),
    IniMat(Vec<Expr>),
    /// Expresión de colección `[a, b]`.
    Lista(Vec<Expr>),
    Bin(Op, C, C, bool),
    Neg(C, bool),
    /// Complemento a uno.
    Compl(C),
    No(C),
    /// Comparación; `bool`: sin signo en enteros, «verdadero si no hay orden» en flotantes.
    Cmp(Cmp, C, C, bool),
    /// Conversión numérica al tipo de la expresión: (origen, comprobada, origen sin signo).
    Conv(C, bool, bool),
    /// `castclass` / `unbox.any`.
    Cast(C),
    EsInst(C, Tipo),
    Caja(C),
    Desencajar(C),
    Largo(C),
    Defecto,
    TokTipo(Tipo),
    TokCampo(Arc<RefCampo>),
    TokMetodo(Arc<RefMetodo>),
    TipoDe(Tipo),
    TamDe(Tipo),
    DirFunc(Arc<RefMetodo>, Option<C>),
    StackAlloc(C),
    /// `stackalloc T[n]` / con inicializador.
    StackAllocT(Tipo, C, Option<Vec<Expr>>),
    ArgLista,
    HacerRef(C),
    ValorRef(C, Tipo),
    TipoRef(C),
    Cond(C, C, C),
    YLog(C, C),
    OLog(C, C),
    Asig(C, C),
    // ---- Azúcar ----
    AsigOp(Op, C, C, bool),
    /// (destino, incremento, posfijo, comprobado)
    IncDec(C, bool, bool, bool),
    Coalesce(C, C),
    /// `a?.b`: receptor y resto, donde `Hueco` marca el receptor.
    CondAcc(C, C),
    Hueco,
    Lambda(Box<Lambda>),
    Interp(Vec<Trozo>),
    Tupla(Vec<Expr>),
    IniObj(C, Vec<Ini>),
    /// `e is T` o `e is T v`.
    Es(C, Tipo, Option<V>),
    EsConst(C, C),
    Espera(C),
    LanzarE(C),
    Utf8(Arc<[u8]>),
    /// Literal ya escrito (decimales).
    Crudo(Arc<str>),
    /// Conversión explícita de C# decidida por el ajuste de tipos: (origen, unchecked).
    CastCs(C, bool),
    CambioE(C, Vec<(Vec<Etq>, Expr)>),
    Con(C, Vec<Ini>),
}

impl PartialEq for Lambda {
    fn eq(&self, _: &Lambda) -> bool {
        false
    }
}

macro_rules! hijos {
    ($k:expr, $f:expr, $it:ident, $opt:ident $(, $m:tt)?) => {
        match $k {
            K::Campo(o, _) | K::DirCampo(o, _) | K::DirFunc(_, o) => if let Some(x) = o { $f(x) },
            K::Elem(a, v) | K::DirElem(a, v) | K::LlamarPtr(_, a, v) => { $f(a); v.$it().for_each($f) }
            K::Deref(a) | K::DirTemp(a) | K::Neg(a, _) | K::Compl(a) | K::No(a) | K::Conv(a, ..) | K::Cast(a)
            | K::EsInst(a, _) | K::Caja(a) | K::Desencajar(a) | K::Largo(a) | K::StackAlloc(a)
            | K::HacerRef(a) | K::ValorRef(a, _) | K::TipoRef(a) | K::IncDec(a, ..) | K::Es(a, ..) | K::Espera(a)
            | K::LanzarE(a) | K::CastCs(a, _) => $f(a),
            K::StackAllocT(_, a, v) => { $f(a); if let Some(v) = v { v.$it().for_each($f) } }
            K::Llamar { args, .. } | K::Prop { args, .. } | K::Nuevo(_, args) | K::NuevaMat(args) | K::IniMat(args) | K::Lista(args) | K::Tupla(args) => args.$it().for_each($f),
            K::Bin(_, a, b, _) | K::Cmp(_, a, b, _) | K::YLog(a, b) | K::OLog(a, b) | K::Asig(a, b)
            | K::AsigOp(_, a, b, _) | K::Coalesce(a, b) | K::CondAcc(a, b) | K::EsConst(a, b) => { $f(a); $f(b) }
            K::Cond(a, b, c) => { $f(a); $f(b); $f(c) }
            K::Interp(v) => for t in v.$it() {
                if let Trozo::Val(e, a, _) = t { $f(e); if let Some(a) = a { $f(a) } }
            },
            K::IniObj(a, v) | K::Con(a, v) => { $f(a); Ini::$opt(v, $f) }
            K::CambioE(a, v) => { $f(a); for (_, e) in v.$it() { $f(e) } }
            K::Nulo | K::Int(_) | K::R4(_) | K::R8(_) | K::Cad(_) | K::Var(_) | K::DirVar(_) | K::Defecto
            | K::TokTipo(_) | K::TokCampo(_) | K::TokMetodo(_) | K::TipoDe(_) | K::TamDe(_) | K::ArgLista | K::Hueco
            | K::Lambda(_) | K::Utf8(_) | K::Crudo(_) => {}
        }
    };
}

impl Ini {
    pub fn cada(v: &[Ini], f: &mut dyn FnMut(&Expr)) {
        for i in v {
            match i {
                Ini::Campo(_, e) => f(e),
                Ini::Indice(a, e) => {
                    a.iter().for_each(&mut *f);
                    f(e)
                }
                Ini::Add(a) => a.iter().for_each(&mut *f),
                Ini::Anidado(_, v) => Ini::cada(v, f),
            }
        }
    }
    pub fn cada_mut(v: &mut [Ini], f: &mut dyn FnMut(&mut Expr)) {
        for i in v {
            match i {
                Ini::Campo(_, e) => f(e),
                Ini::Indice(a, e) => {
                    a.iter_mut().for_each(&mut *f);
                    f(e)
                }
                Ini::Add(a) => a.iter_mut().for_each(&mut *f),
                Ini::Anidado(_, v) => Ini::cada_mut(v, f),
            }
        }
    }
}

impl Expr {
    pub fn nueva(k: K, t: Tipo) -> Expr {
        Expr { k, t }
    }
    pub fn int(v: i64) -> Expr {
        Expr { k: K::Int(v), t: Tipo::I4 }
    }
    pub fn bool(v: bool) -> Expr {
        Expr { k: K::Int(v as i64), t: Tipo::Bool }
    }
    pub fn nulo() -> Expr {
        Expr { k: K::Nulo, t: Tipo::Nulo }
    }
    pub fn cad(s: &str) -> Expr {
        Expr { k: K::Cad(s.encode_utf16().collect::<Vec<_>>().into()), t: Tipo::Cadena }
    }
    pub fn var(v: V, t: Tipo) -> Expr {
        Expr { k: K::Var(v), t }
    }
    pub fn asig(lv: Expr, v: Expr) -> Expr {
        let t = lv.t.clone();
        Expr { k: K::Asig(Box::new(lv), Box::new(v)), t }
    }
    pub fn tomar(&mut self) -> Expr {
        std::mem::replace(self, Expr { k: K::Nulo, t: Tipo::Nulo })
    }
    pub fn es_var(&self) -> Option<V> {
        if let K::Var(v) = self.k { Some(v) } else { None }
    }
    pub fn es_int(&self) -> Option<i64> {
        if let K::Int(v) = self.k { Some(v) } else { None }
    }
    pub fn es_const(&self) -> bool {
        matches!(self.k, K::Int(_) | K::R4(_) | K::R8(_) | K::Cad(_) | K::Nulo)
    }

    /// Hijos inmediatos en orden de evaluación. No entra en lambdas.
    pub fn cada_hijo(&self, f: &mut dyn FnMut(&Expr)) {
        hijos!(&self.k, &mut *f, iter, cada)
    }
    pub fn cada_hijo_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        hijos!(&mut self.k, &mut *f, iter_mut, cada_mut)
    }
    /// Recorrido en preorden, incluido el interior de las lambdas.
    pub fn recorrer(&self, f: &mut dyn FnMut(&Expr)) {
        crate::pasos::paso();
        f(self);
        if let K::Lambda(l) = &self.k {
            recorrer_exprs(&l.cuerpo, f);
        }
        self.cada_hijo(&mut |h| h.recorrer(f));
    }
    /// Recorrido en posorden con mutación, incluido el interior de las lambdas.
    pub fn recorrer_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        crate::pasos::paso();
        self.cada_hijo_mut(&mut |h| h.recorrer_mut(f));
        if let K::Lambda(l) = &mut self.k {
            recorrer_exprs_mut(&mut l.cuerpo, f);
        }
        f(self);
    }
    pub fn alguna(&self, f: &mut dyn FnMut(&Expr) -> bool) -> bool {
        let mut r = false;
        self.recorrer(&mut |e| r = r || f(e));
        r
    }
    pub fn usa(&self, v: V) -> bool {
        self.alguna(&mut |e| e.menciona(v))
    }
    pub fn menciona(&self, v: V) -> bool {
        matches!(self.k, K::Var(x) | K::DirVar(x) | K::Es(_, _, Some(x)) if x == v)
    }
    pub fn contar(&self, v: V) -> usize {
        let mut n = 0;
        self.recorrer(&mut |e| n += e.menciona(v) as usize);
        n
    }
    /// ¿Hay más de `n` niveles? No baja más allá.
    pub fn pasa_de(&self, n: usize) -> bool {
        crate::pasos::paso();
        if n == 0 {
            return true;
        }
        let mut r = false;
        self.cada_hijo(&mut |h| r = r || h.pasa_de(n - 1));
        r
    }
    pub fn tam(&self) -> usize {
        let mut n = 0;
        self.recorrer(&mut |_| n += 1);
        n
    }
}

macro_rules! prim_eq {
    ($($p:pat => $e:expr),* $(,)?) => {
        impl PartialEq for K {
            fn eq(&self, o: &K) -> bool {
                match (self, o) { $($p => $e,)* _ => false }
            }
        }
    };
}
prim_eq! {
    (K::Nulo, K::Nulo) | (K::Defecto, K::Defecto) | (K::Hueco, K::Hueco) => true,
    (K::Int(a), K::Int(b)) => a == b,
    (K::R4(a), K::R4(b)) => a.to_bits() == b.to_bits(),
    (K::R8(a), K::R8(b)) => a.to_bits() == b.to_bits(),
    (K::Cad(a), K::Cad(b)) => a == b,
    (K::Var(a), K::Var(b)) | (K::DirVar(a), K::DirVar(b)) => a == b,
    (K::Campo(a, b), K::Campo(c, d)) | (K::DirCampo(a, b), K::DirCampo(c, d)) => a == c && b == d,
    (K::Elem(a, b), K::Elem(c, d)) | (K::DirElem(a, b), K::DirElem(c, d)) => a == c && b == d,
    (K::Deref(a), K::Deref(b)) | (K::Largo(a), K::Largo(b)) | (K::Cast(a), K::Cast(b)) | (K::Caja(a), K::Caja(b)) | (K::DirTemp(a), K::DirTemp(b)) | (K::No(a), K::No(b)) | (K::Desencajar(a), K::Desencajar(b)) => a == b,
    (K::EsInst(a, t), K::EsInst(b, u)) => t == u && a == b,
    (K::Conv(a, b, c), K::Conv(d, e, f)) => b == e && c == f && a == d,
    (K::Bin(o, a, b, c), K::Bin(p, d, e, f)) => o == p && c == f && a == d && b == e,
    (K::Cmp(o, a, b, c), K::Cmp(p, d, e, f)) => o == p && c == f && a == d && b == e,
    (K::Llamar { m, virt, args, .. }, K::Llamar { m: m2, virt: v2, args: a2, .. }) => virt == v2 && m.def == m2.def && m.nombre == m2.nombre && m.decl == m2.decl && m.params == m2.params && m.gen_args == m2.gen_args && args == a2,
    (K::Prop { nombre, m, virt, args, .. }, K::Prop { nombre: n2, m: m2, virt: v2, args: a2, .. }) => nombre == n2 && virt == v2 && m.decl == m2.decl && args == a2,
    (K::TipoDe(a), K::TipoDe(b)) | (K::TamDe(a), K::TamDe(b)) => a == b,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Etq {
    Valor(Expr),
    /// Rango de enteros o caracteres, ambos incluidos.
    Rango(Expr, Expr),
    Nulo,
    Tipo(Tipo, Option<V>),
    Defecto,
}

#[derive(Clone, Debug)]
pub struct Captura {
    pub tipo: Option<Tipo>,
    pub var: Option<V>,
    pub filtro: Option<Expr>,
    pub cuerpo: Vec<Sent>,
}

#[derive(Clone, Debug)]
pub enum Sent {
    Expr(Expr),
    Decl(V, Option<Expr>),
    /// `var (a, b) = e`
    Desarmar(Vec<Option<V>>, Expr),
    Si(Expr, Vec<Sent>, Vec<Sent>),
    /// `while (true)` si no hay condición.
    Mientras(Option<Expr>, Vec<Sent>),
    HacerMientras(Vec<Sent>, Expr),
    Para(Vec<Sent>, Option<Expr>, Vec<Expr>, Vec<Sent>),
    /// (variable, expresión, cuerpo, asíncrono)
    ParaCada(V, Expr, Vec<Sent>, bool),
    Cambio(Expr, Vec<(Vec<Etq>, Vec<Sent>)>),
    Intentar { cuerpo: Vec<Sent>, capturas: Vec<Captura>, final_: Option<Vec<Sent>>, fallo: bool },
    /// (variable, tipo declarado, expresión, cuerpo, asíncrono)
    Usar(Option<V>, Expr, Vec<Sent>, bool),
    Bloquear(Expr, Vec<Sent>),
    Fijar(V, Expr, Vec<Sent>),
    Volver(Option<Expr>),
    Lanzar(Option<Expr>),
    Ceder(Expr),
    CederFin,
    Romper,
    Continuar,
    Ir(N),
    Etiqueta(N),
    Bloque(Vec<Sent>),
    FuncLocal(Box<FuncLocal>),
    Nota(String),
}

#[derive(Clone, Debug)]
pub struct FuncLocal {
    pub metodo: u32,
    pub nombre: String,
    pub lambda: Lambda,
    pub genericos: Vec<u32>,
    pub iterador: bool,
    /// Tipo de retorno declarado (el de la lambda es el de sus `return`).
    pub ret: Tipo,
}

/// Aplica `f` a las listas de sentencias hijas.
pub fn cada_lista(s: &Sent, f: &mut dyn FnMut(&Vec<Sent>)) {
    match s {
        Sent::Si(_, a, b) => {
            f(a);
            f(b)
        }
        Sent::Mientras(_, c) | Sent::HacerMientras(c, _) | Sent::ParaCada(_, _, c, _) | Sent::Usar(_, _, c, _) | Sent::Bloquear(_, c) | Sent::Fijar(_, _, c) | Sent::Bloque(c) => f(c),
        Sent::Para(i, _, _, c) => {
            f(i);
            f(c)
        }
        Sent::Cambio(_, v) => v.iter().for_each(|x| f(&x.1)),
        Sent::Intentar { cuerpo, capturas, final_, .. } => {
            f(cuerpo);
            capturas.iter().for_each(|c| f(&c.cuerpo));
            if let Some(x) = final_ {
                f(x)
            }
        }
        _ => {}
    }
}
pub fn cada_lista_mut(s: &mut Sent, f: &mut dyn FnMut(&mut Vec<Sent>)) {
    match s {
        Sent::Si(_, a, b) => {
            f(a);
            f(b)
        }
        Sent::Mientras(_, c) | Sent::HacerMientras(c, _) | Sent::ParaCada(_, _, c, _) | Sent::Usar(_, _, c, _) | Sent::Bloquear(_, c) | Sent::Fijar(_, _, c) | Sent::Bloque(c) => f(c),
        Sent::Para(i, _, _, c) => {
            f(i);
            f(c)
        }
        Sent::Cambio(_, v) => v.iter_mut().for_each(|x| f(&mut x.1)),
        Sent::Intentar { cuerpo, capturas, final_, .. } => {
            f(cuerpo);
            capturas.iter_mut().for_each(|c| f(&mut c.cuerpo));
            if let Some(x) = final_ {
                f(x)
            }
        }
        _ => {}
    }
}
/// Expresiones propias de la sentencia (sin las de sus listas hijas).
pub fn cada_expr(s: &Sent, f: &mut dyn FnMut(&Expr)) {
    match s {
        Sent::Expr(e) | Sent::Decl(_, Some(e)) | Sent::Desarmar(_, e) | Sent::Si(e, ..) | Sent::Mientras(Some(e), _)
        | Sent::HacerMientras(_, e) | Sent::ParaCada(_, e, ..) | Sent::Cambio(e, _) | Sent::Usar(_, e, ..)
        | Sent::Bloquear(e, _) | Sent::Fijar(_, e, _) | Sent::Volver(Some(e)) | Sent::Lanzar(Some(e)) | Sent::Ceder(e) => f(e),
        Sent::Para(_, c, i, _) => {
            if let Some(c) = c {
                f(c)
            }
            i.iter().for_each(f)
        }
        Sent::Intentar { capturas, .. } => capturas.iter().filter_map(|c| c.filtro.as_ref()).for_each(f),
        _ => {}
    }
}
pub fn cada_expr_mut(s: &mut Sent, f: &mut dyn FnMut(&mut Expr)) {
    match s {
        Sent::Expr(e) | Sent::Decl(_, Some(e)) | Sent::Desarmar(_, e) | Sent::Si(e, ..) | Sent::Mientras(Some(e), _)
        | Sent::HacerMientras(_, e) | Sent::ParaCada(_, e, ..) | Sent::Cambio(e, _) | Sent::Usar(_, e, ..)
        | Sent::Bloquear(e, _) | Sent::Fijar(_, e, _) | Sent::Volver(Some(e)) | Sent::Lanzar(Some(e)) | Sent::Ceder(e) => f(e),
        Sent::Para(_, c, i, _) => {
            if let Some(c) = c {
                f(c)
            }
            i.iter_mut().for_each(f)
        }
        Sent::Intentar { capturas, .. } => capturas.iter_mut().filter_map(|c| c.filtro.as_mut()).for_each(f),
        _ => {}
    }
}
pub fn recorrer_sents(v: &[Sent], f: &mut dyn FnMut(&Sent)) {
    for s in v {
        crate::pasos::paso();
        f(s);
        if let Sent::FuncLocal(l) = s {
            recorrer_sents(&l.lambda.cuerpo, f);
        }
        cada_lista(s, &mut |l| recorrer_sents(l, f));
    }
}
pub fn recorrer_exprs(v: &[Sent], f: &mut dyn FnMut(&Expr)) {
    recorrer_sents(v, &mut |s| cada_expr(s, &mut |e| e.recorrer(f)));
}
pub fn recorrer_exprs_mut(v: &mut [Sent], f: &mut dyn FnMut(&mut Expr)) {
    for s in v {
        crate::pasos::paso();
        cada_expr_mut(s, &mut |e| e.recorrer_mut(f));
        if let Sent::FuncLocal(l) = s {
            recorrer_exprs_mut(&mut l.lambda.cuerpo, f);
        }
        cada_lista_mut(s, &mut |l| recorrer_exprs_mut(l, f));
    }
}
/// Variables que una sentencia declara o fija por sí misma.
pub fn vars_propias(s: &Sent, f: &mut dyn FnMut(V)) {
    match s {
        Sent::Decl(v, _) | Sent::ParaCada(v, ..) | Sent::Usar(Some(v), ..) | Sent::Fijar(v, ..) => f(*v),
        Sent::Desarmar(v, _) => v.iter().flatten().for_each(|v| f(*v)),
        Sent::Intentar { capturas, .. } => capturas.iter().filter_map(|c| c.var).for_each(f),
        _ => {}
    }
}
/// Apariciones de `v` en una lista (usos, asignaciones y declaraciones).
pub fn contar_en(l: &[Sent], v: V) -> usize {
    let mut n = 0;
    recorrer_sents(l, &mut |s| {
        cada_expr(s, &mut |e| n += e.contar(v));
        vars_propias(s, &mut |x| n += (x == v) as usize);
    });
    n
}

#[derive(Clone, Debug)]
pub enum Term {
    Ir(N),
    Si(Expr, N, N),
    Cambio(Expr, Vec<N>, N),
    Ret(Option<Expr>),
    Lanzar(Expr),
    Relanzar,
    FinFinally,
    FinFiltro(Expr),
    /// `yield break` ya reconstruido.
    CederFin,
    /// Final inalcanzable.
    Nada,
}

impl Term {
    pub fn sucesores(&self) -> Vec<N> {
        match self {
            Term::Ir(a) => vec![*a],
            Term::Si(_, a, b) => vec![*a, *b],
            Term::Cambio(_, v, d) => v.iter().chain([d]).copied().collect(),
            _ => vec![],
        }
    }
    pub fn cada_destino(&mut self, f: &mut dyn FnMut(&mut N)) {
        match self {
            Term::Ir(a) => f(a),
            Term::Si(_, a, b) => {
                f(a);
                f(b)
            }
            Term::Cambio(_, v, d) => {
                v.iter_mut().for_each(&mut *f);
                f(d)
            }
            _ => {}
        }
    }
    pub fn expr(&self) -> Option<&Expr> {
        match self {
            Term::Si(e, ..) | Term::Cambio(e, ..) | Term::Ret(Some(e)) | Term::Lanzar(e) | Term::FinFiltro(e) => Some(e),
            _ => None,
        }
    }
    pub fn expr_mut(&mut self) -> Option<&mut Expr> {
        match self {
            Term::Si(e, ..) | Term::Cambio(e, ..) | Term::Ret(Some(e)) | Term::Lanzar(e) | Term::FinFiltro(e) => Some(e),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Bloque {
    pub pos: u32,
    pub region: u32,
    pub sents: Vec<Sent>,
    pub term: Term,
    pub vivo: bool,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ClaseRegion {
    Raiz,
    /// Cuerpo protegido del intento n.º i.
    Try(u32),
    /// Manejador j del intento i.
    Man(u32, u32),
    /// Filtro j del intento i.
    Filtro(u32, u32),
}

#[derive(Clone, Debug)]
pub struct Region {
    pub clase: ClaseRegion,
    pub padre: u32,
    pub entrada: N,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ClaseMan {
    Captura,
    Finally,
    Fallo,
}

#[derive(Clone, Debug)]
pub struct Man {
    pub clase: ClaseMan,
    pub tipo: Option<Tipo>,
    pub region: u32,
    pub filtro: Option<u32>,
    pub var: Option<V>,
}

#[derive(Clone, Debug)]
pub struct Intento {
    pub region: u32,
    pub mans: Vec<Man>,
    pub vivo: bool,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ClaseVar {
    This,
    Param(u32),
    Local(u32),
    Pila,
    Excep,
    /// Campo de clausura o de máquina de estados convertido en variable.
    Captada,
}

#[derive(Clone, Debug)]
pub struct Var {
    pub clase: ClaseVar,
    pub t: Tipo,
    pub nombre: Option<String>,
    pub fijada: bool,
    /// Su dirección se toma en algún punto, o la comparte una lambda.
    pub dir: bool,
    /// Puede leerse antes de asignarse (vale el cero inicial del IL).
    pub ini: bool,
}

impl Var {
    pub fn temporal(t: Tipo) -> Var {
        Var { clase: ClaseVar::Pila, t, nombre: None, fijada: false, dir: false, ini: false }
    }
}

pub struct Func {
    pub vars: Vec<Var>,
    pub bloques: Vec<Bloque>,
    pub regiones: Vec<Region>,
    pub intentos: Vec<Intento>,
    pub ret: Tipo,
    pub n_params: usize,
    /// Emitir bloques y saltos sin estructurar.
    pub plano: bool,
    pub notas: Vec<String>,
    /// Condiciones de valor fijo retiradas.
    pub opacas: usize,
    /// Llamadas con el prefijo `tail.`.
    pub colas: usize,
}

impl Func {
    pub fn nueva_var(&mut self, clase: ClaseVar, t: Tipo) -> V {
        self.vars.push(Var { clase, t, nombre: None, fijada: false, dir: false, ini: false });
        self.vars.len() as V - 1
    }
    pub fn e(&self, v: V) -> Expr {
        Expr::var(v, self.vars[v as usize].t.clone())
    }
    /// El bloque 0 es siempre la entrada de la función: muda su contenido a otro, que devuelve, y lo deja vacío.
    pub fn mudar_entrada(&mut self) -> N {
        let n = self.bloques.len() as N;
        let nuevo = Bloque { pos: self.bloques[0].pos, region: 0, sents: vec![], term: Term::Ir(n), vivo: true };
        let b = std::mem::replace(&mut self.bloques[0], nuevo);
        self.bloques.push(b);
        for b in &mut self.bloques[1..] {
            b.term.cada_destino(&mut |d| {
                if *d == 0 {
                    *d = n
                }
            });
        }
        self.regiones.iter_mut().skip(1).filter(|g| g.entrada == 0).for_each(|g| g.entrada = n);
        n
    }
    /// En una clase no se puede asignar `this` (F# lo hace en sus llamadas finales): se trabaja con una copia.
    pub fn copiar_this(&mut self, m: &crate::modulo::Modulo) {
        if self.vars.first().is_none_or(|v| v.clase != ClaseVar::This || m.es_valor(v.t.apuntado().unwrap_or(&v.t)) != Some(false)) {
            return;
        }
        let mut asigna = false;
        self.cada_expr(&mut |e| e.recorrer(&mut |x| asigna |= matches!(&x.k, K::Asig(l, _) if matches!(l.k, K::Var(0)))));
        if !asigna {
            return;
        }
        let w = self.nueva_var(ClaseVar::Pila, self.vars[0].t.clone());
        self.cada_expr_mut(&mut |e| {
            e.recorrer_mut(&mut |x| {
                if let K::Var(v) | K::DirVar(v) = &mut x.k {
                    if *v == 0 {
                        *v = w
                    }
                }
            })
        });
        self.mudar_entrada();
        let (a, b) = (self.e(w), self.e(0));
        self.bloques[0].sents.push(Sent::Expr(Expr::asig(a, b)));
    }
    /// ¿Está la región `r` dentro de `en` (o es la misma)?
    pub fn dentro(&self, mut r: u32, en: u32) -> bool {
        loop {
            if r == en {
                return true;
            }
            if r == 0 {
                return false;
            }
            r = self.regiones[r as usize].padre;
        }
    }
    pub fn cada_expr(&self, f: &mut dyn FnMut(&Expr)) {
        for b in self.bloques.iter().filter(|b| b.vivo) {
            b.sents.iter().for_each(|s| cada_expr(s, f));
            if let Some(e) = b.term.expr() {
                f(e)
            }
        }
    }
    pub fn cada_expr_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        for b in self.bloques.iter_mut().filter(|b| b.vivo) {
            b.sents.iter_mut().for_each(|s| cada_expr_mut(s, f));
            if let Some(e) = b.term.expr_mut() {
                f(e)
            }
        }
    }
    /// Entradas de manejadores que protegen a la región `r`.
    pub fn manejadores_de(&self, mut r: u32) -> Vec<N> {
        let mut v = Vec::new();
        while r != 0 {
            let g = &self.regiones[r as usize];
            if let ClaseRegion::Try(i) = g.clase {
                for m in &self.intentos[i as usize].mans {
                    if let Some(f) = m.filtro {
                        v.push(self.regiones[f as usize].entrada);
                    }
                    v.push(self.regiones[m.region as usize].entrada);
                }
            }
            r = g.padre;
        }
        v
    }
    /// Marca los bloques alcanzables y desactiva el resto.
    pub fn podar(&mut self) {
        let n = self.bloques.len();
        let mut visto = vec![false; n];
        let mut reg_vista = vec![false; self.regiones.len()];
        let mut pila = vec![0u32];
        while let Some(b) = pila.pop() {
            if std::mem::replace(&mut visto[b as usize], true) {
                continue;
            }
            pila.extend(self.bloques[b as usize].term.sucesores());
            let r = self.bloques[b as usize].region;
            if !std::mem::replace(&mut reg_vista[r as usize], true) {
                pila.extend(self.manejadores_de(r));
            }
        }
        for (b, v) in self.bloques.iter_mut().zip(&visto) {
            if !*v {
                b.vivo = false;
                b.sents.clear();
                b.term = Term::Nada;
            }
        }
        for i in 0..self.intentos.len() {
            let r = self.intentos[i].region;
            self.intentos[i].vivo = (0..n).any(|b| visto[b] && self.dentro(self.bloques[b].region, r));
        }
    }
    pub fn preds(&self) -> Vec<Vec<N>> {
        let mut p = vec![vec![]; self.bloques.len()];
        for (i, b) in self.bloques.iter().enumerate() {
            if b.vivo {
                for s in b.term.sucesores() {
                    if !p[s as usize].contains(&(i as N)) {
                        p[s as usize].push(i as N);
                    }
                }
            }
        }
        p
    }
}

/// Valor de una expresión de enteros de 32 bits (`fijas`: temporales de valor conocido), como la calcula el IL.
fn constante(e: &Expr, fijas: &[Option<i32>], prof: u32) -> Option<i32> {
    if prof > 40 {
        return None;
    }
    match &e.k {
        K::Var(v) if e.t == Tipo::I4 => fijas.get(*v as usize).copied().flatten(),
        K::Int(v) if matches!(e.t, Tipo::I4 | Tipo::Bool) => i32::try_from(*v).ok(),
        K::Bin(op, a, b, false) if e.t == Tipo::I4 => {
            let (a, b) = (constante(a, fijas, prof + 1)?, constante(b, fijas, prof + 1)?);
            Some(match op {
                Op::Mas => a.wrapping_add(b),
                Op::Menos => a.wrapping_sub(b),
                Op::Por => a.wrapping_mul(b),
                Op::Div => a.checked_div(b)?,
                Op::Resto => a.checked_rem(b)?,
                Op::Y => a & b,
                Op::O => a | b,
                Op::Xor => a ^ b,
                Op::Izq | Op::Der | Op::DerU if !(0..32).contains(&b) => return None,
                Op::Izq => a << b,
                Op::Der => a >> b,
                Op::DerU => ((a as u32) >> b) as i32,
            })
        }
        K::Neg(a, false) if e.t == Tipo::I4 => constante(a, fijas, prof + 1).map(i32::wrapping_neg),
        K::Compl(a) if e.t == Tipo::I4 => constante(a, fijas, prof + 1).map(|v| !v),
        K::No(a) => constante(a, fijas, prof + 1).map(|v| (v == 0) as i32),
        K::Cmp(op, a, b, sin) => {
            let (a, b) = (constante(a, fijas, prof + 1)?, constante(b, fijas, prof + 1)?);
            let o = if *sin { (a as u32).cmp(&(b as u32)) } else { a.cmp(&b) };
            Some(match op {
                Cmp::Igual => o.is_eq(),
                Cmp::Dist => o.is_ne(),
                Cmp::Menor => o.is_lt(),
                Cmp::MenorI => o.is_le(),
                Cmp::Mayor => o.is_gt(),
                Cmp::MayorI => o.is_ge(),
            } as i32)
        }
        _ => None,
    }
}

impl Func {
    /// Deshace el flujo con basura: condiciones que siempre valen lo mismo y trozos en desorden unidos por saltos.
    /// Devuelve cuántas condiciones sobraban.
    pub fn desenredar(&mut self) -> usize {
        // Condiciones calculadas y literales sueltos: estos los pone también el compilador en Debug.
        let (mut opacas, mut literales) = (0, 0);
        // Temporales de pila con una sola asignación, de valor fijo.
        let mut defs = vec![0usize; self.vars.len()];
        let mut fijas: Vec<Option<i32>> = vec![None; self.vars.len()];
        for b in self.bloques.iter().filter(|b| b.vivo) {
            for s in &b.sents {
                if let Sent::Expr(Expr { k: K::Asig(l, e), .. }) = s {
                    if let Some(v) = l.es_var() {
                        defs[v as usize] += 1;
                        if self.vars[v as usize].clase == ClaseVar::Pila && self.vars[v as usize].t == Tipo::I4 {
                            fijas[v as usize] = constante(e, &fijas, 0);
                        }
                    }
                }
            }
        }
        for (v, x) in fijas.iter_mut().enumerate() {
            if defs[v] != 1 || self.vars[v].dir {
                *x = None;
            }
        }
        for b in self.bloques.iter_mut().filter(|b| b.vivo) {
            let d = match &b.term {
                Term::Si(c, a, z) => constante(c, &fijas, 0).map(|v| if v != 0 { *a } else { *z }),
                Term::Cambio(e, v, d) => constante(e, &fijas, 0).map(|x| v.get(x as u32 as usize).copied().unwrap_or(*d)),
                _ => None,
            };
            if let Some(d) = d {
                let literal = match &b.term {
                    Term::Si(c, ..) | Term::Cambio(c, ..) => {
                        let mut n = 0;
                        c.recorrer(&mut |_| n += 1);
                        n <= 2 && !matches!(c.k, K::Var(_))
                    }
                    _ => false,
                };
                b.term = Term::Ir(d);
                if literal { literales += 1 } else { opacas += 1 }
            }
        }
        if opacas + literales > 0 {
            let antes: Vec<bool> = self.bloques.iter().map(|b| b.vivo && (!b.sents.is_empty() || !matches!(b.term, Term::Ir(_)))).collect();
            self.podar();
            // Un literal solo es basura si guardaba código que nunca corre.
            let muerto = self.bloques.iter().zip(&antes).any(|(b, v)| *v && !b.vivo);
            if muerto {
                opacas += literales;
            }
            // Los temporales que solo servían a esas condiciones.
            loop {
                let mut usos = vec![0usize; self.vars.len()];
                self.cada_expr(&mut |e| {
                    e.recorrer(&mut |x| {
                        if let K::Var(v) | K::DirVar(v) = x.k {
                            usos[v as usize] += 1;
                        }
                    })
                });
                let mut quitadas = 0;
                for b in &mut self.bloques {
                    b.sents.retain(|s| {
                        let sobra = matches!(s, Sent::Expr(Expr { k: K::Asig(l, _), .. }) if l.es_var().is_some_and(|v| usos[v as usize] == 1 && fijas[v as usize].is_some()));
                        quitadas += sobra as usize;
                        !sobra
                    });
                }
                if quitadas == 0 {
                    break;
                }
            }
        }
        let mut preds = vec![0usize; self.bloques.len()];
        for b in self.bloques.iter().filter(|b| b.vivo) {
            for s in b.term.sucesores() {
                preds[s as usize] += 1;
            }
        }
        // Las entradas de región se alcanzan también sin salto.
        preds[0] += 2;
        for r in &self.regiones {
            preds[r.entrada as usize] += 2;
        }
        for i in 0..self.bloques.len() {
            while let Term::Ir(d) = self.bloques[i].term {
                let j = d as usize;
                if j == i || preds[j] != 1 || !self.bloques[i].vivo || self.bloques[i].region != self.bloques[j].region {
                    break;
                }
                let b = &mut self.bloques[j];
                b.vivo = false;
                let (s, t) = (std::mem::take(&mut b.sents), std::mem::replace(&mut b.term, Term::Nada));
                self.bloques[i].sents.extend(s);
                self.bloques[i].term = t;
            }
        }
        opacas
    }
    /// Temporales de pila cuyas definiciones son todas la misma dirección de variable, o la misma variable que
    /// nunca cambia: se sustituyen por ese valor, que vale igual en cualquier punto.
    pub fn propagar_fijos(&mut self) {
        for _ in 0..16 {
            let n = self.vars.len();
            // Definición única de cada variable: None = sin definir, Some(None) = varias o no fijas.
            let mut def: Vec<Option<Option<(bool, V)>>> = vec![None; n];
            let mut otras = vec![false; n];
            self.cada_expr(&mut |e| {
                e.recorrer(&mut |x| match &x.k {
                    K::Asig(l, r) => {
                        if let Some(v) = l.es_var() {
                            let d = match r.k {
                                K::DirVar(x) => Some((true, x)),
                                K::Var(x) => Some((false, x)),
                                _ => None,
                            };
                            let y = &mut def[v as usize];
                            *y = match y {
                                None => Some(d),
                                Some(z) if *z == d => Some(d),
                                _ => Some(None),
                            };
                        }
                    }
                    K::DirVar(v) | K::Es(_, _, Some(v)) => otras[*v as usize] = true,
                    K::AsigOp(_, l, ..) | K::IncDec(l, ..) => {
                        if let Some(v) = l.es_var() {
                            otras[v as usize] = true
                        }
                    }
                    _ => {}
                })
            });
            let excep: Vec<V> = self.intentos.iter().flat_map(|i| i.mans.iter().filter_map(|m| m.var)).collect();
            let inmovil = |v: V| def[v as usize].is_none() && !otras[v as usize] && (v as usize) < self.n_params;
            let mut mapa: Vec<Option<(bool, V)>> = vec![None; n];
            let mut hay = false;
            for v in 0..n {
                if self.vars[v].clase != ClaseVar::Pila || otras[v] || self.vars[v].dir || excep.contains(&(v as V)) {
                    continue;
                }
                if let Some(Some((dir, x))) = def[v] {
                    if x as usize != v && (dir || inmovil(x)) && self.vars[x as usize].t.es_ref() <= !dir {
                        mapa[v] = Some((dir, x));
                        hay = true;
                    }
                }
            }
            if !hay {
                return;
            }
            for b in &mut self.bloques {
                b.sents.retain(|s| !matches!(s, Sent::Expr(Expr { k: K::Asig(l, _), .. }) if l.es_var().is_some_and(|v| mapa[v as usize].is_some())));
            }
            let vars = &self.vars;
            let cambia = &mut |e: &mut Expr| {
                e.recorrer_mut(&mut |x| {
                    // Una dirección puede apuntar a otra variable ya sustituida: se resuelve en la vuelta siguiente.
                    if let K::Var(v) = x.k {
                        if let Some((dir, y)) = mapa[v as usize] {
                            x.k = if dir { K::DirVar(y) } else { K::Var(y) };
                            if !dir {
                                x.t = vars[y as usize].t.clone();
                            }
                        }
                    }
                })
            };
            for b in &mut self.bloques {
                b.sents.iter_mut().for_each(|s| cada_expr_mut(s, cambia));
                if let Some(e) = b.term.expr_mut() {
                    cambia(e)
                }
            }
        }
    }
}

/// Aplica `f` a cada aparición de una variable (usos, declaraciones, patrones y parámetros de lambdas).
pub fn cada_var_mut(v: &mut [Sent], f: &mut dyn FnMut(&mut V)) {
    fn etqs(e: &mut [Etq], f: &mut dyn FnMut(&mut V)) {
        for x in e {
            match x {
                Etq::Tipo(_, Some(v)) => f(v),
                Etq::Valor(e) => vars_expr_mut(e, f),
                Etq::Rango(a, b) => {
                    vars_expr_mut(a, f);
                    vars_expr_mut(b, f)
                }
                _ => {}
            }
        }
    }
    pub fn vars_expr_mut(e: &mut Expr, f: &mut dyn FnMut(&mut V)) {
        e.cada_hijo_mut(&mut |h| vars_expr_mut(h, f));
        match &mut e.k {
            K::Var(v) | K::DirVar(v) | K::Es(_, _, Some(v)) => f(v),
            K::Lambda(l) => {
                l.params.iter_mut().for_each(&mut *f);
                cada_var_mut(&mut l.cuerpo, f);
            }
            K::CambioE(_, c) => c.iter_mut().for_each(|c| etqs(&mut c.0, f)),
            _ => {}
        }
    }
    for s in v {
        cada_expr_mut(s, &mut |e| vars_expr_mut(e, f));
        match s {
            Sent::Decl(v, _) | Sent::ParaCada(v, ..) | Sent::Usar(Some(v), ..) | Sent::Fijar(v, ..) => f(v),
            Sent::Desarmar(v, _) => v.iter_mut().flatten().for_each(&mut *f),
            Sent::Intentar { capturas, .. } => capturas.iter_mut().filter_map(|c| c.var.as_mut()).for_each(&mut *f),
            Sent::Cambio(_, c) => c.iter_mut().for_each(|c| etqs(&mut c.0, f)),
            Sent::FuncLocal(l) => {
                l.lambda.params.iter_mut().for_each(&mut *f);
                cada_var_mut(&mut l.lambda.cuerpo, f);
            }
            _ => {}
        }
        cada_lista_mut(s, &mut |l| cada_var_mut(l, f));
    }
}

/// Aplica `f` a cada etiqueta y salto, también dentro de lambdas.
pub fn cada_etiqueta_mut(v: &mut [Sent], f: &mut dyn FnMut(&mut N)) {
    for s in v {
        if let Sent::Ir(n) | Sent::Etiqueta(n) = s {
            f(n)
        }
        cada_expr_mut(s, &mut |e| {
            e.recorrer_mut(&mut |x| {
                if let K::Lambda(l) = &mut x.k {
                    // Las lambdas internas las visita `recorrer_mut` por su cuenta: aquí solo este nivel.
                    fn propias(v: &mut [Sent], f: &mut dyn FnMut(&mut N)) {
                        for s in v {
                            if let Sent::Ir(n) | Sent::Etiqueta(n) = s {
                                f(n)
                            }
                            cada_lista_mut(s, &mut |l| propias(l, f));
                        }
                    }
                    propias(&mut l.cuerpo, f)
                }
            })
        });
        if let Sent::FuncLocal(l) = s {
            cada_etiqueta_mut(&mut l.lambda.cuerpo, f);
        }
        cada_lista_mut(s, &mut |l| cada_etiqueta_mut(l, f));
    }
}

/// Aplica `f` a cada cuerpo de lambda o función local, de dentro afuera, y al final a la propia lista.
pub fn cada_cuerpo_mut(v: &mut Vec<Sent>, f: &mut dyn FnMut(&mut Vec<Sent>)) {
    fn internos(v: &mut [Sent], f: &mut dyn FnMut(&mut Vec<Sent>)) {
        for s in v {
            cada_expr_mut(s, &mut |e| en_expr(e, f));
            if let Sent::FuncLocal(l) = s {
                cada_cuerpo_mut(&mut l.lambda.cuerpo, f);
            }
            cada_lista_mut(s, &mut |l| internos(l, f));
        }
    }
    fn en_expr(e: &mut Expr, f: &mut dyn FnMut(&mut Vec<Sent>)) {
        if let K::Lambda(l) = &mut e.k {
            cada_cuerpo_mut(&mut l.cuerpo, f);
        }
        e.cada_hijo_mut(&mut |h| en_expr(h, f));
    }
    internos(v, f);
    f(v);
}
