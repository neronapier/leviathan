//! Representación intermedia de registros, común a JVM y Dalvik.
use crate::clase::VarLocal;
use crate::modelo::*;
use crate::tipos::*;
use std::sync::Arc;

pub type Reg = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpBin {
    Sum,
    Res,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
    Ushr,
    Y,
    O,
    Xor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rel {
    Ig,
    No,
    Me,
    MaI,
    Ma,
    MeI,
}
impl Rel {
    pub fn negar(self) -> Rel {
        use Rel::*;
        match self {
            Ig => No,
            No => Ig,
            Me => MaI,
            MaI => Me,
            Ma => MeI,
            MeI => Ma,
        }
    }
    pub fn vale(self, o: std::cmp::Ordering) -> bool {
        use Rel::*;
        match self {
            Ig => o.is_eq(),
            No => o.is_ne(),
            Me => o.is_lt(),
            MaI => o.is_ge(),
            Ma => o.is_gt(),
            MeI => o.is_le(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KLl {
    Virtual,
    Estatica,
    Especial,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Const(Lit),
    /// Constante de Dalvik sin tipo: bits y si es ancha.
    ConstAmb(i64, bool),
    Este,
    Param(u32),
    Excepcion,
    /// El registro deja de tener un valor útil.
    Indef,
    Mover,
    Bin(OpBin, Tipo),
    Neg(Tipo),
    Conv(Tipo, Tipo),
    /// Comparación de tres vías; el número es el resultado con NaN (0 para `long`).
    Cmp(Tipo, i8),
    /// Tipo del elemento; `None` para referencias. En la JVM `Byte` vale también para `boolean`.
    ArrLee(Option<Tipo>),
    ArrEsc(Option<Tipo>),
    Longitud,
    CampoLee(Arc<RefC>, bool),
    CampoEsc(Arc<RefC>, bool),
    Llamar(KLl, Arc<RefM>),
    NuevoObj(Arc<RefM>),
    Din(Arc<Dinamica>),
    ConstDin(Arc<Dinamica>),
    ConstAsa(Constante),
    NuevoArr(Tipo),
    ArrLit(Tipo),
    ArrDatos(Arc<Vec<Lit>>),
    Cast(Tipo),
    Es(Tipo),
    MonEnt,
    MonSal,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Inst {
    pub dst: Option<Reg>,
    pub op: Op,
    pub args: Vec<Reg>,
    /// Posición siguiente a la instrucción (para las variables de depuración).
    pub pos: u32,
}

impl Inst {
    /// ¿Puede lanzar una excepción al ejecutarse?
    pub fn lanza(&self) -> bool {
        match &self.op {
            Op::Const(Lit::Clase(_)) => true,
            Op::Const(_) | Op::ConstAmb(..) | Op::Este | Op::Param(_) | Op::Excepcion | Op::Indef | Op::Mover | Op::Neg(_) | Op::Conv(..) | Op::Cmp(..) | Op::Es(_) => false,
            Op::Bin(o, t) => matches!(o, OpBin::Div | OpBin::Mod) && matches!(t, Tipo::Int | Tipo::Long),
            _ => true,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Ir(usize),
    Si(Rel, Reg, Option<Reg>, usize, usize),
    Switch(Reg, Vec<(i32, usize)>, usize),
    Ret(Option<Reg>),
    Lanzar(Reg),
    /// Final normal del bloque `finally` de esa zona.
    FinFinally(usize),
}

impl Term {
    pub fn suc(&self) -> Vec<usize> {
        match self {
            Term::Ir(b) => vec![*b],
            Term::Si(_, _, _, a, b) => vec![*a, *b],
            Term::Switch(_, c, d) => {
                let mut v: Vec<usize> = c.iter().map(|x| x.1).collect();
                v.push(*d);
                v.sort_unstable();
                v.dedup();
                v
            }
            _ => vec![],
        }
    }
    pub fn cambiar(&mut self, f: &mut dyn FnMut(usize) -> usize) {
        match self {
            Term::Ir(b) => *b = f(*b),
            Term::Si(_, _, _, a, b) => {
                *a = f(*a);
                *b = f(*b);
            }
            Term::Switch(_, c, d) => {
                c.iter_mut().for_each(|x| x.1 = f(x.1));
                *d = f(*d);
            }
            _ => {}
        }
    }
    pub fn cambiar_regs(&mut self, f: &dyn Fn(Reg) -> Reg) {
        match self {
            Term::Si(_, a, b, _, _) => {
                *a = f(*a);
                *b = b.map(f);
            }
            Term::Switch(a, _, _) | Term::Ret(Some(a)) | Term::Lanzar(a) => *a = f(*a),
            _ => {}
        }
    }
    pub fn regs(&self) -> Vec<Reg> {
        match self {
            Term::Si(_, a, b, _, _) => std::iter::once(*a).chain(*b).collect(),
            Term::Switch(a, _, _) | Term::Ret(Some(a)) | Term::Lanzar(a) => vec![*a],
            _ => vec![],
        }
    }
}

#[derive(Clone, Debug)]
pub struct BloqueIr {
    pub insts: Vec<Inst>,
    pub term: Term,
    pub pos: u32,
    /// Zonas que lo cubren, de más a menos prioritaria (orden creciente de índice).
    pub cubre: Vec<usize>,
}

impl BloqueIr {
    /// Lo único que puede lanzar es tomar un monitor, y eso solo da `NullPointerException`.
    pub fn solo_toma(&self) -> bool {
        self.insts.iter().any(|i| i.op == Op::MonEnt) && !matches!(self.term, Term::Lanzar(_)) && self.insts.iter().all(|i| i.op == Op::MonEnt || !i.lanza())
    }
    pub fn lanza(&self) -> bool {
        matches!(self.term, Term::Lanzar(_)) || self.insts.iter().any(|i| i.lanza())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ClaseZona {
    /// `catch`; sin tipos equivale a `Throwable`.
    Captura,
    Finally,
    /// Registro con el objeto bloqueado.
    Sync(Reg),
    /// Registro con el recurso.
    Recurso(Reg),
}

#[derive(Clone, Debug)]
pub struct ZonaIr {
    pub tipos: Vec<Nom>,
    pub manejador: usize,
    pub clase: ClaseZona,
}

#[derive(Clone, Debug, Default)]
pub struct Ir {
    pub bloques: Vec<BloqueIr>,
    pub zonas: Vec<ZonaIr>,
    pub nregs: u32,
    /// Los registros menores que este son variables locales de la JVM o registros de Dalvik.
    pub nloc: u32,
    /// Los registros menores que este viven entre bloques.
    pub ncanon: u32,
    pub vars: Vec<VarLocal>,
    /// Registros añadidos al separar valores independientes → registro del que salieron.
    pub origen: std::collections::HashMap<Reg, Reg>,
    pub dex: bool,
}

impl ZonaIr {
    /// ¿Recoge una `NullPointerException`?
    pub fn atrapa_nulo(&self) -> bool {
        self.tipos.is_empty() || self.tipos.iter().any(|t| matches!(&**t, "java/lang/NullPointerException" | "java/lang/RuntimeException" | "java/lang/Exception" | "java/lang/Throwable"))
    }
}

impl Ir {
    /// Sucesores normales y de excepción.
    pub fn suc(&self, b: usize) -> Vec<usize> {
        let mut v = self.bloques[b].term.suc();
        v.extend(self.llegan(b).map(|z| self.zonas[z].manejador));
        v
    }
    /// Zonas a cuyo manejador puede llegar una excepción de `b`: la primera que lo captura todo detiene a las de fuera.
    pub fn llegan(&self, b: usize) -> impl Iterator<Item = usize> + '_ {
        let bl = &self.bloques[b];
        let solo_nulo = bl.solo_toma();
        let mut fin = false;
        bl.cubre.iter().copied().take_while(move |z| {
            let z = &self.zonas[*z];
            let todo = matches!(z.clase, ClaseZona::Captura | ClaseZona::Finally) && (z.tipos.is_empty() || z.tipos.iter().any(|t| &**t == "java/lang/Throwable"));
            let antes = fin;
            fin |= todo;
            !antes
        }).filter(move |z| !solo_nulo || self.zonas[*z].atrapa_nulo())
    }
    pub fn alcanzables(&self) -> Vec<bool> {
        let mut v = vec![false; self.bloques.len()];
        let mut p = vec![0];
        while let Some(b) = p.pop() {
            if !std::mem::replace(&mut v[b], true) {
                p.extend(self.suc(b));
            }
        }
        v
    }
}
