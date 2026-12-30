//! Reconstruye una función: grafo de flujo, forma SSA, variables de pila y llamadas.
use crate::ir::*;
use crate::convenio::{Arq, ClaseGo, traducir, Convenio, Corto, Instr, NoTraducida, Regs};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, serde::Serialize, serde::Deserialize)]
pub enum Lugar {
    /// n-ésimo registro entero de argumentos.
    Entero(u8),
    Flotante(u8),
    /// Desplazamiento desde la pila al entrar.
    Pila(i64),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Ret {
    Nada,
    Entero(u8),
    /// En x86 de 32 bits, por ST(0): un valor que cabe exacto en ese ancho.
    Flotante(u8),
    /// Un valor de 80 bits en ST(0): `long double`.
    Real80,
    /// RAX y RDX a la vez: una estructura de 16 bytes.
    Par,
    /// Los dos primeros registros vectoriales (XMM0 y XMM1, D0 y D1): una estructura de dos `double`.
    ParFlot,
    /// Varios resultados, como los de Go: cuántos en registros enteros y cuántos en los de coma flotante.
    Varios(u8, u8),
    /// Sin información: se conserva RAX completo.
    Desconocido,
}
#[derive(Clone, PartialEq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Firma {
    pub nombre: String,
    /// Lugar y ancho de cada parámetro; ancho 0 si la función no llega a usarlo.
    pub params: Vec<(Lugar, u8)>,
    pub ret: Ret,
    pub variadica: bool,
    pub no_vuelve: bool,
    /// Registros que puede cambiar; `None`: todos los que permite el convenio.
    pub modifica: Option<Regs>,
    /// Bytes de argumentos que retira de la pila al volver (stdcall y parecidos).
    pub limpia: i64,
    /// Devuelve menos de 64 bits y no se sabe qué deja en los demás del registro.
    pub sucia: bool,
}

/// Lo que deja una función en el registro de los reales.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Real {
    /// Un real puesto ahí para devolverlo.
    Seguro,
    /// Algo suyo, que puede ser un resto de copiar memoria.
    Quiza,
    /// Lo que dejó otra función o lo que había al entrar.
    Ajeno,
}
/// Firma corregida por el usuario. Es una petición: si el código la contradice, vale lo que dice el código, y quien la
/// hizo lo nota comparando con `Func::ret` y `Func::parametros`.
#[derive(Clone, PartialEq, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Pedida {
    pub params: Option<Vec<(Lugar, u8)>>,
    pub ret: Option<Ret>,
}
/// Lo que se exige a la función al volver: manda el usuario y después quienes la llaman.
fn exigido(e: &dyn Entorno, dir: u64) -> Option<Ret> {
    e.pedida(dir).and_then(|p| p.ret).or_else(|| e.retorno_exigido(dir).filter(|r| *r != Ret::Desconocido))
}

/// ¿Se ha quedado sin aclarar si esta función devuelve algo? Entonces devuelve lo que haya en el registro de retorno, si se sabe.
fn sin_aclarar(e: &dyn Entorno, dir: u64) -> bool {
    e.convenio_de(dir).go.is_none() && e.retorno_exigido(dir) == Some(Ret::Desconocido) && e.pedida(dir).is_none_or(|p| p.ret.is_none())
}

/// ¿Deja esta llamada sin definir los bits altos de su resultado? Las reglas de llamada no dicen qué hay ahí tras un `int`.
fn es_sucia(conv: &Convenio, a: &Objetivo, f: Option<&Firma>) -> bool {
    // RISC-V, MIPS y PowerPC de 64 bits sí lo dicen: extienden el signo.
    // Con registros de 32 bits, un `int` los llena.
    conv.corto != Corto::Signo && f.is_some_and(|f| if conv.ptr == 32 { f.sucia && matches!(f.ret, Ret::Entero(..32)) } else { matches!(f.ret, Ret::Entero(..64)) && (f.sucia || matches!(a, Objetivo::Importada(_))) })
}
/// Compatibilidad: registros de argumentos enteros en x86-64.
pub fn enteros(win: bool) -> &'static [Reg] {
    if win { crate::convenio::WIN64.enteros } else { crate::convenio::SYSV.enteros }
}
/// Canario común a todo el programa: el dato `__stack_chk_guard`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Canario {
    Dato(u64),
    /// Ranura que guarda su dirección.
    Ranura(u64),
}
/// Lo que el núcleo necesita saber del binario.
pub trait Entorno: Sync {
    fn codigo(&self, dir: u64) -> Option<&[u8]>;
    fn es_funcion(&self, dir: u64) -> bool;
    /// Firma de la función que hay en una dirección (también trampolines de importaciones).
    fn firma(&self, dir: u64) -> Option<Firma>;
    /// Función a la que se llega al llamar a una dirección: otra si es un trampolín hacia el propio programa.
    /// `firma` del trampolín es la de la función, salvo que no promete qué registros respeta.
    fn destino(&self, dir: u64) -> u64 {
        dir
    }
    /// Función importada cuya dirección guarda esta ranura (IAT o GOT).
    fn importada(&self, ranura: u64) -> Option<Firma>;
    /// Valor en memoria que el programa no puede modificar.
    fn constante(&self, dir: u64, w: u8) -> Option<u64>;
    fn convenio(&self) -> &'static Convenio;
    /// El de una función concreta: en un programa de Go conviven varios.
    fn convenio_de(&self, _dir: u64) -> &'static Convenio {
        self.convenio()
    }
    /// ¿Es la rutina que amplía la pila de la gorrutina y vuelve a empezar la función?
    fn amplia_pila(&self, _dir: u64) -> bool {
        false
    }
    /// Cuántos resultados devuelve en registros enteros y flotantes, si un dato del binario lo dice.
    fn resultados(&self, _dir: u64) -> Option<(u8, u8)> {
        None
    }
    /// Cuántos registros enteros y flotantes recibe como mucho, si se sabe. `guarda`: los que pone a salvo antes de ampliar
    /// la pila, que en el código que genera Go son todos los de sus parámetros, los use o no.
    fn entradas(&self, _dir: u64, guarda: Option<(u8, u8)>) -> Option<(u8, u8)> {
        guarda
    }
    /// ¿Puede alguien llamarla por puntero? Entonces no se ven todos los que usan sus resultados.
    fn por_puntero(&self, _dir: u64) -> bool {
        true
    }
    /// Por qué no se puede dar por bueno lo que se sabe de una función, si hay un motivo.
    fn duda_de(&self, _dir: u64) -> Option<&'static str> {
        None
    }
    /// ¿Se la llama de una forma que no se conoce? Entonces tampoco es seguro lo que hace quien la llama.
    fn sin_convenio(&self, _dir: u64) -> bool {
        false
    }
    /// Tipo de retorno que exigen quienes llaman a la función, si contradice el deducido. `Desconocido`: ni ellas aclaran
    /// si devuelve algo.
    fn retorno_exigido(&self, _dir: u64) -> Option<Ret> {
        None
    }
    /// ¿Pueden llamarla desde fuera del programa? Entonces no se ven todas las que usan su resultado.
    fn exportada(&self, _dir: u64) -> bool {
        false
    }
    /// Lo que el usuario dice de la firma de una función.
    fn pedida(&self, _dir: u64) -> Option<Pedida> {
        None
    }
    /// Registros que al entrar en la función siempre valen lo mismo: `gp` en RISC-V, por ejemplo.
    fn valores_de_entrada(&self, _dir: u64) -> Vec<(Reg, u64)> {
        vec![]
    }
    /// Dónde está el canario de la pila cuando no lo guarda el hilo.
    fn canario_global(&self) -> Option<Canario> {
        None
    }
    /// Compatibilidad: solo distingue los dos convenios de x86-64; para lo demás, `convenio`.
    fn win64(&self) -> bool {
        std::ptr::eq(self.convenio(), &crate::convenio::WIN64)
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum Objetivo {
    Directo(u64),
    /// A través de una ranura de importación.
    Importada(u64),
    Indirecto(Id),
}
#[derive(Clone, PartialEq, Debug)]
pub enum Ef {
    Leer { t: u32, w: u8, dir: Id },
    Escribir { w: u8, dir: Id, val: Id },
    Dividir { q: u32, r: u32, w: u8, signo: bool, hi: Id, lo: Id, d: Id },
    /// `st`: significando y exponente de lo que deje en ST(0).
    Llamar { t: u32, flot: u32, seg: u32, st: [u32; 2], a: Objetivo, firma: Option<Firma>, args: Vec<Id>, cand: Option<Box<Candidatos>>, go: Option<Box<LlamadaGo>> },
}
/// Lo que añade una llamada con un convenio de Go.
#[derive(Clone, PartialEq, Debug)]
pub struct LlamadaGo {
    pub conv: &'static Convenio,
    /// Lo que queda en cada registro de resultados, primero los enteros. El primero de cada clase es `t` o `flot`.
    pub mas: Vec<u32>,
    /// Lo que se recoge: lo que dice la firma o, sin ella, lo que se usa.
    pub ret: Ret,
}
/// Valores de los registros de argumentos cuando aún no se conoce la firma.
#[derive(Clone, PartialEq, Debug)]
pub struct Candidatos {
    pub ent: Vec<Id>,
    pub flot: Vec<Id>,
    pub al: Id,
    /// Pila antes de la llamada.
    pub sp: Id,
}
#[derive(Clone, PartialEq, Debug)]
pub enum FinB {
    Ir(usize),
    Rama { c: Id, si: usize, no: usize },
    Salto { v: Id, casos: Vec<(u64, usize)>, otro: Option<usize> },
    /// `a`: dirección a la que vuelve si va en un registro; 0 si está en la pila.
    /// `st`: ST(0) en dos partes y si está vacío; decidido el retorno, un valor de 80 bits pasa a `ent` y `seg`.
    /// `mas`: todos los resultados cuando la función devuelve varios (Go).
    Retorna { ent: Id, flot: Id, seg: Id, a: Id, st: [Id; 3], mas: Vec<Id> },
    Trampa,
    /// Salto calculado sin resolver.
    Indirecto { a: Id, sp: Id },
}
/// En un bloque, uno de los registros de retorno frente a las llamadas que no devuelven nada y lo dejan como estaba.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Tras {
    /// Se lee tal como estaba al empezar.
    antes: bool,
    /// La última de esas llamadas, si nadie lo ha escrito después.
    ultima: Option<u64>,
    /// Aquellas tras las que se lee.
    leidas: Vec<u64>,
}
#[derive(Clone, Debug)]
pub struct Blq {
    pub dir: Destino,
    pub ef: Vec<(u64, Ef)>,
    pub fin: FinB,
    pub fin_dir: u64,
    pub pred: Vec<usize>,
    ent: Vec<(u32, u32)>,
    sal: Vec<(u32, Id)>,
    tras: [Tras; 2],
    /// Lo que hace con los registros de retorno, entero y real: `ESCRITO`, `LEIDO` después de escribirlo o sin escribirlo.
    toca: [u8; 3],
    /// Lo mismo con el segundo registro real y el tercero.
    otros: [u8; 2],
    /// Cuál de los dos se escribió el último: 1, el entero; 2, el real; 0, ninguno desde la última llamada.
    ultimo: u8,
    /// Si lo último que se escribió en el de los enteros, y en el segundo, lo puso ahí una instrucción que no hace nada más (`a_proposito`).
    puesto: [bool; 2],
    /// Si lee el de los enteros, y el segundo, antes de escribirlo.
    antes: [bool; 2],
}
#[derive(Clone, Debug)]
pub struct Phi {
    pub b: usize,
    pub args: Vec<Id>,
}
pub struct Func {
    pub dir: u64,
    pub g: Grafo,
    pub b: Vec<Blq>,
    pub phis: FxHashMap<u32, Phi>,
    n_phi: u32,
    /// Ancho de cada variable de pila, por número.
    var_w: FxHashMap<u32, u8>,
    sust_tmp: FxHashMap<u32, Id>,
    /// Saltos a otras funciones: destino y desplazamiento de la pila en ese punto.
    saltos_fuera: Vec<(u64, i64)>,
    destinos: FxHashMap<u64, Objetivo>,
    /// Resultados de llamadas que, según su firma, no significan nada.
    restos: FxHashSet<u32>,
    /// Los bits altos de lo que devuelve son, por algún camino, lo que dejó una llamada.
    pub sucia: bool,
    /// Los de coma flotante entre ellos: pasados tal cual a otra función no son un argumento.
    no_devueltos: FxHashSet<u32>,
    /// XMM0 tras llamar a quien no se conoce: un resto si solo se deja pasar, un resultado si se calcula con él.
    inciertos: FxHashSet<u32>,
    /// Llamadas cuyo resultado se usa como flotante o entero en contra de su firma.
    /// `Desconocido`: su segundo registro solo se deja pasar; prueba algo solo si la función llamada lo fija siempre.
    pub retornos_usados: Vec<(u64, Ret)>,
    /// Lo que deja en el registro de los reales al volver, y las funciones de las que puede ser si es de otra.
    pub real: (Real, Vec<u64>),
    /// Pasa a otra función, sin tocarlos, registros que no se sabe si son parámetros suyos: hasta cuál.
    pub pasa_hasta: u8,
    /// Registros que quedan puestos al llamar a otra función sin que ella los pida: la función, cuántos con ese, y si no se
    /// ponen aquí sino que ya estaban así al entrar.
    pub puestos: Vec<(u64, u8, bool)>,
    /// Go: registros que no pueden ser resultados: `None`, porque alguna salida no los fija; si no, cuando no lo sean
    /// tampoco los de otras funciones de los que salen.
    pub niega: Vec<(u8, Option<Vec<(u64, u8)>>)>,
    /// Todas las salidas dejan un valor propio en el segundo registro de retorno.
    pub fija_segundo: bool,
    /// Por algún camino vuelve con un real que no es suyo: no puede devolver uno.
    pub pisa_real: bool,
    /// Parece no devolver nada, pero vuelve con un parámetro suyo en el registro de retorno: no se sabe si lo devuelve.
    pub ambigua: bool,
    /// Parámetros de 32 bits que el código usa enteros, sin extenderlos: el convenio dice que ya llegan extendidos.
    pub extendidos: Vec<Reg>,
    /// Nada aclara si devuelve algo.
    pub quiza: bool,
    /// Resultados de llamadas a funciones de las que nada aclara si devuelven algo.
    dudosos: FxHashSet<u32>,
    /// Sin devolver nada, funciones cuyo resultado sigue en el registro de retorno al volver.
    pub pasa: Vec<u64>,
    /// Funciones que no devuelven nada ni tocan ese registro, y tras las que se lee: o devuelven su parámetro, o quien compiló
    /// sabía que no lo tocan.
    pub recoge: Vec<u64>,
    /// Lo que queda en el segundo registro vectorial tras cada llamada directa, y a quién: usarlo dice que devuelve dos.
    segundos_flot: FxHashMap<u32, (u64, u32)>,
    /// Devuelve a propósito dos reales, y las funciones que se los dan por algún camino.
    dos_reales: Option<BTreeSet<u64>>,
    /// Funciones cuyo segundo resultado vectorial cuenta AL como argumento de una llamada variádica.
    contados_flot: BTreeSet<u64>,
    /// Lo que las funciones que la llaman esperan de ella.
    exigido: Option<Ret>,
    /// El usuario dice que solo devuelve 32 bits.
    corto: bool,
    /// Parámetros que ha puesto el usuario, si el código no usa ninguno más.
    fijos: Option<Vec<(Lugar, u8)>>,
    pub ret: Ret,
    /// Bytes de la pila convertidos en variables, y las instrucciones que los tocan. Que otra
    /// instrucción llegue a ellos por puntero sería salirse de un objeto (comportamiento indefinido).
    pub promovidas: BTreeSet<i64>,
    /// Valores de las variables de la pila al entrar, antes de escribir nada en ellas.
    sin_escribir: FxHashSet<Nodo>,
    pub directas: FxHashSet<u64>,
    /// Registros que cambia la función o las que llama.
    pub modifica: Regs,
    /// Bytes de argumentos que retira de la pila al volver.
    pub limpia: i64,
    /// Bytes que retira cada llamada a una función desconocida, deducidos de cómo sigue la pila (x86-32).
    pub retira: FxHashMap<u64, i64>,
    pub conv: &'static Convenio,
    /// Registros cuyo valor al entrar se conoce.
    pub valores: Vec<(Reg, u64)>,
    pub instrucciones: BTreeMap<u64, Instr>,
    /// Entradas de tablas que llevan al relleno que sigue a la función: el programa no puede llegar ahí.
    pub rellenos: BTreeSet<u64>,
    /// Saltos por una tabla cuyo final se supone, y adónde llevan sus entradas.
    pub supuestas: BTreeMap<u64, BTreeSet<u64>>,
    /// Marco de pila que queda en memoria: (desplazamiento mínimo, tamaño).
    pub marco: Option<(i64, u64)>,
    /// Llamada -> qué argumentos suyos, de los deducidos, van en registros vectoriales.
    pub vectoriales: FxHashMap<u64, std::ops::Range<usize>>,
    /// Go: saltos del prólogo que llevan a ampliar la pila, y adónde siguen si hay sitio.
    pub prologo: FxHashMap<u64, Destino>,
    /// Go: registros de argumentos que recibe como mucho.
    entran: Option<(u8, u8)>,
    /// Go: llama con la pila en otro sitio.
    otra_pila: bool,
    /// Resta de la pila algo que no es una constante.
    baja_variable: bool,
    /// Dudas que impiden certificar la función.
    pub dudas: BTreeSet<String>,
    /// Dónde se dejan en la pila los argumentos que la función llamada recibe y su firma no dice: siguen en memoria.
    salientes: BTreeSet<i64>,
    /// Lo mismo donde no se ve escribir nada: puede que se copien de golpe, y entonces se toma esa dirección.
    copiados: BTreeSet<i64>,
    /// x86 de 32 bits: el primer sitio de la zona de argumentos cuya dirección se toma. Desde ahí no se sabe cuántos hay.
    zona_desde: Option<i64>,
}

pub fn sucesores(f: &FinB) -> Vec<usize> {
    let mut v: Vec<usize> = match f {
        FinB::Ir(a) => return vec![*a],
        FinB::Rama { si, no, .. } => return if si == no { vec![*si] } else { vec![*si, *no] },
        FinB::Salto { casos, otro, .. } => casos.iter().map(|c| c.1).chain(*otro).collect(),
        _ => return vec![],
    };
    let mut vistos = FxHashSet::default();
    v.retain(|x| vistos.insert(*x));
    v
}

/// Dirección como registro de pila inicial más constante.
pub fn pila(g: &Grafo, i: Id) -> Option<i64> {
    let (i, w) = match g.n(i) { Nodo::Un(U::Zext, x) if g.w(x) == 32 => (x, 32), _ => (i, g.w(i)) };
    // En 32 bits la dirección es la mitad baja del registro.
    let base = |x: Id| match g.n(x) {
        Nodo::Reg(r) => r == g.sp,
        Nodo::Un(U::Trunc, y) => w == 32 && g.n(y) == Nodo::Reg(g.sp),
        _ => false,
    };
    match g.n(i) {
        _ if base(i) => Some(0),
        // En 32 bits, la segunda parte de un dato de más de 8 bytes se suma a la dirección ya ampliada.
        Nodo::Bin(B::Add, a, b) if w == 64 && matches!(g.n(a), Nodo::Un(U::Zext, x) if g.w(x) == 32) => match (g.n(a), g.constante(b)) {
            (Nodo::Un(_, x), Some(c)) if c < 64 => match g.n(x) {
                Nodo::Bin(B::Add, y, k) if matches!(g.n(y), Nodo::Un(U::Trunc, z) if g.n(z) == Nodo::Reg(g.sp)) => g.constante(k).map(|k| signo(k, 32) + c as i64),
                Nodo::Un(U::Trunc, z) if g.n(z) == Nodo::Reg(g.sp) => Some(c as i64),
                _ => None,
            },
            _ => None,
        },
        Nodo::Bin(B::Add, a, b) if base(a) => g.constante(b).map(|c| signo(c, w)),
        _ => None,
    }
}

/// Dirección en el marco: desde la pila inicial, como `pila`, o desde esa pila alineada (`and esp, -16`), que hace de base.
fn en_marco(g: &Grafo, i: Id) -> Option<(Option<Id>, i64)> {
    if let Some(d) = pila(g, i) { return Some((None, d)) }
    let i = match g.n(i) { Nodo::Un(U::Zext, x) if g.w(x) == 32 => x, _ => i };
    let (b, d) = match g.n(i) { Nodo::Bin(B::Add, b, k) => (b, signo(g.constante(k)?, g.w(i))), _ => (i, 0) };
    let Nodo::Bin(B::And, y, k) = g.n(b) else { return None };
    let suelta = !g.constante(k)? & masc(g.w(b));
    let y = if g.w(y) == 32 { if let Nodo::Bin(B::Add, z, k) = g.n(y) { g.constante(k).and(Some(z))? } else { y } } else { y };
    let de_sp = match g.n(y) { Nodo::Un(U::Trunc, z) => g.n(z) == Nodo::Reg(g.sp), _ => pila(g, y).is_some() };
    (de_sp && suelta < 4096 && suelta & (suelta + 1) == 0).then_some((Some(b), d))
}

/// Duda que queda cuando el C se detiene en un salto cuyos destinos no se conocen.
pub const SALTO_ABIERTO: &str = "salto calculado sin resolver";
/// Duda que queda cuando el final de una tabla de saltos se supone.
pub const TABLA_ABIERTA: &str = "tabla de salto sin límite comprobado en el código";
/// Duda que queda cuando se recoge de una llamada algo distinto de lo que devuelve su única firma.
/// `Entorno::firma` de una función con este bit puesto no es la suya: tiene tantos parámetros como registros de argumentos
/// le dejan puestos quienes la llaman. Solo existe si la función pasa a otra registros que no toca.
pub const PUESTOS: u64 = 1 << 63;
/// `Entorno::firma` de una función con este bit puesto solo existe si toma la dirección de sus argumentos de la pila: su
/// firma no los dice todos, y a quien la llama se le pierden.
pub const ZONA: u64 = 1 << 62;
const PILA_VARIABLE: &str = "reserva en la pila un tamaño que se decide en ejecución, y el C no lo reserva";
/// Duda de quien llama a una de ellas.
const PIERDE_ARGUMENTOS: &str = "llama a una función que recibe en la pila más argumentos de los que se han recuperado";
const TOMA_ZONA: &str = "la función toma la dirección de su zona de argumentos";
/// Estados de un registro que al volver vale lo que al entrar: nadie lo ha tocado; se ha repuesto y no se ha vuelto a leer, así
/// que se devuelve; se ha repuesto y se ha leído, que puede ser la razón de reponerlo.
const INTACTO: u8 = 1;
const REPUESTO: u8 = 2;
const USADO: u8 = 4;
/// Duda que queda cuando no se sabe si devuelve su parámetro.
pub const DEVUELVE_PROPIO: &str = "vuelve con un parámetro en el registro de retorno: no se sabe si lo devuelve";
pub const RETORNO_DUDOSO: &str = "usa un resultado que la función llamada no devuelve según su firma";
/// Tablas de salto ya resueltas: dirección del salto -> destinos.
#[derive(Clone, Default)]
struct Tablas {
    casos: FxHashMap<u64, Vec<u64>>,
    /// Saltos calculados que son llamadas finales.
    finales: FxHashSet<u64>,
    /// Destinos que parecen otra función pero usan el marco de esta.
    internos: FxHashSet<u64>,
    /// Llamadas por puntero cuyo destino acabó siendo único.
    destinos: FxHashMap<u64, Objetivo>,
    /// Saltos cuya tabla se lee sin conocer su final.
    abiertas: FxHashSet<u64>,
    /// Saltos sin comprobación previa, en los que algunas entradas pueden no ser de la tabla.
    supuestas: FxHashSet<u64>,
    /// (salto, destino) que no lleva a código válido: ahí la tabla ya ha terminado.
    vetados: FxHashSet<(u64, u64)>,
    /// Llamadas a funciones desconocidas detrás de las que no hay código: no vuelven.
    mudas: FxHashSet<u64>,
    /// Direcciones de entradas de tablas que están entre el código.
    datos: FxHashSet<u64>,
    /// Go: los argumentos de la pila se ven a través de su dirección.
    con_marco: bool,
    /// Anota, antes de cada retorno, el valor final de los registros volátiles que cambia la función.
    anota: bool,
}

/// Índice de una tabla y destino de cada valor.
type Casos = (Id, BTreeMap<u64, u64>);
/// Condiciones de las que se sabe si se cumplen.
type Sabido = FxHashMap<Id, bool>;
/// Conjunto de valores sin signo: tramos cerrados, en orden y separados.
type Tramos = Vec<(u64, u64)>;
fn normal(mut t: Tramos) -> Tramos {
    t.sort_unstable();
    let mut r: Tramos = vec![];
    for (a, b) in t {
        match r.last_mut() {
            Some(u) if a <= u.1.saturating_add(1) => u.1 = u.1.max(b),
            _ => r.push((a, b)),
        }
    }
    r
}
fn cruza(a: &[(u64, u64)], b: &[(u64, u64)]) -> Tramos {
    normal(a.iter().flat_map(|p| b.iter().map(|q| (p.0.max(q.0), p.1.min(q.1)))).filter(|p| p.0 <= p.1).take(1000).collect())
}
/// Lo que falta hasta `m`.
fn resto(t: &[(u64, u64)], m: u64) -> Tramos {
    let mut r = vec![];
    let mut desde = Some(0);
    for (a, b) in normal(t.to_vec()) {
        if let Some(d) = desde.filter(|d| *d < a) {
            r.push((d, a - 1));
        }
        desde = if b == m { None } else { Some(b + 1) };
    }
    r.extend(desde.map(|d| (d, m)));
    r
}
/// De `a` a `b` hacia arriba, pasando por el máximo `m` si hace falta.
fn vuelta(a: u64, b: u64, m: u64) -> Tramos {
    if a <= b { vec![(a, b)] } else { vec![(0, b), (a, m)] }
}
/// Lo que hace falta para acotar un índice.
struct Ctx<'a> {
    defs: &'a FxHashMap<u32, (Id, u8)>,
    e: &'a dyn Entorno,
    dom: &'a [usize],
}

pub fn construir(e: &dyn Entorno, dir: u64) -> Result<Func, String> {
    let mut tablas = Tablas::default();
    for _ in 0..40 {
        let mut f = match crudo(e, dir, &tablas) {
            Ok(f) => f,
            Err(Fallo { llamada: Some(d), .. }) if tablas.mudas.insert(d) => continue,
            Err(Fallo { entrada: Some(malo), .. }) if tablas.vetados.insert(malo) => {
                tablas.casos.remove(&malo.0);
                continue;
            }
            Err(x) => return Err(x.texto),
        };
        f.a_ssa(true);
        f.valores_de_go();
        f.simplificar(e);
        f.marco_de_go(tablas.con_marco);
        f.argumentos(e);
        f.desencajar();
        f.partir_mitades();
        f.pila_a_variables();
        f.lecturas_repetidas();
        f.simplificar(e);
        if f.decisiones_sabidas() { f.simplificar(e) }
        // Lee un argumento de la pila que en algún camino no ha escrito: es de quien llama.
        if f.conv.go.is_some() && !tablas.con_marco && f.parametros().iter().any(|p| matches!(p.0, Lugar::Pila(_))) {
            tablas.con_marco = true;
            continue;
        }
        let nuevas = f.resolver_saltos(e, &mut tablas) | f.fijar_destinos(&mut tablas);
        if !nuevas {
            let estado = estado_fp(f.conv.ptr);
            if f.b.iter().flat_map(|b| &b.ef).any(|x| matches!(x.1, Ef::Leer { dir, .. } | Ef::Escribir { dir, .. } if f.g.constante(dir) == Some(estado))) {
                f.dudas.insert("lee o cambia el estado de coma flotante, y no se sigue lo que deja en él cada operación".into());
            }
            f.quiza = sin_aclarar(e, dir);
            let pide = if f.conv.go.is_some() { f.retorno_go(e, e.retorno_exigido(dir)) } else { f.retorno(exigido(e, dir)); None };
            if f.conv.go.is_some() && (f.otra_pila || f.b.iter().any(|b| matches!(b.fin, FinB::Indirecto { sp, .. } if pila(&f.g, sp).is_none()))) {
                return Err("cambia de pila: no se puede escribir en C".into());
            }
            if f.ambigua || f.quiza && f.ret == Ret::Nada {
                f.dudas.insert(DEVUELVE_PROPIO.into());
            }
            if f.b.iter().any(|b| matches!(b.fin, FinB::Indirecto { .. })) {
                f.dudas.insert(SALTO_ABIERTO.into());
            }
            f.limpiar();
            // Con todo simplificado: lo que ya no se lee no es un uso.
            if let Some((pide, n)) = pide {
                f.votos_go(pide, n);
                f.restos_usados();
            }
            // Entre rutinas de ensamblador se pasan valores en los registros que quieren.
            let raras: Vec<(&LlamadaGo, (u8, u8))> = f.b.iter().flat_map(|b| &b.ef).filter_map(|x| match &x.1 { Ef::Llamar { a: Objetivo::Directo(d), go: Some(g), firma, .. } if e.sin_convenio(*d) => Some((&**g, firma.as_ref().map_or((0, 0), |f| f.ret.cuenta()))), _ => None }).collect();
            if !raras.is_empty() {
                // Lo que deja en registros que no son de resultados se ha perdido.
                let ne = |g: &LlamadaGo| g.conv.go.as_ref().map_or(0, |g| g.ent.len());
                let perdidos: FxHashSet<u32> = raras.iter().flat_map(|(g, hay)| g.mas[..ne(g)].iter().skip(hay.0 as usize).chain(g.mas[ne(g)..].iter().skip(hay.1 as usize))).copied().collect();
                if f.usados().iter().any(|n| match n { Nodo::Indef(_) => true, Nodo::Tmp(t) => perdidos.contains(t), _ => false }) {
                    return Err("Go: recoge valores de una rutina de ensamblador que no sigue ningún convenio conocido".into());
                }
                f.dudas.insert("Go: llama a una rutina que no sigue ningún convenio conocido".into());
            }
            f.supuestas = tablas.supuestas.iter().filter_map(|d| Some((*d, tablas.casos.get(d)?.iter().copied().collect()))).collect();
            f.contradice_mitad();
            f.conservados(e, &tablas);
            if let Some(ps) = e.pedida(dir).and_then(|p| p.params) { f.pedir(ps) }
            return Ok(f);
        }
    }
    Err("demasiadas tablas de salto encadenadas".into())
}

/// Lo que valen algunos registros al entrar. En x86 todos los convenios exigen que la bandera de dirección esté a 0.
fn de_entrada(e: &dyn Entorno, dir: u64, conv: &Convenio) -> Vec<(Reg, u64)> {
    let mut v = e.valores_de_entrada(dir);
    if conv.arq.es_x86() { v.push((Reg::DF, 0)) }
    v
}
/// Bytes que retiran las llamadas a funciones desconocidas, y si la pila cuadra con ellos.
fn retiradas(e: &dyn Entorno, dir: u64, g: &Grafo, pasos: &BTreeMap<Destino, Paso>, instr: &BTreeMap<u64, Instr>) -> (FxHashMap<u64, i64>, bool) {
    let partes = |d: u64| pasos.range(Destino(d, 0)..=Destino(d, u8::MAX));
    let sigue = |d: u64| {
        let mut v = vec![];
        for (_, p) in partes(d) {
            let mut va = |x: &Destino| if x.0 != d { v.push(instr.contains_key(&x.0).then_some(x.0)) };
            match &p.fin {
                Fin::Sigue(x) => va(x),
                Fin::Rama { si, no, .. } => { va(si); va(no) }
                // Si detrás no hay código, la llamada no vuelve.
                Fin::Llama { vuelve, .. } => if instr.contains_key(vuelve) { v.push(Some(*vuelve)) },
                _ => {}
            }
        }
        v.sort_unstable();
        v.dedup();
        v
    };
    let retira = |d: u64| {
        let a = partes(d).find_map(|(_, p)| match p.fin { Fin::Llama { a, .. } => Some(a), _ => None });
        // Una `call` sin `Fin::Llama` es la que averigua su propia dirección: no llama a nadie.
        let Some(a) = a else { return Some(if instr[&d].len() == 5 && partes(d).any(|(_, p)| p.efectos.is_empty()) { 0 } else { -4 }) };
        let f = match g.n(a) {
            _ if g.constante(a).is_some() => e.firma(g.constante(a).unwrap()),
            Nodo::Tmp(t) => partes(d).flat_map(|(_, p)| &p.efectos).find_map(|x| match x { Efecto::Leer { t: y, dir, .. } if *y == t => g.constante(*dir), _ => None }).and_then(|r| e.importada(r)),
            Nodo::Un(_, x) if matches!(g.n(x), Nodo::Tmp(_)) => {
                let Nodo::Tmp(t) = g.n(x) else { return None };
                partes(d).flat_map(|(_, p)| &p.efectos).find_map(|x| match x { Efecto::Leer { t: y, dir, .. } if *y == t => g.constante(*dir), _ => None }).and_then(|r| e.importada(r))
            }
            _ => None,
        };
        f.filter(|f| f.ret != Ret::Desconocido).map(|f| f.limpia)
    };
    crate::altura::retiradas(&crate::altura::Codigo { dir, instr, sigue: &sigue, retira: &retira })
}

/// Dirección no canónica en la que `anota` escribe los valores finales.
const ANOTADOS: u64 = 0x9e3a_0000_0000_0000;

impl Func {
    /// Quita de `modifica` los registros que la función guarda y restaura aunque el convenio no lo pida,
    /// como hace `__chkstk`: quien la llama sigue usando su valor.
    fn conservados(&mut self, e: &dyn Entorno, tablas: &Tablas) {
        if self.conv.go.is_some() || self.promovidas.is_empty() || self.instrucciones.len() > 64 || self.b.iter().flat_map(|b| &b.ef).any(|x| matches!(x.1, Ef::Llamar { .. })) || self.b.iter().any(|b| matches!(b.fin, FinB::Indirecto { .. })) {
            return;
        }
        let Ok(mut f) = crudo(e, self.dir, &Tablas { anota: true, ..tablas.clone() }) else { return };
        f.a_ssa(true);
        f.simplificar(e);
        f.argumentos(e);
        f.desencajar();
        f.partir_mitades();
        f.pila_a_variables();
        f.lecturas_repetidas();
        f.simplificar(e);
        let (mut iguales, mut otros) = (Regs::default(), Regs::default());
        for (_, x) in f.b.iter().flat_map(|b| &b.ef) {
            let Ef::Escribir { w: 64, dir, val } = x else { continue };
            let Some(d) = f.g.constante(*dir).and_then(|d| d.checked_sub(ANOTADOS)).filter(|d| *d < 8 * 256) else { continue };
            let r = Reg((d / 8) as u8);
            let v = match f.g.n(*val) { Nodo::Un(U::Zext, x) if f.conv.ptr == 32 => x, _ => *val };
            if f.entrada(v) == Some(r) { iguales.pon(r) } else { otros.pon(r) }
        }
        for r in self.conv.volatiles.iter().filter(|r| iguales.tiene(**r) && !otros.tiene(**r)) {
            self.modifica.quita(*r);
        }
    }
}

/// Por qué no se puede recorrer una función, y la suposición que lleva hasta el fallo si la hay.
struct Fallo {
    texto: String,
    /// Salto y destino de la entrada supuesta de una tabla.
    entrada: Option<(u64, u64)>,
    /// Llamada a una función desconocida que se supone que vuelve.
    llamada: Option<u64>,
}

/// ¿Hay ahí solo relleno hasta el comienzo de otra función o el final del código?
fn acaba_en_otra(e: &dyn Entorno, g: &mut Grafo, mut d: u64, ajena: &impl Fn(u64) -> bool) -> bool {
    for k in 0..16 {
        if k > 0 && (ajena(d) || e.codigo(d).is_none()) {
            return true;
        }
        match traducir(e, g, d) {
            Ok((_, i)) if i.relleno() => d = i.sigue(),
            _ => return false,
        }
    }
    false
}

fn crudo(e: &dyn Entorno, dir: u64, tablas: &Tablas) -> Result<Func, Fallo> {
    let conv = e.convenio_de(dir);
    let mut g = Grafo::default();
    g.sp = conv.sp;
    let mut limpia = 0;
    let ajena = |x: u64| x != dir && e.es_funcion(x) && !tablas.internos.contains(&x);
    // Instrucciones alcanzables.
    let mut pasos: BTreeMap<Destino, Paso> = BTreeMap::new();
    let mut instr = BTreeMap::new();
    let mut cabezas: BTreeSet<Destino> = [Destino(dir, 0)].into();
    let mut pend = vec![dir];
    // Lo que solo se alcanza por una tabla supuesta se recorre al final, sabiendo por qué entrada.
    let mut dudosos: Vec<(u64, u64)> = vec![];
    let mut origen = None;
    // Llamadas de destino desconocido con otra función detrás.
    let mut sin_vuelta: FxHashSet<u64> = FxHashSet::default();
    let mut prologo: FxHashMap<u64, Destino> = FxHashMap::default();
    let mut guarda = None;
    // Código que sigue en línea recta a una llamada desconocida -> esa llamada.
    let mut tras: FxHashMap<u64, u64> = FxHashMap::default();
    // Constantes que ARM de 32 bits guarda entre el código, detrás de donde acaba el flujo.
    let mut literales: FxHashSet<u64> = FxHashSet::default();
    // Entradas de tablas que llevan al relleno que sigue a la función.
    let mut rellenos: BTreeSet<u64> = BTreeSet::new();
    loop {
        let Some(d) = pend.pop() else {
            let Some(o) = dudosos.pop() else { break };
            origen = Some(o);
            pend.push(o.1);
            continue;
        };
        if instr.contains_key(&d) {
            continue;
        }
        if instr.len() > 60_000 {
            return Err(Fallo { texto: "función demasiado grande".into(), entrada: None, llamada: None });
        }
        // Lo que no es código delata la suposición que llevó hasta ahí; lo que no se sabe traducir, no.
        let no_es = |texto| Fallo { texto, entrada: origen, llamada: tras.get(&d).copied() };
        if tablas.datos.contains(&d) {
            return Err(no_es(format!("el flujo llega a una tabla de datos en 0x{d:x}")));
        }
        if tras.contains_key(&d) && literales.contains(&(d & !1)) {
            return Err(no_es(format!("el flujo llega a una constante en 0x{d:x}")));
        }
        // Una entrada supuesta que cae a mitad de una instrucción ya vista no es de la tabla.
        if origen.is_some() && instr.range(..d).next_back().is_some_and(|(a, i): (&u64, &Instr)| a + i.len() as u64 > d) {
            return Err(no_es(format!("el flujo llega a mitad de una instrucción en 0x{d:x}")));
        }
        let (ps, i) = traducir(e, &mut g, d).map_err(|x| match x {
            NoTraducida::NoEsCodigo(x) => no_es(x),
            // Si solo se llega por una entrada supuesta, lo más probable es que no fuera de la tabla.
            NoTraducida::SinSemantica(texto) => Fallo { texto, entrada: origen, llamada: None },
        })?;
        limpia = limpia.max(i.limpia());
        if conv.arq == Arq::Arm32 {
            literales.extend(ps.iter().flat_map(|p| &p.efectos).filter_map(|x| if let Efecto::Leer { dir, .. } = x { g.constante(*dir) } else { None }));
        }
        let mut ps = ps;
        if conv.go.is_some() && instr.len() < 16 {
            for p in &mut ps {
                if let Fin::Rama { si, no, .. } = p.fin && let Some((x, rs)) = [(si, no), (no, si)].into_iter().find_map(|x| Some((x, lleva_a_ampliar(e, x.0.0)?))) {
                    let ultimo = |de: &[Reg]| de.iter().rposition(|r| rs.contains(r)).map_or(0, |k| k as u8 + 1);
                    guarda = Some((ultimo(&conv.enteros[..conv.fijos]), ultimo(conv.flotantes)));
                    prologo.insert(d, x.1);
                    p.fin = Fin::Sigue(x.1);
                }
            }
        }
        for (k, p) in ps.into_iter().enumerate() {
            let mut destinos = vec![];
            match &p.fin {
                Fin::Sigue(s) => {
                    if s.0 != i.sigue() || k > 0 {
                        destinos.push(*s);
                    }
                    if s.0 == i.sigue() || !ajena(s.0) {
                        pend.push(s.0);
                    }
                    if let Some(c) = tras.get(&d).copied().filter(|_| s.0 == i.sigue()) {
                        // Entre la llamada y otra función solo hay relleno: la llamada no vuelve.
                        if ajena(s.0) && instr.range(c + 1..d).map(|x| x.1).chain([&i]).all(Instr::relleno) {
                            return Err(Fallo { texto: "el flujo cae en otra función".into(), entrada: None, llamada: Some(c) });
                        }
                        tras.insert(s.0, c);
                    }
                }
                Fin::Rama { si, no, .. } => destinos.extend([*si, *no]),
                Fin::Llama { a, vuelve } => {
                    let firma = g.constante(*a).and_then(|a| e.firma(a));
                    // El compilador no pone código detrás de una llamada que no vuelve: si ahí
                    // empieza otra función y nada dice que esta vuelva, es que no lo hace.
                    let nada = firma.as_ref().is_none_or(|f| f.ret == Ret::Desconocido);
                    // En PowerPC, detrás de la última instrucción va una palabra a cero, que no es ninguna instrucción: volver
                    // ahí sería detenerse.
                    let palabra = |x: u64| e.codigo(x)?.get(..4)?.try_into().ok().map(if conv.mayor() { u32::from_be_bytes } else { u32::from_le_bytes });
                    let acaba = matches!(conv.arq, Arq::Ppc(_)) && {
                        let salta = matches!(palabra(*vuelve), Some(0x6000_0000 | 0xe841_0018));
                        palabra(if salta { *vuelve + 4 } else { *vuelve }) == Some(0)
                    };
                    if acaba {
                    } else if nada && (ajena(*vuelve) || tablas.mudas.contains(&d)) {
                        sin_vuelta.insert(d);
                    } else if !firma.is_some_and(|f| f.no_vuelve) {
                        pend.push(*vuelve);
                        if nada {
                            tras.insert(*vuelve, d);
                        }
                    }
                }
                Fin::Indirecto(_) => {
                    if let Some(t) = tablas.casos.get(&d) {
                        destinos.extend(t.iter().map(|x| Destino(*x, 0)));
                    }
                }
                _ => {}
            }
            for x in destinos {
                // Con un índice imposible, clang manda la tabla justo detrás del código. Entre eso y la función siguiente solo
                // hay relleno: seguir por ahí sería añadir a esta el cuerpo de la otra.
                if matches!(p.fin, Fin::Indirecto(_)) && !instr.contains_key(&x.0) && acaba_en_otra(e, &mut g, x.0, &ajena) {
                    rellenos.insert(x.0);
                    cabezas.insert(x);
                    if let Ok((_, i)) = traducir(e, &mut g, x.0) { instr.insert(x.0, i); }
                    pasos.insert(x, Paso { efectos: vec![], regs: vec![], fin: Fin::Trampa });
                    continue;
                }
                // Un salto al inicio de otra función es una llamada final.
                if ajena(x.0) && x.0 != i.sigue() {
                    continue;
                }
                cabezas.insert(x);
                if matches!(p.fin, Fin::Indirecto(_)) && tablas.supuestas.contains(&d) {
                    dudosos.push((d, x.0));
                } else {
                    pend.push(x.0);
                }
            }
            pasos.insert(Destino(d, k as u8), p);
        }
        instr.insert(d, i);
    }
    let (retira, cuadra) = if conv.arq == Arq::X86 { retiradas(e, dir, &g, &pasos, &instr) } else { Default::default() };
    // Con instrucciones solapadas, dos caminos se juntan sin que haya un salto. Si ahí no empezara un bloque, los pasos
    // comunes quedarían en los dos con los mismos temporales.
    let mut llegan: FxHashSet<Destino> = FxHashSet::default();
    for p in pasos.values() {
        let x = match p.fin { Fin::Sigue(x) => x, Fin::Llama { vuelve, .. } => Destino(vuelve, 0), _ => continue };
        if !llegan.insert(x) {
            cabezas.insert(x);
        }
    }
    // Bloques.
    let mut idx: FxHashMap<Destino, usize> = FxHashMap::default();
    let mut orden: Vec<Destino> = cabezas.iter().copied().filter(|c| pasos.contains_key(c)).collect();
    orden.sort_by_key(|d| (d.0 != dir || d.1 != 0, *d));
    for (k, d) in orden.iter().enumerate() {
        idx.insert(*d, k);
    }
    let mut f = Func {
        dir, g, b: vec![], phis: FxHashMap::default(), n_phi: 0, var_w: FxHashMap::default(), sust_tmp: FxHashMap::default(), saltos_fuera: vec![], destinos: tablas.destinos.clone(), restos: FxHashSet::default(), sucia: false, inciertos: FxHashSet::default(), no_devueltos: FxHashSet::default(), retornos_usados: vec![], dos_reales: None, niega: vec![], fija_segundo: false, pisa_real: false, real: (Real::Quiza, vec![]), pasa_hasta: 0, puestos: vec![], sin_escribir: FxHashSet::default(), salientes: BTreeSet::new(), copiados: BTreeSet::new(), zona_desde: None, ambigua: false, extendidos: vec![], quiza: false, dudosos: FxHashSet::default(), pasa: vec![], recoge: vec![], segundos_flot: FxHashMap::default(), contados_flot: BTreeSet::new(), exigido: exigido(e, dir), corto: conv.go.is_none() && conv.corto != Corto::Signo && e.pedida(dir).is_some_and(|p| p.ret == Some(Ret::Entero(32))), fijos: None, ret: Ret::Nada, promovidas: BTreeSet::new(), directas: FxHashSet::default(), modifica: Regs::default(), limpia, retira, conv, valores: de_entrada(e, dir, conv), instrucciones: instr, marco: None, vectoriales: FxHashMap::default(), prologo, entran: conv.go.as_ref().filter(|g| g.clase == ClaseGo::Interna).and_then(|_| e.entradas(dir, guarda)), otra_pila: false, baja_variable: false, rellenos, supuestas: BTreeMap::new(), dudas: BTreeSet::new(),
    };
    if conv.arq == Arq::X86 && !cuadra {
        f.dudas.insert("no se sabe cuántos argumentos retira de la pila alguna llamada".into());
    }
    let mut externos: Vec<Blq> = vec![];
    let base_ext = orden.len();
    for d in orden.iter() {
        let mut c = Constructor { f: &mut f, act: FxHashMap::default(), ent: vec![], ef: vec![], tmp: FxHashMap::default(), toca: [0; 3], otros: [0; 2], ultimo: 0, puesto: [false; 2], antes: [false; 2], tras: Default::default() };
        let mut aqui = *d;
        let (fin, fin_dir) = loop {
            let p = &pasos[&aqui];
            let sp = c.lee(conv.sp);
            p.regs.iter().for_each(|r| c.f.modifica.pon(r.0));
            let regs = c.aplica(aqui.0, p);
            let ir = |c: &mut Constructor, x: Destino, externos: &mut Vec<Blq>| -> usize {
                if let Some(k) = idx.get(&x) {
                    return *k;
                }
                // Llamada final: bloque propio que llama y retorna.
                let nb = c.final_a(e, Objetivo::Directo(x.0), aqui.0);
                externos.push(nb);
                base_ext + externos.len() - 1
            };
            match &p.fin {
                Fin::Sigue(s) => {
                    c.escribe(regs);
                    // Saltar a otra función es llamarla, aunque su código también se alcance cayendo en él.
                    let otra = s.0 != aqui.0 && s.0 != c.f.instrucciones[&aqui.0].sigue() && ajena(s.0);
                    if idx.contains_key(s) || otra || !pasos.contains_key(s) {
                        break (FinB::Ir(ir(&mut c, *s, &mut externos)), aqui.0);
                    }
                    aqui = *s;
                }
                Fin::Rama { c: cond, si, no } => {
                    let cond = c.valor(*cond);
                    c.escribe(regs);
                    let (a, b) = (ir(&mut c, *si, &mut externos), ir(&mut c, *no, &mut externos));
                    break (if a == b { FinB::Ir(a) } else { FinB::Rama { c: cond, si: a, no: b } }, aqui.0);
                }
                Fin::Trampa => break (FinB::Trampa, aqui.0),
                Fin::Retorna | Fin::RetornaA(_) => {
                    // En x86 la dirección de retorno sale de su sitio en la pila; en las demás, de un registro.
                    let a = match p.fin { Fin::RetornaA(a) if conv.enlace.is_some() => Some(c.valor(a)), _ => None };
                    c.escribe(regs);
                    if tablas.anota {
                        for r in conv.volatiles.iter().filter(|r| r.ancho() == 64 && !conv.es_vectorial(**r)) {
                            let (dir, val) = (c.f.g.k(ANOTADOS + 8 * r.0 as u64, 64), c.lee(*r));
                            c.ef.push((aqui.0, Ef::Escribir { w: 64, dir, val }));
                        }
                    }
                    break (c.retorna(a), aqui.0);
                }
                Fin::Indirecto(a) => {
                    let a = c.valor(*a);
                    c.escribe(regs);
                    if tablas.finales.contains(&aqui.0) {
                        let s8 = c.sube(sp, conv.ret_pila);
                        c.llama(e, Objetivo::Indirecto(a), s8, aqui.0);
                        break (c.retorna(None), aqui.0);
                    }
                    if let Some(t) = tablas.casos.get(&aqui.0) {
                        // El valor es el destino; `resolver_saltos` lo cambia por el índice.
                        let casos: Vec<_> = t.iter().map(|x| (*x, ir(&mut c, Destino(*x, 0), &mut externos))).collect();
                        break (FinB::Salto { v: a, casos, otro: None }, aqui.0);
                    }
                    let sp = c.lee(conv.sp);
                    break (FinB::Indirecto { a, sp }, aqui.0);
                }
                Fin::Llama { a, vuelve } => {
                    let a = c.valor(*a);
                    if conv.ret_pila > 0 {
                        // La dirección de retorno queda por debajo de la pila al volver.
                        c.ef.pop();
                    } else {
                        c.escribe(regs);
                    }
                    let ob = c.f.g.constante(a).map_or(Objetivo::Indirecto(a), Objetivo::Directo);
                    let (no_vuelve, limpia) = c.llama(e, ob, sp, aqui.0);
                    if no_vuelve {
                        sin_vuelta.remove(&aqui.0);
                    }
                    let sp = c.sube(sp, limpia);
                    c.act.insert(conv.sp.0 as u32, sp);
                    if no_vuelve || !pasos.contains_key(&Destino(*vuelve, 0)) {
                        break (FinB::Trampa, aqui.0);
                    }
                    let v = Destino(*vuelve, 0);
                    if let Some(k) = idx.get(&v) {
                        break (FinB::Ir(*k), aqui.0);
                    }
                    aqui = v;
                }
            }
        };
        let (ef, ent) = (std::mem::take(&mut c.ef), std::mem::take(&mut c.ent));
        let sal: Vec<_> = c.act.iter().map(|(k, v)| (*k, *v)).collect();
        let (toca, otros, ultimo, puesto, antes, tras) = (c.toca, c.otros, c.ultimo, c.puesto, c.antes, std::mem::take(&mut c.tras));
        f.b.push(Blq { dir: *d, ef, fin, fin_dir, pred: vec![], ent, sal, toca, otros, ultimo, puesto, antes, tras });
    }
    f.b.extend(externos);
    if !sin_vuelta.is_empty() {
        f.dudas.insert("se supone que una llamada no vuelve: detrás no sigue el código de la función".into());
    }
    f.predecesores();
    if !f.b[0].pred.is_empty() {
        // La entrada no puede ser destino de un bucle.
        let n = f.b.len();
        let mut viejo = Blq { dir: Destino(dir, 255), ef: vec![], fin: FinB::Ir(n), fin_dir: dir, pred: vec![], ent: vec![], sal: vec![], toca: [0; 3], otros: [0; 2], ultimo: 0, puesto: [false; 2], antes: [false; 2], tras: Default::default() };
        std::mem::swap(&mut f.b[0], &mut viejo);
        f.b.push(viejo);
        for b in f.b.iter_mut().skip(1) {
            renumera(&mut b.fin, |x| if x == 0 { n } else { x });
        }
        f.predecesores();
    }
    Ok(f)
}

fn renumera(f: &mut FinB, m: impl Fn(usize) -> usize) {
    match f {
        FinB::Ir(a) => *a = m(*a),
        FinB::Rama { si, no, .. } => (*si, *no) = (m(*si), m(*no)),
        FinB::Salto { casos, otro, .. } => {
            casos.iter_mut().for_each(|c| c.1 = m(c.1));
            if let Some(o) = otro {
                *o = m(*o);
            }
        }
        _ => {}
    }
}

/// Encadena los valores de los registros dentro de un bloque.
struct Constructor<'a> {
    f: &'a mut Func,
    act: FxHashMap<u32, Id>,
    ent: Vec<(u32, u32)>,
    ef: Vec<(u64, Ef)>,
    tmp: FxHashMap<Id, Id>,
    toca: [u8; 3],
    /// Lo mismo con el segundo registro real y el tercero.
    otros: [u8; 2],
    /// Cuál de los dos se escribió el último: 1, el entero; 2, el real; 0, ninguno desde la última llamada.
    ultimo: u8,
    /// Si lo último que se escribió en el de los enteros, y en el segundo, lo puso ahí una instrucción que no hace nada más (`a_proposito`).
    puesto: [bool; 2],
    /// Si lee el de los enteros, y el segundo, antes de escribirlo.
    antes: [bool; 2],
    tras: [Tras; 2],
}
const ESCRITO: u8 = 1;
const LEIDO: u8 = 2;
/// Con `ESCRITO`: es el resultado de una cuenta entre reales.
const CALCULADO: u8 = 4;
/// Se leyó antes de escribirlo.
const ANTES: u8 = 8;
impl Constructor<'_> {
    fn marca(&mut self, r: Reg, escribe: bool) {
        for (k, q) in [self.f.conv.segundo_real(), self.f.conv.tercero_real()].into_iter().enumerate() {
            let x = &mut self.otros[k];
            if q == Some(r) { *x = if escribe { ESCRITO | *x & ANTES } else { *x | LEIDO | if *x & ESCRITO == 0 { ANTES } else { 0 } } }
        }
        for (k, q) in [Some(self.f.conv.ent), self.f.conv.flot, Some(self.f.conv.seg)].into_iter().enumerate() {
            if q == Some(r) {
                if k != 1 && !escribe && self.toca[k] == 0 { self.antes[k / 2] = true }
                self.toca[k] = if escribe { ESCRITO } else { self.toca[k] | LEIDO };
                if escribe {
                    if k < 2 {
                        self.tras[k].ultima = None;
                        self.ultimo = k as u8 + 1;
                    }
                    if k != 1 { self.puesto[k / 2] = false }
                }
            }
        }
    }
    fn lee(&mut self, r: Reg) -> Id {
        if let Some(v) = self.act.get(&(r.0 as u32)) {
            return *v;
        }
        let (t, v) = self.f.g.tmp(r.ancho());
        self.ent.push((r.0 as u32, t));
        self.act.insert(r.0 as u32, v);
        v
    }
    /// Cambia cada registro por su valor actual.
    fn valor(&mut self, raiz: Id) -> Id {
        let mut pila = vec![raiz];
        while let Some(&i) = pila.last() {
            if self.tmp.contains_key(&i) {
                pila.pop();
                continue;
            }
            let w = self.f.g.w(i);
            let hijos: Vec<Id> = hijos(self.f.g.n(i)).into_iter().filter(|h| !self.tmp.contains_key(h)).collect();
            if !hijos.is_empty() {
                pila.extend(hijos);
                continue;
            }
            let v = match self.f.g.n(i) {
                Nodo::Reg(r) => {
                    self.marca(r, false);
                    if let Some(k) = [Some(self.f.conv.ent), self.f.conv.flot].iter().position(|q| *q == Some(r)) {
                        let (escrito, t) = (self.toca[k] & ESCRITO != 0, &mut self.tras[k]);
                        if let Some(d) = t.ultima { t.leidas.push(d) } else if !escrito { t.antes = true }
                    }
                    self.lee(r)
                }
                Nodo::Un(op, a) => self.f.g.un(op, self.tmp[&a], w),
                Nodo::Bin(op, a, b) => self.f.g.bin(op, self.tmp[&a], self.tmp[&b]),
                Nodo::Si(c, a, b) => self.f.g.si(self.tmp[&c], self.tmp[&a], self.tmp[&b]),
                #[cfg(feature = "ampliado")]
                Nodo::Fma(a, b, c) => self.f.g.fma(self.tmp[&a], self.tmp[&b], self.tmp[&c]),
                #[cfg(feature = "ampliado")]
                Nodo::Real80(op, p, v) => self.f.g.real80(op, p, v.map(|x| self.tmp[&x]), w),
                _ => i,
            };
            self.tmp.insert(i, v);
            pila.pop();
        }
        self.tmp[&raiz]
    }
    fn aplica(&mut self, dir: u64, p: &Paso) -> Vec<(u32, Id)> {
        self.tmp.clear();
        for e in &p.efectos {
            let n = match *e {
                Efecto::Leer { t, w, dir } => Ef::Leer { t, w, dir: self.valor(dir) },
                Efecto::Escribir { w, dir, val } => Ef::Escribir { w, dir: self.valor(dir), val: self.valor(val) },
                Efecto::Dividir { q, r, w, signo, hi, lo, d } => {
                    let (hi, lo, d) = (self.valor(hi), self.valor(lo), self.valor(d));
                    Ef::Dividir { q, r, w, signo, hi, lo, d }
                }
            };
            self.ef.push((dir, n));
        }
        p.regs.iter().map(|(r, v)| (r.0 as u32, self.valor(*v))).collect()
    }
    /// ¿Es un valor traído tal cual, sin operar? Quien opera puede hacerlo solo por los indicadores.
    fn copia(&self, mut i: Id) -> bool {
        loop {
            i = match self.f.g.n(i) {
                Nodo::Un(U::Zext | U::Sext | U::Trunc, x) => x,
                n => return matches!(n, Nodo::Const(_) | Nodo::Reg(_) | Nodo::Tmp(_)),
            }
        }
    }
    fn escribe(&mut self, rs: Vec<(u32, Id)>) {
        rs.iter().for_each(|x| self.marca(Reg(x.0 as u8), true));
        // `pop rax` también sirve para retirar una palabra de la pila.
        if !rs.iter().any(|x| x.0 == self.f.conv.sp.0 as u32) {
            for (k, r) in [self.f.conv.ent, self.f.conv.seg].into_iter().enumerate() {
                if let Some((_, v)) = rs.iter().find(|x| x.0 == r.0 as u32) { self.puesto[k] = rs.len() == 1 || self.copia(*v) }
            }
        }
        if let Some((_, v)) = rs.iter().find(|x| x.0 == self.f.conv.sp.0 as u32) {
            let g = &self.f.g;
            let v = match g.n(*v) { Nodo::Un(U::Zext, x) => x, _ => *v };
            self.f.baja_variable |= matches!(g.n(v), Nodo::Bin(B::Add | B::Sub, _, k) if g.constante(k).is_none());
        }
        for (k, q) in [self.f.conv.segundo_real(), self.f.conv.tercero_real()].into_iter().enumerate() {
            if rs.iter().any(|x| q == Some(Reg(x.0 as u8)) && self.f.calcula_real(x.1)) { self.otros[k] |= CALCULADO }
        }
        self.act.extend(rs);
        self.tmp.clear();
    }
    /// Dirección de pila `k` bytes más arriba.
    fn sube(&mut self, sp: Id, k: i64) -> Id {
        let w = self.f.conv.ptr;
        let g = &mut self.f.g;
        let (x, k) = (g.un(U::Trunc, sp, w), g.k(k as u64, w));
        let x = g.bin(B::Add, x, k);
        g.un(U::Zext, x, 64)
    }
    /// Fin de la función. `a`: dirección a la que vuelve, si no es la que hay en la pila.
    fn retorna(&mut self, a: Option<Id>) -> FinB {
        let conv = self.f.conv;
        let (ent, seg) = (self.lee(conv.ent), self.lee(conv.segundo(self.f.exigido.unwrap_or(Ret::Nada))));
        let flot = match conv.flot { Some(r) => self.lee(r), None => self.f.g.indef(64) };
        let a = a.unwrap_or_else(|| self.f.g.k(0, 64));
        let st = if conv.x87() { [Reg::st(0, false), Reg::st(0, true), Reg::vacio(0)].map(|r| self.lee(r)) } else { [self.f.g.k(1, 1); 3] };
        let mas = conv.resultados((u8::MAX, u8::MAX)).chain(conv.copia_ent()).chain(conv.segundo_real()).collect::<Vec<_>>().into_iter().map(|r| self.lee(r)).collect();
        FinB::Retorna { ent, flot, seg, a, st, mas }
    }
    /// Añade la llamada y lo que cambia en los registros. Devuelve si no vuelve y cuánto retira de la pila.
    fn llama(&mut self, e: &dyn Entorno, a: Objetivo, sp: Id, dir: u64) -> (bool, i64) {
        self.tmp.clear();
        let a = match self.f.destinos.get(&dir) {
            Some(o) if matches!(a, Objetivo::Indirecto(_)) => o.clone(),
            _ => a,
        };
        let firma = match a {
            Objetivo::Directo(d) => e.firma(d),
            Objetivo::Importada(d) => e.importada(d),
            _ => None,
        };
        // Manda el convenio de la función llamada. Por puntero, en Go, siempre se llama con el de registros.
        let conv = match a {
            Objetivo::Directo(d) => e.convenio_de(d),
            _ if self.f.conv.go.is_some() => e.convenio(),
            _ => self.f.conv,
        };
        if conv.go.is_some() {
            return self.llama_go(conv, a, firma, sp, dir);
        }
        let ent: Vec<Id> = conv.enteros.iter().map(|r| self.lee(*r)).collect();
        let flot: Vec<Id> = conv.flotantes.iter().map(|r| self.lee(*r)).collect();
        conv.enteros.iter().chain(conv.flotantes).for_each(|r| self.marca(*r, false));
        let al = self.lee(conv.ent);
        let ((t, v), (tf, vf), (ts, vs)) = (self.f.g.tmp(64), self.f.g.tmp(64), self.f.g.tmp(64));
        // Un `int` deja sin definir la mitad alta: el valor llega entero, y a quien la use se le nota.
        let sucia = es_sucia(conv, &a, firma.as_ref());
        let no_vuelve = firma.as_ref().is_some_and(|f| f.no_vuelve);
        let limpia = self.f.retira.get(&dir).copied().unwrap_or_else(|| firma.as_ref().map_or(0, |f| f.limpia));
        let todos = Regs::de(conv.volatiles);
        // Una función local puede dejar intactos registros que el convenio no protege, y el
        // compilador lo aprovecha.
        let propia = a == Objetivo::Directo(self.f.dir);
        let a = if let Objetivo::Directo(d) = a { Objetivo::Directo(e.destino(d)) } else { a };
        let directo = if let Objetivo::Directo(d) = a { Some(d) } else { None };
        let cambia = firma.as_ref().and_then(|f| f.modifica).map_or(todos, |m| m.comun(todos));
        if !propia {
            self.f.modifica = self.f.modifica.une(cambia);
        }
        let ret = firma.as_ref().map_or(Ret::Desconocido, |f| f.ret);
        if !matches!(ret, Ret::Entero(_) | Ret::Par | Ret::Desconocido) {
            self.f.restos.insert(t);
        }
        // Se declara, pero nadie cuenta con él: es un resto como si no devolviera nada.
        if let (Some(d), Ret::Entero(_) | Ret::Flotante(_)) = (directo, ret) {
            if sin_aclarar(e, d) {
                let r = if matches!(ret, Ret::Entero(_)) { t } else { tf };
                self.f.restos.insert(r);
                self.f.dudosos.insert(r);
            }
        }
        match ret {
            Ret::Flotante(_) | Ret::ParFlot => {}
            // Aunque la firma diga otra cosa: si se calcula con él, es la firma la que se contradice, y tiene que verse.
            Ret::Desconocido => { self.f.inciertos.insert(tf); }
            _ => { self.f.inciertos.insert(tf); self.f.no_devueltos.insert(tf); }
        }
        if !matches!(ret, Ret::Par | Ret::ParFlot) {
            self.f.restos.insert(ts);
        }
        let ((tm, vm), (te, ve)) = (self.f.g.tmp(64), self.f.g.tmp(16));
        let deja = conv.deja_st0(firma.as_ref());
        // El segundo resultado vectorial; mientras la firma no lo diga, un resto cuyo uso cuenta como voto.
        let segundo = conv.segundo(Ret::ParFlot);
        let vx = match a {
            _ if ret == Ret::ParFlot || segundo == conv.seg => None,
            Objetivo::Directo(d) => {
                let (tx, vx) = self.f.g.tmp(64);
                self.f.segundos_flot.insert(tx, (d, tf));
                // Calcular con él lo da por bueno; dejarlo pasar, no.
                self.f.inciertos.insert(tx);
                self.f.no_devueltos.insert(tx);
                Some(vx)
            }
            _ => None,
        };
        let copia = firma.as_ref().and_then(|f| f.modifica).is_none_or(|m| !m.tiene(crate::m68k::PROPIO));
        self.ef.push((dir, Ef::Llamar { t, flot: tf, seg: ts, st: [tm, te], a, firma, args: vec![], cand: Some(Box::new(Candidatos { ent, flot, al, sp })), go: None }));
        // En 32 bits, un resultado de 64 llega repartido entre los dos registros.
        let mitad = conv.ptr == 32;
        let g = &mut self.f.g;
        let corto = |g: &mut Grafo, v: Id| { let x = g.un(U::Trunc, v, 32); g.un(U::Zext, x, 64) };
        let entero = |g: &mut Grafo, v: Id| if conv.corto == Corto::Ceros { corto(g, v) } else { let x = g.un(U::Trunc, v, 32); g.un(U::Sext, x, 64) };
        for r in conv.volatiles.iter().copied() {
            if !cambia.tiene(r) {
                continue;
            }
            let i = if r == conv.ent {
                // Un resultado de 32 bits llega con la mitad alta a cero, o con el signo, si es la función quien la pone.
                if mitad && conv.mayor() && ret == Ret::Entero(64) {
                    let k = g.k(32, 64);
                    g.bin(B::Shr, v, k)
                } else if mitad { corto(g, v) } else if ret == Ret::Entero(32) && !sucia { entero(g, v) } else { v }
            } else if Some(r) == conv.flot {
                if ret != Ret::Flotante(32) { vf } else if conv.real_alto() {
                    let (k, resto) = (g.k(32, 64), g.indef(32));
                    let vf = corto(g, vf);
                    let (alta, resto) = (g.bin(B::Shl, vf, k), g.un(U::Zext, resto, 64));
                    g.bin(B::Or, alta, resto)
                } else if conv.real_bajo() {
                    let (k, resto) = (g.k(32, 64), g.indef(32));
                    let (baja, resto) = (corto(g, vf), g.un(U::Zext, resto, 64));
                    let alta = g.bin(B::Shl, resto, k);
                    g.bin(B::Or, alta, baja)
                } else if conv.encajado { encaja(g, vf) } else { corto(g, vf) }
            } else if r == segundo && r != conv.seg && (ret == Ret::ParFlot || vx.is_some()) {
                vx.unwrap_or(vs)
            } else if r == conv.seg && ret != Ret::ParFlot {
                if mitad && conv.mayor() { corto(g, if ret == Ret::Entero(64) { v } else { vs }) } else if mitad && matches!(ret, Ret::Entero(64) | Ret::Desconocido) {
                    let k = g.k(32, 64);
                    g.bin(B::Shr, v, k)
                } else if mitad { corto(g, vs) } else { vs }
            } else {
                g.indef(r.ancho())
            };
            self.act.insert(r.0 as u32, i);
        }
        conv.volatiles.iter().filter(|r| cambia.tiene(**r)).for_each(|r| self.marca(*r, true));
        // Lo que deja otra función solo se devuelve si ella lo da por bueno.
        if ret != Ret::ParFlot { self.otros[0] |= LEIDO }
        self.otros[1] |= LEIDO;
        self.ultimo = 0;
        if let (Ret::Nada, Some(d)) = (ret, directo) {
            for (k, r) in [Some(conv.ent), conv.flot].into_iter().enumerate() {
                if r.is_some_and(|r| !cambia.tiene(r)) { self.tras[k].ultima = Some(d) }
            }
        }
        if let Some(r) = conv.copia_ent().filter(|r| cambia.tiene(*r) && copia) {
            let v = self.lee(conv.ent);
            self.act.insert(r.0 as u32, v);
        }
        if deja {
            let (mut st, mut tope) = ([vm, ve], None);
            #[cfg(feature = "ampliado")]
            if let (Ret::Flotante(w), None) = (ret, conv.flot) {
                let g = &mut self.f.g;
                let (x, z, z16) = (g.un(U::Trunc, vf, w), g.k(0, 64), g.k(0, 16));
                let op = if w == 32 { crate::f80::X::DeF32 } else { crate::f80::X::DeF64 };
                st = [g.real80(op, 0, [x, z16, z, z16], 64), g.real80(op, 1, [x, z16, z, z16], 16)];
            }
            if conv.arq.es_x86() && matches!(ret, Ret::Flotante(_) | Ret::Real80) {
                let t = self.lee(Reg::TOPE);
                let k = self.f.g.k(7, 3);
                tope = Some(self.f.g.bin(B::Add, t, k));
            }
            // Al llamar, la pila de la x87 está vacía: solo queda lo que deja la función.
            let (tope, lleno) = (tope.unwrap_or_else(|| self.f.g.indef(3)), self.f.g.k(0, 1));
            self.act.extend([(Reg::st(0, false), st[0]), (Reg::st(0, true), st[1]), (Reg::vacio(0), lleno), (Reg::TOPE, tope)].map(|(r, v)| (r.0 as u32, v)));
        }
        (no_vuelve, limpia)
    }
    /// Una llamada con un convenio de Go: resultados en varios registros, casi ninguno conservado y, si hay
    /// argumentos en la pila, su dirección como un argumento más.
    fn llama_go(&mut self, conv: &'static Convenio, a: Objetivo, firma: Option<Firma>, sp: Id, dir: u64) -> (bool, i64) {
        let go = conv.go.as_ref().expect("convenio de Go");
        let ent: Vec<Id> = conv.enteros.iter().map(|r| if *r == Reg::MARCO { self.sube(sp, go.desp - conv.ret_pila) } else { self.lee(*r) }).collect();
        let flot: Vec<Id> = conv.flotantes.iter().map(|r| self.lee(*r)).collect();
        let ret = firma.as_ref().map_or(Ret::Desconocido, |f| f.ret);
        let (ne, nf) = ret.cuenta();
        let ((t, vt), (tf, vf), (ts, _)) = (self.f.g.tmp(64), self.f.g.tmp(64), self.f.g.tmp(64));
        let (mut mas, mut vals) = (vec![], vec![]);
        for (k, _) in go.ent.iter().enumerate() {
            let (x, v) = if k == 0 { (t, vt) } else { self.f.g.tmp(64) };
            if k >= ne as usize { self.f.inciertos.insert(x); if ret != Ret::Desconocido { self.f.no_devueltos.insert(x); } }
            mas.push(x);
            vals.push(v);
        }
        for (k, _) in go.flot.iter().enumerate() {
            let (x, v) = if k == 0 { (tf, vf) } else { self.f.g.tmp(64) };
            if k >= nf as usize { self.f.inciertos.insert(x); if ret != Ret::Desconocido { self.f.no_devueltos.insert(x); } }
            mas.push(x);
            vals.push(v);
        }
        // El compilador da por perdidos todos los registros; el ensamblador puede contar con lo que hace cada rutina.
        let todos = Regs::de(conv.volatiles);
        let cambia = firma.as_ref().filter(|_| self.f.entran.is_none()).and_then(|f| f.modifica).map_or(todos, |m| m.comun(todos));
        if a != Objetivo::Directo(self.f.dir) {
            self.f.modifica = self.f.modifica.une(cambia);
        }
        let no_vuelve = firma.as_ref().is_some_and(|f| f.no_vuelve);
        let al = self.f.g.k(0, 64);
        let (st0, st1) = (self.f.g.tmp(64).0, self.f.g.tmp(16).0);
        self.ef.push((dir, Ef::Llamar { t, flot: tf, seg: ts, st: [st0, st1], a, firma, args: vec![], cand: Some(Box::new(Candidatos { ent, flot, al, sp })), go: Some(Box::new(LlamadaGo { conv, mas, ret })) }));
        for r in conv.volatiles.iter().filter(|r| cambia.tiene(**r)) {
            let i = self.f.g.indef(r.ancho());
            self.act.insert(r.0 as u32, i);
        }
        let rs: Vec<Reg> = conv.resultados((u8::MAX, u8::MAX)).collect();
        for (k, (r, v)) in rs.into_iter().zip(vals).enumerate().filter(|x| cambia.tiene(x.1.0)) {
            let corto = k == 0 && ret == Ret::Entero(32) || k == go.ent.len() && ret == Ret::Flotante(32);
            let v = if corto { let x = self.f.g.un(U::Trunc, v, 32); self.f.g.un(U::Zext, x, 64) } else { v };
            self.act.insert(r.0 as u32, v);
        }
        (no_vuelve, 0)
    }
    fn final_a(&mut self, e: &dyn Entorno, a: Objetivo, dir: u64) -> Blq {
        let mut c = Constructor { f: self.f, act: FxHashMap::default(), ent: vec![], ef: vec![], tmp: FxHashMap::default(), toca: [0; 3], otros: [0; 2], ultimo: 0, puesto: [false; 2], antes: [false; 2], tras: Default::default() };
        // En una llamada final la pila ya apunta a la dirección de retorno.
        let sp = c.lee(c.f.conv.sp);
        let sp = c.sube(sp, c.f.conv.ret_pila);
        let (nv, limpia) = c.llama(e, a, sp, dir);
        c.f.limpia = c.f.limpia.max(limpia);
        let fin = if nv { FinB::Trampa } else { c.retorna(None) };
        let sal = c.act.iter().map(|(k, v)| (*k, *v)).collect();
        Blq { dir: Destino(dir, 254), ef: c.ef, fin, fin_dir: dir, pred: vec![], ent: c.ent, sal, toca: c.toca, otros: c.otros, ultimo: c.ultimo, puesto: c.puesto, antes: c.antes, tras: c.tras }
    }
}

/// `float` con los 32 bits altos a uno.
fn encaja(g: &mut Grafo, v: Id) -> Id {
    let (x, k) = (g.un(U::Trunc, v, 32), g.k(0xffff_ffff << 32, 64));
    let x = g.un(U::Zext, x, 64);
    g.bin(B::Or, x, k)
}
/// El `float` de un valor con los 32 bits altos a uno, o él mismo si es constante.
fn encajado(g: &Grafo, i: Id) -> Option<Id> {
    match g.n(i) {
        Nodo::Const(c) if c >> 32 == 0xffff_ffff => Some(i),
        Nodo::Bin(B::Or, a, b) if g.constante(b) == Some(0xffff_ffff << 32) => match g.n(a) { Nodo::Un(U::Zext, x) if g.w(x) <= 32 => Some(x), _ => None },
        _ => None,
    }
}

/// ¿Lleva este código, sin decidir nada por el camino, a la rutina que amplía la pila de la gorrutina?
/// Antes solo se guardan los argumentos que están en registros: devuelve cuáles.
fn lleva_a_ampliar(e: &dyn Entorno, mut d: u64) -> Option<FxHashSet<Reg>> {
    let mut g = Grafo::default();
    let mut guarda = FxHashSet::default();
    for _ in 0..48 {
        let (ps, i) = traducir(e, &mut g, d).ok()?;
        for (_, x) in ps.iter().flat_map(|p| &p.efectos).map(|x| ((), x)) {
            let Efecto::Escribir { val, .. } = x else { continue };
            let mut pend = vec![*val];
            while let Some(v) = pend.pop() {
                match g.n(v) { Nodo::Reg(r) => { guarda.insert(r); } n => pend.extend(hijos(n)) }
            }
        }
        match ps.last().map(|p| &p.fin) {
            Some(Fin::Sigue(x)) if ps.len() == 1 && x.1 == 0 => d = x.0,
            Some(Fin::Llama { a, .. }) => return g.constante(*a).is_some_and(|a| e.amplia_pila(a)).then_some(guarda),
            _ => return None,
        }
        if i.len() == 0 { return None }
    }
    None
}
impl Ret {
    /// Cuántos registros enteros y flotantes ocupa.
    pub fn cuenta(self) -> (u8, u8) {
        match self {
            Ret::Nada | Ret::Desconocido | Ret::Real80 => (0, 0),
            Ret::Entero(_) => (1, 0),
            Ret::Flotante(_) => (0, 1),
            Ret::Par => (2, 0),
            Ret::ParFlot => (0, 2),
            Ret::Varios(e, f) => (e, f),
        }
    }
    pub fn de_cuenta(c: (u8, u8)) -> Ret {
        match c {
            (0, 0) => Ret::Nada,
            (1, 0) => Ret::Entero(64),
            (0, 1) => Ret::Flotante(64),
            (e, f) => Ret::Varios(e, f),
        }
    }
    /// Lo que cabe tanto en uno como en otro.
    pub fn une(self, o: Ret) -> Ret {
        let (a, b) = (self.cuenta(), o.cuenta());
        Ret::de_cuenta((a.0.max(b.0), a.1.max(b.1)))
    }
}
fn es_real80(n: Nodo) -> bool {
    #[cfg(feature = "ampliado")]
    return matches!(n, Nodo::Real80(..));
    #[cfg(not(feature = "ampliado"))]
    return { let _ = n; false };
}
pub fn hijos(n: Nodo) -> Vec<Id> {
    match n {
        Nodo::Un(_, a) => vec![a],
        Nodo::Bin(_, a, b) => vec![a, b],
        Nodo::Si(c, a, b) => vec![c, a, b],
        #[cfg(feature = "ampliado")]
        Nodo::Fma(a, b, c) => vec![a, b, c],
        #[cfg(feature = "ampliado")]
        Nodo::Real80(_, _, v) => v.to_vec(),
        _ => vec![],
    }
}

/// Los mismos que `hijos`, en el mismo orden, sin reservar memoria.
fn cada_hijo(n: Nodo, mut f: impl FnMut(Id)) {
    match n {
        Nodo::Un(_, a) => f(a),
        Nodo::Bin(_, a, b) => { f(a); f(b) }
        Nodo::Si(c, a, b) => { f(c); f(a); f(b) }
        n => hijos(n).into_iter().for_each(f),
    }
}

impl Ef {
    fn raices(&mut self) -> Vec<&mut Id> {
        match self {
            Ef::Leer { dir, .. } => vec![dir],
            Ef::Escribir { dir, val, .. } => vec![dir, val],
            Ef::Dividir { hi, lo, d, .. } => vec![hi, lo, d],
            Ef::Llamar { a, args, cand, .. } => {
                let mut v: Vec<&mut Id> = args.iter_mut().collect();
                if let Objetivo::Indirecto(x) = a {
                    v.push(x);
                }
                if let Some(c) = cand {
                    v.extend(c.ent.iter_mut().chain(c.flot.iter_mut()).chain([&mut c.al, &mut c.sp]));
                }
                v
            }
        }
    }
    /// Los mismos que `raices`, en el mismo orden.
    pub fn usa(&self) -> Vec<Id> {
        match self {
            Ef::Leer { dir, .. } => vec![*dir],
            Ef::Escribir { dir, val, .. } => vec![*dir, *val],
            Ef::Dividir { hi, lo, d, .. } => vec![*hi, *lo, *d],
            Ef::Llamar { a, args, cand, .. } => {
                let mut v = args.clone();
                if let Objetivo::Indirecto(x) = a {
                    v.push(*x);
                }
                if let Some(c) = cand {
                    v.extend(c.ent.iter().chain(c.flot.iter()).chain([&c.al, &c.sp]));
                }
                v
            }
        }
    }
}
impl FinB {
    fn raices(&mut self) -> Vec<&mut Id> {
        match self {
            FinB::Rama { c, .. } => vec![c],
            FinB::Salto { v, .. } => vec![v],
            FinB::Indirecto { a, sp } => vec![a, sp],
            FinB::Retorna { ent, flot, seg, a, st: [x, y, z], mas } => [ent, flot, seg, a, x, y, z].into_iter().chain(mas).collect(),
            _ => vec![],
        }
    }
    pub fn usa(&self) -> Vec<Id> {
        match self {
            FinB::Rama { c, .. } => vec![*c],
            FinB::Salto { v, .. } => vec![*v],
            FinB::Indirecto { a, sp } => vec![*a, *sp],
            FinB::Retorna { ent, flot, seg, a, st: [x, y, z], mas } => [ent, flot, seg, a, x, y, z].into_iter().chain(mas).copied().collect(),
            _ => vec![],
        }
    }
}

impl Func {
    pub fn predecesores(&mut self) {
        for b in &mut self.b {
            b.pred.clear();
        }
        for i in 0..self.b.len() {
            for s in sucesores(&self.b[i].fin) {
                self.b[s].pred.push(i);
            }
        }
    }
    /// Recorrido en postorden inverso desde la entrada.
    pub fn rpo(&self) -> Vec<usize> {
        let mut visto = vec![false; self.b.len()];
        let mut post = vec![];
        // Cada bloque con los sucesores que le quedan. Se visita primero el último para que el primero quede antes.
        let mut pila = vec![(0usize, sucesores(&self.b[0].fin))];
        visto[0] = true;
        while let Some((b, s)) = pila.last_mut() {
            match s.pop() {
                Some(x) if !visto[x] => {
                    visto[x] = true;
                    pila.push((x, sucesores(&self.b[x].fin)));
                }
                Some(_) => {}
                None => {
                    post.push(*b);
                    pila.pop();
                }
            }
        }
        post.reverse();
        post
    }

    fn ancho_var(&self, v: u32, regs: bool) -> u8 {
        if regs { Reg(v as u8).ancho() } else { self.var_w[&v] }
    }
    /// Pone en SSA las variables que figuran en `ent`/`sal` de cada bloque.
    fn a_ssa(&mut self, regs: bool) {
        let n = self.b.len();
        let rpo = self.rpo();
        let sal: Vec<FxHashMap<u32, Id>> = self.b.iter().map(|b| b.sal.iter().copied().collect()).collect();
        let mut vivo: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); n];
        loop {
            let mut cambia = false;
            for &b in rpo.iter().rev() {
                let mut v: BTreeSet<u32> = self.b[b].ent.iter().map(|x| x.0).collect();
                for s in sucesores(&self.b[b].fin) {
                    v.extend(vivo[s].iter().filter(|x| !sal[b].contains_key(x)));
                }
                if v.len() != vivo[b].len() {
                    vivo[b] = v;
                    cambia = true;
                }
            }
            if !cambia {
                break;
            }
        }
        let mut entrada: Vec<FxHashMap<u32, Id>> = vec![FxHashMap::default(); n];
        let mut nuevos = vec![];
        for &b in &rpo {
            for &v in &vivo[b] {
                let w = self.ancho_var(v, regs);
                let x = if b == 0 {
                    // Una variable de pila positiva es un parámetro; las demás empiezan sin valor.
                    // Al entrar, la pila de la x87 está vacía y la palabra de control es la de siempre.
                    let x86 = regs && self.conv.st();
                    if let Some((_, k)) = self.valores.iter().find(|x| regs && x.0.0 as u32 == v) { self.g.k(*k, w) }
                    else if x86 && (Reg::vacio(0)..=Reg::vacio(7)).contains(&Reg(v as u8)) { self.g.k(1, 1) }
                    else if x86 && v == Reg::CW.0 as u32 { self.g.k(0x37f, 16) }
                    else if regs || (PARAM..LOCALES).contains(&v) { let r = self.g.reg(Reg(v as u8)); self.g.un(U::Trunc, r, w) } else { let x = self.g.indef(w); self.sin_escribir.insert(self.g.n(x)); x }
                } else if self.b[b].pred.len() == 1 {
                    let p = self.b[b].pred[0];
                    sal[p].get(&v).copied().unwrap_or_else(|| entrada[p][&v])
                } else {
                    let p = self.n_phi;
                    self.n_phi += 1;
                    nuevos.push((p, v, b));
                    self.g.crudo(Nodo::Phi(p), w)
                };
                entrada[b].insert(v, x);
            }
        }
        for (p, v, b) in nuevos {
            let w = self.ancho_var(v, regs);
            let args = self.b[b].pred.clone().into_iter().map(|q| match sal[q].get(&v).or(entrada[q].get(&v)) {
                Some(x) => *x,
                None => self.g.indef(w), // predecesor inalcanzable
            });
            let args = args.collect();
            self.phis.insert(p, Phi { b, args });
        }
        let mut sub = FxHashMap::default();
        for (b, en) in self.b.iter_mut().zip(&entrada) {
            for (v, t) in std::mem::take(&mut b.ent) {
                if let Some(x) = en.get(&v) {
                    sub.insert(Nodo::Tmp(t), *x);
                }
            }
            b.sal.clear();
        }
        self.rehacer(&sub);
    }

    /// Reconstruye el grafo aplicando sustituciones de hojas, y descarta lo que no se usa. Devuelve las hojas que no ha
    /// sustituido porque acababan dependiendo de sí mismas.
    fn rehacer(&mut self, sub: &FxHashMap<Nodo, Id>) -> Vec<Nodo> {
        let viejo = std::mem::take(&mut self.g);
        let nuevo = viejo.vacio();
        let n = viejo.tam();
        let mut c = Copia { viejo, nuevo, sub, memo: vec![None; n], phis: vec![], abiertos: vec![false; n], ciclos: vec![] };
        for b in &mut self.b {
            for (_, e) in &mut b.ef {
                e.raices().into_iter().for_each(|r| *r = c.copia(*r));
            }
            b.fin.raices().into_iter().for_each(|r| *r = c.copia(*r));
        }
        let mut hechas = FxHashMap::default();
        while let Some(p) = c.phis.pop() {
            if hechas.contains_key(&p) {
                continue;
            }
            let mut f = self.phis[&p].clone();
            f.args.iter_mut().for_each(|r| *r = c.copia(*r));
            hechas.insert(p, f);
        }
        self.phis = hechas;
        self.g = c.nuevo;
        // Una phi se queda como estaba; de cualquier otra hoja falta su valor.
        if c.ciclos.iter().any(|x| !matches!(x, Nodo::Phi(_))) {
            self.dudas.insert("un valor se define a partir de sí mismo".into());
        }
        c.ciclos
    }

    /// Rehace los predecesores tras quitar aristas, sin descuadrar las phi.
    fn podar(&mut self) {
        let vivo: FxHashSet<usize> = self.rpo().into_iter().collect();
        for (i, b) in self.b.iter_mut().enumerate() {
            if !vivo.contains(&i) {
                (b.ef, b.fin) = (vec![], FinB::Trampa);
            }
        }
        let viejos: Vec<Vec<usize>> = self.b.iter().map(|b| b.pred.clone()).collect();
        self.predecesores();
        let b = &self.b;
        for f in self.phis.values_mut() {
            let v = &viejos[f.b];
            f.args = b[f.b].pred.iter().map(|p| f.args[v.iter().position(|x| x == p).expect("arista nueva")]).collect();
        }
    }

    /// Aplica hasta el final las simplificaciones que no dependen de la pila.
    fn simplificar(&mut self, e: &dyn Entorno) {
        let global = e.canario_global();
        let mut ciclos: FxHashSet<Nodo> = FxHashSet::default();
        loop {
            let mut sub: FxHashMap<Nodo, Id> = FxHashMap::default();
            self.copias(&mut sub);
            self.alturas(&mut sub);
            sub.retain(|x, _| !ciclos.contains(x));
            let mut poda = false;
            let mut tarde = vec![];
            let mut leidas: FxHashMap<Id, Id> = FxHashMap::default();
            // Punteros al canario global.
            let mut guardas: FxHashSet<Id> = FxHashSet::default();
            for b in 0..self.b.len() {
                let mut corte = None;
                for k in 0..self.b[b].ef.len() {
                    match self.b[b].ef[k].1.clone() {
                        Ef::Leer { t, w, dir } => {
                            if w == self.conv.ptr && (self.es_canario(dir) || global.is_some_and(|c| match c { Canario::Dato(d) => self.g.constante(dir) == Some(d), Canario::Ranura(_) => guardas.contains(&dir) })) {
                                let v = self.g.reg(Reg::CANARIO);
                                let v = self.g.un(U::Trunc, v, w);
                                sub.insert(Nodo::Tmp(t), v);
                            }
                            if let (Some(d), Some(Canario::Ranura(r))) = (self.g.constante(dir), global) {
                                if d == r {
                                    let v = self.g.crudo(Nodo::Tmp(t), w);
                                    guardas.insert(self.g.un(U::Zext, v, 64));
                                }
                            }
                            if let Some(d) = self.g.constante(dir) {
                                if let Some(v) = e.constante(d, w) {
                                    let v = self.g.k(v, w);
                                    sub.insert(Nodo::Tmp(t), v);
                                } else if e.importada(d).is_some() {
                                    let v = self.g.crudo(Nodo::Tmp(t), w);
                                    leidas.insert(v, dir);
                                    // Con 32 bits, la dirección a la que se llama es la leída, ampliada.
                                    if self.conv.arq != Arq::X86 {
                                        leidas.insert(self.g.un(U::Zext, v, 64), dir);
                                    }
                                }
                            }
                        }
                        Ef::Llamar { a: Objetivo::Indirecto(x), .. } => {
                            let nuevo = if let Some(d) = self.g.constante(x) {
                                Some((Objetivo::Directo(e.destino(d)), e.firma(d)))
                            } else {
                                leidas.get(&x).and_then(|d| self.g.constante(*d)).map(|d| (Objetivo::Importada(d), e.importada(d)))
                            };
                            if let (Some((o, f)), Ef::Llamar { a, firma, .. }) = (nuevo, &mut self.b[b].ef[k].1) {
                                if f.as_ref().is_some_and(|f| f.no_vuelve) {
                                    corte = Some(k + 1);
                                }
                                (*a, *firma) = (o, f);
                                tarde.push((b, k));
                                poda = true;
                            }
                        }
                        _ => {}
                    }
                    if corte.is_some() {
                        break;
                    }
                }
                if let Some(k) = corte {
                    self.b[b].ef.truncate(k);
                    self.b[b].fin = FinB::Trampa;
                }
                if let FinB::Rama { c, si, no } = self.b[b].fin {
                    if let Some(v) = self.g.constante(c) {
                        self.b[b].fin = FinB::Ir(if v != 0 { si } else { no });
                        poda = true;
                    }
                }
            }
            // En Go los sitios de los argumentos no son seguidos: `fijar_destinos` rehace la función con la firma.
            for (b, k) in tarde.into_iter().filter(|_| self.conv.go.is_none()) {
                // La firma se supo después de elegir los argumentos: sobran los que no pide.
                let Some((_, Ef::Llamar { args, firma: Some(f), cand: None, .. })) = self.b[b].ef.get(k).cloned() else { continue };
                if !f.variadica && f.params.len() <= args.len() && f.params.iter().all(|p| matches!(p.0, Lugar::Entero(_))) {
                    let args = args.iter().zip(&f.params).map(|(a, p)| if p.1 == 0 { self.g.k(0, 32) } else { self.g.un(U::Trunc, *a, p.1) }).collect();
                    if let Ef::Llamar { args: a, .. } = &mut self.b[b].ef[k].1 {
                        *a = args;
                    }
                }
            }
            if poda {
                self.podar();
            }
            let quitadas = self.quitar_muertos();
            if sub.is_empty() && !poda && !quitadas && self.estrechar(&mut sub) {
                sub.retain(|x, _| !ciclos.contains(x));
                if sub.is_empty() {
                    return;
                }
                ciclos.extend(self.rehacer(&sub));
                continue;
            }
            if sub.is_empty() && !poda && !quitadas {
                return;
            }
            ciclos.extend(self.rehacer(&sub));
        }
    }
    /// Uniones que siempre dan la misma altura de la pila, aunque unos caminos la bajen antes de unirse y la suban después. Se
    /// supone que sí y se quitan las que se contradicen, hasta que no cambia nada.
    fn alturas(&mut self, sub: &mut FxHashMap<Nodo, Id>) {
        // Altura de un valor: fija, la de otra unión y un desplazamiento, u otra cosa.
        let de = |g: &Grafo, i: Id| -> Option<(Option<u32>, i64)> {
            if let Some(d) = pila(g, i) { return Some((None, d)) }
            let (mut i, mut d) = (i, 0);
            loop {
                match g.n(i) {
                    Nodo::Phi(p) => return Some((Some(p), d)),
                    Nodo::Un(U::Zext, x) | Nodo::Un(U::Trunc, x) if g.w(x).min(g.w(i)) == self.conv.ptr => i = x,
                    Nodo::Bin(B::Add, x, k) if g.w(i) == self.conv.ptr => (i, d) = (x, d + signo(g.constante(k)?, self.conv.ptr)),
                    _ => return None,
                }
            }
        };
        let mut ps: BTreeMap<u32, Vec<(Option<u32>, i64)>> = BTreeMap::new();
        for (p, f) in &self.phis {
            if let Some(v) = f.args.iter().map(|a| if self.g.w(*a) == 64 { de(&self.g, *a) } else { None }).collect() { ps.insert(*p, v); }
        }
        if !ps.values().flatten().any(|x| x.0.is_none()) { return }
        let mut val: FxHashMap<u32, i64> = FxHashMap::default();
        loop {
            let (mut cambia, mut fuera) = (false, vec![]);
            for (p, args) in &ps {
                for (q, d) in args {
                    let x = match q {
                        None => *d,
                        Some(q) if !ps.contains_key(q) => { fuera.push(*p); break }
                        Some(q) => match val.get(q) { Some(x) => x + d, None => continue },
                    };
                    if *val.entry(*p).or_insert_with(|| { cambia = true; x }) != x { fuera.push(*p); break }
                }
            }
            if !fuera.is_empty() {
                // Lo que salió de una que sobra se vuelve a mirar.
                fuera.iter().for_each(|p| { ps.remove(p); });
                val.clear();
            } else if !cambia { break }
        }
        let sp = self.g.reg(self.conv.sp);
        for (p, d) in val {
            let v = if d == 0 && self.conv.ptr == 64 { sp } else { self.sube(sp, d) };
            sub.entry(Nodo::Phi(p)).or_insert(v);
        }
    }
    /// Lo que se elige según una condición por la que ya se ha saltado es una de las dos ramas: en Thumb, un bloque IT escribe
    /// un registro y el salto que va detrás mira la misma condición. ¿Ha cambiado algo?
    fn decisiones_sabidas(&mut self) -> bool {
        if !self.g.nodos().any(|n| matches!(n, Nodo::Si(..))) { return false }
        let dom = self.dominadores();
        let arista = |s: &Self, p: usize, b: usize| match s.b[p].fin {
            FinB::Rama { c, si, no } if si != no => Some((c, si == b)),
            _ => None,
        };
        // Lo que se sabe al entrar en `b`: lo decidido en las aristas por las que se pasa siempre.
        let sabe = |s: &Self, mut b: usize| {
            let mut v: Sabido = FxHashMap::default();
            loop {
                if let ([p], true) = (&s.b[b].pred[..], v.len() < 200) {
                    if let Some((c, x)) = arista(s, *p, b) { s.anota(&mut v, c, x) }
                }
                if dom[b] == b { return v }
                b = dom[b];
            }
        };
        let (mut cambia, mut queda) = (false, 200_000);
        for b in 0..self.b.len() {
            let v = sabe(self, b);
            let mut memo = FxHashMap::default();
            let (mut ef, mut fin) = (std::mem::take(&mut self.b[b].ef), self.b[b].fin.clone());
            for r in ef.iter_mut().flat_map(|e| e.1.raices()).chain(fin.raices()) {
                let x = self.sabiendo(*r, &v, &mut memo, &mut queda, 0);
                cambia |= x != *r;
                *r = x;
            }
            (self.b[b].ef, self.b[b].fin) = (ef, fin);
        }
        let mut ps: Vec<u32> = self.phis.keys().copied().collect();
        ps.sort_unstable();
        for p in ps {
            let b = self.phis[&p].b;
            for k in 0..self.phis[&p].args.len() {
                let (q, i) = (self.b[b].pred[k], self.phis[&p].args[k]);
                let mut v = sabe(self, q);
                if let Some((c, x)) = arista(self, q, b) { self.anota(&mut v, c, x) }
                let x = self.sabiendo(i, &v, &mut FxHashMap::default(), &mut queda, 0);
                cambia |= x != i;
                self.phis.get_mut(&p).expect("phi").args[k] = x;
            }
        }
        cambia
    }
    fn anota(&self, v: &mut Sabido, c: Id, x: bool) {
        v.entry(c).or_insert(x);
        if let Nodo::Un(U::Not, z) = self.g.n(c) { v.entry(z).or_insert(!x); }
    }
    /// `raiz` cuando se sabe `v`. Dentro de cada rama de una elección se sabe además su condición, hasta `prof` 3.
    fn sabiendo(&mut self, raiz: Id, v: &Sabido, memo: &mut FxHashMap<Id, Id>, queda: &mut u32, prof: u8) -> Id {
        let mut pila = vec![raiz];
        while let Some(&i) = pila.last() {
            if memo.contains_key(&i) { pila.pop(); continue }
            if *queda == 0 { return raiz }
            *queda -= 1;
            let (nodo, w) = (self.g.n(i), self.g.w(i));
            let sabe = |c: Id| v.get(&c).copied().or_else(|| if let Nodo::Un(U::Not, z) = self.g.n(c) { v.get(&z).map(|x| !x) } else { None });
            let elegido = if let Nodo::Si(c, a, b) = nodo { sabe(c).map(|x| if x { a } else { b }) } else { None };
            let antes = pila.len();
            match elegido {
                Some(x) => if !memo.contains_key(&x) { pila.push(x) },
                None => cada_hijo(nodo, |h| if !memo.contains_key(&h) { pila.push(h) }),
            }
            if pila.len() > antes { continue }
            let m = |x: Id| memo[&x];
            let nuevo = match nodo {
                _ if elegido.is_some() => m(elegido.unwrap_or(i)),
                _ if { let mut igual = true; cada_hijo(nodo, |h| igual &= m(h) == h); igual } => i,
                Nodo::Un(op, a) => crate::simple::un(&mut self.g, op, m(a), w),
                Nodo::Bin(op, a, b) => crate::simple::bin(&mut self.g, op, m(a), m(b)),
                Nodo::Si(c, a, b) => crate::simple::si(&mut self.g, m(c), m(a), m(b)),
                _ => i,
            };
            let nuevo = match self.g.n(nuevo) {
                Nodo::Si(c, a, b) if prof < 3 => {
                    let [a, b] = [(a, true), (b, false)].map(|(i, x)| {
                        let mut v = FxHashMap::default();
                        self.anota(&mut v, c, x);
                        self.sabiendo(i, &v, &mut FxHashMap::default(), queda, prof + 1)
                    });
                    crate::simple::si(&mut self.g, c, a, b)
                }
                _ => nuevo,
            };
            memo.insert(i, nuevo);
        }
        memo[&raiz]
    }
    /// Phi que siempre valen lo mismo que otro valor, aunque formen ciclos entre ellas.
    fn copias(&self, sub: &mut FxHashMap<Nodo, Id>) {
        let mut ps: Vec<(usize, u32)> = self.phis.iter().map(|(p, f)| (f.b, *p)).collect();
        let mut n = vec![0; self.b.len()];
        self.rpo().into_iter().enumerate().for_each(|(k, b)| n[b] = k);
        ps.sort_unstable_by_key(|x| (n[x.0], x.1));
        // Ausente: aún sin información. `None`: valor propio.
        let mut val: FxHashMap<u32, Option<Id>> = FxHashMap::default();
        loop {
            let mut cambia = false;
            for (_, p) in &ps {
                if val.get(p) == Some(&None) {
                    continue;
                }
                let mut v: Option<Id> = None;
                let mut varios = false;
                for a in &self.phis[p].args {
                    let x = match self.g.n(*a) {
                        Nodo::Phi(q) => match val.get(&q) {
                            None => continue,
                            Some(None) => *a,
                            Some(Some(x)) => *x,
                        },
                        _ => *a,
                    };
                    varios |= v.is_some_and(|v| v != x);
                    v = Some(x);
                }
                let nuevo = match (v, varios) {
                    (None, _) => continue,
                    (_, true) => None,
                    (Some(x), _) => Some(x),
                };
                // Solo se baja en la retícula: de un valor a otro distinto es valor propio.
                let nuevo = match val.get(p) { Some(Some(x)) if Some(*x) != nuevo => None, _ => nuevo };
                if val.get(p) != Some(&nuevo) {
                    val.insert(*p, nuevo);
                    cambia = true;
                }
            }
            if !cambia {
                break;
            }
        }
        sub.extend(val.into_iter().filter_map(|(p, v)| Some((Nodo::Phi(p), v?))));
    }
    /// Bits bajos que alguien necesita de cada valor.
    fn demanda(&self) -> FxHashMap<Id, u8> {
        let mut pide: FxHashMap<Id, u8> = FxHashMap::default();
        let mut pend: Vec<(Id, u8)> = vec![];
        for b in &self.b {
            pend.extend(b.ef.iter().flat_map(|e| e.1.usa()).chain(b.fin.usa()).map(|i| (i, self.g.w(i))));
        }
        while let Some((i, n)) = pend.pop() {
            let v = pide.entry(i).or_insert(0);
            if *v >= n {
                continue;
            }
            *v = n;
            match self.g.n(i) {
                Nodo::Un(U::Trunc | U::Zext | U::Sext, a) => {
                    let ext = matches!(self.g.n(i), Nodo::Un(U::Sext, _)) && n > self.g.w(a);
                    pend.push((a, if ext { self.g.w(a) } else { n.min(self.g.w(a)) }));
                }
                Nodo::Un(U::Not | U::Neg, a) => pend.push((a, n)),
                Nodo::Bin(B::And, a, k) if self.g.constante(k).is_some() => {
                    let m = 64 - self.g.constante(k).unwrap().leading_zeros() as u8;
                    // Si la máscara borra todo lo que se pide, el valor no importa.
                    if self.g.constante(k).unwrap() & masc(n) != 0 {
                        pend.push((a, n.min(m)));
                    }
                    pend.push((k, n));
                }
                Nodo::Bin(B::Add | B::Sub | B::Mul | B::And | B::Or | B::Xor, a, b) => pend.extend([(a, n), (b, n)]),
                Nodo::Bin(B::Shl, a, k) if self.g.constante(k).is_some() => pend.extend([(a, n), (k, self.g.w(k))]),
                Nodo::Si(c, a, b) => pend.extend([(c, 1), (a, n), (b, n)]),
                Nodo::Phi(p) => pend.extend(self.phis[&p].args.iter().map(|a| (*a, n))),
                x => cada_hijo(x, |h| pend.push((h, self.g.w(h)))),
            }
        }
        pide
    }
    /// Reduce las phi a los bits que de verdad llevan información.
    fn estrechar(&mut self, sub: &mut FxHashMap<Nodo, Id>) -> bool {
        let pide = self.demanda();
        // Mayor conjunto de phi cuyos bits altos son siempre cero, o copia del signo.
        let mut nodo: FxHashMap<u32, Id> = FxHashMap::default();
        for i in 0..self.g.tam() as u32 {
            if let Nodo::Phi(p) = self.g.n(Id(i)) {
                nodo.insert(p, Id(i));
            }
        }
        let mut cambios: BTreeMap<u32, (U, u8)> = BTreeMap::new();
        for (p, i) in &nodo {
            let n = pide.get(i).copied().unwrap_or(0).max(1);
            let n = if n == 1 { 1 } else { n.next_power_of_two().max(8) };
            if self.phis.contains_key(p) && n < self.g.w(*i) {
                cambios.insert(*p, (U::Zext, n));
            }
        }
        for op in [U::Zext, U::Sext] {
            for w in [1u8, 8, 16, 32] {
                let mut c: BTreeSet<u32> = nodo.iter().filter(|(p, i)| self.phis.contains_key(p) && self.g.w(**i) > w && !cambios.contains_key(p)).map(|x| *x.0).collect();
                loop {
                    let fuera: Vec<u32> = c.iter().copied().filter(|p| {
                        let mut real = false;
                        !self.phis[p].args.iter().all(|a| match self.g.n(*a) {
                            Nodo::Const(k) => if op == U::Zext { k <= masc(w) } else { signo(k, self.g.w(*a)) == signo(k & masc(w), w) },
                            Nodo::Un(o, x) => { real = true; o == op && self.g.w(x) <= w }
                            Nodo::Phi(q) => c.contains(&q),
                            Nodo::Indef(_) => true,
                            _ => false,
                        }) || (!real && w < 32)
                    }).collect();
                    if fuera.is_empty() {
                        break;
                    }
                    fuera.iter().for_each(|p| { c.remove(p); });
                }
                cambios.extend(c.into_iter().map(|p| (p, (op, w))));
            }
        }
        for (p, (op, w)) in &cambios {
            let q = self.n_phi;
            self.n_phi += 1;
            let f = self.phis[p].clone();
            let args = f.args.iter().map(|a| self.g.un(U::Trunc, *a, *w)).collect();
            self.phis.insert(q, Phi { b: f.b, args });
            let v = self.g.crudo(Nodo::Phi(q), *w);
            let v = self.g.un(*op, v, self.g.w(nodo[p]));
            sub.insert(Nodo::Phi(*p), v);
        }
        !cambios.is_empty()
    }
    /// Temporales y phi que usa algún efecto con consecuencias.
    fn usados(&self) -> FxHashSet<Nodo> {
        self.usados_con(&|e| e.usa(), &|f| f.usa())
    }
    /// Hojas a las que se llega desde lo que `usa` dice que necesita cada efecto, y desde los finales de bloque.
    fn usados_con(&self, usa: &dyn Fn(&Ef) -> Vec<Id>, usa_fin: &dyn Fn(&FinB) -> Vec<Id>) -> FxHashSet<Nodo> {
        self.usados_por(usa, usa_fin, &|_| true)
    }
    /// Lo mismo, y de lo que llega a cada unión de caminos, solo lo que diga `une`.
    fn usados_por(&self, usa: &dyn Fn(&Ef) -> Vec<Id>, usa_fin: &dyn Fn(&FinB) -> Vec<Id>, une: &dyn Fn(Id) -> bool) -> FxHashSet<Nodo> {
        let mut def: FxHashMap<u32, (usize, usize)> = FxHashMap::default();
        let mut pend: Vec<Id> = vec![];
        for (i, b) in self.b.iter().enumerate() {
            for (k, (_, e)) in b.ef.iter().enumerate() {
                match e {
                    Ef::Leer { t, .. } => { def.insert(*t, (i, k)); }
                    Ef::Dividir { q, r, .. } => { def.insert(*q, (i, k)); def.insert(*r, (i, k)); }
                    _ => pend.extend(usa(e)),
                }
            }
            pend.extend(usa_fin(&b.fin));
        }
        let mut visto = vec![false; self.g.tam()];
        let mut hojas = FxHashSet::default();
        while let Some(i) = pend.pop() {
            if std::mem::replace(&mut visto[i.0 as usize], true) {
                continue;
            }
            let n = self.g.n(i);
            cada_hijo(n, |h| pend.push(h));
            match n {
                Nodo::Tmp(t) => {
                    if hojas.insert(n) {
                        if let Some((b, k)) = def.get(&t) {
                            pend.extend(self.b[*b].ef[*k].1.usa());
                        }
                    }
                }
                Nodo::Phi(p) => {
                    if hojas.insert(n) {
                        pend.extend(self.phis[&p].args.iter().filter(|a| une(**a)));
                    }
                }
                Nodo::Reg(_) | Nodo::Indef(_) => {
                    hojas.insert(n);
                }
                _ => {}
            }
        }
        hojas
    }
    fn es_canario(&self, dir: Id) -> bool {
        let sin = |i: Id, op: U| match self.g.n(i) { Nodo::Un(o, x) if o == op => x, _ => i };
        let Some((r, d)) = self.conv.canario else { return false };
        matches!(self.g.n(sin(dir, U::Zext)), Nodo::Bin(B::Add, s, k) if self.g.constante(k) == Some(d) && self.g.n(sin(s, U::Trunc)) == Nodo::Reg(r))
    }
    /// Registro cuyo valor de entrada es este, entero o su mitad baja en 32 bits.
    fn entrada(&self, i: Id) -> Option<Reg> {
        match self.g.n(i) {
            Nodo::Reg(r) => Some(r),
            Nodo::Un(U::Trunc, x) if self.conv.ptr == 32 && self.g.w(i) == 32 => match self.g.n(x) { Nodo::Reg(r) => Some(r), _ => None },
            _ => None,
        }
    }
    /// ¿Es la pila de entrada más una constante, aunque la phi que une los caminos aún no se haya resuelto?
    fn es_marco(&self, i: Id) -> bool {
        let (mut pend, mut visto) = (vec![i], FxHashSet::default());
        while let Some(i) = pend.pop() {
            if !visto.insert(i) {
                continue;
            }
            match self.g.n(i) {
                Nodo::Reg(r) if r == self.conv.sp => {}
                Nodo::Un(U::Zext | U::Trunc, x) if self.conv.ptr == 32 && self.g.w(i).min(self.g.w(x)) == 32 => pend.push(x),
                Nodo::Bin(B::Add, a, b) if self.g.constante(b).is_some() => pend.push(a),
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                _ => return false,
            }
        }
        true
    }
    /// Donde un `float` va con los 32 bits altos a uno, quita las comprobaciones de esa marca que siempre se cumplen: en
    /// las phi que solo reciben valores marcados y en los parámetros que solo se usan como `float`.
    fn desencajar(&mut self) {
        if !self.conv.encajado {
            return;
        }
        // Quién usa cada valor fuera de las comprobaciones y de los recortes a 32 bits.
        let mut otros: FxHashSet<Id> = FxHashSet::default();
        let mut cortos: FxHashSet<Id> = FxHashSet::default();
        let mut altas: FxHashMap<Id, Id> = FxHashMap::default();
        for b in &self.b {
            otros.extend(b.ef.iter().flat_map(|e| e.1.usa()));
            if !matches!(b.fin, FinB::Retorna { .. }) {
                otros.extend(b.fin.usa());
            }
        }
        for i in (0..self.g.tam() as u32).map(Id) {
            match self.g.n(i) {
                Nodo::Un(U::Trunc, x) if self.g.w(i) <= 32 => { cortos.insert(x); }
                // La mitad alta solo puede servir para comprobar la marca.
                Nodo::Bin(B::Shr, x, k) if self.g.constante(k) == Some(32) => { altas.insert(i, x); }
                Nodo::Bin(B::Eq, x, k) if self.g.constante(k) == Some(0xffff_ffff) && matches!(self.g.n(x), Nodo::Bin(B::Shr, ..)) => {}
                n => otros.extend(hijos(n)),
            }
        }
        otros.extend(altas.iter().filter(|x| otros.contains(x.0)).map(|x| *x.1).collect::<Vec<_>>());
        // Una phi pasa el valor: si ella se usa de otra forma, también sus argumentos.
        loop {
            let n = otros.len();
            for i in (0..self.g.tam() as u32).map(Id) {
                if let (Nodo::Phi(p), true) = (self.g.n(i), otros.contains(&i)) {
                    otros.extend(self.phis.get(&p).into_iter().flat_map(|f| f.args.iter().copied()));
                }
            }
            if n == otros.len() {
                break;
            }
        }
        for f in self.phis.values() {
            cortos.extend(&f.args);
        }
        // El valor nuevo contiene al registro: se pasa por un temporal.
        let (mut sub, mut vuelta): (FxHashMap<Nodo, Id>, Vec<(u32, Reg)>) = Default::default();
        for r in self.conv.flotantes {
            let v = self.g.reg(*r);
            if cortos.contains(&v) && !otros.contains(&v) {
                let (t, x) = self.g.tmp(64);
                sub.insert(Nodo::Reg(*r), encaja(&mut self.g, x));
                vuelta.push((t, *r));
            }
        }
        if !sub.is_empty() {
            self.rehacer(&sub);
            let sub = vuelta.into_iter().map(|(t, r)| (Nodo::Tmp(t), self.g.reg(r))).collect();
            self.rehacer(&sub);
        }
        let mut c: BTreeSet<u32> = self.phis.keys().copied().collect();
        loop {
            let fuera: Vec<u32> = c.iter().copied().filter(|p| {
                let mut real = false;
                !self.phis[p].args.iter().all(|a| match self.g.n(*a) {
                    Nodo::Phi(q) => c.contains(&q),
                    Nodo::Indef(_) => self.g.w(*a) == 64,
                    _ => encajado(&self.g, *a).is_some_and(|_| { real = true; true }),
                }) || (!real && !self.phis[p].args.iter().any(|a| matches!(self.g.n(*a), Nodo::Phi(q) if q != *p)))
            }).collect();
            if fuera.is_empty() {
                break;
            }
            fuera.iter().for_each(|p| { c.remove(p); });
        }
        let mut sub: FxHashMap<Nodo, Id> = FxHashMap::default();
        for p in c {
            let q = self.n_phi;
            self.n_phi += 1;
            let f = self.phis[&p].clone();
            let args = f.args.iter().map(|a| self.g.un(U::Trunc, *a, 32)).collect();
            self.phis.insert(q, Phi { b: f.b, args });
            let v = self.g.crudo(Nodo::Phi(q), 32);
            let v = self.g.un(U::Zext, v, 64);
            sub.insert(Nodo::Phi(p), encaja(&mut self.g, v));
        }
        if !sub.is_empty() {
            self.rehacer(&sub);
        }
    }
    /// En SPARC dos `float` comparten registro: una phi de la que solo se usan las mitades se parte en dos.
    fn partir_mitades(&mut self) {
        if !self.conv.real_alto() {
            return;
        }
        let entero = |s: &Self, k: Id, v: u64| s.g.constante(k) == Some(v);
        let mut otros: FxHashSet<Id> = FxHashSet::default();
        for b in &self.b {
            otros.extend(b.ef.iter().flat_map(|e| e.1.usa()));
            if !matches!(b.fin, FinB::Retorna { .. }) {
                otros.extend(b.fin.usa());
            }
        }
        let mut nodo: BTreeMap<u32, Id> = BTreeMap::new();
        for i in (0..self.g.tam() as u32).map(Id) {
            match self.g.n(i) {
                Nodo::Phi(p) => if self.g.w(i) == 64 && self.phis.contains_key(&p) { nodo.insert(p, i); }
                Nodo::Un(U::Trunc, _) if self.g.w(i) <= 32 => {}
                Nodo::Bin(B::Shr, _, k) if entero(self, k, 32) => {}
                Nodo::Bin(B::And, _, k) if entero(self, k, 0xffff_ffff) => {}
                n => otros.extend(hijos(n)),
            }
        }
        // Una phi pasa el valor: si ella se usa entera, también sus argumentos.
        let mut pend: Vec<u32> = nodo.iter().filter(|x| otros.contains(x.1)).map(|x| *x.0).collect();
        let mut enteras: FxHashSet<u32> = pend.iter().copied().collect();
        while let Some(p) = pend.pop() {
            for a in &self.phis[&p].args {
                if let Nodo::Phi(q) = self.g.n(*a) {
                    if self.phis.contains_key(&q) && enteras.insert(q) { pend.push(q) }
                }
            }
        }
        let partido = |s: &Self, i: Id| matches!(s.g.n(i), Nodo::Bin(B::Or, a, b) if [a, b].iter().any(|x| matches!(s.g.n(*x), Nodo::Bin(B::Shl, _, k) if entero(s, k, 32))));
        let mut c: BTreeSet<u32> = nodo.keys().copied().filter(|p| !enteras.contains(p) && self.phis[p].args.iter().any(|a| partido(self, *a))).collect();
        // Y las que reciben o dan su valor a una de esas.
        loop {
            let mas: Vec<u32> = nodo.keys().copied().filter(|p| !c.contains(p) && !enteras.contains(p) && self.phis[p].args.iter().any(|a| matches!(self.g.n(*a), Nodo::Phi(q) if c.contains(&q)))).collect();
            if mas.is_empty() {
                break;
            }
            c.extend(mas);
        }
        let mut sub: FxHashMap<Nodo, Id> = FxHashMap::default();
        let k = self.g.k(32, 64);
        for p in c {
            let f = self.phis[&p].clone();
            let mitades = [false, true].map(|alta| {
                let args = f.args.iter().map(|a| {
                    let a = if alta { self.g.bin(B::Shr, *a, k) } else { *a };
                    self.g.un(U::Trunc, a, 32)
                }).collect();
                let q = self.n_phi;
                self.n_phi += 1;
                self.phis.insert(q, Phi { b: f.b, args });
                let v = self.g.crudo(Nodo::Phi(q), 32);
                self.g.un(U::Zext, v, 64)
            });
            let alta = self.g.bin(B::Shl, mitades[1], k);
            sub.insert(Nodo::Phi(p), self.g.bin(B::Or, mitades[0], alta));
        }
        if !sub.is_empty() {
            self.rehacer(&sub);
        }
    }
    fn quitar_muertos(&mut self) -> bool {
        let u = self.usados();
        let mut cambio = false;
        // Lo que restaura registros que ya nadie lee sigue siendo un acceso conocido al marco.
        let marco: Vec<u64> = self.b.iter().flat_map(|b| &b.ef).filter_map(|(i, e)| match e {
            Ef::Leer { t, dir, .. } if !u.contains(&Nodo::Tmp(*t)) && self.es_marco(*dir) => Some(*i),
            _ => None,
        }).collect();
        self.directas.extend(marco);
        for b in &mut self.b {
            let n = b.ef.len();
            b.ef.retain(|(_, e)| match e {
                Ef::Leer { t, .. } => u.contains(&Nodo::Tmp(*t)),
                Ef::Dividir { q, r, .. } => u.contains(&Nodo::Tmp(*q)) || u.contains(&Nodo::Tmp(*r)),
                _ => true,
            });
            cambio |= n != b.ef.len();
        }
        let n = self.phis.len();
        self.phis.retain(|p, _| u.contains(&Nodo::Phi(*p)));
        cambio || n != self.phis.len()
    }

    /// ¿El valor es un resto sin significado, o el registro tal como entró?
    fn basura(&self, i: Id, propio: Option<Reg>, visto: &mut FxHashSet<Id>) -> bool {
        if !visto.insert(i) {
            return false;
        }
        // El mismo `float` con la marca puesta es el mismo valor.
        if let (true, Some(x)) = (self.conv.encajado, encajado(&self.g, i)) {
            if let Nodo::Un(U::Trunc, y) = self.g.n(x) {
                return self.basura(y, propio, visto);
            }
        }
        // Un `float` en medio registro: que la otra mitad sea un resto no lo hace serlo.
        if let (true, Nodo::Bin(B::Or, a, b)) = (propio.is_some() && propio == self.conv.flot && (self.conv.real_bajo() || self.conv.real_alto()), self.g.n(i)) {
            let alta = |i: Id| matches!(self.g.n(i), Nodo::Bin(B::Shl, _, k) if self.g.constante(k) == Some(32));
            if let Some((alta, baja)) = if alta(a) { Some((a, b)) } else if alta(b) { Some((b, a)) } else { None } {
                return self.basura(if self.conv.real_alto() { alta } else { baja }, None, visto);
            }
        }
        match self.g.n(i) {
            Nodo::Indef(_) => true,
            Nodo::Tmp(t) => self.restos.contains(&t) || propio.is_some() && self.inciertos.contains(&t),
            // El valor que vigila la pila se deja en un registro al comprobarlo: no es de nadie.
            Nodo::Reg(r) => Some(r) == propio || r == Reg::CANARIO,
            // Una variable de la pila que por algún camino no se ha escrito: si por otro sí, lo que se lee es la variable.
            Nodo::Phi(p) => {
                let sin = |a: Id| self.sin_escribir.contains(&self.g.n(a));
                let args = &self.phis[&p].args;
                if args.iter().any(|a| sin(*a)) && !self.algo_escrito(i) { return true }
                args.iter().any(|a| !sin(*a) && self.basura(*a, propio, visto))
            }
            // Parte alta que se conserva al escribir un registro de 8 o 16 bits.
            Nodo::Bin(B::And, _, m) if self.g.constante(m).is_some_and(|m| m == !0xff || m == !0xffff) => false,
            Nodo::Un(U::Zext | U::Trunc, x) if self.conv.ptr == 32 => self.basura(x, propio, visto),
            // `bsr` y `bsf` dejan el destino como estaba si el origen es 0. Quien los usa sin mirarlo da por hecho que no lo
            // es: el valor es el que calculan, no un resto.
            Nodo::Si(c, x, y) if self.cuenta_ceros(x) != self.cuenta_ceros(y) => {
                let z = if self.cuenta_ceros(x) { x } else { y };
                self.basura(c, None, visto) || self.basura(z, None, visto)
            }
            n => hijos(n).into_iter().any(|h| self.basura(h, None, visto)),
        }
    }
    /// ¿Llega a esta phi algo distinto de una variable sin escribir?
    fn algo_escrito(&self, i: Id) -> bool {
        let (mut pend, mut visto) = (vec![i], FxHashSet::default());
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                Nodo::Indef(_) => {}
                _ => return true,
            }
        }
        false
    }
    /// ¿Lee alguien, después de ese bloque, el registro de retorno de los enteros, o el segundo, tal como lo deja?
    fn se_lee(&self, b: usize, segundo: bool) -> bool {
        let (mut pend, mut visto) = (sucesores(&self.b[b].fin), FxHashSet::default());
        while let Some(b) = pend.pop() {
            if !visto.insert(b) { continue }
            if self.b[b].antes[segundo as usize] { return true }
            if self.b[b].toca[2 * segundo as usize] == 0 { pend.extend(sucesores(&self.b[b].fin)) }
        }
        false
    }
    /// ¿Se pone en el registro de retorno de los enteros, o en el segundo, por algún camino, un valor que ya no lee nadie? Un
    /// compilador no escribe lo que no hace falta: es para devolverlo.
    fn a_proposito(&self, segundo: bool) -> bool {
        let r = if segundo { self.conv.seg } else { self.conv.ent };
        let (mut pend, mut visto) = (vec![], FxHashSet::default());
        for (b, q) in self.b.iter().enumerate() {
            if let FinB::Retorna { ent, seg, .. } = q.fin {
                // Lo puesto tiene que valer algo: reponer lo que había al entrar no cuenta.
                if self.trae_algo(if segundo { seg } else { ent }, Some(r)) { pend.push(b) }
            }
        }
        while let Some(b) = pend.pop() {
            if !visto.insert(b) { continue }
            match self.b[b].toca[2 * segundo as usize] {
                0 => pend.extend(&self.b[b].pred),
                // Si por otro camino se lee, se puso para eso.
                ESCRITO if self.b[b].puesto[segundo as usize] && !self.se_lee(b, segundo) => return true,
                _ => {}
            }
        }
        false
    }
    /// ¿Por cada camino es una constante o si se cumple una condición? Eso no queda en un registro por casualidad.
    fn elegido(&self, i: Id) -> bool {
        let (mut pend, mut visto, mut fija) = (vec![i], FxHashSet::default(), false);
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                Nodo::Const(_) => fija = true,
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                Nodo::Un(U::Zext, x) if self.g.w(x) == 1 => fija = true,
                // Poner o quitar un bit. Una suma no: podría ser la cuenta de un bucle.
                Nodo::Bin(B::Or | B::And | B::Xor | B::Shl, x, k) if self.g.constante(k).is_some() => pend.push(x),
                _ if self.g.w(i) == 1 => {}
                Nodo::Un(U::Zext | U::Sext | U::Trunc, x) => pend.push(x),
                Nodo::Si(_, a, b) => pend.extend([a, b]),
                _ => return false,
            }
        }
        fija
    }
    /// ¿Es una cuenta de ceros, como mucho ajustada con una constante?
    fn cuenta_ceros(&self, mut i: Id) -> bool {
        loop {
            i = match self.g.n(i) {
                Nodo::Un(U::Clz | U::Ctz, _) => return true,
                Nodo::Un(U::Zext | U::Sext | U::Trunc, x) => x,
                Nodo::Bin(B::Add | B::Sub | B::Xor, x, k) if self.g.constante(k).is_some() => x,
                Nodo::Bin(B::Add | B::Sub | B::Xor, k, x) if self.g.constante(k).is_some() => x,
                _ => return false,
            }
        }
    }
    /// Cómo puede estar al final de cada bloque el registro de retorno `k` (0, el entero; 1, el real) si vale lo que al entrar.
    fn repuesto(&self, k: usize) -> Vec<u8> {
        let mut sal = vec![0u8; self.b.len()];
        let mut pend: Vec<usize> = (0..self.b.len()).rev().collect();
        while let Some(b) = pend.pop() {
            let q = &self.b[b];
            let en = q.pred.iter().fold(if b == 0 { INTACTO } else { 0 }, |x, p| x | sal[*p]);
            let n = match q.toca[k] {
                _ if en == 0 => 0,
                0 => en,
                ESCRITO => REPUESTO,
                x if x & ESCRITO != 0 => USADO,
                _ => en & INTACTO | if en & !INTACTO != 0 { USADO } else { 0 },
            };
            if n != sal[b] {
                sal[b] = n;
                pend.extend(sucesores(&q.fin));
            }
        }
        sal
    }
    /// De lo que hay en un registro de retorno al volver: si por algún camino es un resto, y en qué estado (`repuesto`) llega
    /// cuando es lo que traía al entrar.
    fn propio(&self, i: Id, b: usize, r: Reg, est: &[u8], visto: &mut FxHashSet<(Id, usize)>) -> (bool, u8) {
        if !visto.insert((i, b)) {
            return (false, 0);
        }
        match self.g.n(i) {
            Nodo::Reg(q) if q == r => (false, est[b].max(INTACTO)),
            Nodo::Phi(p) => {
                let p = &self.phis[&p];
                p.args.iter().zip(&self.b[p.b].pred).fold((false, 0), |x, (a, q)| {
                    let y = self.propio(*a, *q, r, est, visto);
                    // Con que un camino solo lo deje donde estaba, no basta con que otro lo reponga.
                    (x.0 | y.0, x.1 | y.1)
                })
            }
            Nodo::Un(U::Zext | U::Trunc, x) if self.conv.ptr == 32 => self.propio(x, b, r, est, visto),
            _ => (self.basura(i, Some(r), &mut FxHashSet::default()), 0),
        }
    }
    /// Funciones que no devuelven nada ni tocan un registro de retorno: aquellas tras las que se vuelve y tras las que se lee.
    fn intactas(&self) -> (Vec<u64>, Vec<u64>) {
        let (mut pasa, mut lee) = (FxHashSet::default(), FxHashSet::default());
        for k in 0..2 {
            let mut en = vec![FxHashSet::default(); self.b.len()];
            let sale = |b: &Blq, en: &FxHashSet<u64>| match b.tras[k].ultima {
                Some(d) => FxHashSet::from_iter([d]),
                None if b.toca[k] & ESCRITO != 0 => FxHashSet::default(),
                None => en.clone(),
            };
            let mut pend: Vec<usize> = (0..self.b.len()).filter(|b| self.b[*b].tras[k].ultima.is_some()).collect();
            while let Some(b) = pend.pop() {
                let v = sale(&self.b[b], &en[b]);
                for x in sucesores(&self.b[b].fin) {
                    let n = en[x].len();
                    en[x].extend(&v);
                    if en[x].len() > n { pend.push(x) }
                }
            }
            for (b, en) in self.b.iter().zip(&en) {
                lee.extend(&b.tras[k].leidas);
                if b.tras[k].antes { lee.extend(en) }
                if matches!(b.fin, FinB::Retorna { .. }) { pasa.extend(sale(b, en)) }
            }
        }
        let ordena = |v: FxHashSet<u64>| { let mut v: Vec<u64> = v.into_iter().collect(); v.sort_unstable(); v };
        (ordena(pasa), ordena(lee))
    }
    /// Funciones cuyo resultado, valga lo que valga, sigue en un registro de retorno al volver.
    fn deja_pasar(&self) -> Vec<u64> {
        let mut de: FxHashMap<u32, u64> = FxHashMap::default();
        for (_, e) in self.b.iter().flat_map(|b| &b.ef) {
            if let Ef::Llamar { a: Objetivo::Directo(d), t, flot, .. } = e { de.extend([(*t, *d), (*flot, *d)]) }
        }
        let (mut v, mut visto) = (vec![], FxHashSet::default());
        let mut pend: Vec<Id> = self.b.iter().flat_map(|b| if let FinB::Retorna { ent, flot, .. } = b.fin { vec![ent, flot] } else { vec![] }).collect();
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                Nodo::Tmp(t) => v.extend(de.get(&t)),
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                Nodo::Un(U::Zext | U::Sext | U::Trunc, x) => pend.push(x),
                _ => {}
            }
        }
        v.sort_unstable();
        v.dedup();
        v
    }
    /// ¿Es, por algún camino, el registro tal como lo dejó una llamada que no devuelve nada en él?
    fn pasa_resto(&self, i: Id) -> bool {
        let (mut pend, mut visto) = (vec![i], FxHashSet::default());
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                Nodo::Tmp(t) if self.no_devueltos.contains(&t) => return true,
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                _ => {}
            }
        }
        false
    }
    /// ¿Deja en el registro de los reales lo que dejó ahí otra función del programa, aunque su firma no lo dé? Solo si el de
    /// los enteros no trae nada propio: viene de la misma llamada, es ese mismo real o es una constante, como el 0 que queda
    /// al comprobar el canario.
    fn deja_real(&self, ent: Id, flot: Id) -> Vec<u64> {
        let suyos: FxHashMap<u32, (u32, u64)> = self.b.iter().flat_map(|b| &b.ef).filter_map(|(_, e)| if let Ef::Llamar { a: Objetivo::Directo(d), t, flot, .. } = e { Some((*flot, (*t, *d))) } else { None }).collect();
        let llegan = |i: Id| {
            let (mut pend, mut visto, mut v, mut otros) = (vec![i], FxHashSet::default(), FxHashSet::default(), false);
            while let Some(i) = pend.pop() {
                match self.g.n(i) {
                    _ if !visto.insert(i) => {}
                    Nodo::Tmp(t) => { v.insert(t); }
                    Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                    Nodo::Un(U::Zext | U::Sext | U::Trunc, x) => pend.push(x),
                    Nodo::Const(_) => {}
                    _ => otros = true,
                }
            }
            (v, otros)
        };
        let ((e, otros), (f, _)) = (llegan(ent), llegan(flot));
        if otros || !e.iter().all(|x| f.contains(x) || f.iter().any(|y| suyos.get(y).is_some_and(|y| y.0 == *x))) { return vec![] }
        f.iter().filter_map(|x| Some(suyos.get(x)?.1)).collect()
    }
    /// ¿Queda en el registro de los reales, al volver por algún camino, lo que dejó una llamada que no devuelve un real?
    /// Si el registro de los enteros viene de la misma llamada, no prueba nada: devuelve lo que devuelva ella, sea lo que sea.
    /// Con `estricto`, también cuenta: es lo que dice la firma de esa llamada.
    fn pisa_real(&self, estricto: bool) -> bool {
        let m68k = self.conv.copia_ent().is_some();
        let ajenos: FxHashMap<u32, u32> = self.b.iter().flat_map(|b| &b.ef).filter_map(|e| match &e.1 {
            Ef::Llamar { t, flot, st, firma: Some(Firma { ret: Ret::Entero(_) | Ret::Par | Ret::Nada, .. }), .. } => Some((if m68k { st[0] } else { *flot }, *t)),
            _ => None,
        }).collect();
        let llegan = |i: Id| {
            let (mut pend, mut visto, mut v) = (vec![i], FxHashSet::default(), FxHashSet::default());
            while let Some(i) = pend.pop() {
                match self.g.n(i) {
                    _ if !visto.insert(i) => {}
                    Nodo::Tmp(t) => { v.insert(t); }
                    Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                    Nodo::Un(U::Zext | U::Sext | U::Trunc, x) => pend.push(x),
                    _ => {}
                }
            }
            v
        };
        !ajenos.is_empty() && self.b.iter().any(|b| matches!(b.fin, FinB::Retorna { ent, flot, st, .. } if {
            let e = llegan(ent);
            llegan(if m68k { st[0] } else { flot }).iter().any(|f| ajenos.get(f).is_some_and(|t| estricto || !e.contains(t)))
        }))
    }
    /// ¿Llega algún valor de verdad por alguno de los caminos? Que otro devuelva el parámetro que ya estaba en ese
    /// registro no lo desmiente: así acaba `return n > 0 ? leer() : por_defecto`.
    fn trae_algo(&self, i: Id, r: Option<Reg>) -> bool {
        let (mut pend, mut visto) = (vec![i], FxHashSet::default());
        while let Some(i) = pend.pop() {
            if visto.insert(i) {
                match self.g.n(i) {
                    Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                    // Al leer la variable de la pila se amplía o se recorta: los caminos se siguen viendo por separado. En el
                    // segundo registro no: ahí lo que queda por un camino suele ser de otra cuenta.
                    Nodo::Un(U::Zext | U::Sext | U::Trunc, x) if r == Some(self.conv.ent) => pend.push(x),
                    _ if r == Some(self.conv.seg) && self.a_medias(i, self.conv.seg) => {}
                    _ if !self.basura(i, r, &mut FxHashSet::default()) => return true,
                    _ => {}
                }
            }
        }
        false
    }
    /// En 32 bits, el segundo registro con un byte escrito encima de un resto es un borrador (`setg dl`), y no media respuesta.
    fn a_medias(&self, i: Id, r: Reg) -> bool {
        let Nodo::Bin(B::Or, a, b) = self.g.n(i) else { return false };
        self.conv.ptr == 32 && [a, b].into_iter().any(|x| match self.g.n(x) {
            Nodo::Bin(B::And, x, m) if self.g.constante(m).is_some_and(|m| [0xff, 0xffff, 0xff00].contains(&(!m & 0xffff_ffff))) => self.basura(x, Some(r), &mut FxHashSet::default()) || self.a_medias(x, r),
            _ => self.a_medias(x, r),
        })
    }
    /// Si solo se fijó la parte baja del registro, lo de arriba es un resto: queda la parte baja.
    fn util(&mut self, i: Id, r: Reg) -> Id {
        if let Nodo::Bin(B::Or, a, b) = self.g.n(i) {
            for (x, y) in [(a, b), (b, a)] {
                if let (Nodo::Un(U::Zext, z), Nodo::Bin(B::And, v, m)) = (self.g.n(x), self.g.n(y)) {
                    let w = self.g.w(z).max(8);
                    if self.g.constante(m) == Some(!masc(w)) && self.basura(v, Some(r), &mut FxHashSet::default()) {
                        return self.g.un(U::Zext, z, w);
                    }
                }
            }
        }
        i
    }
    fn sube(&mut self, sp: Id, k: i64) -> Id {
        let w = self.conv.ptr;
        let (x, k) = (self.g.un(U::Trunc, sp, w), self.g.k(k as u64, w));
        let x = self.g.bin(B::Add, x, k);
        self.g.un(U::Zext, x, 64)
    }
    /// ¿Este registro llega a la llamada como estaba al entrar, al menos por algún camino, y sin nada dudoso por los demás?
    fn sin_tocar(&self, v: Id, r: Reg) -> bool {
        let (mut pend, mut visto, mut hay) = (vec![v], FxHashSet::default(), false);
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                Nodo::Reg(x) if x == r => hay = true,
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                _ if self.pasa_resto(i) || self.basura(i, Some(r), &mut FxHashSet::default()) => return false,
                _ => {}
            }
        }
        hay
    }
    /// ¿Ha podido pasar por otra llamada que cambia `r` antes de llegar al efecto `k` del bloque `b`? Si aun así tiene el
    /// valor de la entrada, es que se ha vuelto a poner ahí.
    fn tras_llamada(&self, b: usize, k: usize, r: Reg) -> bool {
        let cambia = |e: &Ef| matches!(e, Ef::Llamar { firma, .. } if firma.as_ref().and_then(|f| f.modifica).is_none_or(|m| m.tiene(r)));
        if self.b[b].ef[..k].iter().any(|e| cambia(&e.1)) {
            return true;
        }
        let (mut pend, mut visto) = (self.b[b].pred.clone(), FxHashSet::default());
        while let Some(x) = pend.pop() {
            if visto.insert(x) {
                if self.b[x].ef.iter().any(|e| cambia(&e.1)) {
                    return true;
                }
                pend.extend(&self.b[x].pred);
            }
        }
        false
    }
    /// ¿El último argumento fijo es un texto constante que no pide ningún argumento?
    fn texto_sin_huecos(&self, e: &dyn Entorno, c: &Candidatos, fijos: usize) -> bool {
        let texto = fijos.checked_sub(1).and_then(|k| c.ent.get(k)).and_then(|v| self.g.constante(*v)).and_then(|d| crate::formato::cadena(e, d));
        texto.is_some_and(|t| crate::formato::sin_huecos(&t))
    }
    /// Los argumentos que pide el formato de una llamada variádica, si se conoce y se pueden escribir todos: cuántos
    /// registros enteros y reales, contando los fijos, y cuántos huecos de la pila. Dice también si es seguro.
    fn de_formato(&self, e: &dyn Entorno, f: &Firma, c: &Candidatos, fijos: usize, nf: usize) -> Option<(usize, usize, i64, bool)> {
        use crate::formato::{argumentos, cadena, familia, Familia, Pide};
        let conv = self.conv;
        if !matches!(conv.arq, Arq::X64 | Arq::Arm64) || conv.comunes || conv.var_pila || conv.var_entera || !f.variadica {
            return None;
        }
        let texto = cadena(e, self.g.constante(*c.ent.get(fijos.checked_sub(1)?)?)?)?;
        let clase = familia(&f.nombre);
        let pide = argumentos(&texto, clase.unwrap_or(Familia::Imprime))?;
        // De una función del programa solo se supone que sigue las reglas de `printf` si el texto lo parece.
        if clase.is_none() && pide.is_empty() || pide.contains(&Pide::Largo) {
            return None;
        }
        let (mut e, mut r, mut p) = (fijos, nf, 0);
        for x in pide {
            let (n, tope) = if x != Pide::Real { (&mut e, conv.fijos) } else { (&mut r, conv.flotantes.len()) };
            if *n < tope { *n += 1 } else { p += 1 }
        }
        // Un entero de más iría a un registro libre y no a la pila.
        let pone = |v: &Id| !matches!(self.g.n(*v), Nodo::Indef(_));
        (p == 0 || e == conv.fijos).then_some(())?;
        (c.ent[fijos..e].iter().all(pone) && c.flot[nf..r].iter().all(pone)).then_some((e, r, p, clase.is_some()))
    }
    /// Lo último que se deja en ese sitio de la pila antes del efecto `k` del bloque `b`, por cada camino y hasta la llamada
    /// anterior, que lo escrito antes de ella era suyo: si se escribe por alguno, si por todos y qué valores, con su sitio.
    /// `cuentan`: los registros que no son parámetros de esta función también se meten en la pila para alinearla.
    fn escrito_en_la_pila(&self, b: usize, k: usize, q: i64, cuentan: &dyn Fn(Reg) -> bool) -> (bool, bool, Vec<(i64, u8, Id)>) {
        // Lo que se guarda al empezar para reponerlo al salir no es un argumento.
        let guarda = |v: Id| self.entrada(v).is_some_and(|r| r == Reg::CANARIO || Some(r) == self.conv.enlace || self.conv.guardados.contains(&r) || !cuentan(r));
        let (mut pend, mut visto, mut todos, mut v) = (vec![(b, k)], FxHashSet::default(), true, vec![]);
        while let Some((b, k)) = pend.pop() {
            let deja = self.b[b].ef[..k].iter().rev().find_map(|x| match x.1 {
                Ef::Escribir { dir, val, w } if !guarda(val) => pila(&self.g, dir).filter(|d| (*d..d + (w as i64 / 8).max(self.conv.hueco)).contains(&q)).map(|d| Some((d, w, val))),
                Ef::Llamar { .. } => Some(None),
                _ => None,
            });
            match deja {
                Some(Some(x)) => if !v.contains(&x) { v.push(x) },
                Some(None) => todos = false,
                None if b == 0 => todos = false,
                None => pend.extend(self.b[b].pred.iter().filter(|p| visto.insert(**p)).map(|p| (*p, self.b[*p].ef.len()))),
            }
        }
        (!v.is_empty(), todos, v)
    }
    /// x86 de 32 bits: los argumentos sin nombre están todos en la pila. Los cuenta el formato, si se conoce, y si no, lo
    /// que se dejó escrito. Dice si es seguro.
    fn variables_en_la_pila(&mut self, e: &dyn Entorno, b: usize, k: usize, sp: i64, firma: &Option<Firma>, propios: &FxHashSet<Reg>, args: &mut Vec<Id>, antes: &mut Vec<(u64, Ef)>) -> bool {
        use crate::formato::{argumentos, cadena, familia, Familia, Pide};
        let (conv, dir) = (self.conv, self.b[b].ef[k].0);
        let fijos = || firma.iter().flat_map(|f| &f.params).filter_map(|p| if let Lugar::Pila(d) = p.0 { Some((d, (p.1.max(conv.ptr) / 8) as i64)) } else { None });
        let mut q = fijos().map(|p| p.0 + p.1).max().unwrap_or(conv.pila0) - conv.ret_pila + sp;
        let clase = firma.as_ref().and_then(|f| familia(&f.nombre));
        // Un texto que no pide nada: lo que haya detrás es relleno.
        let liso = clase.is_none() && fijos().map(|p| p.0).max().is_some_and(|d| {
            let (_, todos, v) = self.escrito_en_la_pila(b, k, sp + d - conv.ret_pila, &|_| true);
            todos && v.iter().all(|x| self.g.constante(x.2).and_then(|d| cadena(e, d)).is_some_and(|t| crate::formato::sin_huecos(&t)))
        });
        let texto = fijos().map(|p| p.0).max().and_then(|d| {
            let (_, true, v) = self.escrito_en_la_pila(b, k, sp + d - conv.ret_pila, &|_| true) else { return None };
            // Con varios textos posibles, todos tienen que pedir lo mismo.
            let mut pide = v.iter().map(|x| argumentos(&cadena(e, self.g.constante(x.2)?)?, clase.unwrap_or(Familia::Imprime)));
            let p = pide.next()??;
            pide.all(|x| x.as_ref() == Some(&p)).then_some(p)
        }).filter(|p| clase.is_some() || !p.is_empty());
        let mut pone = |s: &mut Self, q: i64, w: u8| {
            let c = if let Ef::Llamar { cand: Some(c), .. } = &s.b[b].ef[k].1 { c.sp } else { return };
            let d = s.sube(c, q - sp);
            let (t, v) = s.g.tmp(w);
            antes.push((dir, Ef::Leer { t, w, dir: d }));
            args.push(v);
        };
        if let Some(p) = &texto {
            let anchos: Vec<u8> = p.iter().flat_map(|x| match x { Pide::Entero => &[32][..], Pide::Doble | Pide::Real => &[64], Pide::Largo => &[32, 32, 32] }).copied().collect();
            let fin = q + anchos.iter().map(|w| *w as i64 / 8).sum::<i64>();
            if (q..fin).step_by(4).all(|q| self.escrito_en_la_pila(b, k, q, &|_| true).1) {
                for w in anchos {
                    pone(self, q, w);
                    q += w as i64 / 8;
                }
                // Un `long double` ocupa 8 bytes o 12, según la biblioteca.
                return clase.is_some() && !p.contains(&Pide::Largo);
            }
        }
        if liso { return false }
        // Lo que hay hasta un hueco sin escribir. Un registro que no se sabe si es parámetro también se mete para alinear, y entonces
        // queda detrás de los argumentos: con otro valor detrás, o con otro registro igual de dudoso al lado, sí se pasa.
        let mut sitios: Vec<(i64, u8, Option<Reg>)> = vec![];
        for _ in 0..64 {
            let (hay, todos, v) = self.escrito_en_la_pila(b, k, q, &|_| true);
            if !todos {
                // Por algún camino hay más de los que se recuperan.
                if hay { self.salientes.insert(q); self.dudas.insert(PIERDE_ARGUMENTOS.into()); } else { self.copiados.insert(q); }
                break;
            }
            let w = if v.iter().all(|x| x.0 == q && x.1 == 64) { 64 } else { 32 };
            let dudoso = v.first().and_then(|x| self.entrada(x.2)).filter(|r| conv.enteros.contains(r) && !propios.contains(r) && v.iter().all(|x| self.entrada(x.2) == Some(*r)));
            sitios.push((q, w, dudoso));
            q += w as i64 / 8;
        }
        if let Some(r @ Some(_)) = sitios.last().map(|x| x.2) {
            let n = sitios.iter().rposition(|x| x.2 != r).map_or(0, |n| n + 1);
            if n == 0 || sitios[n - 1].2.is_none() {
                self.copiados.insert(sitios[n].0);
                sitios.truncate(n);
            }
        }
        for (q, w, _) in sitios { pone(self, q, w) }
        false
    }
    /// Un `alloca` o una matriz de tamaño variable bajan la pila lo que se decide en ejecución, y el C no reserva ese sitio. Se ve
    /// en las llamadas: la pila no está a una distancia fija ni de la entrada ni del marco alineado.
    fn mira_altura(&mut self) {
        if self.conv.go.is_some() { return }
        let suelta = |mut x: Id| loop {
            x = match self.g.n(x) {
                Nodo::Un(U::Zext | U::Trunc, x) => x,
                // También alineada.
                Nodo::Bin(B::Add | B::And, x, k) if self.g.constante(k).is_some() => x,
                n => return n != Nodo::Reg(self.conv.sp) && n != Nodo::Reg(Reg::MARCO),
            }
        };
        let mut alturas = self.b.iter().flat_map(|b| &b.ef).filter_map(|e| if let Ef::Llamar { cand: Some(c), go: None, .. } = &e.1 { Some(c.sp) } else { None }).peekable();
        if if alturas.peek().is_none() { self.baja_variable } else { alturas.any(suelta) } { self.dudas.insert(PILA_VARIABLE.into()); }
    }
    /// Decide los argumentos de cada llamada.
    fn argumentos(&mut self, e: &dyn Entorno) {
        let conv = self.conv;
        self.mira_altura();
        // Parámetros seguros de la función: pasarlos tal cual a otra es deliberado.
        let mut propios: FxHashSet<Reg> = FxHashSet::default();
        let mut dobles: FxHashSet<u32> = FxHashSet::default();
        {
            let mut copia: Vec<Id> = vec![];
            for b in &self.b {
                for (_, e) in &b.ef {
                    match e {
                        Ef::Llamar { a, firma, cand: Some(c), .. } => {
                            if let Objetivo::Indirecto(x) = a { copia.push(*x) }
                            for (l, _) in firma.iter().flat_map(|f| &f.params) {
                                if let Lugar::Entero(n) = l { copia.push(c.ent[*n as usize]) }
                                if let Lugar::Flotante(n) = l { copia.push(c.flot[*n as usize]) }
                            }
                        }
                        // Guardar un registro protegido no es usarlo.
                        Ef::Escribir { dir, val, .. } if pila(&self.g, *dir).is_some() && self.entrada(*val).is_some() => {}
                        e => copia.extend(e.usa()),
                    }
                }
                if !matches!(b.fin, FinB::Retorna { .. }) { copia.extend(b.fin.usa()) }
            }
            let raices = copia.clone();
            let mut visto = FxHashSet::default();
            while let Some(i) = copia.pop() {
                if visto.insert(i) {
                    if let Nodo::Reg(r) = self.g.n(i) { propios.insert(r); }
                    copia.extend(hijos(self.g.n(i)));
                }
            }
            // De una llamada solo se puede recoger un resultado: si se calcula con el flotante, el entero que
            // quedó en su registro es un resto, y no se añade como argumento supuesto de otra. También si lo
            // calculado solo va a un registro vectorial de otra llamada; dejarlo pasar tal cual no dice nada.
            // Las cuentas que llegan a esos registros: `false`, los enteros; `true`, los vectoriales.
            let cuentas = |vect: bool| {
                let mut pend: Vec<Id> = self.b.iter().flat_map(|b| &b.ef).filter_map(|(_, e)| if let Ef::Llamar { cand: Some(c), .. } = e { Some(if vect { &c.flot[..] } else { &c.ent[..conv.fijos.min(c.ent.len())] }) } else { None }).flatten().copied().collect();
                let (mut vistas, mut r) = (FxHashSet::default(), vec![]);
                while let Some(i) = pend.pop() {
                    match self.g.n(i) {
                        _ if !vistas.insert(i) => {}
                        Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                        Nodo::Tmp(_) | Nodo::Reg(_) | Nodo::Indef(_) => {}
                        _ => r.push(i),
                    }
                }
                r
            };
            let alcanza = |mut pend: Vec<Id>| -> FxHashSet<u32> {
                let mut firmes = FxHashSet::default();
                while let Some(i) = pend.pop() {
                    if firmes.insert(i) {
                        pend.extend(hijos(self.g.n(i)));
                        if let Nodo::Phi(p) = self.g.n(i) { pend.extend(&self.phis[&p].args) }
                    }
                }
                firmes.into_iter().filter_map(|i| if let Nodo::Tmp(t) = self.g.n(i) { Some(t) } else { None }).collect()
            };
            let firmes = alcanza([raices.clone(), cuentas(true)].concat());
            let enteros = alcanza([raices, cuentas(false)].concat());
            dobles.extend(self.b.iter().flat_map(|b| &b.ef).filter_map(|(_, e)| match e {
                Ef::Llamar { t, flot, .. } if firmes.contains(flot) && !firmes.contains(t) => Some(*t),
                // Al revés igual: si se calcula con el entero, lo que haya en el registro vectorial no es suyo.
                Ef::Llamar { t, flot, firma, .. } if enteros.contains(t) && !firmes.contains(flot) && firma.as_ref().is_none_or(|f| f.ret == Ret::Desconocido) => Some(*flot),
                _ => None,
            }));
            let regs = &conv.enteros[..conv.fijos];
            if let Some(k) = regs.iter().rposition(|r| propios.contains(r)) {
                propios.extend(&regs[..k]);
            }
        }
        // Lo que sirve aquí de dirección para leer o escribir, y la de lo que se recibe en la pila, puede estar en un registro de
        // argumento solo por eso: tras uno que no se toca, no dice que se pase nada.
        let bases: FxHashSet<Id> = self.b.iter().flat_map(|b| &b.ef).filter_map(|(_, e)| match e {
            Ef::Leer { dir, .. } | Ef::Escribir { dir, .. } => Some(*dir),
            _ => None,
        }).map(|mut i| loop {
            i = match self.g.n(i) {
                Nodo::Un(U::Zext | U::Trunc, x) if self.g.w(x).min(self.g.w(i)) == conv.ptr => x,
                Nodo::Bin(B::Add, x, k) if self.g.constante(k).is_some() => x,
                _ => return i,
            }
        }).collect();
        let base = |g: &Grafo, i: Id| pila(g, i).is_some_and(|d| d >= conv.pila0) || bases.contains(&i) || matches!(g.n(i), Nodo::Un(U::Zext, x) if bases.contains(&x));
        // Cuántos registros le ponen quienes la llaman; solo se pregunta si hace falta.
        let mut puestos: Option<usize> = None;
        for b in &self.b {
            if let (Destino(_, 254), Some((_, Ef::Llamar { a: Objetivo::Directo(d), cand: Some(c), .. }))) = (b.dir, b.ef.first()) {
                if let Some(s) = pila(&self.g, c.sp) {
                    self.saltos_fuera.push((*d, s - conv.ret_pila));
                }
            }
        }
        for b in 0..self.b.len() {
            let mut k = 0;
            while k < self.b[b].ef.len() {
                let (dir, ef) = self.b[b].ef[k].clone();
                let Ef::Llamar { a, firma, cand: Some(c), go, .. } = ef else {
                    k += 1;
                    continue;
                };
                if go.is_some() {
                    self.argumentos_go(b, k);
                    k += 1;
                    continue;
                }
                let limpio = |s: &Self, v: Id, r: Reg| !s.pasa_resto(v) && !s.basura(v, (!propios.contains(&r)).then_some(r), &mut FxHashSet::default());
                let doble = |s: &Self, v: Id| {
                    let (mut pend, mut visto) = (vec![v], FxHashSet::default());
                    while let Some(i) = pend.pop() {
                        match s.g.n(i) {
                            _ if !visto.insert(i) => {}
                            Nodo::Tmp(t) if dobles.contains(&t) => return true,
                            Nodo::Phi(p) => pend.extend(&s.phis[&p].args),
                            _ => {}
                        }
                    }
                    false
                };
                let mut args = vec![];
                let mut antes = vec![];
                let fijos = firma.as_ref().map_or(0, |f| f.params.iter().filter(|p| matches!(p.0, Lugar::Entero(_))).count());
                for (l, w) in firma.iter().flat_map(|f| f.params.clone()) {
                    if w == 0 {
                        args.push(self.g.k(0, 32));
                        continue;
                    }
                    let v = match l {
                        Lugar::Entero(n) => c.ent[n as usize],
                        Lugar::Flotante(n) => c.flot[n as usize],
                        Lugar::Pila(d) => {
                            let q = self.sube(c.sp, d - conv.ret_pila);
                            let wl = w.max(conv.ptr);
                            let (t, v) = self.g.tmp(wl);
                            antes.push((dir, Ef::Leer { t, w: wl, dir: q }));
                            v
                        }
                    };
                    args.push(self.g.un(U::Trunc, v, w.max(8)));
                }
                if firma.as_ref().is_none_or(|f| f.variadica) {
                    let regs = if conv.var_pila && firma.is_some() { &[] } else { &conv.enteros[..conv.fijos] };
                    let nf = firma.as_ref().map_or(0, |f| f.params.iter().filter(|p| matches!(p.0, Lugar::Flotante(_))).count());
                    let sabido = firma.as_ref().and_then(|f| self.de_formato(e, f, &c, fijos, nf));
                    let mut hasta = fijos;
                    let mut seguro = false;
                    // Sin firma, si aquí se pone el tercer registro, los dos primeros los pasa tal como los recibió.
                    if firma.is_none() {
                        let destino = if let Objetivo::Indirecto(x) = a { Some(self.g.un(U::Zext, x, 64)) } else { None };
                        let suyo = |n: usize| !doble(self, c.ent[n]) && limpio(self, c.ent[n], regs[n]);
                        let hueco = |n: usize| !doble(self, c.ent[n]) && self.sin_tocar(c.ent[n], regs[n]);
                        let n = (0..regs.len()).take_while(|n| suyo(*n) || hueco(*n)).filter(|n| suyo(*n) && Some(c.ent[*n]) != destino && (!base(&self.g, c.ent[*n]) || (0..*n).all(suyo))).last();
                        hasta = n.map_or(0, |n| n + 1);
                    }
                    while hasta < sabido.map_or(regs.len(), |s| s.0) {
                        let (v, r) = (c.ent[hasta], regs[hasta]);
                        // El formato lo pide: no hay que adivinar.
                        if sabido.is_none() && (doble(self, v) || !limpio(self, v, r)) {
                            // Puede que lo pasara quien llamó a esta función y aquí no se toque: eso solo se ve allí.
                            // Sin la firma de la llamada no hay prueba de que ella lo espere: se queda en la duda de siempre. Tampoco
                            // si se lee el último argumento fijo y es un texto que no pide ninguno.
                            if firma.is_none() || doble(self, v) || !self.sin_tocar(v, r) || self.texto_sin_huecos(e, &c, fijos) { break }
                            if self.g.n(v) != Nodo::Reg(r) || !self.tras_llamada(b, k, r) {
                                self.pasa_hasta = self.pasa_hasta.max(hasta as u8 + 1);
                                if *puestos.get_or_insert_with(|| e.firma(self.dir | PUESTOS).map_or(0, |f| f.params.len())) <= hasta { break }
                            }
                        }
                        hasta += 1;
                    }
                    let extra: Vec<Id> = (fijos..hasta).map(|n| self.util(c.ent[n], regs[n])).collect();
                    let n_extra = extra.len();
                    args.extend(extra);
                    let ini = args.len();
                    if let Some((_, r, ..)) = sabido {
                        args.extend(&c.flot[nf..r]);
                    } else if conv.al {
                        // En System V, AL indica cuántos registros vectoriales lleva la llamada.
                        // Si solo se fijó AL, lo que haya en el resto del registro no cuenta.
                        let bajo = match self.g.n(c.al) {
                            Nodo::Bin(B::Or, x, y) => [(x, y), (y, x)].into_iter().find(|(x, _)| matches!(self.g.n(*x), Nodo::Bin(B::And, _, m) if self.g.constante(m) == Some(!0xff))).map_or(c.al, |x| x.1),
                            _ => c.al,
                        };
                        // En las demás llamadas AL puede ser un resto: solo cuentan valores con sentido, y con el registro entero.
                        let al = if firma.is_none() { bajo } else { self.g.un(U::Trunc, bajo, 8) };
                        let n = match self.g.constante(al) {
                            Some(n) if n <= 8 => {
                                if firma.is_some() {
                                    let v = (nf.max(1)..n as usize).flat_map(|n| self.segundos_flot.iter().filter(|(t, _)| self.sale_de(c.flot[n], **t)).map(|x| x.1.0).collect::<Vec<_>>()).collect::<Vec<_>>();
                                    self.contados_flot.extend(v);
                                }
                                n as u8
                            }
                            _ => 8,
                        };
                        let n = (nf..n as usize).take_while(|&n| limpio(self, c.flot[n], conv.flotantes[n]) && !doble(self, c.flot[n])).count();
                        args.extend(&c.flot[nf..nf + n]);
                    } else if !conv.comunes && !((conv.var_pila || conv.var_entera) && firma.is_some()) {
                        let n = conv.flotantes.iter().enumerate().skip(nf).take_while(|(n, r)| limpio(self, c.flot[*n], **r) && !doble(self, c.flot[*n])).count();
                        args.extend(&c.flot[nf..nf + n]);
                    }
                    self.vectoriales.insert(dir, ini..args.len());
                    if let (Arq::X86, Some(s0)) = (conv.arq, pila(&self.g, c.sp)) {
                        seguro = self.variables_en_la_pila(e, b, k, s0, &firma, &propios, &mut args, &mut antes);
                    } else if !conv.comunes && fijos + n_extra >= regs.len() {
                        // Lo que se dejó escrito justo encima de la pila son más argumentos.
                        let ya = firma.iter().flat_map(|f| &f.params).filter_map(|p| if let Lugar::Pila(d) = p.0 { Some(d + (p.1.max(conv.ptr) / 8) as i64) } else { None }).max().unwrap_or(conv.pila0);
                        for n in 0..sabido.map_or(64, |s| s.2) {
                            let q = self.sube(c.sp, ya - conv.ret_pila + n * conv.hueco);
                            let hay = sabido.is_some() || self.b[b].ef[..k].iter().rev().take_while(|e| !matches!(e.1, Ef::Llamar { .. })).any(|e| matches!(e.1, Ef::Escribir { dir, .. } if dir == q));
                            if !hay {
                                break;
                            }
                            let (t, v) = self.g.tmp(conv.ptr);
                            antes.push((dir, Ef::Leer { t, w: conv.ptr, dir: q }));
                            args.push(v);
                        }
                    }
                    if !seguro && !sabido.is_some_and(|s| s.3) {
                        self.dudas.insert(if firma.is_some() { "argumentos variables deducidos" } else { "llamada a una función de firma desconocida" }.into());
                    }
                } else if let Objetivo::Directo(d) = a {
                    if let Some(s) = pila(&self.g, c.sp).filter(|_| d != self.dir) {
                        let ya = firma.iter().flat_map(|f| &f.params).filter_map(|p| if let Lugar::Pila(d) = p.0 { Some(d + (p.1.max(conv.ptr) / 8) as i64) } else { None }).max().unwrap_or(conv.pila0);
                        let q = s + ya - conv.ret_pila;
                        if e.firma(d | ZONA).is_some() {
                            if q >= conv.pila0 {
                                // Salta a ella con la pila como la recibió: es su zona la que lee, y quien llame a esta también la pierde.
                                self.dudas.extend([PIERDE_ARGUMENTOS.into(), TOMA_ZONA.into()]);
                            } else if self.escrito_en_la_pila(b, k, q, &|_| true).0 {
                                self.salientes.insert(q);
                                self.dudas.insert(PIERDE_ARGUMENTOS.into());
                            } else { self.copiados.insert(q); }
                        }
                    }
                    // Lo que se deja puesto en los registros siguientes, por si ella lo pasa a otra sin tocarlo.
                    for n in fijos..conv.fijos {
                        let pasa = doble(self, c.ent[n]) || !limpio(self, c.ent[n], conv.enteros[n]);
                        if pasa && self.g.n(c.ent[n]) != Nodo::Reg(conv.enteros[n]) { break }
                        self.puestos.push((d, n as u8 + 1, pasa));
                    }
                }
                if let Ef::Llamar { args: a, cand, .. } = &mut self.b[b].ef[k].1 {
                    (*a, *cand) = (args, None);
                }
                k += 1 + antes.len();
                let p = k - 1 - antes.len();
                self.b[b].ef.splice(p..p, antes);
            }
        }
        self.quitar_muertos();
    }

    /// Los argumentos de una llamada de Go. Sin firma, los registros en orden hasta el primero que no se fijó.
    fn argumentos_go(&mut self, b: usize, k: usize) {
        let Ef::Llamar { firma, cand: Some(c), go: Some(go), .. } = self.b[b].ef[k].1.clone() else { return };
        let (dir, conv) = (self.b[b].ef[k].0, go.conv);
        // Con otra pila, lo que haga la rutina llamada no es de esta función.
        let base = match self.g.n(c.sp) { Nodo::Bin(B::Add, a, k) if self.g.constante(k).is_some() => a, _ => c.sp };
        self.otra_pila |= pila(&self.g, c.sp).is_none() && self.g.n(base) != Nodo::Reg(Reg::MARCO);
        let mut args = vec![];
        match &firma {
            Some(f) => for (l, w) in &f.params {
                let v = match l {
                    Lugar::Entero(n) => c.ent[*n as usize],
                    Lugar::Flotante(n) => c.flot[*n as usize],
                    Lugar::Pila(_) => unreachable!("Go pasa la pila por su dirección"),
                };
                args.push(if *w == 0 { self.g.k(0, 32) } else { self.g.un(U::Trunc, v, (*w).max(8)) });
            },
            None => {
                // Lo que queda en su mismo registro, sea de la entrada o de otra llamada, no se ha puesto ahí a propósito.
                let puesto = |s: &Self, v: Id, r: Reg| match s.g.n(v) {
                    Nodo::Tmp(t) if s.inciertos.contains(&t) => !s.b.iter().flat_map(|b| &b.ef).any(|(_, e)| matches!(e, Ef::Llamar { go: Some(g), .. } if g.conv.resultados((u8::MAX, u8::MAX)).zip(&g.mas).any(|x| x.0 == r && *x.1 == t))),
                    _ => !s.basura(v, Some(r), &mut FxHashSet::default()),
                };
                let ne = (0..conv.fijos).take_while(|n| puesto(self, c.ent[*n], conv.enteros[*n])).count();
                args.extend((0..ne).map(|n| c.ent[n]));
                let ini = args.len();
                let nf = (0..conv.flotantes.len()).take_while(|n| puesto(self, c.flot[*n], conv.flotantes[*n])).count();
                args.extend(&c.flot[..nf]);
                self.vectoriales.insert(dir, ini..args.len());
                self.dudas.insert("llamada a una función de firma desconocida".into());
            }
        }
        if let Ef::Llamar { args: a, cand, .. } = &mut self.b[b].ef[k].1 {
            (*a, *cand) = (args, None);
        }
    }
    /// Go: ¿es un registro de argumentos que esta función no recibe? Lo que haya en él es un resto de quien la llama.
    fn sobra(&self, r: Reg) -> bool {
        let Some((n, nf)) = self.entran else { return false };
        let conv = self.conv;
        conv.enteros[..conv.fijos].iter().skip(n as usize).chain(conv.flotantes.iter().skip(nf as usize)).any(|x| *x == r)
    }
    /// Go: ¿puede ser esto, en algún camino, algo que nadie puso? Un resultado nunca lo es. `None`: sí; si no, los
    /// resultados de otras funciones de los que depende: (función, posición entre los registros de resultados).
    fn sin_poner(&self, i: Id, de: &FxHashMap<u32, (u64, u8)>, visto: &mut FxHashSet<Id>) -> Option<Vec<(u64, u8)>> {
        if !visto.insert(i) { return Some(vec![]) }
        match self.g.n(i) {
            Nodo::Indef(_) => None,
            Nodo::Reg(r) if self.sobra(r) => None,
            Nodo::Tmp(t) => Some(de.get(&t).copied().into_iter().collect()),
            Nodo::Phi(p) => {
                let mut v = vec![];
                for a in &self.phis[&p].args { v.extend(self.sin_poner(*a, de, visto)?) }
                Some(v)
            }
            _ => Some(vec![]),
        }
    }
    /// Go: cuántos bits bajos no dependen de restos. Un valor de 8 bits se devuelve sin limpiar el resto del registro.
    fn bits_limpios(&self, i: Id, hecho: &mut FxHashMap<Id, u8>) -> u8 {
        if let Some(n) = hecho.get(&i) { return *n }
        let w = self.g.w(i);
        // Por si se vuelve a pasar por él, un ciclo no ensucia nada por sí mismo.
        hecho.insert(i, w);
        let n = match self.g.n(i) {
            Nodo::Reg(r) => if self.sobra(r) { 0 } else { w },
            Nodo::Phi(p) => self.phis[&p].args.clone().iter().map(|a| self.bits_limpios(*a, hecho)).min().unwrap_or(w),
            Nodo::Bin(B::And, a, b) => {
                let (x, y) = (self.bits_limpios(a, hecho), self.bits_limpios(b, hecho));
                // Los ceros de una máscara tapan lo que haya debajo.
                let tapa = |m: Id, x: u8| self.g.constante(m).map_or(x, |m| if x as u32 >= 64 - m.leading_zeros() { w } else { x.max(m.trailing_zeros().min(w as u32) as u8) });
                tapa(b, x).min(tapa(a, y))
            }
            Nodo::Bin(B::Or | B::Xor | B::Add | B::Sub | B::Mul, a, b) => self.bits_limpios(a, hecho).min(self.bits_limpios(b, hecho)),
            Nodo::Un(U::Trunc, a) => self.bits_limpios(a, hecho).min(w),
            Nodo::Un(U::Zext | U::Sext, a) => { let x = self.bits_limpios(a, hecho); if x >= self.g.w(a) { w } else { x } }
            n => if hijos(n).into_iter().all(|h| self.bits_limpios(h, hecho) >= self.g.w(h)) { w } else { 0 },
        };
        hecho.insert(i, n);
        n
    }
    /// Go: lo que haya en un registro que no es de sus argumentos no puede influir en nada, salvo en la parte alta de
    /// un resultado pequeño.
    fn restos_usados(&mut self) {
        if self.entran.is_none() || !self.usados().iter().any(|n| matches!(n, Nodo::Reg(r) if self.sobra(*r))) { return }
        let mut hecho = FxHashMap::default();
        let limpio = self.b.iter().all(|b| {
            let sale = matches!(b.fin, FinB::Retorna { .. });
            b.ef.iter().flat_map(|e| e.1.usa()).all(|i| self.bits_limpios(i, &mut hecho) >= self.g.w(i))
                && b.fin.usa().into_iter().all(|i| self.bits_limpios(i, &mut hecho) >= if sale { self.g.w(i).min(8) } else { self.g.w(i) })
        });
        if !limpio { self.dudas.insert("Go: lee un registro que no es de sus argumentos".into()); }
    }
    /// Go: lo que valen al entrar los registros que el convenio fija.
    fn valores_de_go(&mut self) {
        let Some(go) = &self.conv.go else { return };
        if !go.ceros.is_empty() {
            let sub = go.ceros.iter().map(|r| (Nodo::Reg(*r), self.g.k(0, r.ancho()))).collect();
            self.rehacer(&sub);
        }
    }
    /// Go: la zona de argumentos es de quien llama. Si la función recibe o devuelve algo por ella, se accede a través de
    /// su dirección, que pasa a ser un parámetro: así nada de lo que se deja ahí se pierde sin que se note.
    fn marco_de_go(&mut self, exigido: bool) {
        let Some(go) = &self.conv.go else { return };
        let suyo = |o: i64| o >= go.desp;
        let mut hace_falta = exigido || go.clase == ClaseGo::Pila;
        if !hace_falta {
            let (mut leidos, mut escritos, mut pend) = (BTreeSet::new(), BTreeSet::new(), vec![]);
            for (_, x) in self.b.iter().flat_map(|b| &b.ef) {
                match x {
                    Ef::Leer { w, dir, .. } if let Some(o) = pila(&self.g, *dir) => leidos.extend(o..o + *w as i64 / 8),
                    Ef::Escribir { w, dir, val } if let Some(o) = pila(&self.g, *dir) => { escritos.extend(o..o + *w as i64 / 8); pend.push(*val) }
                    // Que se le pase a otra se ve al elegir sus argumentos: los candidatos no cuentan, salvo que los pida.
                    Ef::Llamar { a, firma, cand: Some(c), go, .. } => {
                        if let Objetivo::Indirecto(x) = a { pend.push(*x) }
                        for (l, _) in firma.iter().flat_map(|f| &f.params) {
                            match l { Lugar::Entero(n) => pend.push(c.ent[*n as usize]), Lugar::Flotante(n) => pend.push(c.flot[*n as usize]), _ => {} }
                        }
                        if firma.is_none() { pend.extend(&c.ent[..go.as_ref().map_or(0, |g| g.conv.fijos)]) }
                    }
                    x => pend.extend(x.usa()),
                }
            }
            pend.extend(self.phis.values().flat_map(|p| p.args.iter().copied()));
            self.b.iter().for_each(|b| pend.extend(b.fin.usa()));
            let mut visto = FxHashSet::default();
            while let Some(i) = pend.pop() {
                if visto.insert(i) {
                    match pila(&self.g, i) {
                        Some(o) => hace_falta |= suyo(o),
                        None => pend.extend(hijos(self.g.n(i))),
                    }
                }
            }
            // Leído sin haberlo escrito, es un argumento; escrito sin leerlo, un resultado.
            hace_falta |= leidos.symmetric_difference(&escritos).any(|o| suyo(*o));
        }
        if !hace_falta {
            return;
        }
        let m = self.g.reg(Reg::MARCO);
        let mut sub = FxHashMap::default();
        for i in 0..self.g.tam() as u32 {
            if let Some(o) = pila(&self.g, Id(i)).filter(|o| suyo(*o)) {
                let k = self.g.k((o - go.desp) as u64, 64);
                let v = self.g.bin(B::Add, m, k);
                sub.insert(self.g.n(Id(i)), v);
            }
        }
        self.rehacer(&sub);
    }
    /// Go: qué se devuelve. Manda lo que dice el binario; si no, lo que recogen quienes llaman y, si alguien puede
    /// llamarla sin que se vea, todos los registros en que todas las salidas dejan un valor propio.
    fn retorno_go(&mut self, e: &dyn Entorno, exigido: Option<Ret>) -> Option<((usize, usize), usize)> {
        let conv = self.conv;
        let ne = conv.go.as_ref().map_or(0, |g| g.ent.len());
        let regs: Vec<Reg> = conv.resultados((u8::MAX, u8::MAX)).collect();
        let sal: Vec<Vec<Id>> = self.b.iter().filter_map(|b| if let FinB::Retorna { mas, .. } = &b.fin { Some(mas.clone()) } else { None }).collect();
        let hecho = e.resultados(self.dir);
        let (mut n, mut nf) = hecho.unwrap_or_else(|| exigido.map_or((0, 0), Ret::cuenta));
        // Un resultado tiene valor en todas las salidas: esto dice cuáles no pueden serlo.
        let mut de = FxHashMap::default();
        for (_, x) in self.b.iter().flat_map(|b| &b.ef) {
            if let Ef::Llamar { a: Objetivo::Directo(d), go: Some(g), .. } = x { de.extend(g.mas.iter().enumerate().map(|(k, t)| (*t, (*d, k as u8)))) }
        }
        self.niega = (0..regs.len() as u8).filter_map(|k| {
            let mut v = vec![];
            for s in &sal {
                match self.sin_poner(s[k as usize], &de, &mut FxHashSet::default()) { None => return Some((k, None)), Some(x) => v.extend(x) }
            }
            v.sort_unstable();
            v.dedup();
            (!v.is_empty()).then_some((k, Some(v)))
        }).collect();
        let pedidos = (n as usize, nf as usize);
        if hecho.is_none() && !sal.is_empty() && e.por_puntero(self.dir) {
            let fijo = |k: usize| sal.iter().all(|s| !self.basura(s[k], Some(regs[k]), &mut FxHashSet::default()));
            while (n as usize) < ne && fijo(n as usize) { n += 1 }
            // Los de coma flotante sirven también para copiar: hace falta que se calcule con ellos.
            while ne + (nf as usize) < regs.len() && fijo(ne + nf as usize) && sal.iter().any(|s| self.de_flotante(s[ne + nf as usize])) { nf += 1 }
        }
        self.ret = Ret::de_cuenta((n, nf));
        let z = self.g.k(0, 64);
        for b in 0..self.b.len() {
            let FinB::Retorna { a, mas, .. } = self.b[b].fin.clone() else { continue };
            if self.g.constante(a).is_none() && self.entrada(a) != conv.enlace {
                self.dudas.insert("vuelve a una dirección que no parece la de quien la llamó".into());
            }
            let v: Vec<Id> = (0..n as usize).map(|k| mas[k]).chain((0..nf as usize).map(|k| mas[ne + k])).collect();
            let (ent, flot) = (if n > 0 { mas[0] } else { z }, if nf > 0 { mas[ne] } else { z });
            self.b[b].fin = FinB::Retorna { ent, flot, seg: z, a: z, st: [z; 3], mas: if matches!(self.ret, Ret::Varios(..)) { v } else { vec![] } };
        }
        self.votos_go(pedidos, n as usize);
        Some((pedidos, n as usize))
    }
    /// Go: los resultados que se usan de cada llamada. Lo que esta función solo devuelve por si acaso no cuenta como
    /// uso: si contara, un resto pasaría de una función a otra como si alguien lo hubiera pedido.
    fn votos_go(&mut self, (n, nf): (usize, usize), total: usize) {
        self.retornos_usados.clear();
        self.dudas.remove(RETORNO_DUDOSO);
        self.quitar_muertos();
        self.rehacer(&FxHashMap::default());
        let u = self.usados();
        let varios = matches!(self.ret, Ret::Varios(..));
        let pedidos = self.usados_con(&|e| e.usa(), &|f| match f {
            FinB::Retorna { mas, .. } if varios => mas.iter().take(n).chain(mas.iter().skip(total).take(nf)).copied().collect(),
            FinB::Retorna { ent, flot, .. } => (n > 0).then_some(*ent).into_iter().chain((nf > 0).then_some(*flot)).collect(),
            f => f.usa(),
        });
        let mut nuevos = vec![];
        for (b, bl) in self.b.iter().enumerate() {
            for (k, (_, x)) in bl.ef.iter().enumerate() {
                let Ef::Llamar { a, firma, go: Some(g), .. } = x else { continue };
                let ne = g.conv.go.as_ref().map_or(0, |g| g.ent.len());
                let ultimo = |u: &FxHashSet<Nodo>, v: &[u32]| v.iter().rposition(|t| u.contains(&Nodo::Tmp(*t))).map_or(0, |k| k as u8 + 1);
                let usa = (ultimo(&u, &g.mas[..ne]), ultimo(&u, &g.mas[ne..]));
                let pide = (ultimo(&pedidos, &g.mas[..ne]), ultimo(&pedidos, &g.mas[ne..]));
                let dice = firma.as_ref().map_or(Ret::Desconocido, |f| f.ret);
                let hay = dice.cuenta();
                if let (Objetivo::Directo(d), true) = (a, pide != (0, 0)) {
                    self.retornos_usados.push((*d, Ret::de_cuenta(pide)));
                }
                if firma.is_some() && dice != Ret::Desconocido && (usa.0 > hay.0 || usa.1 > hay.1) {
                    self.dudas.insert(RETORNO_DUDOSO.into());
                }
                nuevos.push((b, k, if usa.0 > hay.0 || usa.1 > hay.1 { dice.une(Ret::de_cuenta(usa)) } else if firma.is_none() { Ret::Nada } else { dice }));
            }
        }
        for (b, k, r) in nuevos {
            if let Ef::Llamar { go: Some(g), .. } = &mut self.b[b].ef[k].1 { g.ret = r }
        }
    }
    /// Parte en dos los accesos de 8 bytes a caballo de dos parámetros: así cada uno sigue en su variable.
    fn partir_cruces(&mut self) {
        let conv = self.conv;
        let mut sub: FxHashMap<Nodo, Id> = FxHashMap::default();
        for b in 0..self.b.len() {
            for (d, e) in std::mem::take(&mut self.b[b].ef) {
                let dir = match e { Ef::Leer { w: 64, dir, .. } | Ef::Escribir { w: 64, dir, .. } => Some(dir), _ => None };
                let cruza = dir.filter(|x| conv.hueco == 8 && pila(&self.g, *x).is_some_and(|k| k >= conv.pila0 && k & 7 == 4));
                let Some(dir) = cruza else {
                    self.b[b].ef.push((d, e));
                    continue;
                };
                let (k, c) = (self.g.k(4, 64), self.g.k(32, 64));
                let alta = self.g.bin(B::Add, dir, k);
                match e {
                    Ef::Leer { t, .. } => {
                        let ((p, x), (q, y)) = (self.g.tmp(32), self.g.tmp(32));
                        self.b[b].ef.extend([(d, Ef::Leer { t: p, w: 32, dir }), (d, Ef::Leer { t: q, w: 32, dir: alta })]);
                        let (x, y) = (self.g.un(U::Zext, x, 64), self.g.un(U::Zext, y, 64));
                        let (x, y) = if conv.mayor() { (y, x) } else { (x, y) };
                        let y = self.g.bin(B::Shl, y, c);
                        sub.insert(Nodo::Tmp(t), self.g.bin(B::Or, x, y));
                    }
                    Ef::Escribir { val, .. } => {
                        let y = self.g.bin(B::Shr, val, c);
                        let (x, y) = (self.g.un(U::Trunc, val, 32), self.g.un(U::Trunc, y, 32));
                        let (x, y) = if conv.mayor() { (y, x) } else { (x, y) };
                        self.b[b].ef.extend([(d, Ef::Escribir { w: 32, dir, val: x }), (d, Ef::Escribir { w: 32, dir: alta, val: y })]);
                    }
                    _ => {}
                }
            }
        }
        if !sub.is_empty() {
            self.rehacer(&sub);
        }
    }
    /// Direcciones de la pila que salen de la función o se guardan, y accesos directos a ella.
    fn uso_de_la_pila(&self) -> (BTreeSet<i64>, BTreeSet<(i64, i64)>) {
        let mut visto: FxHashSet<Id> = FxHashSet::default();
        let mut escapes: BTreeSet<i64> = BTreeSet::new();
        let mut acc: BTreeSet<(i64, i64)> = BTreeSet::new();
        let mut pend: Vec<Id> = vec![];
        for b in &self.b {
            for (_, e) in &b.ef {
                match e {
                    Ef::Leer { w, dir, .. } | Ef::Escribir { w, dir, .. } => {
                        match pila(&self.g, *dir) {
                            Some(d) => { acc.insert((d, d + *w as i64 / 8)); }
                            None => pend.push(*dir),
                        }
                        if let Ef::Escribir { val, .. } = e {
                            pend.push(*val);
                        }
                    }
                    _ => pend.extend(e.usa()),
                }
            }
            if !matches!(b.fin, FinB::Retorna { .. }) {
                pend.extend(b.fin.usa());
            }
        }
        // Lo que solo llega al registro del resultado no escapa: es lo que quedó en él, no algo que se devuelva.
        escapes.extend(&self.salientes);
        while let Some(i) = pend.pop() {
            if visto.insert(i) {
                if let Nodo::Phi(p) = self.g.n(i) { pend.extend(&self.phis[&p].args) }
                match pila(&self.g, i) {
                    // En PowerPC todo marco empieza por la dirección del anterior, y ahí nunca hay un objeto.
                    Some(0) if matches!(self.conv.arq, Arq::Ppc(_)) => {}
                    Some(d) => { escapes.insert(d); }
                    None => pend.extend(hijos(self.g.n(i))),
                }
            }
        }
        (escapes, acc)
    }
    /// Sin optimizar, la dirección de una estructura recibida por valor se guarda en una variable y se lee de ella cada vez.
    /// Si en esa variable no se guarda otra cosa y nadie más la alcanza, cada lectura es esa dirección.
    fn direcciones_guardadas(&mut self) {
        let ptr = self.conv.ptr;
        let n = ptr as i64 / 8;
        let mut guarda: BTreeMap<i64, Id> = BTreeMap::new();
        for (_, e) in self.b.iter().flat_map(|b| &b.ef) {
            if let Ef::Escribir { w, dir, val } = e {
                if let (true, Some(d), Some(0..)) = (*w == ptr, pila(&self.g, *dir).filter(|d| *d < 0), pila(&self.g, *val)) {
                    guarda.insert(d, *val);
                }
            }
        }
        if guarda.is_empty() {
            return;
        }
        let (escapes, acc) = self.uso_de_la_pila();
        let min_neg = escapes.iter().copied().find(|e| *e < 0).unwrap_or(0);
        guarda.retain(|d, _| d + n <= min_neg && !acc.iter().any(|(a, z)| *a < d + n && *z > *d && (*a, *z) != (*d, d + n)));
        for (_, e) in self.b.iter().flat_map(|b| &b.ef) {
            if let Ef::Escribir { dir, val, .. } = e {
                if let Some(d) = pila(&self.g, *dir) {
                    if guarda.get(&d).is_some_and(|v| pila(&self.g, *v) != pila(&self.g, *val)) { guarda.remove(&d); }
                }
            }
        }
        let mut sub: FxHashMap<Nodo, Id> = FxHashMap::default();
        for b in 0..self.b.len() {
            for (k, e) in std::mem::take(&mut self.b[b].ef) {
                let d = match &e { Ef::Leer { dir, .. } | Ef::Escribir { dir, .. } => pila(&self.g, *dir).filter(|d| guarda.contains_key(d)), _ => None };
                let Some(d) = d else {
                    self.b[b].ef.push((k, e));
                    continue;
                };
                self.directas.insert(k);
                self.promovidas.extend(d..d + n);
                if let Ef::Leer { t, w, .. } = e {
                    let v = self.g.un(U::Trunc, guarda[&d], w);
                    sub.insert(Nodo::Tmp(t), v);
                }
            }
        }
        if !sub.is_empty() {
            self.rehacer(&sub);
        }
    }
    /// Convierte en variables las posiciones de pila que nadie puede alcanzar por puntero.
    fn pila_a_variables(&mut self) {
        self.direcciones_guardadas();
        self.partir_cruces();
        let (escapes, acc) = self.uso_de_la_pila();
        if self.copiados.iter().any(|q| escapes.contains(q)) { self.dudas.insert(PIERDE_ARGUMENTOS.into()); }
        if acc.iter().any(|a| a.0 < self.conv.ret_pila && a.1 > 0) {
            self.dudas.insert("accede a la dirección de retorno".into());
        }
        let ptr = self.conv.ptr;
        // Los registros guardados y el canario ocupan ranuras propias, que ningún objeto pisa.
        let mut propias: BTreeSet<i64> = BTreeSet::new();
        for (_, e) in self.b.iter().flat_map(|b| &b.ef) {
            if let Ef::Escribir { w, dir, val } = e {
                let guarda = *w == ptr && self.entrada(*val).is_some_and(|r| r == Reg::CANARIO || Some(r) == self.conv.enlace || self.conv.guardados.contains(&r));
                if let (true, Some(d)) = (guarda, pila(&self.g, *dir)) {
                    if d < 0 && !escapes.range(d..d + ptr as i64 / 8).any(|_| true) {
                        propias.insert(d);
                    }
                }
            }
        }
        let (limite_param, hueco, techo) = (self.conv.pila_local(), self.conv.hueco, self.conv.ret_pila);
        // Un objeto crece hacia direcciones altas: lo que queda por debajo del primer escape es seguro.
        let min_neg = escapes.iter().copied().find(|e| *e < 0).unwrap_or(0);
        let min_pos = escapes.iter().copied().find(|e| *e >= 0).unwrap_or(i64::MAX);
        let mut grupos: Vec<(i64, i64)> = vec![];
        // De un parámetro cuenta el hueco entero: si no, dos accesos que comparten uno parecerían ajenos.
        let enteros: BTreeSet<(i64, i64)> = acc.iter().map(|&(a, z)| if a >= limite_param { (a & -hueco, (z + hueco - 1) & -hueco) } else { (a, z) }).collect();
        for (a, z) in enteros {
            match grupos.last_mut() {
                Some(g) if a < g.1 => g.1 = g.1.max(z),
                _ => grupos.push((a, z)),
            }
        }
        let mut var: FxHashMap<i64, (u32, i64)> = FxHashMap::default();
        for (k, &(a, z)) in grupos.iter().enumerate() {
            let seguro = if propias.contains(&a) && z == a + ptr as i64 / 8 { true } else if a < 0 { z <= min_neg } else { a >= techo && z <= min_pos };
            let param = a >= limite_param;
            // Un parámetro ocupa su hueco entero, o dos seguidos si es de 64 bits en una pila de 32.
            let (a, z) = if param { (a & -hueco, (a & -hueco) + if hueco == 4 && z > (a & -4) + 4 { 8 } else { hueco }) } else { (a, z) };
            let w = ((z - a) as u64).next_power_of_two() * 8;
            if !seguro || w > 64 || (param && z < grupos[k].1) || (param && a / hueco > 50) {
                continue;
            }
            let v = if param { PARAM + (a / hueco) as u32 } else if (k as u32) < PARAM { k as u32 } else { LOCALES + k as u32 };
            self.var_w.insert(v, w as u8);
            for d in a..z {
                var.insert(d, (v, a));
                self.promovidas.insert(d);
            }
        }
        for b in 0..self.b.len() {
            let mut act: FxHashMap<u32, Id> = FxHashMap::default();
            let mut sub: FxHashMap<u32, Id> = FxHashMap::default();
            let ef = std::mem::take(&mut self.b[b].ef);
            for (dir, e) in ef {
                let d = match &e {
                    Ef::Leer { dir, .. } | Ef::Escribir { dir, .. } => pila(&self.g, *dir).and_then(|d| var.get(&d).map(|v| (d, *v))),
                    _ => None,
                };
                let Some((d, (v, base))) = d else {
                    self.b[b].ef.push((dir, e));
                    continue;
                };
                self.directas.insert(dir);
                let w = self.var_w[&v];
                let we = match &e { Ef::Leer { w, .. } | Ef::Escribir { w, .. } => *w, _ => 0 };
                let bit = self.conv.bits_en(w as i64 / 8, d - base, we as i64 / 8) as u64;
                let desp = self.g.k(bit, w);
                let mut actual = |s: &mut Self| *act.entry(v).or_insert_with(|| {
                    let (t, x) = s.g.tmp(w);
                    s.b[b].ent.push((v, t));
                    x
                });
                match e {
                    Ef::Leer { t, w: wl, .. } => {
                        let x = actual(self);
                        let x = self.g.bin(B::Shr, x, desp);
                        let x = self.g.un(U::Trunc, x, wl);
                        sub.insert(t, x);
                    }
                    Ef::Escribir { w: we, val, .. } => {
                        let x = if we == w {
                            val
                        } else {
                            let x = actual(self);
                            let m = self.g.k(!(masc(we) << bit), w);
                            let x = self.g.bin(B::And, x, m);
                            let v = self.g.un(U::Zext, val, w);
                            let v = self.g.bin(B::Shl, v, desp);
                            self.g.bin(B::Or, x, v)
                        };
                        act.insert(v, x);
                    }
                    _ => unreachable!(),
                }
            }
            self.b[b].sal = act.into_iter().collect();
            self.sust_tmp.extend(sub);
        }
        let sub: FxHashMap<Nodo, Id> = std::mem::take(&mut self.sust_tmp).into_iter().map(|(t, x)| (Nodo::Tmp(t), x)).collect();
        // Primero se resuelven las lecturas; los valores de entrada se enlazan al pasar a SSA.
        self.rehacer_con_salidas(&sub);
        self.a_ssa(false);
        // Lo que sigue en memoria forma el marco.
        let mut min = i64::MAX;
        for (a, _) in grupos.iter().filter(|g| g.0 < 0 && !var.contains_key(&g.0)) {
            min = min.min(*a);
        }
        min = min.min(min_neg);
        if min < 0 {
            self.marco = Some((min, (-min) as u64));
        }
        if self.conv.arq == Arq::X86 && self.conv.var_pila && !escapes.contains(&0) && !self.otra_pila {
            self.zona_desde = escapes.iter().copied().find(|e| *e >= self.conv.pila0 && (e - self.conv.pila0) % self.conv.hueco == 0);
        }
        if escapes.iter().any(|e| *e >= 0) || grupos.iter().any(|g| g.0 >= techo && !var.contains_key(&g.0)) {
            self.dudas.insert(TOMA_ZONA.into());
        }
    }
    fn rehacer_con_salidas(&mut self, sub: &FxHashMap<Nodo, Id>) {
        // `sal` contiene valores del grafo: se protegen durante la copia como si fueran efectos.
        let marcas: Vec<Vec<(u32, Id)>> = self.b.iter_mut().map(|b| std::mem::take(&mut b.sal)).collect();
        for (b, m) in self.b.iter_mut().zip(&marcas) {
            b.ef.extend(m.iter().map(|(v, x)| (*v as u64, Ef::Leer { t: u32::MAX, w: 0, dir: *x })));
        }
        self.rehacer(sub);
        for (b, m) in self.b.iter_mut().zip(&marcas) {
            let n = b.ef.len() - m.len();
            b.sal = b.ef.split_off(n).into_iter().map(|(v, e)| (v as u32, e.usa()[0])).collect();
        }
    }

    /// Hojas y nodos de los que depende un valor.
    fn depende(&self, i: Id, de: Id) -> bool {
        let mut pend = vec![i];
        let mut visto = FxHashSet::default();
        while let Some(i) = pend.pop() {
            if i == de {
                return true;
            }
            if visto.insert(i) {
                pend.extend(hijos(self.g.n(i)));
                match self.g.n(i) {
                    Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                    Nodo::Tmp(t) => pend.extend(self.b.iter().flat_map(|b| &b.ef).filter_map(|(_, e)| match e {
                        Ef::Leer { t: x, dir, .. } if *x == t => Some(*dir),
                        _ => None,
                    })),
                    _ => {}
                }
            }
        }
        false
    }
    /// ¿El valor sale de una operación de coma flotante?
    fn de_flotante(&self, i: Id) -> bool {
        let mut pend = vec![i];
        let mut visto = FxHashSet::default();
        while let Some(i) = pend.pop() {
            if !visto.insert(i) {
                continue;
            }
            match self.g.n(i) {
                Nodo::Bin(B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax, ..) | Nodo::Un(U::FSqrt | U::FConv | U::DeInt, _) => return true,
                Nodo::Reg(r) => if self.conv.es_vectorial(r) { return true },
                Nodo::Tmp(t) => if self.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Llamar { flot, .. } if flot == t)) { return true },
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                n => pend.extend(hijos(n)),
            }
        }
        false
    }
    /// Un valor de 80 bits que cabe exacto en `float` o `double`: ese valor y su ancho; 0 si es una constante.
    fn estrecha(&mut self, m: Id, se: Id, fases: bool) -> Option<(Id, u8)> {
        #[cfg(feature = "ampliado")]
        {
            use crate::f80::X;
            if let (Some(a), Some(b)) = (self.g.constante(m), self.g.constante(se)) {
                let v = crate::f80::opera(X::AF64, 0, [a, b, 0, 0], 64);
                let igual = [0, 1].map(|p| crate::f80::opera(X::DeF64, p, [v, 0, 0, 0], 64)) == [a, b];
                return igual.then(|| (self.g.k(v, 64), 0));
            }
            match (self.g.n(m), self.g.n(se)) {
                (Nodo::Real80(o @ (X::DeF32 | X::DeF64), 0, x), Nodo::Real80(p, 1, y)) if o == p && x[0] == y[0] => {
                    // El operando viene en una palabra de 64 bits: el ancho lo dice la conversión.
                    let w = if o == X::DeF32 { 32 } else { 64 };
                    return Some((self.g.un(U::Trunc, x[0], w), w));
                }
                (Nodo::Phi(p), Nodo::Phi(q)) if fases && self.phis[&p].b == self.phis[&q].b => {
                    let (b, ps, qs) = (self.phis[&p].b, self.phis[&p].args.clone(), self.phis[&q].args.clone());
                    let v: Vec<_> = ps.into_iter().zip(qs).map(|(x, y)| self.estrecha(x, y, false)).collect::<Option<_>>()?;
                    let w = if v.iter().all(|x| x.1 == 32) { 32 } else { 64 };
                    let args = v.into_iter().map(|(x, y)| if y == 32 && w == 64 { self.g.un(U::FConv, x, 64) } else { x }).collect();
                    let n = self.n_phi;
                    self.n_phi += 1;
                    self.phis.insert(n, Phi { b, args });
                    return Some((self.g.crudo(Nodo::Phi(n), w), w));
                }
                _ => {}
            }
        }
        let _ = (m, se, fases);
        None
    }
    /// ¿Valen lo mismo, también por cada camino?
    fn iguales(&self, a: Id, b: Id) -> bool {
        let (mut pend, mut visto) = (vec![(a, b)], FxHashSet::default());
        while let Some((a, b)) = pend.pop() {
            if a == b || !visto.insert((a, b)) {
                continue;
            }
            match (self.g.n(a), self.g.n(b)) {
                (Nodo::Phi(p), Nodo::Phi(q)) if self.phis[&p].b == self.phis[&q].b => pend.extend(self.phis[&p].args.iter().copied().zip(self.phis[&q].args.iter().copied())),
                _ => return false,
            }
        }
        true
    }
    /// ¿Pone por algún camino en el segundo registro real algo que no lee nadie después? Un compilador no escribe lo que no hace
    /// falta: es la otra mitad de lo que devuelve, aunque nadie llame a esta función. Por los demás tiene que volver con los dos
    /// reales que recibió, o con los que dejó otra función: da cuáles, que entonces también devuelven dos.
    fn pone_dos_reales(&self, r: Reg) -> Option<BTreeSet<u64>> {
        let mut otras = BTreeSet::new();
        let primeros: FxHashMap<u32, u64> = self.segundos_flot.values().map(|(d, t)| (*t, *d)).collect();
        // `de`: si vale lo que deja una llamada, aunque su firma aún no lo diga.
        let vale = |i: Id, r: Option<Reg>, de: &mut dyn FnMut(u32) -> bool| {
            let (mut pend, mut visto) = (vec![i], FxHashSet::default());
            while let Some(i) = pend.pop() {
                if !visto.insert(i) { continue }
                match self.g.n(i) {
                    Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                    Nodo::Reg(x) if Some(x) == r => {}
                    Nodo::Tmp(t) if de(t) => {}
                    _ => if self.basura(i, r, &mut FxHashSet::default()) { return false },
                }
            }
            true
        };
        for b in &self.b {
            let FinB::Retorna { flot, mas, .. } = &b.fin else { continue };
            let segundo = mas.first().is_some_and(|x| vale(*x, Some(r), &mut |t| self.segundos_flot.get(&t).is_some_and(|x| { otras.insert(x.0); true })));
            if !segundo || !vale(*flot, self.conv.flot, &mut |t| primeros.get(&t).is_some_and(|d| otras.contains(d))) { return None }
        }
        self.puesto_sin_leer(0).then_some(otras)
    }
    /// ¿Es una cuenta entre reales, y no un valor traído o al que solo se le cambian bits?
    fn calcula_real(&self, i: Id) -> bool {
        let (mut pend, mut visto) = (vec![i], FxHashSet::default());
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                Nodo::Const(_) | Nodo::Reg(_) | Nodo::Tmp(_) | Nodo::Indef(_) => {}
                Nodo::Un(U::Zext | U::Sext | U::Trunc | U::Not, x) => pend.push(x),
                Nodo::Bin(B::Or | B::And | B::Xor | B::Shl | B::Shr, a, b) => pend.extend([a, b]),
                _ => return true,
            }
        }
        false
    }
    /// ¿Se escribe para devolverlo el segundo registro real (0) o el tercero (1)? Sí, si alguna escritura llega a volver sin que
    /// nadie la lea por ningún camino: por uno solo no basta, que las cargas se adelantan a los saltos. Una cuenta puede estar
    /// solo por las excepciones que provoca (`math_force_eval`): tiene que haberla por todos.
    fn puesto_sin_leer(&self, k: usize) -> bool {
        let mut lee: Vec<bool> = self.b.iter().map(|b| b.otros[k] & ANTES != 0).collect();
        let mut pend: Vec<usize> = (0..self.b.len()).filter(|b| lee[*b]).collect();
        while let Some(b) = pend.pop() {
            for p in &self.b[b].pred {
                if self.b[*p].otros[k] == 0 && !std::mem::replace(&mut lee[*p], true) { pend.push(*p) }
            }
        }
        let mut pend: Vec<usize> = (0..self.b.len()).filter(|b| matches!(self.b[*b].fin, FinB::Retorna { .. })).collect();
        let (mut visto, mut todos) = (FxHashSet::default(), !pend.is_empty());
        while let Some(b) = pend.pop() {
            if !visto.insert(b) { continue }
            let x = self.b[b].otros[k];
            if x == 0 {
                todos &= b != 0;
                pend.extend(&self.b[b].pred);
            } else if x & ESCRITO == 0 || x & LEIDO != 0 || sucesores(&self.b[b].fin).into_iter().any(|s| lee[s]) {
                todos = false;
            } else if x & CALCULADO == 0 {
                return true;
            }
        }
        todos
    }
    fn retorno(&mut self, exigido: Option<Ret>) {
        self.enteros_de_paso();
        let m68k = self.conv.copia_ent().is_some();
        if m68k {
            // Quien llama solo puede leer el resultado en a0 si en todas las salidas es el mismo que en d0.
            let propio = self.b.iter().any(|b| matches!(&b.fin, FinB::Retorna { ent, mas, .. } if mas.first().is_none_or(|a| !self.iguales(*a, *ent))));
            if propio { self.modifica.pon(crate::m68k::PROPIO) }
            self.b.iter_mut().for_each(|b| if let FinB::Retorna { mas, .. } = &mut b.fin { mas.clear() });
        }
        self.dos_reales = self.conv.segundo_real().and_then(|r| self.pone_dos_reales(r));
        if self.conv.segundo_real().is_some() {
            self.b.iter_mut().for_each(|b| if let FinB::Retorna { mas, .. } = &mut b.fin { mas.clear() });
        }
        // La pila de la x87 tiene que quedar equilibrada: si al volver hay algo en ella, es el resultado.
        // Lo que dejó una función desconocida no cuenta mientras nadie lo pida, salvo que aquí mismo se use: entonces es un real.
        let sts: Vec<[Id; 3]> = self.b.iter().filter_map(|b| if let FinB::Retorna { st, .. } = b.fin { Some(st) } else { None }).collect();
        let lleno = |s: &Self, x: &[Id; 3]| s.g.constante(x[2]) == Some(0);
        let usados = if self.conv.arq.es_x86() { self.usados_con(&|e| e.usa(), &|f| if matches!(f, FinB::Retorna { .. }) { vec![] } else { f.usa() }) } else { FxHashSet::default() };
        let ajenos: FxHashSet<u32> = self.b.iter().flat_map(|b| &b.ef).filter_map(|e| match &e.1 {
            Ef::Llamar { st, firma, .. } if firma.as_ref().is_none_or(|f| f.ret != Ret::Real80) && !usados.contains(&Nodo::Tmp(st[0])) => Some(st[0]),
            _ => None,
        }).collect();
        let resto = |s: &Self, i: Id| {
            let (mut pend, mut visto) = (vec![i], FxHashSet::default());
            while let Some(i) = pend.pop() {
                match s.g.n(i) {
                    _ if !visto.insert(i) => {}
                    Nodo::Indef(_) => return true,
                    Nodo::Tmp(t) if ajenos.contains(&t) => return true,
                    Nodo::Phi(p) => pend.extend(&s.phis[&p].args),
                    // Extendido, recortado o elegido, un resto lo sigue siendo; lo que calcula la x87, no.
                    n if !es_real80(n) => pend.extend(hijos(n)),
                    _ => {}
                }
            }
            false
        };
        let real = self.conv.x87() && exigido != Some(Ret::Nada) && if matches!(exigido, Some(Ret::Real80)) || self.conv.flot.is_none() && matches!(exigido, Some(Ret::Flotante(_))) {
            sts.iter().any(|x| self.g.constante(x[2]) != Some(1))
        } else {
            sts.iter().any(|x| lleno(self, x) && !resto(self, x[0])) && sts.iter().all(|x| lleno(self, x))
        };
        // En m68k fp0 es un registro más: haberlo usado no quiere decir que se devuelva. Como con RAX y XMM0, gana el entero
        // si se fijó a propósito o sale del real.
        self.pisa_real = m68k && self.pisa_real(false);
        let mezcla = m68k && real && !self.pisa_real && self.pisa_real(true);
        if mezcla { self.dudas.insert("el valor de retorno puede ser entero o de coma flotante".into()); }
        let real = !mezcla && real && (!m68k || !self.pisa_real && {
            let ents: Vec<(Id, Id)> = self.b.iter().filter_map(|b| if let FinB::Retorna { ent, st, .. } = b.fin { Some((ent, st[0])) } else { None }).collect();
            let en = ents.iter().all(|x| !self.basura(x.0, Some(self.conv.ent), &mut FxHashSet::default()));
            if en { self.dudas.insert("el valor de retorno puede ser entero o de coma flotante".into()); }
            match exigido {
                Some(x) => matches!(x, Ret::Real80 | Ret::Flotante(_)),
                None => !en || !ents.iter().any(|x| self.g.constante(x.0).is_some() || self.depende(x.0, x.1)),
            }
        });
        if real {
            let cortos: Option<Vec<(Id, u8)>> = if self.conv.flot.is_some() || exigido == Some(Ret::Real80) { None } else { sts.iter().map(|x| self.estrecha(x[0], x[1], true)).collect() };
            let w = cortos.as_ref().map(|c| if c.iter().all(|x| x.1 == 32) { 32 } else { 64 });
            self.ret = w.map_or(Ret::Real80, Ret::Flotante);
            let z = self.g.k(0, 64);
            let mut k = 0;
            for b in 0..self.b.len() {
                if let FinB::Retorna { a, .. } = self.b[b].fin {
                    if self.g.constante(a).is_none() {
                        self.dudas.insert("vuelve a una dirección que no parece la de quien la llamó".into());
                    }
                    let (ent, seg, flot) = match (&cortos, w) {
                        (Some(c), Some(w)) => (z, z, if c[k].1 == 32 && w == 64 { self.g.un(U::FConv, c[k].0, 64) } else { c[k].0 }),
                        _ => (sts[k][0], sts[k][1], z),
                    };
                    k += 1;
                    self.b[b].fin = FinB::Retorna { ent, flot, seg, a: z, st: [z; 3], mas: vec![] };
                }
            }
        } else {
            if sts.iter().any(|x| self.g.constante(x[2]) != Some(1)) && self.conv.x87() {
                self.modifica.pon(Reg::vacio(0));
            }
            self.retorno_en_registros(exigido.filter(|x| *x != Ret::Real80));
        }
        self.votos();
    }
    /// De una llamada sin firma solo se recoge un resultado. Si se usa el flotante, lo que quedó en el registro entero
    /// es un resto: que siga ahí al volver, o al llamar a otra, no prueba que nadie lo quiera.
    fn enteros_de_paso(&mut self) {
        let m68k = self.conv.copia_ent().is_some();
        let pares: Vec<(u32, u32)> = self.b.iter().flat_map(|b| &b.ef).filter_map(|(_, e)| match e {
            Ef::Llamar { t, flot, st, firma, .. } if firma.as_ref().is_none_or(|f| f.ret == Ret::Desconocido) => Some((*t, if m68k { st[0] } else { *flot })),
            _ => None,
        }).collect();
        if pares.is_empty() || self.conv.flot.is_none() && !m68k {
            return;
        }
        let u = self.usados_con(&|e| match e {
            Ef::Llamar { firma, .. } if firma.as_ref().is_none_or(|f| f.variadica || f.ret == Ret::Desconocido) => e.usa().into_iter().filter(|i| !matches!(self.g.n(*i), Nodo::Tmp(_) | Nodo::Phi(_))).collect(),
            _ => e.usa(),
        }, &|f| if matches!(f, FinB::Retorna { .. }) { vec![] } else { f.usa() });
        self.restos.extend(pares.iter().filter(|(t, f)| u.contains(&Nodo::Tmp(*f)) && !u.contains(&Nodo::Tmp(*t))).map(|x| x.0));
    }
    /// La mitad baja de un valor hecho de dos.
    fn baja(&self, i: Id) -> Option<Id> {
        let Nodo::Bin(B::Or, a, b) = self.g.n(i) else { return None };
        [(a, b), (b, a)].into_iter().find(|x| matches!(self.g.n(x.1), Nodo::Bin(B::Shl, _, k) if self.g.constante(k) == Some(32))).map(|x| x.0)
    }
    /// En los convenios que devuelven un `float` en la mitad alta: ¿es solo un resto la otra mitad?
    fn mitad_alta(&self, i: Id) -> bool {
        let Some(x) = self.baja(i) else { return false };
        let (mut pend, mut visto) = (vec![x], FxHashSet::default());
        while let Some(x) = pend.pop() {
            if !visto.insert(x) { continue }
            match self.g.n(x) {
                Nodo::Un(U::Zext, y) => pend.push(y),
                // Media parte de un valor de 64 bits, sin la otra: es lo que quedaba en el registro.
                Nodo::Un(U::Trunc, y) if self.g.w(y) == 64 => {}
                Nodo::Un(U::Trunc, y) => pend.push(y),
                Nodo::Bin(B::And, _, k) if self.g.w(x) == 64 && self.g.constante(k) == Some(0xffff_ffff) => {}
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                _ => if !self.basura(x, self.conv.flot, &mut FxHashSet::default()) { return false },
            }
        }
        true
    }
    /// Qué registros de retorno son los últimos escritos en los caminos que llegan a volver: bit 0, el entero; bit 1, el real.
    fn ultimos(&self) -> u8 {
        let mut pend: Vec<usize> = (0..self.b.len()).filter(|b| matches!(self.b[*b].fin, FinB::Retorna { .. })).collect();
        let (mut visto, mut r) = (FxHashSet::default(), 0);
        while let Some(b) = pend.pop() {
            if !visto.insert(b) { continue }
            match self.b[b].ultimo {
                0 => pend.extend(&self.b[b].pred),
                x => r |= x,
            }
        }
        r
    }
    /// Con registros reales de 32 bits por parejas (o32), un `float` escribe la mitad baja y deja la otra como estaba. ¿Es eso lo
    /// que hay en `i`? Lo primero, si puede ser un `float`; lo segundo, si además no puede ser otra cosa.
    fn mitad_baja(&self, i: Id) -> (bool, bool) {
        let (mut pend, mut visto, mut seguro) = (vec![(i, false)], FxHashSet::default(), false);
        while let Some((x, alta)) = pend.pop() {
            if !visto.insert((x, alta)) { continue }
            // La mitad alta de una pareja, en su sitio.
            let alto = |i: Id| match self.g.n(i) {
                Nodo::Bin(B::Shl, y, k) if self.g.constante(k) == Some(32) => Some((y, true)),
                Nodo::Bin(B::And, y, k) if self.g.constante(k) == Some(!masc(32)) => Some((y, false)),
                _ => None,
            };
            // `alta`: `x` ya es solo la mitad alta. Si no, es la pareja, de la que importa la mitad alta.
            match self.g.n(x) {
                Nodo::Phi(p) => pend.extend(self.phis[&p].args.iter().map(|a| (*a, alta))),
                Nodo::Reg(r) if Some(r) == self.conv.flot => seguro = true,
                Nodo::Indef(_) => seguro = true,
                Nodo::Un(U::Zext | U::Trunc, y) if alta => pend.push((y, true)),
                Nodo::Bin(B::Shr, y, k) if alta && self.g.constante(k) == Some(32) => pend.push((y, false)),
                Nodo::Tmp(t) if !alta => {
                    if !self.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Llamar { flot, .. } if flot == t)) { return (false, false) }
                }
                Nodo::Bin(B::Or, a, b) if !alta => {
                    let Some((h, lo)) = alto(a).map(|h| (h, b)).or(alto(b).map(|h| (h, a))) else { return (false, false) };
                    // La mitad baja de un `double` no sale de una cuenta entre `float`: la otra es un resto, sea lo que sea.
                    // Una constante sobre la mitad alta de otra cosa tampoco lo desmiente (`1.0f`), pero no basta.
                    if self.g.opera_float(lo) { seguro = true } else if self.g.constante(lo).is_none_or(|k| k == 0) { pend.push(h) }
                }
                // Un 0.0 no se ve en la mitad baja.
                _ => match alto(x).filter(|_| !alta) { Some(h) => pend.push(h), None => return (false, false) },
            }
        }
        (true, seguro)
    }
    /// De una llamada sin firma de la que se usa el real, lo que queda en el registro de los enteros es un resto.
    fn uno_solo(&mut self) {
        if self.conv.go.is_some() { return }
        let firmes = self.usados_con(&|e| e.usa(), &|f| if matches!(f, FinB::Retorna { .. }) { vec![] } else { f.usa() });
        let usa = |t: &u32| firmes.contains(&Nodo::Tmp(*t));
        let sobran: Vec<u32> = self.b.iter().flat_map(|b| &b.ef).filter_map(|e| match &e.1 {
            Ef::Llamar { t, flot, st, firma, .. } if firma.as_ref().is_none_or(|f| f.ret == Ret::Desconocido) && !usa(t) && (usa(flot) || usa(&st[0])) => Some(*t),
            _ => None,
        }).collect();
        self.restos.extend(sobran);
    }
    fn retorno_en_registros(&mut self, exigido: Option<Ret>) {
        let m68k = self.conv.copia_ent().is_some();
        // Si tampoco de esta se sabe, lo que dejan las otras es lo que devuelve.
        if self.quiza { self.restos.retain(|t| !self.dudosos.contains(t)) }
        self.uno_solo();
        let rs: Vec<(Id, Id)> = self.b.iter().filter_map(|b| if let FinB::Retorna { ent, flot, .. } = b.fin { Some((ent, flot)) } else { None }).collect();
        let vale = |s: &Self, f: fn(&(Id, Id)) -> Id, r| !rs.is_empty() && rs.iter().all(|x| !s.basura(f(x), Some(r), &mut FxHashSet::default()));
        // Un registro de argumentos que al volver vale lo que al entrar. Si se perdió y se ha repuesto, es para devolverlo.
        let salidas: Vec<(usize, Id, Id)> = self.b.iter().enumerate().filter_map(|(k, b)| if let FinB::Retorna { ent, flot, .. } = b.fin { Some((k, ent, flot)) } else { None }).collect();
        let propio = |s: &Self, k: usize, r: Option<Reg>| -> Vec<(bool, u8)> {
            let Some(r) = r.filter(|r| if k == 0 { s.conv.enteros.contains(r) } else { s.conv.flotantes.contains(r) }) else { return vec![] };
            let est = s.repuesto(k);
            salidas.iter().map(|x| s.propio(if k == 0 { x.1 } else { x.2 }, x.0, r, &est, &mut FxHashSet::default())).collect()
        };
        let (pasa, recoge) = self.intactas();
        self.recoge = recoge;
        let (pe, pf) = (propio(self, 0, Some(self.conv.ent)), propio(self, 1, self.conv.flot));
        let hay = |v: &[(bool, u8)]| !v.is_empty() && v.iter().all(|x| !x.0) && v.iter().any(|x| x.1 != 0);
        // Al cambiar de ventana, SPARC repone siempre los registros de argumentos.
        let ventana = matches!(self.conv.arq, Arq::Sparc(_));
        let repone = |v: &[(bool, u8)]| !ventana && hay(v) && v.iter().all(|x| x.1 == 0 || x.1 & REPUESTO != 0);
        // Aunque lo pida quien llama, tiene que ser suyo: lo ha repuesto o lo usa para algo más que volver. Si no, quien llama
        // recoge lo que ya había ahí antes.
        let usadas = if exigido.is_some() && !(pe.is_empty() && pf.is_empty()) { self.usados_con(&|e| e.usa(), &|f| if matches!(f, FinB::Retorna { .. }) { vec![] } else { f.usa() }) } else { FxHashSet::default() };
        // Y si en otra salida solo queda un resto, no hay qué devolver.
        let cabe = |v: &[(bool, u8)], r: Option<Reg>| !v.iter().any(|x| x.0) && v.iter().any(|x| !x.0 && x.1 != 0) && (!ventana && v.iter().any(|x| x.1 & !INTACTO != 0) || r.is_some_and(|r| usadas.contains(&Nodo::Reg(r))));
        let (en, fl) = (vale(self, |x| x.0, self.conv.ent) || repone(&pe), self.conv.flot.is_some_and(|r| vale(self, |x| x.1, r)) || repone(&pf));
        // Una llamada deja cosas distintas en los dos registros. Si por todos los caminos llevan lo mismo, alguien lo copió de
        // uno a otro para devolverlo: así acaban, sin optimizar, las funciones que devuelven un real.
        let copia = self.conv.flot.is_some() && !rs.is_empty() && rs.iter().all(|x| x.0 == x.1) && rs.iter().any(|x| self.g.constante(x.0).is_none() && !matches!(self.g.n(x.0), Nodo::Indef(_)));
        // El destino de la copia es el último que se escribió: los bits de un real se devuelven justo al revés.
        let ultimos = if copia { self.ultimos() } else { 0 };
        let (copiado, a_bits) = (copia && ultimos & 1 == 0, ultimos == 1);
        // Lo que alguna salida pone ahí para devolverlo se devuelve, aunque por otra solo quede un resto: es que no se llega a ella
        // o que ahí no importa. Sin esto, si solo la llaman por un puntero, nadie diría que falta.
        let en = en || !fl && !copiado && exigido.is_none() && self.a_proposito(false);
        let fl = fl || copiado;
        if !m68k { self.pisa_real = !copiado && self.pisa_real(false) }
        let segs: Vec<Id> = self.b.iter().filter_map(|b| if let FinB::Retorna { seg, .. } = b.fin { Some(seg) } else { None }).collect();
        // Dos `double` solo si todas las salidas los fijan; si no, se decide como si nadie los hubiera pedido.
        let par_doble = exigido == Some(Ret::ParFlot) && (self.dos_reales.is_some() || fl && segs.iter().all(|x| !self.basura(*x, Some(self.conv.segundo(Ret::ParFlot)), &mut FxHashSet::default())));
        self.fija_segundo = exigido != Some(Ret::ParFlot) && !segs.is_empty() && segs.iter().all(|x| !self.a_medias(*x, self.conv.seg) && !self.basura(*x, Some(self.conv.seg), &mut FxHashSet::default()));
        let exigido = exigido.filter(|x| *x != Ret::ParFlot || par_doble);
        if self.conv.flot.is_some() {
            // Sin nada propio en el de los enteros, lo que se ha puesto en el de los reales es para devolverlo.
            let solo = |x: &(Id, Id)| self.g.constante(x.0).is_some() || x.0 == x.1 || !self.trae_algo(x.0, Some(self.conv.ent));
            let clase = if fl && rs.iter().any(|x| self.de_flotante(x.1)) || fl && rs.iter().all(solo) { Real::Seguro } else if rs.iter().any(|x| self.trae_algo(x.1, self.conv.flot)) { Real::Quiza } else { Real::Ajeno };
            self.real = (clase, rs.iter().flat_map(|x| self.deja_real(x.0, x.1)).collect());
        }
        // RAX sirve también de borrador, XMM0 rara vez: con ambos, entero solo si RAX se fijó
        // a propósito (una constante) o sale de convertir el valor de XMM0.
        // Una página de datos o los bits altos de un real, que se cargan en el entero para llegar a otra cosa, dicen que es un borrador.
        // Un solo bit no, si no pasa de los de un `int`: puede ser el menor entero o una opción. El 52 es el menor `double` normal.
        let borrador = rs.iter().any(|x| self.g.constante(x.0).is_some_and(|c| {
            let v = signo(c, if c <= u32::MAX as u64 { 32 } else { 64 }).unsigned_abs();
            v >= 1 << 16 && v & 0xfff == 0 && (v.count_ones() > 1 || v > 1 << 32 && v < 1 << 63)
        }));
        let flotante = match exigido {
            // Alguna salida tiene que dejar algo en XMM0, aunque sea lo que dejó ahí otra función del programa: si quien
            // llama a esta lo usa, es aquella la que lo devuelve, y `votos` se lo pide.
            Some(x) => matches!(x, Ret::Flotante(_) | Ret::ParFlot) && (self.real.0 != Real::Ajeno || !self.real.1.is_empty() || cabe(&pf, self.conv.flot)),
            // Copiar estructuras o poner ceros también pasa por XMM0: hace falta una señal de cálculo.
            // Si no hace nada más y no deja nada en RAX, ese es su resultado.
            None if copiado => true,
            None if a_bits => false,
            None if fl && !rs.iter().any(|x| self.trae_algo(x.0, Some(self.conv.ent))) && !self.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Escribir { .. } | Ef::Llamar { .. })) => true,
            None => fl && (repone(&pf) || rs.iter().any(|x| self.de_flotante(x.1))) && !(en && !borrador && rs.iter().any(|x| self.elegido(x.0) || x.0 != x.1 && self.depende(x.0, x.1))),
        };
        let cortas: FxHashSet<u32> = self.b.iter().flat_map(|b| &b.ef).filter_map(|e| match &e.1 {
            Ef::Llamar { t, firma: Some(Firma { ret: Ret::Entero(32), .. }), .. } => Some(*t),
            Ef::Llamar { flot, firma: Some(Firma { ret: Ret::Flotante(32), .. }), .. } => Some(*flot),
            _ => None,
        }).collect();
        let corto = |s: &Self, i: Id| matches!(s.g.n(i), Nodo::Tmp(t) if cortas.contains(&t))
            || matches!(s.g.n(i), Nodo::Un(U::Zext, y) if s.g.w(y) <= 32)
            || s.g.constante(i).is_some_and(|c| c <= u32::MAX as u64);
        let entero = |s: &Self, i: Id| if s.conv.corto == Corto::Ceros { corto(s, i) } else {
            // La mitad alta tiene que ser copia del signo.
            matches!(s.g.n(i), Nodo::Un(U::Sext, y) if s.g.w(y) <= 32) || matches!(s.g.n(i), Nodo::Un(U::Zext, y) if s.g.w(y) < 32) || s.g.constante(i).is_some_and(|c| signo(c, 32) as u64 == c)
        };
        // `cvtsd2ss` deja en la mitad alta la del `double` de origen: el valor es el `float` de la baja.
        let mezcla = |s: &Self, i: Id| match s.g.n(i) {
            Nodo::Bin(B::Or, a, b) => [(a, b), (b, a)].into_iter().any(|(a, b)| matches!(s.g.n(a), Nodo::Un(U::Zext, y) if s.g.w(y) == 32) && matches!(s.g.n(b), Nodo::Bin(B::And, _, m) if s.g.constante(m) == Some(!masc(32)))),
            _ => false,
        };
        let real = |s: &Self, i: Id| if s.conv.real_alto() { s.mitad_alta(i) } else if s.conv.encajado { encajado(&s.g, i).is_some() } else {
            let (mut pend, mut visto) = (vec![i], FxHashSet::default());
            while let Some(i) = pend.pop() {
                match s.g.n(i) {
                    _ if !visto.insert(i) || corto(s, i) || mezcla(s, i) => {}
                    Nodo::Phi(p) => pend.extend(&s.phis[&p].args),
                    // Cambiar solo el signo de la mitad baja.
                    Nodo::Bin(B::Xor | B::And | B::Or, x, k) if s.g.constante(k).is_some_and(|k| k <= u32::MAX as u64) => pend.push(x),
                    _ => return false,
                }
            }
            true
        };
        let mitad = self.conv.ptr == 32;
        // Una estructura devuelta por dirección: vuelve con ella en EAX y la retira de la pila. EDX es un resto.
        let estructura = self.conv.arq == Arq::X86 && self.limpia == 4 && !rs.is_empty() && rs.iter().all(|x| {
            let i = if let Nodo::Un(U::Zext, y) = self.g.n(x.0) { y } else { x.0 };
            self.entrada(i) == Some(Reg((PARAM + 1) as u8))
        });
        self.ret = if rs.is_empty() && self.b.iter().any(|b| matches!(b.fin, FinB::Indirecto { .. })) {
            // Vuelve por donde no se ha podido seguir: decir que no devuelve nada confundiría a quien la llama.
            exigido.unwrap_or(Ret::Desconocido)
        } else if exigido == Some(Ret::Nada) {
            Ret::Nada
        } else if par_doble {
            Ret::ParFlot
        } else if flotante {
            // Un `float` ocupa la mitad baja y deja ceros encima.
            let bajas: Vec<_> = if self.conv.real_bajo() { rs.iter().map(|x| self.mitad_baja(x.1)).collect() } else { vec![] };
            let baja = bajas.iter().all(|x| x.0) && bajas.iter().any(|x| x.1);
            // Con la mitad baja sin poner en alguna salida no es un `double`, y lo que devuelva otra función se toma como `float`.
            let sin_poner = |i: Id| self.baja(i).is_some_and(|x| self.basura(x, self.conv.flot, &mut FxHashSet::default()));
            let de_otra = |i: Id| matches!(self.g.n(i), Nodo::Tmp(t) if self.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Llamar { flot, .. } if flot == t)));
            let baja = baja || self.conv.real_alto() && rs.iter().all(|x| self.mitad_alta(x.1) || de_otra(x.1)) && rs.iter().any(|x| sin_poner(x.1));
            Ret::Flotante(if baja || rs.iter().all(|x| real(self, x.1)) && rs.iter().any(|x| self.g.constante(x.1).is_none()) { 32 } else { 64 })
        } else if exigido == Some(Ret::Par) && !estructura && self.b.iter().any(|b| matches!(b.fin, FinB::Retorna { seg, .. } if self.trae_algo(seg, Some(self.conv.seg)))) {
            if mitad { Ret::Entero(64) } else { Ret::Par }
        } else if mitad && en && !estructura && !matches!(exigido, Some(Ret::Par)) && self.fija_segundo && self.a_proposito(true) {
            // La mitad alta de un resultado de 64 bits, aunque nadie que se vea la recoja.
            Ret::Entero(64)
        } else if en || matches!(exigido, Some(Ret::Entero(_))) && (rs.iter().any(|x| self.trae_algo(x.0, Some(self.conv.ent))) || cabe(&pe, Some(self.conv.ent))) {
            // Con que en un camino los bits altos sean lo que dejó una llamada, quien llama no puede contar con ellos.
            let sucios = self.sucios();
            let w = if self.conv.corto == Corto::Signo { 64 } else { rs.iter().map(|x| self.definidos(x.0, true, &sucios, &mut FxHashMap::default())).filter(|w| *w >= 8).min().unwrap_or(64) };
            let w = if mitad && w >= 32 { 64 } else { w };
            self.sucia = w < 64;
            Ret::Entero(match w { 8..16 => 8, 16..32 => 16, 32..64 => 32, _ if mitad || rs.iter().all(|x| entero(self, x.0)) => 32, _ if self.corto => { self.sucia = true; 32 } _ => 64 })
        } else {
            Ret::Nada
        };
        if matches!(exigido, Some(Ret::Flotante(_) | Ret::Entero(_))) && self.conv.flot.is_some() && matches!(self.ret, Ret::Flotante(_)) != matches!(exigido, Some(Ret::Flotante(_))) {
            self.dudas.insert("quien la llama usa otro resultado que el que se ve en su código".into());
        }
        // Al volver, el registro tiene con seguridad su parámetro: devolverlo es fiel, sea o no `void` el original. En SPARC no
        // se hace: con la ventana acaba así una de cada cuatro funciones, casi siempre por casualidad.
        if self.ret == Ret::Nada && self.quiza && !ventana {
            let fines: Vec<FinB> = self.b.iter().map(|b| b.fin.clone()).collect();
            let z = self.g.k(0, 64);
            self.b.iter_mut().for_each(|b| if let FinB::Retorna { ent, flot, seg, .. } = &mut b.fin { (*ent, *flot, *seg) = (z, z, z) });
            let ps = self.parametros();
            self.b.iter_mut().zip(fines).for_each(|(b, f)| b.fin = f);
            let suyo = |v: &[(bool, u8)], r: Option<Reg>| if !hay(v) { None } else {
                ps.iter().find(|p| Some(self.conv.registro(p.0)) == r).map(|p| p.1).or(v.iter().any(|x| x.1 & REPUESTO != 0).then_some(64))
            };
            match (suyo(&pe, Some(self.conv.ent)), suyo(&pf, self.conv.flot)) {
                (Some(w), None) => {
                    // En otros caminos puede quedar algo que solo se sabe en parte, o nada.
                    let sucios = self.sucios();
                    let sabe = rs.iter().map(|x| self.definidos(x.0, false, &sucios, &mut FxHashMap::default())).min().unwrap_or(0);
                    let w = match if mitad { 32 } else if self.conv.corto == Corto::Signo { 64 } else { w }.min(sabe) { 64.. => 64, 32.. => 32, 16.. => 16, 8.. => 8, _ => 0 };
                    if w > 0 && (w == 64 || mitad || self.conv.corto != Corto::Signo) {
                        self.ret = Ret::Entero(w);
                        self.sucia = w < 64 && !mitad;
                    }
                }
                (None, Some(w)) if rs.iter().all(|x| self.definidos(x.1, false, &FxHashMap::default(), &mut FxHashMap::default()) == 64) => self.ret = Ret::Flotante(w),
                _ => {}
            }
        }
        if self.ret == Ret::Nada && exigido.is_none() {
            self.pasa = self.deja_pasar();
            self.pasa.extend(&pasa);
            self.pasa.sort_unstable();
            self.pasa.dedup();
        }
        if en && fl && !copiado {
            self.dudas.insert("el valor de retorno puede ser entero o de coma flotante".into());
        }
        for b in 0..self.b.len() {
            if let FinB::Retorna { ent, flot, seg, a, .. } = self.b[b].fin {
                let z = self.g.k(0, 64);
                if self.g.constante(a).is_none() && self.entrada(self.sin_bit0(a)) != self.conv.enlace {
                    self.dudas.insert("vuelve a una dirección que no parece la de quien la llamó".into());
                }
                let (ent, flot, seg) = match self.ret {
                    Ret::Entero(64) if mitad => {
                        let (ent, seg) = if self.conv.mayor() { (seg, ent) } else { (ent, seg) };
                        let (lo, k) = (self.g.un(U::Trunc, ent, 32), self.g.k(32, 64));
                        let (lo, hi) = (self.g.un(U::Zext, lo, 64), self.g.bin(B::Shl, seg, k));
                        (self.g.bin(B::Or, hi, lo), z, z)
                    }
                    Ret::Par => (ent, z, seg),
                    Ret::ParFlot => (flot, z, seg),
                    Ret::Entero(w) => (self.g.un(U::Trunc, ent, w), z, z),
                    Ret::Flotante(32) if self.conv.real_alto() => {
                        let k = self.g.k(32, 64);
                        let v = self.g.bin(B::Shr, flot, k);
                        (z, self.g.un(U::Trunc, v, 32), z)
                    }
                    Ret::Flotante(w) => (z, self.g.un(U::Trunc, flot, w), z),
                    _ => (z, z, z),
                };
                self.b[b].fin = FinB::Retorna { ent, flot, seg, a: z, st: [z; 3], mas: vec![] };
            }
        }
        // Sin tocarlo nunca, solo cuenta si es un parámetro: si no, cualquier función devolvería lo que no conoce.
        if self.ret == Ret::Nada && exigido.is_none() {
            let ps = self.parametros();
            for (v, r) in [(&pe, Some(self.conv.ent)), (&pf, self.conv.flot)] {
                if hay(v) && (!ventana && v.iter().any(|x| x.1 & REPUESTO != 0) || ps.iter().any(|p| Some(self.conv.registro(p.0)) == r)) { self.ambigua = true }
            }
        }
    }
    /// JALR (RISC-V) borra el bit 0 del destino, que en una dirección de vuelta ya es 0. En ARM elige el modo. Con
    /// 32 bits, la mitad alta del registro es siempre 0.
    fn sin_bit0(&self, a: Id) -> Id {
        let mut i = a;
        while let Nodo::Un(U::Zext, x) = self.g.n(i) {
            i = x;
        }
        match self.g.n(i) {
            Nodo::Bin(B::Add, x, k) if matches!(self.conv.arq, Arq::Sparc(_)) && self.g.constante(k).is_some_and(|k| self.conv.es_vuelta(0, k)) => x,
            Nodo::Bin(B::And, x, k) if self.conv.enlace.is_some() && self.g.constante(k) == Some(masc(self.g.w(i)) & !1) => x,
            _ if self.conv.ptr == 32 && self.conv.enlace.is_some() => i,
            _ => a,
        }
    }
    /// Resultados cuyos bits altos no pone nadie: cuántos devuelve y la llamada que los da. Se miran las firmas ya
    /// definitivas: a quién se llama puede haberse sabido después de construir la función.
    fn sucios(&self) -> FxHashMap<u32, (u8, u64)> {
        self.b.iter().flat_map(|b| &b.ef).filter_map(|(d, e)| match e {
            Ef::Llamar { t, a, firma: Some(f @ Firma { ret: Ret::Entero(w), .. }), .. } if es_sucia(self.conv, a, Some(f)) => Some((*t, (*w, *d))),
            _ => None,
        }).collect()
    }
    /// Cuántos bits de este valor, desde el más bajo, no dependen de lo que una llamada dejó sin definir; 64 si son todos.
    /// `solo`: es lo que se devuelve, sin más cuentas. Entonces el camino que no trae nada no importa: quien llama no mira
    /// ahí el resultado.
    fn definidos(&self, i: Id, solo: bool, sucios: &FxHashMap<u32, (u8, u64)>, visto: &mut FxHashMap<Id, u8>) -> u8 {
        if !solo {
            if let Some(w) = visto.get(&i) {
                return *w;
            }
        } else if visto.contains_key(&i) {
            return 0;
        }
        visto.insert(i, 64);
        let sigue = solo && matches!(self.g.n(i), Nodo::Phi(_));
        let mut de = |i: Id| self.definidos(i, sigue, sucios, visto);
        let w = match self.g.n(i) {
            Nodo::Indef(_) => 0,
            // Lo que hubiera al entrar donde se devuelve el resultado, si por ahí no llegan argumentos.
            Nodo::Reg(r) if r == self.conv.ent && !self.conv.enteros.contains(&r) => 0,
            Nodo::Tmp(t) => if self.restos.contains(&t) { 0 } else { sucios.get(&t).map_or(64, |x| x.0) },
            Nodo::Phi(p) => self.phis[&p].args.iter().map(|a| de(*a)).filter(|w| !solo || *w > 0).min().unwrap_or(0),
            Nodo::Si(_, a, b) => de(a).min(de(b)),
            Nodo::Un(U::Trunc, a) => match de(a) { x if x < self.g.w(i) => x, _ => 64 },
            Nodo::Un(U::Zext | U::Sext | U::Not | U::Neg, a) => de(a),
            Nodo::Bin(B::And, a, k) if let Some(k) = self.g.constante(k) => match de(a) { 64 => 64, x => ((k >> x << x).trailing_zeros() as u8).min(64) },
            Nodo::Bin(B::Shl, a, k) if let Some(k) = self.g.constante(k) => (de(a) as u64).saturating_add(k).min(64) as u8,
            Nodo::Bin(B::Add | B::Sub | B::Mul | B::And | B::Or | B::Xor, a, b) => de(a).min(de(b)),
            n => if hijos(n).into_iter().all(|h| de(h) == 64) { 64 } else { 0 },
        };
        visto.insert(i, w);
        w
    }
    /// Quien usa los bits altos de un `int` contradice la firma de la función que lo devolvió.
    fn contradice_mitad(&mut self) {
        let sucios = self.sucios();
        if sucios.is_empty() {
            return;
        }
        let pide = self.demanda();
        let d = pide.iter().filter_map(|(i, n)| match self.g.n(*i) { Nodo::Tmp(t) => sucios.get(&t).filter(|x| *n > x.0).map(|x| (x.1, x.0, *n)), _ => None }).min();
        if let Some((d, w, n)) = d {
            self.dudas.insert(format!("usa {n} bits del resultado de la llamada de 0x{d:x}, que solo devuelve {w}"));
        }
    }
    fn tras_recorte(&self, i: Id) -> Nodo {
        match self.g.n(i) { Nodo::Un(U::Trunc | U::Zext, x) => self.g.n(x), n => n }
    }
    /// De lo que se devuelve en el segundo registro, lo que no es solo el resto de una llamada: el segundo resultado
    /// de una función cuenta si por el mismo camino se devuelve también el primero.
    fn segundos_firmes(&self, ent: Id, seg: Id, parejas: &FxHashMap<u32, u32>) -> Vec<Id> {
        let (mut pend, mut visto, mut firmes) = (vec![(ent, seg)], FxHashSet::default(), vec![]);
        while let Some((e, s)) = pend.pop() {
            if !visto.insert((e, s)) {
                continue;
            }
            match (self.g.n(s), self.g.n(e)) {
                (Nodo::Phi(p), Nodo::Phi(q)) if self.phis[&p].b == self.phis[&q].b => pend.extend(self.phis[&q].args.iter().copied().zip(self.phis[&p].args.iter().copied())),
                (Nodo::Phi(p), _) => pend.extend(self.phis[&p].args.iter().map(|a| (e, *a))),
                _ => match self.tras_recorte(s) {
                    Nodo::Tmp(t) if parejas.get(&t).is_some_and(|t| !self.sale_de(e, *t)) => {}
                    _ => firmes.push(s),
                },
            }
        }
        firmes
    }
    /// Lo que se usa, sin contar los segundos argumentos vectoriales que solo se dejan pasar: el segundo resultado de
    /// una llamada cuenta si con él se pasa también el primero.
    fn usados_en_pareja(&self) -> FxHashSet<Nodo> {
        self.usados_con(&|e| {
            let mut u = e.usa();
            // Sin firma, los argumentos son una suposición.
            if let Ef::Llamar { firma: None, .. } = e {
                u.retain(|i| !matches!(self.g.n(*i), Nodo::Tmp(t) if self.segundos_flot.contains_key(&t)));
            }
            if let Ef::Llamar { args, firma: Some(f), .. } = e {
                let en = |n: u8| f.params.iter().position(|p| p.0 == Lugar::Flotante(n)).and_then(|k| args.get(k).copied());
                if let Some(x) = en(1) {
                    if self.segundos_flot.iter().any(|(t, (_, flot))| self.sale_de(x, *t) && en(0).is_none_or(|y| !self.sale_de(y, *flot))) {
                        u.retain(|i| *i != x);
                    }
                }
            }
            u
        }, &|f| f.usa())
    }
    fn sale_de(&self, i: Id, t: u32) -> bool {
        let (mut pend, mut visto) = (vec![i], FxHashSet::default());
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                Nodo::Tmp(x) if x == t => return true,
                Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                n => pend.extend(hijos(n)),
            }
        }
        false
    }
    /// Lo que se usa del resultado de cada llamada, por si contradice la firma.
    fn votos(&mut self) {
        let mut restos = vec![];
        let mitad = self.conv.ptr == 32;
        self.quitar_muertos();
        self.rehacer(&FxHashMap::default());
        let u = self.usados();
        // Un segundo registro que se queda donde estaba y solo se «pasa» desde ahí no prueba que la función
        // devuelva dos: quien llama no lo fijó. Sí cuenta si va junto al primero, como una estructura entera.
        let segundos: FxHashSet<u32> = self.b.iter().flat_map(|b| &b.ef).filter_map(|e| if let Ef::Llamar { seg, .. } = &e.1 { Some(*seg) } else { None }).collect();
        let parejas: FxHashMap<u32, u32> = self.b.iter().flat_map(|b| &b.ef).filter_map(|e| match &e.1 {
            Ef::Llamar { flot, seg, firma: Some(Firma { ret: Ret::ParFlot, .. }), .. } => Some((*seg, *flot)),
            Ef::Llamar { t, seg, .. } => Some((*seg, *t)),
            _ => None,
        }).collect();
        let firmes = self.usados_con(&|e| match e {
            Ef::Llamar { args, firma, .. } => {
                let conv = self.conv;
                let ps = firma.as_ref().map_or(&[][..], |f| &f.params);
                let en = |k: usize| match ps.get(k) { Some((Lugar::Entero(n), _)) => conv.enteros.get(*n as usize), Some(_) => None, None => conv.enteros[..conv.fijos].get(k) };
                let entera = en(0) == Some(&conv.ent) && args.first().is_some_and(|a| matches!(self.tras_recorte(*a), Nodo::Tmp(_)));
                let suelto = |k: usize| en(k) == Some(&conv.seg) && !entera && matches!(self.tras_recorte(args[k]), Nodo::Tmp(t) if segundos.contains(&t));
                let quita: Vec<Id> = (0..args.len()).filter(|k| suelto(*k)).map(|k| args[k]).collect();
                e.usa().into_iter().filter(|i| !quita.contains(i)).collect()
            }
            _ => e.usa(),
        }, &|f| match f {
            // Al volver pasa igual: quien devuelve `Option` deja en RDX lo que hubiera cuando no hay valor.
            FinB::Retorna { ent, seg, .. } => {
                let mut v = self.segundos_firmes(*ent, *seg, &parejas);
                v.extend(f.usa().into_iter().filter(|i| i != seg));
                v
            }
            _ => f.usa(),
        });
        // Segundos registros que llegan a un retorno sin ser firmes por ningún otro uso.
        let sueltos: FxHashSet<u32> = {
            let (mut pend, mut visto, mut v) = (vec![], FxHashSet::default(), FxHashSet::default());
            pend.extend(self.b.iter().filter_map(|b| if let FinB::Retorna { seg, .. } = b.fin { Some(seg) } else { None }));
            while let Some(i) = pend.pop() {
                match self.g.n(i) {
                    _ if !visto.insert(i) => {}
                    Nodo::Phi(p) => pend.extend(&self.phis[&p].args),
                    _ => if let Nodo::Tmp(t) = self.tras_recorte(i) { if segundos.contains(&t) && !firmes.contains(&Nodo::Tmp(t)) { v.insert(t); } },
                }
            }
            v
        };
        let pide = if mitad { self.demanda() } else { FxHashMap::default() };
        let altos: FxHashSet<u32> = pide.into_iter().filter(|x| x.1 > 32).filter_map(|x| if let Nodo::Tmp(t) = self.g.n(x.0) { Some(t) } else { None }).collect();
        for (_, e) in self.b.iter().flat_map(|b| &b.ef) {
            // En el orden mayor, sin firma no se sabe si los dos registros son un solo número.
            if let (true, Ef::Llamar { seg, firma, .. }) = (mitad && self.conv.mayor(), e) {
                if firma.as_ref().is_none_or(|f| f.ret == Ret::Desconocido) && firmes.contains(&Nodo::Tmp(*seg)) {
                    self.dudas.insert("usa dos resultados de una llamada".into());
                }
            }
            if let Ef::Llamar { t, flot, firma: None, .. } = e {
                if u.contains(&Nodo::Tmp(*t)) && u.contains(&Nodo::Tmp(*flot)) {
                    self.dudas.insert("usa dos resultados de una llamada".into());
                }
            }
            if let Ef::Llamar { t, flot, seg, st, a, firma: Some(f), .. } = e {
                let z = u.contains(&Nodo::Tmp(*seg)) || altos.contains(t);
                let (x, y) = (u.contains(&Nodo::Tmp(*t)), u.contains(&Nodo::Tmp(*flot)));
                let s = st.iter().any(|t| u.contains(&Nodo::Tmp(*t)));
                // Quien devuelve un flotante deja en el registro entero un resto: no es un segundo resultado.
                if (x || z) && (s || y && matches!(f.ret, Ret::Flotante(_))) {
                    restos.extend([*t, *seg]);
                }
                if x && y || s && (x || y || z) {
                    self.dudas.insert("usa dos resultados de una llamada".into());
                }
                // Quien recoge lo que la firma no da la contradice. Si es la firma la que está mal, el voto la cambia;
                // si no, se lee ese registro tal cual (nunca se convierte el valor) y queda la duda.
                let (entero, flotante, par) = (matches!(f.ret, Ret::Entero(_)), matches!(f.ret, Ret::Flotante(_)), matches!(f.ret, Ret::Par | Ret::ParFlot));
                let flotante = flotante || f.ret == Ret::ParFlot;
                if f.ret != Ret::Desconocido && (x && !entero && f.ret != Ret::Par || y && !flotante || (firmes.contains(&Nodo::Tmp(*seg)) || sueltos.contains(seg)) && !par && !(mitad && entero) || s && !flotante && f.ret != Ret::Real80) {
                    self.dudas.insert(RETORNO_DUDOSO.into());
                }
                if let Objetivo::Directo(d) = a {
                    // El segundo se devuelve sin más: se anota y lo decide el código de la función llamada.
                    if sueltos.contains(seg) && !s && !par && !mitad {
                        self.retornos_usados.push((*d, Ret::Desconocido));
                    }
                    match f.ret {
                        Ret::Real80 if s => {}
                        _ if s => self.retornos_usados.push((*d, Ret::Real80)),
                        Ret::Par | Ret::ParFlot => {}
                        Ret::Entero(64) if mitad => {}
                        _ if firmes.contains(&Nodo::Tmp(*seg)) || altos.contains(t) => self.retornos_usados.push((*d, Ret::Par)),
                        Ret::Flotante(_) | Ret::Real80 if x && !y => self.retornos_usados.push((*d, Ret::Entero(64))),
                        Ret::Entero(_) | Ret::Nada if y && !x => self.retornos_usados.push((*d, Ret::Flotante(64))),
                        Ret::Nada if x => self.retornos_usados.push((*d, Ret::Entero(64))),
                        // Quien está conforme también vota: si no, bastaría uno en contra para cambiar la firma.
                        Ret::Entero(_) if x && !y => self.retornos_usados.push((*d, Ret::Entero(64))),
                        Ret::Flotante(_) if y && !x => self.retornos_usados.push((*d, Ret::Flotante(64))),
                        _ => {}
                    }
                }
            }
        }
        if self.puesto_sin_leer(1) {
            self.dudas.insert("deja tres reales o más al volver, y aún no se sabe declararlo".into());
        }
        if let Some(otras) = &self.dos_reales {
            self.retornos_usados.extend(otras.iter().chain([&self.dir]).map(|d| (*d, Ret::ParFlot)));
            if self.ret != Ret::ParFlot { self.dudas.insert("deja dos reales al volver, y su firma no los devuelve".into()); }
        }
        let parejas_flot = if self.segundos_flot.is_empty() { FxHashSet::default() } else { self.usados_en_pareja() };
        for (t, (d, _)) in &self.segundos_flot {
            if parejas_flot.contains(&Nodo::Tmp(*t)) || self.contados_flot.contains(d) {
                self.retornos_usados.push((*d, Ret::ParFlot));
                self.dudas.insert(RETORNO_DUDOSO.into());
            }
            if u.contains(&Nodo::Tmp(*t)) {
                restos.push(*t);
            }
        }
        if !restos.is_empty() {
            let ind = self.g.indef(64);
            self.rehacer(&restos.into_iter().map(|t| (Nodo::Tmp(t), ind)).collect());
        }
    }

    /// Une bloques en cadena y elimina los inalcanzables.
    fn limpiar(&mut self) {
        self.podar();
        for i in 0..self.b.len() {
            while let FinB::Ir(s) = self.b[i].fin {
                if s == i || s == 0 || self.b[s].pred.len() != 1 || self.phis.values().any(|p| p.b == s) {
                    break;
                }
                let x = std::mem::replace(&mut self.b[s].fin, FinB::Trampa);
                let ef = std::mem::take(&mut self.b[s].ef);
                let fd = self.b[s].fin_dir;
                self.b[i].ef.extend(ef);
                (self.b[i].fin, self.b[i].fin_dir) = (x, fd);
                for t in sucesores(&self.b[i].fin) {
                    self.b[t].pred.iter_mut().filter(|p| **p == s).for_each(|p| *p = i);
                }
                self.b[s].pred.clear();
            }
        }
        // Compacta los índices.
        let mut nuevo = vec![usize::MAX; self.b.len()];
        let orden = self.rpo();
        for (k, b) in orden.iter().enumerate() {
            nuevo[*b] = k;
        }
        let mut bs: Vec<Option<Blq>> = std::mem::take(&mut self.b).into_iter().map(Some).collect();
        for b in orden {
            let mut x = bs[b].take().unwrap();
            renumera(&mut x.fin, |i| nuevo[i]);
            x.pred.iter_mut().for_each(|p| *p = nuevo[*p]);
            self.b.push(x);
        }
        self.phis.values_mut().for_each(|p| p.b = nuevo[p.b]);
    }

    /// Primer registro entero que una variádica de System V deja en la zona que recorre `va_arg`: ahí se guardan
    /// seguidos, uno cada 8 bytes en x86-64, desde el primero sin nombre hasta el último.
    fn primero_variable(&self) -> Option<usize> {
        // En PowerPC de 32 bits es igual, de 4 en 4 bytes.
        let paso = if self.conv.al || self.conv.arq == Arq::Arm64 && !self.conv.var_pila && !self.conv.var_entera && self.conv.go.is_none() { 8 } else if matches!(self.conv.arq, Arq::Ppc(m) if !m.x64) { 4 } else { return None };
        let en = |r: Reg| self.b.iter().flat_map(|b| &b.ef).filter_map(move |e| match &e.1 {
            Ef::Escribir { dir, val, .. } if self.entrada(*val) == Some(r) => pila(&self.g, *dir),
            _ => None,
        });
        let regs = &self.conv.enteros[..self.conv.fijos];
        en(regs[regs.len() - 1]).map(|z| regs.iter().enumerate().rev().take_while(|(k, r)| en(**r).any(|d| d == z - paso * (regs.len() - 1 - k) as i64)).last().map_or(regs.len(), |x| x.0)).min()
    }
    /// Lleva a alguna parte la dirección del primer argumento de la pila, sin limitarse a leerlo: `va_list` la guarda.
    fn recorre_pila(&self) -> bool {
        let es = |i: Id| pila(&self.g, i) == Some(self.conv.pila0);
        self.phis.values().any(|p| p.args.iter().any(|a| es(*a))) || self.b.iter().flat_map(|b| &b.ef).any(|e| matches!(&e.1, Ef::Escribir { val, .. } if es(*val)))
    }
    /// Así empiezan las variádicas en System V: guardan los registros vectoriales solo si AL no es cero o, si no los
    /// usan, al menos los enteros junto a la dirección de los argumentos de la pila.
    pub fn variadica(&self) -> bool {
        if self.zona_desde.is_some() { return true }
        let u = self.usados();
        if self.recorre_pila() && self.primero_variable().is_some_and(|k| k + 1 < self.conv.fijos) {
            return true;
        }
        self.conv.al && u.contains(&Nodo::Reg(Reg::RAX)) && (0..8).all(|k| u.contains(&Nodo::Reg(Reg::xmm(k, false))))
    }
    /// ¿Recibe en la pila argumentos que su firma no dice?
    pub fn toma_zona(&self) -> bool {
        // En los demás convenios las estructuras grandes van por referencia: si la toma, es una variádica.
        self.conv.arq.es_x86() && !self.conv.comunes && self.dudas.contains(TOMA_ZONA) && !self.variadica()
    }
    /// Firma que ven las demás funciones.
    pub fn firma(&self, nombre: String) -> Firma {
        let variadica = self.variadica();
        let mut params = self.parametros();
        if let Some(z) = self.zona_desde {
            // Los que hay hasta esa dirección son los que tienen nombre.
            params.retain(|p| !matches!(p.0, Lugar::Pila(d) if d >= z));
            let mut d = params.iter().filter_map(|p| if let Lugar::Pila(d) = p.0 { Some(d + (p.1.max(self.conv.ptr) / 8) as i64) } else { None }).max().unwrap_or(self.conv.pila0);
            while d < z {
                params.push((Lugar::Pila(d), 0));
                d += self.conv.hueco;
            }
        } else if variadica {
            // Los que tienen nombre van siempre, aunque la función no los use; quien llama pasa los demás detrás.
            let n = self.primero_variable().unwrap_or(0);
            params = (0..n as u8).map(|k| (Lugar::Entero(k), params.iter().find(|p| p.0 == Lugar::Entero(k)).map_or(0, |p| p.1))).collect();
        }
        let sale = |f: fn(&FinB) -> bool| self.b.iter().any(|b| f(&b.fin));
        let abierta = sale(|f| matches!(f, FinB::Indirecto { .. }));
        let vuelve = abierta || sale(|f| matches!(f, FinB::Retorna { .. }));
        if abierta && !sale(|f| matches!(f, FinB::Retorna { .. })) && self.conv.go.is_none() {
            // Lo que sigue al salto no se ve: ni qué recibe, ni qué devuelve, ni qué registros cambia.
            return Firma { nombre, params, ret: Ret::Desconocido, variadica: true, no_vuelve: false, modifica: None, limpia: self.limpia, sucia: false };
        }
        let llama = self.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Llamar { .. }));
        Firma { nombre, params, ret: self.ret, variadica, no_vuelve: !vuelve && llama, modifica: Some(self.modifica), limpia: self.limpia, sucia: self.sucia }
    }
    /// Toma los parámetros que pide el usuario si entre ellos están todos los que usa el código.
    fn pedir(&mut self, ps: Vec<(Lugar, u8)>) {
        if self.conv.go.is_some() || self.variadica() { return }
        let cabe = |(l, w): &(Lugar, u8)| ps.iter().any(|(m, x)| l == m && if matches!(l, Lugar::Flotante(_)) { x == w } else { x >= w });
        if self.parametros().iter().filter(|p| p.1 > 0).all(cabe) { self.fijos = Some(ps) }
    }
    /// ¿Es `i` un registro tal como entró, o una mitad?
    fn es_medio_o_entero(&self, mut i: Id) -> bool {
        loop {
            i = match self.g.n(i) {
                Nodo::Un(U::Zext | U::Trunc, x) => x,
                Nodo::Bin(B::Shl | B::Shr | B::And, x, k) if self.g.constante(k).is_some() => x,
                n => return matches!(n, Nodo::Reg(_)),
            }
        }
    }
    /// Registros y posiciones de pila de entrada que la función usa como parámetros.
    pub fn parametros(&self) -> Vec<(Lugar, u8)> {
        if let Some(ps) = &self.fijos { return ps.clone() }
        let conv = self.conv;
        let regs = conv.enteros;
        let mut hojas = self.usados();
        // Con 32 bits, si EDX solo sirve para volver con él en la mitad alta, es un resto que nadie pasa. Dicho que lo recibe,
        // quien la llama le daría el resto de otra, y las dos se darían la razón.
        if conv.arq == Arq::X86 && self.ret == Ret::Entero(64) && hojas.contains(&Nodo::Reg(conv.seg)) {
            let firmes = self.usados_con(&|e| e.usa(), &|f| if matches!(f, FinB::Retorna { .. }) { vec![] } else { f.usa() });
            if !firmes.contains(&Nodo::Reg(conv.seg)) { hojas.remove(&Nodo::Reg(conv.seg)); }
        }
        let usa = |r: Reg| hojas.contains(&Nodo::Reg(r));
        let mut anchos: FxHashMap<Reg, u8> = FxHashMap::default();
        for (i, n) in self.demanda() {
            if let Nodo::Reg(r) = self.g.n(i) {
                anchos.insert(r, if n <= 32 { 32 } else { 64 });
            }
        }
        // Un registro de 32 bits se modela con 64, pero lo que llega en él son 32.
        let tope_r = |r: Reg| if conv.ptr == 32 && regs.contains(&r) { 32 } else { 64 };
        let ancho = |r: Reg| anchos.get(&r).copied().unwrap_or(if usa(r) { 64 } else { 0 }).min(tope_r(r));
        let en_pila = |k: i64| Reg((PARAM + k as u32) as u8);
        // Si lee la zona de argumentos por su dirección, los que no usa por su nombre también cuentan.
        let zona = if self.dudas.contains(TOMA_ZONA) { conv.ptr } else { 0 };
        let ini = [conv.pila_local(), conv.pila0].map(|d| d / conv.hueco);
        let k0 = if (ini[0]..ini[1]).any(|k| usa(en_pila(k))) { ini[0] } else { ini[1] };
        let ultimo = (k0..51).rev().find(|&k| usa(en_pila(k)));
        let ultimo_de = |rs: &[Reg]| rs.iter().rposition(|r| usa(*r)).map_or(0, |k| k + 1);
        // Con posiciones comunes, un real puede ir en un registro donde un entero ya va en la pila. Son argumentos raros: si lo
        // que traía solo se une al valor de otros caminos, es una variable que en ese no se había puesto.
        let lejos = conv.flotantes.get(conv.fijos..).filter(|v| conv.comunes && v.iter().any(|r| usa(*r)));
        let opera = lejos.map(|_| self.usados_por(&|e| e.usa(), &|f| f.usa(), &|a| !self.es_medio_o_entero(a)));
        let real = |k: i64| {
            let n = conv.fijos + usize::try_from(k - ini[1]).ok()?;
            conv.flotantes.get(n).filter(|r| opera.as_ref().is_some_and(|o| o.contains(&Nodo::Reg(**r))) && !usa(en_pila(k))).map(|r| (Lugar::Flotante(n as u8), ancho(*r)))
        };
        let ultimo = ultimo.max((ini[1]..ini[1] + 16).rev().find(|k| real(*k).is_some()));
        let mut v = vec![];
        if conv.comunes {
            // Los cuatro primeros comparten posición entre enteros y flotantes.
            let n = if ultimo.is_some() { regs.len() } else { ultimo_de(regs).max(ultimo_de(&conv.flotantes[..conv.fijos])) };
            for k in 0..n {
                let x = conv.flotantes[k];
                v.push(if usa(x) && !usa(regs[k]) { (Lugar::Flotante(k as u8), ancho(x)) } else { (Lugar::Entero(k as u8), ancho(regs[k])) });
            }
        } else {
            let (tope, topef) = self.entran.map_or((conv.fijos, conv.flotantes.len()), |(n, nf)| (n as usize, nf as usize));
            // En la pila solo hay parámetros si los registros están llenos, salvo una estructura pasada por valor. Con los
            // registros libres declarados, aunque no se usen, el C recoge lo demás donde lo deja quien llama.
            let llenos = conv.arq == Arq::X64 && conv.go.is_none() && ultimo.is_some();
            let n = if llenos { conv.fijos } else { ultimo_de(&regs[..tope.min(conv.fijos)]) };
            v.extend((0..n).map(|k| (Lugar::Entero(k as u8), ancho(regs[k]))));
            v.extend((conv.fijos..regs.len()).filter(|k| usa(regs[*k])).map(|k| (Lugar::Entero(k as u8), ancho(regs[k]))));
            v.extend((0..ultimo_de(&conv.flotantes[..topef.min(conv.flotantes.len())])).map(|k| (Lugar::Flotante(k as u8), ancho(conv.flotantes[k]))));
        }
        let mut k = k0;
        while ultimo.is_some_and(|n| k <= n) {
            // Entre la dirección del resultado y los argumentos está el sitio de los que van en registros.
            if matches!(conv.arq, Arq::Sparc(_)) && k < ini[1] && !usa(en_pila(k)) {
                k += 1;
                continue;
            }
            if let Some(p) = real(k) {
                v.push(p);
                k += 1;
                continue;
            }
            // En una pila de 32 bits, un parámetro de 64 ocupa dos huecos.
            let doble = conv.hueco == 4 && self.var_w.get(&(PARAM + k as u32)) == Some(&64);
            v.push((Lugar::Pila(k * conv.hueco), if doble { 64 } else { ancho(en_pila(k)).max(zona) }));
            k += 1 + doble as i64;
        }
        v
    }

    /// Resuelve saltos calculados probando valores del índice bajo las condiciones que los guardan.
    /// Devuelve si aparecieron destinos nuevos.
    /// Una lectura da lo mismo que la anterior de esa dirección, o lo último escrito en ella, si por
    /// el camino no hay escrituras que puedan alcanzarla ni llamadas.
    fn lecturas_repetidas(&mut self) {
        let mut sub: FxHashMap<Nodo, Id> = FxHashMap::default();
        let mut fin: Vec<Option<FxHashMap<(Id, u8), Id>>> = vec![None; self.b.len()];
        // El estado de coma flotante lo cambia cada operación: ninguna lectura repite otra.
        let estado = estado_fp(self.conv.ptr);
        for b in self.rpo() {
            let mut hay = match self.b[b].pred[..] {
                [p] if p != b => fin[p].clone().unwrap_or_default(),
                _ => FxHashMap::default(),
            };
            for (_, e) in &self.b[b].ef {
                match e {
                    Ef::Leer { dir, .. } | Ef::Escribir { dir, .. } if self.g.constante(*dir) == Some(estado) => {}
                    Ef::Leer { t, w, dir } => match hay.get(&(*dir, *w)) {
                        Some(v) => { sub.insert(Nodo::Tmp(*t), *v); }
                        None => {
                            let v = self.g.crudo(Nodo::Tmp(*t), *w);
                            hay.insert((*dir, *w), v);
                        }
                    },
                    Ef::Escribir { w, dir, val } => {
                        let g = &self.g;
                        let o = pila(g, *dir);
                        // Solo se sabe que no se pisan dos sitios de la propia pila.
                        hay.retain(|(d, n), _| matches!((o, pila(g, *d)), (Some(x), Some(y)) if x + *w as i64 / 8 <= y || y + *n as i64 / 8 <= x));
                        if self.g.w(*val) == *w {
                            hay.insert((*dir, *w), *val);
                        }
                    }
                    Ef::Llamar { .. } => hay.clear(),
                    Ef::Dividir { .. } => {}
                }
            }
            if hay.len() > 256 {
                hay.clear();
            }
            fin[b] = Some(hay);
        }
        // Una lectura puede sustituirse por otra ya sustituida.
        for k in sub.keys().copied().collect::<Vec<_>>() {
            let mut v = sub[&k];
            // Una variable sin iniciar que se copia a sí misma en un bucle cierra la cadena: esa lectura se queda.
            let mut vistos: FxHashSet<Nodo> = [k].into_iter().collect();
            while let Some(s) = sub.get(&self.g.n(v)) {
                if !vistos.insert(self.g.n(v)) {
                    break;
                }
                v = *s;
            }
            if vistos.contains(&self.g.n(v)) {
                sub.remove(&k);
            } else {
                sub.insert(k, v);
            }
        }
        if !sub.is_empty() {
            self.rehacer(&sub);
        }
    }
    /// ¿Se eligieron los argumentos de esta llamada sin saber a quién se llamaba?
    fn dudosa(&self, dir: u64) -> bool {
        self.vectoriales.contains_key(&dir)
    }
    /// Una llamada por puntero que resulta tener destino conocido se rehace con su firma.
    fn fijar_destinos(&mut self, tablas: &mut Tablas) -> bool {
        let mut nuevas = false;
        for (dir, ef) in self.b.iter().flat_map(|b| &b.ef) {
            if let Ef::Llamar { a: a @ (Objetivo::Directo(_) | Objetivo::Importada(_)), firma: Some(f), args, .. } = ef {
                // En MIPS casi toda llamada pasa por la GOT: hay que rehacerla también por lo que devuelve y lo que conserva.
                // En las demás de 32 bits y orden mayor, un resultado de 64 se reparte de otro modo si no se sabe que lo es.
                let mips = (matches!(self.conv.arq, Arq::Mips(_)) || self.conv.ptr == 32 && self.conv.mayor()) && (f.ret != Ret::Desconocido || f.modifica.is_some());
                if (!f.variadica && (f.params.len() != args.len() || self.conv.go.is_some() && self.dudosa(*dir)) || mips) && !tablas.destinos.contains_key(dir) {
                    tablas.destinos.insert(*dir, a.clone());
                    nuevas = true;
                }
            }
        }
        nuevas
    }
    /// Índice, destino de cada valor y si salen de un muestreo; aparte, si el límite de la tabla se supone.
    fn hallar(&mut self, b: usize, v: Id, salto: u64, ctx: &Ctx, tablas: &Tablas) -> (Option<(Id, BTreeMap<u64, u64>, bool)>, bool) {
        let (defs, e) = (ctx.defs, ctx.e);
        let vale = |c: &BTreeMap<u64, u64>| !c.values().any(|d| tablas.vetados.contains(&(salto, *d)));
        if let Some((x, c)) = self.casos_de_division(b, v, ctx).filter(|c| vale(&c.1)) {
            return (Some((x, c, false)), false);
        }
        let seguro = (1..=3).find_map(|nivel| self.casos(b, v, nivel, ctx)).filter(|c| vale(&c.1))
            .or_else(|| (1..=3).find_map(|nivel| self.casos_finitos(v, nivel, defs, e)).filter(|c| vale(&c.1)).map(|(x, c)| (x, c, false)));
        if seguro.is_some() {
            return (seguro, false);
        }
        // Con un índice de un byte sin comprobar valen las 256 entradas, si todas llevan a código.
        let mut r = (1..=3).find_map(|nivel| self.casos_byte(v, nivel, defs, e)).filter(|c| vale(&c.1));
        if r.is_none() && tablas.abiertas.contains(&salto) {
            r = self.casos_abiertos(v, defs, e, |d| tablas.vetados.contains(&(salto, d)));
        }
        let hay = r.is_some();
        (r.map(|(x, c)| (x, c, false)), hay)
    }
    /// Un salto al que llegan varias lecturas de tabla, cada una por su camino: se reúnen sus destinos y se
    /// elige por el propio destino.
    fn hallar_phi(&mut self, v: Id, salto: u64, ctx: &Ctx, tablas: &Tablas) -> (Option<(Id, BTreeMap<u64, u64>, bool)>, bool) {
        let Nodo::Phi(p) = self.g.n(v) else { return (None, false) };
        let Some((b, args)) = self.phis.get(&p).map(|p| (p.b, p.args.clone())) else { return (None, false) };
        let caminos: Vec<_> = args.into_iter().zip(self.b[b].pred.clone()).filter(|x| x.0 != v).collect();
        let (mut casos, mut muestra, mut supuesta) = (BTreeMap::new(), false, false);
        for (a, q) in caminos {
            if let Some(d) = self.g.constante(a) {
                if ctx.e.codigo(d).is_none() || tablas.vetados.contains(&(salto, d)) {
                    return (None, false);
                }
                casos.insert(d, d);
                continue;
            }
            let (Some((_, c, m)), s) = self.hallar(q, a, salto, ctx, tablas) else { return (None, false) };
            casos.extend(c.values().map(|d| (*d, *d)));
            muestra |= m;
            supuesta |= s;
        }
        ((!casos.is_empty()).then_some((v, casos, muestra)), supuesta)
    }
    /// Un parámetro del que solo se comprueban 32 bits y que después elige en la tabla con los 64: es un `int`, y quien compiló
    /// contaba con que el convenio lo da extendido. Devuelve el índice de 32 bits y si con él la tabla queda acotada del todo.
    fn indice_corto(&mut self, b: usize, x: Id, casos: &[(u64, usize)], ctx: &Ctx) -> Option<(Id, bool)> {
        let Nodo::Reg(r) = self.g.n(x) else { return None };
        if self.conv.corto != Corto::Signo || self.g.w(x) != 64 || !self.conv.enteros.contains(&r) || casos.iter().any(|c| c.0 > i32::MAX as u64) {
            return None;
        }
        // Las condiciones que lo miran tienen que mirar solo la mitad baja.
        let (mut pend, mut visto, mut corto) = (self.guardas(b, ctx.dom).into_iter().map(|g| g.0).collect::<Vec<_>>(), FxHashSet::default(), false);
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                _ if !visto.insert(i) => {}
                _ if i == x => return None,
                Nodo::Un(U::Trunc, y) if y == x && self.g.w(i) == 32 => corto = true,
                n => pend.extend(hijos(n)),
            }
        }
        if !corto { return None }
        if !self.extendidos.contains(&r) { self.extendidos.push(r) }
        let x = self.g.un(U::Trunc, x, 32);
        // Con 32 bits la cota puede ser exacta.
        let exacta = self.valores(x, b, ctx, 0, true).is_some_and(|(v, m)| !m && v.iter().eq(casos.iter().map(|c| &c.0)));
        Some((x, exacta))
    }
    fn resolver_saltos(&mut self, e: &dyn Entorno, tablas: &mut Tablas) -> bool {
        let mut defs: FxHashMap<u32, (Id, u8)> = FxHashMap::default();
        for b in &self.b {
            for (_, x) in &b.ef {
                if let Ef::Leer { t, w, dir } = x {
                    defs.insert(*t, (*dir, *w));
                }
            }
        }
        let mut nuevas = false;
        let mut pendientes = vec![];
        for (d, sp) in std::mem::take(&mut self.saltos_fuera) {
            if sp != 0 {
                nuevas |= tablas.internos.insert(d);
            }
        }
        let dom = self.dominadores();
        for b in 0..self.b.len() {
            let (v, viejo) = match &self.b[b].fin {
                FinB::Indirecto { a, .. } => (*a, None),
                FinB::Salto { v, casos, .. } => (*v, Some(casos.clone())),
                _ => continue,
            };
            let (tal_cual, mut memo) = (v, FxHashMap::default());
            let mut v = self.sin_guardados(v, e, &mut defs, &mut memo, 0);
            if let FinB::Indirecto { sp, .. } = self.b[b].fin {
                // Con la pila como al entrar y sin tabla, es una llamada final por puntero.
                if pila(&self.g, sp) == Some(0) && self.g.constante(v).is_none() && !self.tiene_tabla(v, &defs, e) && self.casos_de_division(b, v, &Ctx { defs: &defs, e, dom: &dom }).is_none() {
                    nuevas |= tablas.finales.insert(self.b[b].fin_dir);
                    continue;
                }
            }
            if let Some(d) = self.g.constante(v).filter(|d| e.codigo(*d).is_some()) {
                // Un solo destino por ahora; al seguirlo pueden aparecer más valores del índice.
                match viejo.as_ref().and_then(|c| c.iter().find(|c| c.0 == d)) {
                    Some(c) => {
                        self.b[b].fin = FinB::Ir(c.1);
                        self.podar();
                    }
                    None => {
                        tablas.casos.insert(self.b[b].fin_dir, vec![d]);
                        nuevas = true;
                    }
                }
                continue;
            }
            // El índice puede salir a su vez de otra tabla: se prueba primero con el más cercano.
            let salto = self.b[b].fin_dir;
            let (mut hallado, mut supuesta) = self.hallar(b, tal_cual, salto, &Ctx { defs: &defs, e, dom: &dom }, tablas);
            // Tal como está en el código es como lo comprueban las condiciones que lo guardan. Si así no basta, con lo
            // guardado en la pila en su sitio.
            if v != tal_cual {
                if hallado.as_ref().is_some_and(|h| !h.2) && !supuesta {
                    v = tal_cual;
                } else {
                    let (h, s) = self.hallar(b, v, salto, &Ctx { defs: &defs, e, dom: &dom }, tablas);
                    if h.is_some() || hallado.is_none() { (hallado, supuesta) = (h, s) } else { v = tal_cual }
                }
            }
            if hallado.is_none() {
                (hallado, supuesta) = self.hallar_phi(v, salto, &Ctx { defs: &defs, e, dom: &dom }, tablas);
            }
            let Some((x, casos, muestra)) = hallado else {
                    if viejo.is_none() && self.tiene_tabla(v, &defs, e) {
                        // Con la pila como al entrar, y si ni suponiendo dónde acaba es la tabla de un `switch`, lo que se lee
                        // son punteros a función.
                        let final_ = matches!(self.b[b].fin, FinB::Indirecto { sp, .. } if pila(&self.g, sp) == Some(0));
                        if final_ && tablas.abiertas.contains(&salto) && self.es_puntero_leido(v, &defs) {
                            nuevas |= tablas.finales.insert(salto);
                            continue;
                        }
                        pendientes.push(self.b[b].fin_dir);
                    }
                    if viejo.is_some() {
                        // Se conservan los destinos vistos antes, pero ya no hay prueba de que sean todos.
                        self.dudas.insert(TABLA_ABIERTA.into());
                    }
                    continue;
                };
            if let Some(dir) = self.lectura(v, &defs, e) {
                // Entradas entre el código: ahí no hay instrucciones.
                let n = defs.values().find(|d| d.0 == dir).map_or(1, |d| d.1 as u64 / 8);
                for k in casos.keys() {
                    if let Some(a) = self.evalua(dir, x, *k, &defs, e, 0).filter(|a| e.codigo(*a).is_some()) {
                        tablas.datos.extend(a..a.saturating_add(n));
                    }
                }
            }
            if supuesta {
                tablas.supuestas.insert(salto);
            } else {
                tablas.supuestas.remove(&salto);
            }
            let mut destinos: Vec<u64> = casos.values().copied().collect();
            destinos.sort_unstable();
            destinos.dedup();
            match viejo {
                Some(vs) if vs.iter().map(|c| c.0).collect::<BTreeSet<_>>() == destinos.iter().copied().collect() => {
                    let bl: FxHashMap<u64, usize> = vs.into_iter().collect();
                    let casos: Vec<_> = casos.into_iter().map(|(k, d)| (k, bl[&d])).collect();
                    let corto = self.indice_corto(b, x, &casos, &Ctx { defs: &defs, e, dom: &dom });
                    let x = corto.map_or(x, |c| c.0);
                    // Las lecturas que solo existen en `defs` vuelven a ser las del código.
                    let mut suyas: FxHashMap<Nodo, Id> = FxHashMap::default();
                    for (i, r) in memo.iter().filter(|(i, r)| i != r && matches!(self.g.n(**r), Nodo::Tmp(_)) && !memo.contains_key(r)) {
                        let x = suyas.entry(self.g.n(*r)).or_insert(*i);
                        *x = (*x).min(*i);
                    }
                    let x = self.con_las_suyas(x, &suyas);
                    if muestra && !corto.is_some_and(|c| c.1) {
                        self.dudas.insert("tabla de salto acotada por muestreo".into());
                    }
                    self.b[b].fin = FinB::Salto { v: x, casos, otro: None };
                }
                _ => {
                    tablas.casos.insert(self.b[b].fin_dir, destinos);
                    nuevas = true;
                }
            }
        }
        // Suponer el final de una tabla es lo último: antes tiene que estar visto todo lo demás.
        if !nuevas {
            pendientes.into_iter().for_each(|d| nuevas |= tablas.abiertas.insert(d));
        }
        if !nuevas {
            self.quitar_muertos();
        }
        nuevas
    }
    /// Dominador inmediato de cada bloque; la entrada y los inalcanzables se tienen a sí mismos.
    fn dominadores(&self) -> Vec<usize> {
        let rpo = self.rpo();
        let mut pos = vec![usize::MAX; self.b.len()];
        rpo.iter().enumerate().for_each(|(k, b)| pos[*b] = k);
        let mut dom: Vec<Option<usize>> = vec![None; self.b.len()];
        dom[0] = Some(0);
        loop {
            let mut cambia = false;
            for &b in rpo.iter().skip(1) {
                let mut n: Option<usize> = None;
                for &p in self.b[b].pred.iter().filter(|p| dom[**p].is_some()) {
                    n = Some(match n {
                        None => p,
                        Some(mut x) => {
                            let mut y = p;
                            while x != y {
                                while pos[x] > pos[y] { x = dom[x].unwrap_or(0) }
                                while pos[y] > pos[x] { y = dom[y].unwrap_or(0) }
                            }
                            x
                        }
                    });
                }
                if n != dom[b] {
                    dom[b] = n;
                    cambia = true;
                }
            }
            if !cambia {
                return dom.into_iter().enumerate().map(|(b, d)| d.unwrap_or(b)).collect();
            }
        }
    }
    /// Valor de una variable de la pila que, se llegue por donde se llegue a leerla, lo último que recibe es siempre la misma
    /// escritura o la misma constante. Volver a guardar lo que se acaba de leer de ella no la cambia. Sirve para destinos de
    /// salto: que otro objeto la pisara sería salirse de él.
    fn guardado(&self, v: Id, defs: &FxHashMap<u32, (Id, u8)>) -> Option<Id> {
        let Nodo::Tmp(t) = self.g.n(v) else { return None };
        let &(dir, w) = defs.get(&t)?;
        let (base, d) = en_marco(&self.g, dir).filter(|d| d.1 < 0)?;
        let fin = d + w as i64 / 8;
        let donde = |t: u32| self.b.iter().enumerate().find_map(|(i, b)| Some((i, b.ef.iter().position(|(_, e)| matches!(e, Ef::Leer { t: x, .. } if *x == t))?)));
        let (mut pend, mut visto, mut leidas, mut unico) = (vec![donde(t)?], FxHashSet::default(), FxHashSet::from_iter([t]), None);
        while let Some((i, n)) = pend.pop() {
            let escrita = self.b[i].ef[..n].iter().enumerate().rev().find_map(|(k, (_, e))| match e {
                Ef::Escribir { w: we, dir, val } => match en_marco(&self.g, *dir)? {
                    (b, o) if b == base => (o < fin && o + *we as i64 / 8 > d).then_some((k, (o == d && *we == w).then_some(*val))),
                    // Desde otra base no se sabe si es el mismo sitio, salvo los argumentos.
                    (None, 0..) => None,
                    _ => Some((k, None)),
                },
                _ => None,
            });
            match escrita {
                Some((k, val)) => {
                    let val = val?;
                    match self.g.n(val) {
                        // Lo que valía al leerla es lo que sigue valiendo.
                        Nodo::Tmp(t) if defs.get(&t).is_some_and(|x| x.1 == w && en_marco(&self.g, x.0) == Some((base, d))) => {
                            if leidas.insert(t) { pend.push(donde(t)?) }
                            continue;
                        }
                        _ => {}
                    }
                    let (a, b, x) = *unico.get_or_insert((i, k, val));
                    if x != val || (a, b) != (i, k) && self.g.constante(val).is_none() { return None }
                }
                None if self.b[i].pred.is_empty() || i == 0 => return None,
                None => pend.extend(self.b[i].pred.iter().filter(|p| visto.insert(**p)).map(|p| (*p, self.b[*p].ef.len()))),
            }
        }
        unico.map(|u| u.2)
    }
    /// Destino de un salto con lo guardado en la pila en su sitio, también dentro de la dirección de la tabla
    /// (en código de 32 bits su base se guarda ahí). Las lecturas nuevas solo existen en `defs`.
    fn sin_guardados(&mut self, i: Id, e: &dyn Entorno, defs: &mut FxHashMap<u32, (Id, u8)>, memo: &mut FxHashMap<Id, Id>, prof: u32) -> Id {
        if let Some(x) = memo.get(&i) {
            return *x;
        }
        if prof > 40 || memo.len() > 500 {
            return i;
        }
        memo.insert(i, i);
        let r = match self.g.n(i) {
            Nodo::Tmp(t) => match (self.guardado(i, defs), defs.get(&t).copied()) {
                (Some(x), _) => self.sin_guardados(x, e, defs, memo, prof + 1),
                (None, Some((dir, w))) => {
                    let n = self.sin_guardados(dir, e, defs, memo, prof + 1);
                    if n == dir {
                        i
                    } else if let Some(k) = self.g.constante(n).and_then(|n| e.constante(n, w)) {
                        self.g.k(k, w)
                    } else {
                        let (t, x) = self.g.tmp(w);
                        defs.insert(t, (n, w));
                        x
                    }
                }
                _ => i,
            },
            Nodo::Un(op, a) => {
                let w = self.g.w(i);
                let x = self.sin_guardados(a, e, defs, memo, prof + 1);
                if x == a { i } else { self.g.un(op, x, w) }
            }
            Nodo::Bin(op, a, b) => {
                let (x, y) = (self.sin_guardados(a, e, defs, memo, prof + 1), self.sin_guardados(b, e, defs, memo, prof + 1));
                if (x, y) == (a, b) { i } else { self.g.bin(op, x, y) }
            }
            // En o32, `gp` se guarda al entrar y se repone tras cada llamada: por todos los caminos vale lo mismo.
            Nodo::Phi(p) if matches!(self.conv.arq, Arq::Mips(_)) => {
                // Las uniones pueden formar ciclos: se miran todos los valores que entran en ellas.
                let (mut vistas, mut pend, mut hojas) = (FxHashSet::from_iter([p]), vec![p], vec![]);
                while let Some(p) = pend.pop().filter(|_| hojas.len() < 200) {
                    for a in self.phis.get(&p).map_or(vec![], |f| f.args.clone()) {
                        match self.g.n(a) {
                            Nodo::Phi(q) => if vistas.insert(q) { pend.push(q) },
                            _ => hojas.push(a),
                        }
                    }
                }
                hojas.sort_unstable();
                hojas.dedup();
                let v: Vec<Id> = hojas.into_iter().map(|a| self.sin_guardados(a, e, defs, memo, prof + 1)).collect();
                match v[..] { [x, ref r @ ..] if pend.is_empty() && self.g.constante(x).is_some() && r.iter().all(|y| *y == x) => x, _ => i }
            }
            _ => i,
        };
        memo.insert(i, r);
        r
    }
    fn con_las_suyas(&mut self, i: Id, suyas: &FxHashMap<Nodo, Id>) -> Id {
        if suyas.is_empty() { return i }
        if let Some(x) = suyas.get(&self.g.n(i)) { return *x }
        let w = self.g.w(i);
        match self.g.n(i) {
            Nodo::Un(op, a) => { let a = self.con_las_suyas(a, suyas); self.g.un(op, a, w) }
            Nodo::Bin(op, a, b) => { let (a, b) = (self.con_las_suyas(a, suyas), self.con_las_suyas(b, suyas)); self.g.bin(op, a, b) }
            Nodo::Si(c, a, b) => { let (c, a, b) = (self.con_las_suyas(c, suyas), self.con_las_suyas(a, suyas), self.con_las_suyas(b, suyas)); self.g.si(c, a, b) }
            _ => i,
        }
    }
    /// Condiciones que se cumplen siempre al llegar a un bloque.
    fn guardas(&self, b: usize, dom: &[usize]) -> Vec<(Id, bool)> {
        let mut v = vec![];
        let mut c = b;
        while dom[c] != c && v.len() < 200 {
            if let [p] = self.b[c].pred[..] {
                if let FinB::Rama { c: cond, si, no } = self.b[p].fin {
                    if si != no {
                        v.push((cond, si == c));
                    }
                }
            }
            c = dom[c];
        }
        v
    }
    /// Valores que puede tener `x` al llegar a `b`, y si salen de un muestreo. `None`: no se sabe.
    /// Solo se muestrea si `x` es una variable (`hoja`), no un cálculo que podría repetirse.
    fn valores(&self, x: Id, b: usize, ctx: &Ctx, prof: u32, hoja: bool) -> Option<(BTreeSet<u64>, bool)> {
        const MAX: usize = 1024;
        if let Some(c) = self.g.constante(x) {
            return Some(([c].into(), false));
        }
        let w = self.g.w(x);
        let mut centros: BTreeSet<u64> = [0].into();
        let mut utiles = vec![];
        let mut tramos: Tramos = vec![self.tramo_de_ceros(x, b, ctx).unwrap_or((0, masc(w)))];
        for (g, s) in self.guardas(b, ctx.dom) {
            let mut ks = vec![];
            if self.solo_depende(g, x, ctx.defs, &mut ks) {
                if let Some(t) = self.tramos(g, s, x, 0) {
                    tramos = cruza(&tramos, &t);
                }
                centros.extend(ks.iter().flat_map(|k| [*k, k.wrapping_neg() & masc(w)]));
                utiles.push((g, s));
            }
        }
        let pasa = |val: u64| utiles.iter().all(|(g, s)| self.evalua(*g, x, val, ctx.defs, ctx.e, 0).is_some_and(|r| (r != 0) == *s));
        // Sin ninguna condición que lo reduzca, que un byte tenga 256 valores no acota nada.
        if tramos != [(0, masc(w))] && tramos.iter().try_fold(0u64, |n, t| n.checked_add((t.1 - t.0).checked_add(1)?)).is_some_and(|n| n <= MAX as u64) {
            return Some((tramos.iter().flat_map(|t| t.0..=t.1).filter(|k| pasa(*k)).collect(), false));
        }
        if let Some(v) = self.finito(x, &mut FxHashSet::default()) {
            return Some((v.into_iter().filter(|k| pasa(*k)).collect(), false));
        }
        if let Some((mut v, m)) = self.de_phi(x, ctx, prof) {
            v.retain(|k| pasa(*k));
            return Some((v, m));
        }
        if utiles.is_empty() || !hoja {
            return None;
        }
        // Condiciones que no se saben despejar: se prueban valores, y solo vale si todo lo que pasa
        // queda lejos del borde de lo probado.
        let mut v = BTreeSet::new();
        for c in centros {
            for k in -40i64..1100 {
                let val = c.wrapping_add(k as u64) & masc(w);
                if !v.contains(&val) && pasa(val) {
                    v.insert(val);
                    if !(-8..1060).contains(&k) && w > 11 || v.len() > MAX {
                        return None;
                    }
                }
            }
        }
        (!v.is_empty()).then_some((v, w > 8))
    }
    /// Una phi vale lo que traiga cada camino, con las condiciones de ese camino.
    fn de_phi(&self, x: Id, ctx: &Ctx, prof: u32) -> Option<(BTreeSet<u64>, bool)> {
        let Nodo::Phi(p) = self.g.n(x) else { return None };
        if prof >= 4 {
            return None;
        }
        let f = self.phis.get(&p)?;
        let (mut v, mut muestra) = (BTreeSet::new(), false);
        for (a, q) in f.args.iter().zip(&self.b[f.b].pred) {
            if *a == x {
                continue;
            }
            // El valor suele llegar extendido o recortado: se busca la hoja de la que depende.
            let h = if self.g.constante(*a).is_some() { *a } else { self.indice(*a, 0, ctx.defs, ctx.e)? };
            let (vs, m) = self.valores(h, *q, ctx, prof + 1, true)?;
            muestra |= m;
            for k in vs {
                v.insert(self.evalua(*a, h, k, ctx.defs, ctx.e, 0)?);
            }
            if v.len() > 1024 {
                return None;
            }
        }
        Some((v, muestra))
    }
    /// Valores de `x`, como tramos sin signo, con los que `g` vale `s`. `None`: no se sabe despejar.
    fn tramos(&self, g: Id, s: bool, x: Id, prof: u32) -> Option<Tramos> {
        if prof > 8 {
            return None;
        }
        match self.g.n(g) {
            Nodo::Un(U::Not, a) => self.tramos(a, !s, x, prof + 1),
            Nodo::Bin(op @ (B::And | B::Or), a, b) if self.g.w(g) == 1 => {
                let (a, b) = (self.tramos(a, s, x, prof + 1), self.tramos(b, s, x, prof + 1));
                if (op == B::And) == s {
                    // Se cumplen las dos: con una basta para acotar.
                    match (a, b) { (Some(a), Some(b)) => Some(cruza(&a, &b)), (a, b) => a.or(b) }
                } else {
                    Some(normal(a?.into_iter().chain(b?).collect()))
                }
            }
            Nodo::Bin(op @ (B::Ult | B::Slt | B::Eq), a, b) => {
                let (i, k, izq) = match (self.g.constante(a), self.g.constante(b)) {
                    (None, Some(k)) => (a, k, true),
                    (Some(k), None) => (b, k, false),
                    _ => return None,
                };
                let w = self.g.w(i);
                let m = masc(w);
                let menor = 1u64 << (w - 1);
                // Tramos de `i` con los que se cumple la comparación; los de signo dan la vuelta en el máximo.
                let t = match (op, izq) {
                    (B::Eq, _) => vec![(k, k)],
                    (B::Ult, true) => if k == 0 { vec![] } else { vec![(0, k - 1)] },
                    (B::Ult, false) => if k == m { vec![] } else { vec![(k + 1, m)] },
                    (_, true) => if k == menor { vec![] } else { vuelta(menor, k.wrapping_sub(1) & m, m) },
                    (_, false) => if k == menor - 1 { vec![] } else { vuelta((k + 1) & m, menor - 1, m) },
                };
                let t = if s { normal(t) } else { resto(&t, m) };
                self.despeja(i, t, x, 0)
            }
            _ => None,
        }
    }
    /// Pasa los tramos de `i` a tramos de `x`, si `i` es `x` más una constante, quizá extendido.
    fn despeja(&self, i: Id, t: Tramos, x: Id, prof: u32) -> Option<Tramos> {
        if i == x {
            return Some(t);
        }
        let m = masc(self.g.w(i));
        match self.g.n(i) {
            _ if prof > 8 => None,
            Nodo::Bin(B::Add, a, k) => {
                let k = self.g.constante(k)?;
                let t = t.into_iter().flat_map(|(p, q)| vuelta(p.wrapping_sub(k) & m, q.wrapping_sub(k) & m, m)).collect();
                self.despeja(a, normal(t), x, prof + 1)
            }
            Nodo::Un(U::Zext, a) => self.despeja(a, cruza(&t, &[(0, masc(self.g.w(a)))]), x, prof + 1),
            _ => None,
        }
    }
    /// Salto a mitad de un bucle desenrollado, como el de la división por programa de ARM (`__aeabi_uidiv`): el destino no se
    /// lee de ninguna tabla, sino que sale de la diferencia entre los ceros a la izquierda del divisor y los del dividendo.
    fn casos_de_division(&self, b: usize, v: Id, ctx: &Ctx) -> Option<Casos> {
        let (mut pend, mut visto) = (vec![v], FxHashSet::default());
        while let Some(i) = pend.pop().filter(|_| visto.len() < 50) {
            if self.resta_de_ceros(i).is_some() {
                let (vals, _) = self.solo_depende(v, i, ctx.defs, &mut vec![]).then(|| self.valores(i, b, ctx, 0, false))?.filter(|v| !v.1)?;
                return Some((i, self.destinos_de(v, i, vals, ctx.defs, ctx.e)?));
            }
            if visto.insert(i) { pend.extend(hijos(self.g.n(i))) }
        }
        None
    }
    /// `clz(a) - clz(c)`: `a` y `c`.
    fn resta_de_ceros(&self, x: Id) -> Option<(Id, Id)> {
        let Nodo::Bin(B::Sub, p, q) = self.g.n(x) else { return None };
        match (self.g.n(p), self.g.n(q)) { (Nodo::Un(U::Clz, a), Nodo::Un(U::Clz, c)) => Some((a, c)), _ => None }
    }
    /// Tramo de `clz(a) - clz(c)` cuando antes se ha comprobado que `a` no es mayor que `c`.
    fn tramo_de_ceros(&self, x: Id, b: usize, ctx: &Ctx) -> Option<(u64, u64)> {
        let (a, c) = self.resta_de_ceros(x)?;
        let mut pend = self.guardas(b, ctx.dom);
        let (mut menor, mut algo, mut n) = (false, false, 0);
        while let Some((g, s)) = pend.pop().filter(|_| n < 500) {
            n += 1;
            match self.g.n(g) {
                Nodo::Un(U::Not, y) => pend.push((y, !s)),
                Nodo::Bin(op @ (B::And | B::Or), y, z) if self.g.w(g) == 1 && (op == B::And) == s => pend.extend([(y, s), (z, s)]),
                Nodo::Bin(B::Ult, y, z) => menor |= if s { (y, z) == (a, c) } else { (y, z) == (c, a) },
                _ => {}
            }
            algo |= self.solo_depende(g, a, ctx.defs, &mut vec![]) && self.evalua(g, a, 0, ctx.defs, ctx.e, 0).is_some_and(|r| (r != 0) != s);
        }
        menor.then(|| (0, self.g.w(a) as u64 - u64::from(algo)))
    }
    /// Valores del índice que llegan al salto y adónde lleva cada uno.
    fn casos(&self, b: usize, v: Id, nivel: u32, ctx: &Ctx) -> Option<(Id, BTreeMap<u64, u64>, bool)> {
        if let Some(x) = self.indice(v, nivel, ctx.defs, ctx.e) {
            if let Some((vals, muestra)) = self.valores(x, b, ctx, 0, true) {
                let hoja = (x, self.destinos_de(v, x, vals, ctx.defs, ctx.e)?, muestra);
                // De un muestreo se escapan valores (los bits que tapa una máscara): mejor un cálculo intermedio acotado.
                let exacto = muestra.then(|| self.casos_calculados(b, v, nivel, ctx).filter(|c| !c.2)).flatten();
                return Some(exacto.unwrap_or(hoja));
            }
        }
        self.casos_calculados(b, v, nivel, ctx)
    }
    /// El índice puede ser un cálculo con varias variables, comparado ya calculado.
    fn casos_calculados(&self, b: usize, v: Id, nivel: u32, ctx: &Ctx) -> Option<(Id, BTreeMap<u64, u64>, bool)> {
        self.cortes(v, nivel, ctx).into_iter().rev().find_map(|x| {
            let (vals, muestra) = self.valores(x, b, ctx, 0, false)?;
            Some((x, self.destinos_de(v, x, vals, ctx.defs, ctx.e)?, muestra))
        })
    }
    /// Nodos por los que pasa todo lo variable de `v`, del más externo al más interno.
    fn cortes(&self, v: Id, nivel: u32, ctx: &Ctx) -> Vec<Id> {
        let (mut r, mut i, mut prof) = (vec![], v, 0);
        while r.len() < 100 {
            let hs: Vec<Id> = match self.g.n(i) {
                Nodo::Tmp(t) if prof < nivel && ctx.defs.get(&t).is_some_and(|d| !self.hojas_puras(d.0, ctx.defs, ctx.e)) => {
                    prof += 1;
                    vec![ctx.defs[&t].0]
                }
                n => {
                    if prof > 0 {
                        r.push(i);
                    }
                    hijos(n).into_iter().filter(|h| self.g.constante(*h).is_none()).collect()
                }
            };
            let [h] = hs[..] else { break };
            i = h;
        }
        r
    }
    fn casos_byte(&self, v: Id, nivel: u32, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno) -> Option<Casos> {
        let x = self.indice(v, nivel, defs, e).filter(|x| self.g.w(*x) <= 8)?;
        Some((x, self.destinos_de(v, x, 0..=masc(self.g.w(x)), defs, e)?))
    }
    /// Destino para cada valor del índice, si todos llevan a código.
    fn destinos_de(&self, v: Id, x: Id, vals: impl IntoIterator<Item = u64>, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno) -> Option<BTreeMap<u64, u64>> {
        let casos: Option<BTreeMap<u64, u64>> = vals.into_iter().map(|k| Some((k, self.evalua(v, x, k, defs, e, 0).filter(|d| e.codigo(*d).is_some())?))).collect();
        casos.filter(|c| !c.is_empty())
    }
    /// Índice sin comparación previa, pero con pocos valores posibles (`x & 3`, constantes elegidas
    /// por condiciones): se recorren todos. Si alguno no lleva a código, no se resuelve.
    fn casos_finitos(&self, v: Id, nivel: u32, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno) -> Option<Casos> {
        let x = self.hoja_finita(v, nivel, defs, e, &mut FxHashMap::default()).ok()??;
        let vals = self.finito(x, &mut FxHashSet::default())?;
        Some((x, self.destinos_de(v, x, vals, defs, e)?))
    }
    /// En la dirección de una entrada, `base + índice * tamaño`, el índice sin extender.
    fn escalado(&self, dir: Id, e: &dyn Entorno) -> Option<Id> {
        let mut i = dir;
        for _ in 0..8 {
            i = match self.g.n(i) {
                Nodo::Bin(B::Add, a, b) => match (self.g.constante(a), self.g.constante(b)) {
                    (None, Some(k)) if e.constante(k, 8).is_some() => a,
                    (Some(k), None) if e.constante(k, 8).is_some() => b,
                    _ => return None,
                },
                Nodo::Bin(B::Shl | B::Mul, a, k) if self.g.constante(k).is_some() => {
                    let Nodo::Un(U::Zext | U::Sext, x) = self.g.n(a) else { return Some(a) };
                    return Some(x);
                }
                Nodo::Un(U::Zext | U::Sext, a) => a,
                _ => return None,
            };
        }
        None
    }
    /// Dirección de la que se lee la entrada de la tabla.
    fn lectura(&self, v: Id, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno) -> Option<Id> {
        let mut pend = vec![v];
        let mut n = 0;
        loop {
            n += 1;
            match self.g.n(pend.pop().filter(|_| n < 500)?) {
                Nodo::Tmp(t) if defs.get(&t).is_some_and(|d| !self.hojas_puras(d.0, defs, e)) => return Some(defs[&t].0),
                n => pend.extend(hijos(n)),
            }
        }
    }
    /// Tabla sin ninguna comprobación (el compilador sabía que el índice siempre es válido). Se lee
    /// mientras las entradas caigan en esta función y no se llegue a otro dato: es una suposición y
    /// queda anotada.
    fn casos_abiertos(&mut self, v: Id, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno, vetado: impl Fn(u64) -> bool) -> Option<Casos> {
        if !self.tiene_tabla(v, defs, e) {
            return None;
        }
        let lee = self.lectura(v, defs, e)?;
        // El índice es lo que se multiplica dentro de la dirección de la tabla, con su máscara y su resta: la
        // variable de debajo puede valer otra cosa (`*p & 7`) o no empezar en cero (`tipo - 5`).
        let x = self.escalado(lee, e).filter(|x| (0..2).any(|k| self.evalua(v, *x, k, defs, e, 0).is_some()));
        let x = x.or_else(|| self.indice(v, 1, defs, e))?;
        let mut casos = BTreeMap::new();
        let mut hasta = self.dir;
        // Donde empieza otro dato que usa la función acaba la tabla.
        let datos: FxHashSet<u64> = (0..self.g.tam() as u32).filter_map(|i| self.g.constante(Id(i))).filter(|c| e.constante(*c, 8).is_some()).collect();
        let fin = 512u64.min(masc(self.g.w(x)).saturating_add(1));
        let destino = |k: u64| self.evalua(v, x, k, defs, e, 0).filter(|d| *d > self.dir && *d - self.dir < 1 << 20 && e.codigo(*d).is_some());
        // Si la resta va dentro del desplazamiento de la lectura (`-20(a2)`), el primer índice no es el cero: es el que lee
        // donde empieza la tabla, y a ese principio se suma lo leído.
        let mut primero = 0;
        // RISC-V no mira el último bit del destino.
        let suma = match self.g.n(v) { Nodo::Bin(B::And, a, k) if self.g.constante(k) == Some(masc(self.g.w(v)) & !1) => a, _ => v };
        if let (None, Nodo::Bin(B::Add, a, b)) = (destino(0), self.g.n(suma)) {
            if let Some(base) = self.g.constante(a).or(self.g.constante(b)) {
                primero = (0..fin.min(256)).find(|k| self.evalua(lee, x, *k, defs, e, 0) == Some(base)).unwrap_or(0);
            }
        }
        for k in primero..fin {
            if k > primero && self.evalua(lee, x, k, defs, e, 0).is_none_or(|d| datos.contains(&d)) {
                break;
            }
            let Some(d) = destino(k) else { break };
            if vetado(d) || (hasta + 1..=d).any(|q| e.es_funcion(q)) {
                break;
            }
            hasta = hasta.max(d);
            casos.insert(k, d);
        }
        if casos.len() < 2 {
            return None;
        }
        self.dudas.insert(TABLA_ABIERTA.into());
        // Al multiplicarlo por el tamaño de la entrada se pierden los bits altos: el índice es lo que queda.
        let x = match self.g.n(lee) {
            _ if self.g.w(x) != 64 => x,
            Nodo::Bin(B::Add, a, b) => [a, b].into_iter().find_map(|i| match self.g.n(i) { Nodo::Bin(B::Shl, y, k) if y == x => self.g.constante(k), _ => None }).filter(|k| (1..8).contains(k)).map_or(x, |k| {
                let m = self.g.k(masc(64 - k as u8), 64);
                self.g.bin(B::And, x, m)
            }),
            _ => x,
        };
        Some((x, casos))
    }
    /// Nodo más profundo con un conjunto finito de valores del que depende todo lo demás.
    #[allow(clippy::type_complexity)]
    fn hoja_finita(&self, i: Id, nivel: u32, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno, memo: &mut FxHashMap<(Id, u32), Result<Option<Id>, ()>>) -> Result<Option<Id>, ()> {
        if let Some(r) = memo.get(&(i, nivel)) {
            return *r;
        }
        let propio = |s: &Self| if s.finito(i, &mut FxHashSet::default()).is_some() { Ok(Some(i)) } else { Err(()) };
        let r = match self.g.n(i) {
            Nodo::Const(_) => Ok(None),
            Nodo::Indef(_) => Err(()),
            Nodo::Tmp(t) if nivel > 0 && defs.get(&t).is_some_and(|d| !self.hojas_puras(d.0, defs, e)) => self.hoja_finita(defs[&t].0, nivel - 1, defs, e, memo),
            Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Reg(_) => propio(self),
            n => {
                let mut hoja = Ok(None);
                for h in hijos(n) {
                    hoja = match (hoja, self.hoja_finita(h, nivel, defs, e, memo)) {
                        (Ok(a), Ok(b)) if a.is_none() || b.is_none() || a == b => Ok(a.or(b)),
                        _ => Err(()),
                    };
                }
                hoja.or_else(|_| propio(self))
            }
        };
        memo.insert((i, nivel), r);
        r
    }
    /// Conjunto que contiene todos los valores posibles, si es pequeño.
    fn finito(&self, i: Id, visto: &mut FxHashSet<Id>) -> Option<BTreeSet<u64>> {
        const MAX: usize = 1024;
        let w = self.g.w(i);
        if let Nodo::Const(c) = self.g.n(i) {
            return Some([c].into());
        }
        if w == 1 {
            return Some([0, 1].into());
        }
        // Un ciclo o un nodo repetido en exceso no se sigue.
        if visto.len() > 200 || !visto.insert(i) {
            return None;
        }
        let r = match self.g.n(i) {
            Nodo::Un(op @ (U::Not | U::Neg | U::Zext | U::Sext | U::Trunc), a) => Some(self.finito(a, visto)?.into_iter().map(|x| crate::emular::un(op, x, self.g.w(a), w)).collect()),
            Nodo::Bin(B::And, a, k) if self.g.constante(k).is_some_and(|m| m.count_ones() <= 10) && self.finito(a, visto).is_none() => {
                let m = self.g.constante(k).unwrap();
                // Todos los subconjuntos de bits de la máscara.
                let (mut v, mut x) = (BTreeSet::new(), m);
                loop {
                    v.insert(x);
                    if x == 0 { break }
                    x = (x - 1) & m;
                }
                Some(v)
            }
            Nodo::Bin(B::Shr, _, k) if self.g.constante(k).is_some_and(|k| k < w as u64 && w as u64 - k <= 10) => Some((0..1u64 << (w as u64 - self.g.constante(k).unwrap())).collect()),
            Nodo::Bin(op, a, b) => {
                let (x, y) = (self.finito(a, visto)?, self.finito(b, visto)?);
                if x.len() * y.len() > 1 << 14 {
                    return None;
                }
                Some(x.iter().flat_map(|p| y.iter().map(move |q| (*p, *q))).map(|(p, q)| crate::emular::bin(op, p, q, self.g.w(a))).collect())
            }
            Nodo::Si(_, a, b) => {
                let mut x = self.finito(a, visto)?;
                x.extend(self.finito(b, visto)?);
                Some(x)
            }
            Nodo::Phi(p) => {
                let mut x = BTreeSet::new();
                for a in &self.phis.get(&p)?.args {
                    x.extend(self.finito(*a, visto)?);
                }
                Some(x)
            }
            _ => None,
        };
        visto.remove(&i);
        r.filter(|x: &BTreeSet<u64>| x.len() <= MAX)
    }
    /// ¿Es una palabra leída tal cual, sin cuentas?
    fn es_puntero_leido(&self, v: Id, defs: &FxHashMap<u32, (Id, u8)>) -> bool {
        let mut i = v;
        loop {
            i = match self.g.n(i) {
                Nodo::Tmp(t) => return defs.get(&t).is_some_and(|d| d.1 == self.conv.ptr),
                Nodo::Un(U::Zext | U::Trunc, x) => x,
                // El bit que elige el modo en ARM, o los que PowerPC y RISC-V no miran.
                Nodo::Bin(B::And, x, k) if self.g.constante(k).is_some_and(|k| !k & masc(self.conv.ptr) < 4) => x,
                _ => return false,
            }
        }
    }
    /// ¿El destino sale de memoria constante?
    fn tiene_tabla(&self, v: Id, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno) -> bool {
        let mut pend = vec![v];
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                Nodo::Tmp(t) if defs.get(&t).is_some_and(|d| !self.hojas_puras(d.0, defs, e)) => return true,
                Nodo::Tmp(_) | Nodo::Phi(_) => {}
                n => pend.extend(hijos(n)),
            }
        }
        false
    }
    /// Única hoja variable de la que depende el salto, con el menor ancho que se usa de ella.
    fn indice(&self, v: Id, nivel: u32, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno) -> Option<Id> {
        let mut pend = vec![(v, None, 0)];
        let mut hoja: Option<Id> = None;
        let mut visto = FxHashSet::default();
        while let Some((i, trunc, prof)) = pend.pop() {
            if !visto.insert((i, trunc, prof)) {
                continue;
            }
            match self.g.n(i) {
                Nodo::Tmp(t) if prof < nivel && defs.get(&t).is_some_and(|d| !self.hojas_puras(d.0, defs, e)) => pend.push((defs[&t].0, None, prof + 1)),
                Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Reg(_) => {
                    let x = trunc.unwrap_or(i);
                    if hoja.is_some_and(|h| h != x) {
                        return None;
                    }
                    hoja = Some(x);
                }
                Nodo::Indef(_) => return None,
                Nodo::Un(U::Trunc, a) => pend.push((a, Some(i), prof)),
                n => pend.extend(hijos(n).into_iter().map(|h| (h, None, prof))),
            }
        }
        hoja
    }
    /// ¿Es, según las firmas y lo que se usa, un registro que la llamada dejó como estaba?
    pub fn es_resto(&self, t: u32) -> bool {
        self.restos.contains(&t)
    }
    /// Una lectura cuya dirección no lleva ninguna constante de tabla es un dato, no una tabla.
    fn hojas_puras(&self, dir: Id, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno) -> bool {
        // En una imagen que empieza en 0, el desplazamiento de un campo también parece una dirección.
        // Una tabla se distingue por su índice: multiplicado por el tamaño de la entrada, o corto. Y si a la constante
        // se le suman un puntero leído de la memoria y un índice, la tabla es la del puntero: la constante es un campo.
        let (mut sumas, mut puntero, mut escala) = (vec![dir], false, false);
        while let Some(i) = sumas.pop() {
            match self.g.n(i) {
                Nodo::Bin(B::Add, a, b) => sumas.extend([a, b]),
                Nodo::Tmp(t) => puntero |= defs.get(&t).is_some_and(|d| d.1 == self.conv.ptr),
                Nodo::Bin(B::Shl | B::Mul, _, k) => escala |= self.g.constante(k).is_some(),
                _ => {}
            }
        }
        if puntero && escala {
            return true;
        }
        let (mut pend, mut base, mut indice) = (vec![dir], None, false);
        while let Some(i) = pend.pop() {
            match self.g.n(i) {
                Nodo::Const(c) if e.constante(c, 8).is_some() => base = base.max(Some(c)),
                n => {
                    indice |= matches!(n, Nodo::Bin(B::Shl | B::Mul, ..)) || matches!(n, Nodo::Un(U::Zext | U::Sext, x) if self.g.w(x) < self.conv.ptr);
                    pend.extend(hijos(n));
                }
            }
        }
        // Las de ARM de 32 bits van en el propio código, detrás del salto, y las de TBB tienen entradas de un byte.
        let propia = |c: u64| self.conv.arq == Arq::Arm32 && c > self.dir && c - self.dir < 0x1_0000;
        base.is_none_or(|c| !indice && c < 0x1_0000 && !propia(c))
    }
    fn solo_depende(&self, g: Id, x: Id, _: &FxHashMap<u32, (Id, u8)>, ks: &mut Vec<u64>) -> bool {
        let mut pend = vec![g];
        let mut usa = false;
        let mut n = 0;
        while let Some(i) = pend.pop() {
            n += 1;
            if n > 500 {
                return false;
            }
            if i == x {
                usa = true;
                continue;
            }
            match self.g.n(i) {
                Nodo::Const(c) => ks.push(c),
                Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Reg(_) | Nodo::Indef(_) => return false,
                m => pend.extend(hijos(m)),
            }
        }
        usa
    }
    fn evalua(&self, i: Id, x: Id, val: u64, defs: &FxHashMap<u32, (Id, u8)>, e: &dyn Entorno, prof: u32) -> Option<u64> {
        if i == x {
            return Some(val);
        }
        if prof > 60 {
            return None;
        }
        let r = |j: Id| self.evalua(j, x, val, defs, e, prof + 1);
        match self.g.n(i) {
            Nodo::Const(c) => Some(c),
            Nodo::Tmp(t) => {
                let (d, w) = *defs.get(&t)?;
                e.constante(r(d)?, w)
            }
            Nodo::Un(op, a) => Some(crate::emular::un(op, r(a)?, self.g.w(a), self.g.w(i))),
            Nodo::Bin(op, a, b) => Some(crate::emular::bin(op, r(a)?, r(b)?, self.g.w(a))),
            Nodo::Si(c, a, b) => r(if r(c)? != 0 { a } else { b }),
            _ => None,
        }
    }
}

/// Primer número de las variables que son parámetros en la pila (`Reg` 200 en adelante).
pub const PARAM: u32 = 200;
/// Desde aquí se numeran las variables de la pila que ya no caben antes de `PARAM`.
const LOCALES: u32 = 256;

struct Copia<'a> {
    viejo: Grafo,
    nuevo: Grafo,
    sub: &'a FxHashMap<Nodo, Id>,
    /// Por número de nodo del viejo, el del nuevo.
    memo: Vec<Option<Id>>,
    phis: Vec<u32>,
    /// Nodos a medio copiar.
    abiertos: Vec<bool>,
    /// Hojas cuya sustitución depende de ellas mismas (la phi de un bucle al que no se llega): se dejan sin sustituir.
    ciclos: Vec<Nodo>,
}
impl Copia<'_> {
    fn copia(&mut self, raiz: Id) -> Id {
        if let Some(v) = self.memo[raiz.0 as usize] {
            return v;
        }
        let mut pila = vec![raiz];
        while let Some(&i) = pila.last() {
            if self.memo[i.0 as usize].is_some() {
                pila.pop();
                continue;
            }
            let nodo = self.viejo.n(i);
            self.abiertos[i.0 as usize] = true;
            let otro = self.sub.get(&nodo).copied().filter(|s| *s != i);
            if let Some(v) = otro.and_then(|s| self.memo[s.0 as usize]) {
                self.memo[i.0 as usize] = Some(v);
                continue;
            }
            let antes = pila.len();
            match otro {
                Some(s) => pila.push(s),
                None => cada_hijo(nodo, |h| if self.memo[h.0 as usize].is_none() { pila.push(h) }),
            }
            if pila[antes..].iter().any(|h| self.abiertos[h.0 as usize]) {
                pila.truncate(antes);
                // Un ciclo pasa siempre por alguna sustitución: la última se deshace.
                let Some(k) = pila.iter().rev().copied().find(|k| self.abiertos[k.0 as usize] && self.memo[k.0 as usize].is_none() && self.sub.get(&self.viejo.n(*k)).is_some_and(|s| s != k)) else { unreachable!("ciclo sin sustituciones") };
                let hoja = self.viejo.n(k);
                let v = self.nuevo.crudo(hoja, self.viejo.w(k));
                if let Nodo::Phi(p) = hoja { self.phis.push(p) }
                self.ciclos.push(hoja);
                self.memo[k.0 as usize] = Some(v);
                continue;
            }
            if pila.len() > antes {
                continue;
            }
            let (m, w) = (|x: Id| self.memo[x.0 as usize].expect("operando sin copiar"), self.viejo.w(i));
            let v = match nodo {
                Nodo::Un(op, a) => crate::simple::un(&mut self.nuevo, op, m(a), w),
                Nodo::Bin(op, a, b) => crate::simple::bin(&mut self.nuevo, op, m(a), m(b)),
                Nodo::Si(c, a, b) => crate::simple::si(&mut self.nuevo, m(c), m(a), m(b)),
                #[cfg(feature = "ampliado")]
                Nodo::Fma(a, b, c) => self.nuevo.fma(m(a), m(b), m(c)),
                #[cfg(feature = "ampliado")]
                Nodo::Real80(op, p, v) => self.nuevo.real80(op, p, v.map(|x| m(x)), w),
                x => self.nuevo.crudo(x, w),
            };
            if let Nodo::Phi(p) = nodo {
                self.phis.push(p);
            }
            self.memo[i.0 as usize] = Some(v);
        }
        self.memo[raiz.0 as usize].expect("raíz sin copiar")
    }
}
