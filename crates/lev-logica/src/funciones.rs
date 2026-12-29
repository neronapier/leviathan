//! Nivel N3: el C de una función equivale a sus instrucciones para toda entrada.
//!
//! Se ejecutan los dos lados con valores simbólicos y se demuestra que terminan igual, devuelven lo mismo y
//! dejan la misma memoria. El original sale de las instrucciones, no de la función recuperada; el C, de su
//! árbol, con las reglas de tipos del propio C (no con las que apunta el generador). Los saltos calculados
//! quedan fuera.
//!
//! Una llamada y la llegada a la cabeza de un bucle son sucesos: los dos lados deben pasar por los mismos, en
//! el mismo orden y con la misma memoria a la vista. Tras una llamada, el resultado y la memoria son símbolos
//! nuevos, los mismos en los dos lados. En la cabeza de un bucle, lo que el bucle cambia pasa a valer
//! cualquier cosa que cumpla el invariante (cada variable del C vale lo que un registro o una ranura del
//! original, y la memoria es la misma); se demuestra que se cumple al entrar y que cada vuelta lo conserva. Así
//! cada instrucción se ejecuta una vez y no se supone nada sobre el número de vueltas.
//!
//! Se da por supuesto (`SUPUESTOS`) lo que ninguna demostración sobre fórmulas puede comprobar. Lo demás
//! que haga falta y no se consiga demostrar deja la función sin N3.
use crate::{Veredicto, demostrar_hasta};
use lev_nucleo::c::{Dest, E, FuncionC, S, Ty};
use lev_nucleo::convenio::{Arq, Convenio, Instr, Regs, traducir};
use lev_nucleo::func::{Entorno, FinB, Firma, Func, Lugar, Ret};
use lev_nucleo::ir::*;
use lev_nucleo::simple;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};

mod copia;
mod mundo;
mod original;
#[doc(hidden)]
pub mod resumen;
use copia::*;
use original::*;

/// Lo que hay que creer para que «demostrada» signifique que el programa hace lo mismo.
pub const SUPUESTOS: [&str; 16] = [
    "el decodificador (iced-x86 en x86-64) lee bien los bytes, y el código no se modifica al ejecutarse",
    "la semántica de cada instrucción (`x86::traducir`, `arm64::traducir`) es la del procesador",
    "la traducción del árbol de C a fórmulas de este módulo es la de C17 con -fwrapv y -fno-strict-aliasing",
    "el texto que se escribe del árbol, el preludio y el compilador que lo compile son correctos",
    "el demostrador (circuito, álgebra, comprobador de refutaciones) y las reglas de `simple` y del grafo son correctos",
    "convenio de llamada: parámetros y resultado donde dice la firma, DF = 0 al entrar y nadie usa más resultado que el declarado",
    "solo cuentan las entradas con las que el original no falla (división imposible o memoria no accesible)",
    "ninguna dirección que no se calcule a partir de la pila cae en los 16 MiB bajo la pila de entrada, en la dirección de retorno ni en los argumentos en la pila (en Win64, con los 32 bytes reservados), salvo las que devuelva una llamada a la que se entregó un puntero a esa zona",
    "la memoria de solo lectura del programa conserva su contenido, y nadie más cambia la memoria mientras tanto",
    "las operaciones de coma flotante son funciones de sus operandos, las mismas en el procesador y en el C",
    "una función llamada hace lo mismo y devuelve lo mismo en los dos lados si recibe los mismos argumentos, ve la misma memoria y se han hecho antes las mismas llamadas; que el C de esa función sea correcto se demuestra aparte, en la suya",
    "una función llamada respeta el convenio (registros conservados, pila y DF), no toca los registros volátiles que su firma da por intactos, solo usa los argumentos de su firma y devuelve el tipo que declara; si no hay firma o el número de argumentos es variable, solo los que le pasa el C",
    "una función llamada solo alcanza el marco de quien la llama desde el puntero más bajo que se le ha entregado hacia arriba, y no depende de los registros guardados ni de los bytes sin iniciar que haya ahí",
    "las funciones marcadas como que no vuelven no vuelven, y los nombres importados se enlazan a lo que hay en su ranura",
    "el original no usa bytes de su marco que nadie ha escrito",
    "los bucles dan las mismas vueltas en los dos lados, así que acaban o no acaban a la vez; no se demuestra que acaben, y el compilador no debe aprovechar que C17 le deja suponerlo (6.8.5p6)",
];

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Prueba {
    /// Igualdades que hubo que demostrar, y las que salieron solas al construir las fórmulas.
    pub obligaciones: usize,
    pub inmediatas: usize,
}
#[derive(Clone, Copy, Debug)]
pub struct Esfuerzo {
    pub instrucciones: usize,
    pub nodos: usize,
    /// Conflictos del SAT por obligación.
    pub conflictos: u64,
    /// Tope de trabajo por función, en las unidades de `demostrar_hasta`.
    pub trabajo: u64,
    pub alcance: Alcance,
}
/// Clases de función que se admiten además de las de x86-64 sin llamadas ni bucles. Cada una sigue desactivada
/// por defecto hasta que pasa su prueba de mutantes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Alcance {
    pub llamadas: bool,
    pub bucles: bool,
    pub arm64: bool,
}
impl Alcance {
    pub const TODO: Alcance = Alcance { llamadas: true, bucles: true, arm64: true };
}
impl Default for Esfuerzo {
    fn default() -> Self {
        Self { instrucciones: 600, nodos: 60_000, conflictos: 3_000, trabajo: 400_000, alcance: Alcance::default() }
    }
}
type R<T> = Result<T, String>;
/// Bytes de pila por debajo de la entrada que son de la función.
const MARCO: i64 = 0x100_0000;
/// Lecturas y escrituras de una ejecución sin resolver: más allá, la comparación no acabaría.
const MAX_ACCESOS: usize = 400;
/// Veces que se rehace la ejecución buscando los invariantes.
const PASADAS: usize = 60;

/// Condiciones que se cumplen a la vez; vacía es siempre cierta.
type Guarda = BTreeSet<Id>;
/// Dirección como suma de coeficiente por valor más una constante.
#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
struct Dir {
    base: Vec<(Id, u64)>,
    off: u64,
}
impl Dir {
    fn mas(&self, j: u64) -> Dir {
        Dir { base: self.base.clone(), off: self.off.wrapping_add(j) }
    }
}
#[derive(Clone, Copy, PartialEq, Debug)]
enum Zona {
    /// Marco propio, dirección de retorno y argumentos: distancia a la pila de entrada.
    Propia(i64),
    /// Depende de la pila o de algo sin definir. Cada acceso así lleva la obligación de quedar dentro del marco
    /// propio (`en_marco`); por inducción sobre el orden de los accesos, los demás pueden darla por cumplida.
    Mixta,
    Ajena,
    /// Sale de una llamada que pudo quedarse con un puntero al marco: es ajena o es la parte entregada.
    Dudosa,
}
/// De qué depende un valor: de la pila de entrada, de algo sin definir, o de una llamada que conoce el marco.
const PILA: u8 = 1;
const BASURA: u8 = 2;
const DUDOSO: u8 = 4;
#[derive(Clone, Copy, PartialEq, Debug)]
enum Capa { Pasa, Comun, Basura, Parte }
#[derive(Clone, Debug)]
struct Acceso {
    guarda: Guarda,
    dir: Dir,
    bytes: u64,
    val: Id,
    /// No es una escritura, sino lo que un suceso cambia de una vez.
    capa: Option<usize>,
    /// Sucesos que pueden haber ocurrido antes.
    suc: BTreeSet<usize>,
}
/// Lo que nombra un valor en un estado, y qué vale si no está.
trait Clave: Ord + Clone {
    fn falta(&self, g: &mut Grafo, w: u8) -> Id;
}
impl Clave for Reg {
    fn falta(&self, g: &mut Grafo, _: u8) -> Id {
        g.reg(*self)
    }
}
impl Clave for String {
    fn falta(&self, g: &mut Grafo, w: u8) -> Id {
        g.indef(w)
    }
}
/// Lo que ha hecho hasta un punto uno de los dos lados.
#[derive(Clone)]
struct Est<K: Clave> {
    guarda: Guarda,
    v: BTreeMap<K, (Id, Ty)>,
    /// Escrituras que pueden haber ocurrido, en orden.
    mem: Vec<usize>,
    suc: BTreeSet<usize>,
}
#[derive(Default)]
struct Lado {
    escr: Vec<Acceso>,
    lect: Vec<Acceso>,
    /// Divisiones hechas: operandos, condición con la que se hicieron y sucesos anteriores.
    divs: Vec<((Id, Id, Id, bool), Guarda, BTreeSet<usize>, Id, Id)>,
    trampas: Vec<Guarda>,
}
/// Una llamada, o la llegada a la cabeza de un bucle.
struct Suceso {
    /// Cambia la memoria ajena, y la parte del marco que el C guarda en memoria.
    ajena: bool,
    marco: bool,
    /// En el original, lo que queda por debajo en la pila deja de tener valor.
    muerto: i64,
    /// Puede dejar inaccesible memoria que antes lo era.
    borra: bool,
    guarda: Guarda,
    mem: Vec<usize>,
    llamada: Option<Llamada>,
    /// Veces que aparece en el C, en orden.
    copias: Vec<(Guarda, usize)>,
}
#[derive(Clone)]
struct Llamada {
    destino: Id,
    regs: BTreeMap<Reg, (Id, Ty)>,
    /// Pila al entrar en la función llamada, desde la de entrada en esta.
    sp: i64,
    ent: Id,
    flot: Id,
    seg: Id,
}
/// Sitio del original que un bucle cambia.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Sitio {
    R(Reg),
    /// Ranura del marco: desplazamiento y bytes.
    P(i64, u8),
}
/// Lo que se sabe del valor de un sitio en la cabeza de un bucle.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Forma {
    /// Extensión con ceros, o con signo, de tantos bits.
    Ceros(u8),
    Signo(u8),
}
/// Hipótesis de inducción sobre un bucle. Solo se debilitan; al dejar de cambiar, son un invariante.
#[derive(Default)]
struct HipBucle {
    ajena: bool,
    marco: bool,
    muerto: Option<i64>,
    /// Trozos del marco que el bucle escribe y el C no guarda en memoria: desplazamiento y bytes.
    ranuras: BTreeSet<(i64, u8)>,
    /// Sitios que cambian de una vuelta a otra: forma, de qué dependen y con cuál coinciden siempre.
    formas: BTreeMap<Sitio, (Forma, u8, Sitio)>,
}
/// Sitio con el que se empareja una variable del C.
#[derive(Default)]
struct Pareja {
    actual: Option<Sitio>,
    probadas: BTreeSet<Sitio>,
    vueltas: u8,
}
#[derive(Default)]
struct Hipotesis {
    unir: bool,
    /// El marco queda al alcance de alguna función llamada.
    escapa: bool,
    bucles: BTreeMap<Destino, HipBucle>,
    vars: BTreeMap<(Destino, String), Pareja>,
}
/// Un bucle durante una ejecución.
struct Lazo {
    suceso: usize,
    entrada: EstO,
    vuelta: Option<EstO>,
    /// Valor en la cabeza de cada sitio que cambia, y el que tenía al llegar.
    sitios: Vec<(Sitio, Id, Id)>,
    vuelta_c: Option<EstC>,
    /// Variables del C que cambian, con su pareja.
    vars: Vec<(String, Ty, Option<Sitio>)>,
}
struct Mundo<'a> {
    e: &'a dyn Entorno,
    conv: &'static Convenio,
    g: Grafo,
    efectos: Vec<Efecto>,
    /// Contenido de cada byte de memoria en cada época.
    bytes: FxHashMap<(Dir, usize), Id>,
    /// Bytes sin iniciar del marco del C.
    gemelas: FxHashMap<Id, Dir>,
    /// De qué depende cada valor.
    pila: FxHashMap<Id, u8>,
    /// Operandos de cada temporal de división.
    cocientes: FxHashMap<u32, [Id; 3]>,
    /// Condiciones que el C debe cumplir para tener significado, y por qué.
    pedidas: Vec<(&'static str, Id)>,
    iguales: Vec<(&'static str, Id, Id)>,
    /// Sumandos de direcciones ya vistos, y por cuál se cambia cada uno. Si `unir`, los que se demuestran iguales
    /// pasan a ser el mismo: sin eso, una dirección escrita de dos formas parecería dos.
    atomos: Vec<Id>,
    canon: FxHashMap<Id, Id>,
    unir: bool,
    queda: u64,
    /// Matriz `marco` del C, y bytes de la pila que el generador convirtió en variables.
    marco: Option<(i64, u64)>,
    promo: &'a BTreeSet<i64>,
    /// Tipo con el que el C declara cada variable.
    decl: BTreeMap<String, Ty>,
    /// Fin de los argumentos en la pila.
    techo: i64,
    lado: [Lado; 2],
    esf: Esfuerzo,
    hip: Hipotesis,
    rehacer: bool,
    /// Bucles en los que está lo que se ejecuta.
    dentro: Vec<Destino>,
    hay_sucesos: bool,
    suc: Vec<Suceso>,
    lazos: BTreeMap<Destino, Lazo>,
    /// Suceso de cada instrucción que llama.
    llamadas: FxHashMap<u64, usize>,
    pistas: &'a FxHashMap<u64, Pista>,
    /// Cabeza que corresponde a cada bucle del C, por orden de aparición.
    parejas: &'a [Destino],
    lazo_c: usize,
    /// Estado con el que retorna el original.
    fin_o: Option<EstO>,
    orden_c: usize,
    /// Puntero al marco más bajo que se ha entregado.
    desde: i64,
    /// Registros de argumentos que son parámetros de la función.
    propios: Regs,
}
fn grafo(conv: &Convenio) -> Grafo {
    let mut g = Grafo::default();
    g.sp = conv.sp;
    g
}
const ORIG: usize = 0;
const COPIA: usize = 1;

// ---- La comparación ----

/// Demuestra que `c` hace lo mismo que las instrucciones de `f.dir`. `Err` dice por qué no se consiguió, que
/// no significa que sean distintos. De `f` se toman la dirección, la firma y qué bytes de la pila son variables;
/// lo último solo orienta: si está mal, no se demuestra.
pub fn demostrar_funcion(e: &dyn Entorno, f: &Func, c: &FuncionC, esf: Esfuerzo) -> R<Prueba> {
    demostrar(e, f, c, esf, None)
}
fn demostrar(e: &dyn Entorno, f: &Func, c: &FuncionC, esf: Esfuerzo, mut resumen: Option<&mut Option<resumen::Resumen>>) -> R<Prueba> {
    let conv = e.convenio();
    if !matches!(conv.arq, Arq::X64 | Arq::Arm64) {
        return Err("arquitectura que aún no se trata".into());
    }
    if f.conv.go.is_some() {
        return Err("convenio de Go, que aún no se demuestra".into());
    }
    if c.variadica {
        return Err("número variable de argumentos".into());
    }
    if conv.arq == Arq::Arm64 && !esf.alcance.arm64 {
        return Err("arquitectura que aún no se trata".into());
    }
    // Un salto sin resolver, o cualquier otra duda al recuperarla, la descarta aunque el resto cuadre.
    if !f.dudas.is_empty() || f.b.iter().any(|b| matches!(b.fin, FinB::Indirecto { .. })) {
        return Err("tiene saltos sin resolver o dudas al recuperarla".into());
    }
    // Si C ve otros tipos que quien escribió el árbol, es un fallo de la herramienta: no se demuestra nada sobre él.
    if let Some(x) = lev_nucleo::verificar::incoherencias(f, c).into_iter().next() {
        return Err(x);
    }
    let pistas = pistas(e, c)?;
    if !pistas.is_empty() && !esf.alcance.llamadas {
        return Err("hace llamadas".into());
    }
    let fl = Flujo::nuevo(e, f.dir, &pistas, esf.instrucciones)?;
    fl.coteja(f)?;
    if !fl.lazos.is_empty() && !esf.alcance.bucles {
        return Err("tiene bucles".into());
    }
    let parejas = empareja(&fl, c)?;
    let mut hip = Hipotesis::default();
    let mut queda = esf.trabajo;
    for _ in 0..PASADAS {
        let mut m = Mundo::nuevo(e, c, &f.promovidas, esf, hip, queda, &pistas, &parejas);
        m.hay_sucesos = !fl.lazos.is_empty() || !pistas.is_empty();
        let r = m.intentar(&fl, f, c);
        if let (true, Some(x)) = (r.is_ok(), resumen.as_mut()) { **x = Some(m.resumen(&fl, m.fin_o.clone().as_ref())) }
        // Una unidad es alrededor de un microsegundo: lo que cuesta construir unos pocos nodos.
        queda = m.queda.saturating_sub(m.g.tam() as u64 / 4 + fl.orden.len() as u64);
        let rehacer = m.rehacer;
        hip = m.hip;
        match r {
            _ if rehacer && queda > 0 => {}
            Err(x) if x.starts_with(POSIBLE) && !hip.unir && queda > 0 => hip.unir = true,
            _ if rehacer => return Err("se agotó el trabajo previsto".into()),
            r => return r,
        }
    }
    Err("no se encuentra un invariante".into())
}
const POSIBLE: &str = "hay un caso posible, o que el modelo no descarta, en el que ";
/// Motivo que no es un fallo de la demostración, sino que falta el C de una llamada.
const FALTA: &str = "el C no hace una llamada";

impl<'a> Mundo<'a> {
    #[allow(clippy::too_many_arguments)]
    fn nuevo(e: &'a dyn Entorno, c: &FuncionC, promo: &'a BTreeSet<i64>, esf: Esfuerzo, hip: Hipotesis, queda: u64, pistas: &'a FxHashMap<u64, Pista>, parejas: &'a [Destino]) -> Self {
        let conv = e.convenio();
        Mundo {
            e, conv, g: grafo(conv), efectos: vec![], bytes: FxHashMap::default(), gemelas: FxHashMap::default(), pila: FxHashMap::default(), cocientes: FxHashMap::default(),
            pedidas: vec![], iguales: vec![], atomos: vec![], canon: FxHashMap::default(), unir: hip.unir, queda, marco: c.marco, promo,
            decl: c.params.iter().chain(&c.vars).cloned().chain(c.registros.iter().map(|r| (r.0.clone(), Ty::N(64)))).collect(),
            techo: 0, lado: Default::default(), esf, hip, rehacer: false, dentro: vec![], hay_sucesos: false, suc: vec![], lazos: BTreeMap::new(), llamadas: FxHashMap::default(),
            pistas, parejas, lazo_c: 0, orden_c: 0, fin_o: None, desde: 0, propios: Regs::default(),
        }
    }
}
impl Mundo<'_> {
    fn intentar(&mut self, fl: &Flujo, f: &Func, c: &FuncionC) -> R<Prueba> {
        let ps = f.parametros();
        if ps.len() != c.params.len() {
            return Err("los parámetros del C no son los de la firma".into());
        }
        let (conv, ret_pila) = (self.conv, self.conv.ret_pila);
        // En Win64, también los 32 bytes que quien llama reserva para la función llamada.
        self.techo = ps.iter().map(|p| if let Lugar::Pila(d) = p.0 { d + 8 } else { ret_pila }).max().unwrap_or(ret_pila).max(conv.pila0);
        let rsp = self.g.reg(conv.sp);
        // Dirección de retorno y argumentos, tal como estaban al entrar.
        let en_pila = |m: &mut Self, d: i64| -> Id {
            let v: Vec<Id> = (0..8).map(|j| m.inicial(ORIG, &Dir { base: vec![(rsp, 1)], off: (d + j) as u64 })).collect();
            m.pega(&v)
        };
        let vuelta = if ret_pila > 0 { Some(en_pila(self, 0)) } else { None };
        let mut vars = BTreeMap::new();
        for ((l, _), (n, t)) in ps.iter().zip(&c.params) {
            if *t == Ty::Bool || t.bits() > 64 {
                return Err("parámetro de un tipo que aún no se trata".into());
            }
            let v = match *l {
                Lugar::Entero(k) => {
                    let r = *conv.enteros.get(k as usize).ok_or("parámetro sin registro")?;
                    self.propios.pon(r);
                    self.g.reg(r)
                }
                Lugar::Flotante(k) => {
                    let r = *conv.flotantes.get(k as usize).ok_or("parámetro sin registro")?;
                    self.propios.pon(r);
                    self.g.reg(r)
                }
                Lugar::Pila(d) if (conv.pila0..1 << 12).contains(&d) => en_pila(self, d),
                Lugar::Pila(_) => return Err("parámetro fuera de los argumentos".into()),
            };
            let v = self.ajusta(v, t.bits());
            vars.insert(n.clone(), (v, *t));
        }
        let fin_o = self.original(fl)?;
        self.fin_o = fin_o.clone();
        self.ajusta_formas(fl)?;
        if self.rehacer {
            return Err(String::new());
        }

        // Los demás registros al entrar no tienen valor en C: quedan sin definir y, si importan, no se demuestra.
        let mut sal = Salidas::default();
        let cae = self.lista(&c.cuerpo, Some(Est { guarda: Guarda::new(), v: vars, mem: vec![], suc: BTreeSet::new() }), c, &mut sal)?;
        if sal.etiquetas.values().any(Option::is_some) {
            return Err("salto a una etiqueta que no existe".into());
        }
        if let Some(x) = cae {
            self.retorna(x, &mut sal);
        }
        let fin_c = sal.fin.take();
        if self.rehacer {
            return Err(String::new());
        }
        self.ajusta_vars()?;
        if self.rehacer {
            return Err(String::new());
        }

        // Una trampa del C a la que no se llega no se puede comparar con nada: la puso el decompilador.
        if c.cuerpo.iter().map(cuenta_trampas).sum::<usize>() != self.lado[COPIA].trampas.len() || !self.lado[COPIA].trampas.is_empty() && self.lado[ORIG].trampas.is_empty() {
            return Err("el C se detiene donde el original no tiene una instrucción que lo haga".into());
        }
        self.no_vacia(fin_o.as_ref())?;

        // Terminan igual: con los mismos sucesos y las mismas vueltas, lo que no retorna se detiene.
        let (to, tc) = (self.lado[ORIG].trampas.clone(), self.lado[COPIA].trampas.clone());
        let (to, tc) = (self.alguna(&to), self.alguna(&tc));
        self.iguales.push(("no se detienen en los mismos casos", to, tc));
        self.sucesos()?;
        match (fin_o, fin_c) {
            (None, None) => {}
            (Some(o), Some(k)) => {
                let en = o.guarda.clone();
                // Lo que el original debe a quien lo llamó: pila, dirección de retorno y registros.
                let sube = self.k(ret_pila as u64, 64);
                let esperado = self.bin(B::Add, rsp, sube);
                let sp = self.reg(&o, conv.sp);
                self.igual(&en, sp, esperado, "la pila no queda como estaba");
                if let Some(v) = vuelta {
                    let ahora = self.valor(ORIG, &o.mem, &en, &Dir { base: vec![(rsp, 1)], off: 0 }, 8)?;
                    self.igual(&en, ahora, v, "cambia su dirección de retorno");
                }
                for r in conv.guardados.iter().filter(|r| Some(**r) != conv.enlace) {
                    let (a, b) = (self.reg(&o, *r), self.g.reg(*r));
                    self.igual(&en, a, b, "no conserva un registro que debe");
                }
                self.sin_df(&o.v, &en);
                // Quien la llama puede haber contado con que no toca otros registros.
                if let Some(m) = self.e.firma(f.dir).and_then(|f| f.modifica) {
                    for r in conv.volatiles.iter().filter(|r| !m.tiene(**r)) {
                        let (a, b) = (self.reg(&o, *r), self.g.reg(*r));
                        self.igual(&en, a, b, "cambia un registro que su firma da por intacto");
                    }
                }
                let ret = |m: &mut Self, r: Reg, w: u8, n: &str| -> R<()> {
                    let (v, t) = *k.v.get(n).ok_or("el C no siempre devuelve un valor")?;
                    if t.bits() != w && !(t == Ty::Bool && w == 8) {
                        return Err("el C devuelve otro tamaño".into());
                    }
                    let a = m.reg(&o, r);
                    let (a, b) = (m.ajusta(a, w), m.ajusta(v, w));
                    m.igual(&en, a, b, "devuelven valores distintos");
                    if m.toca_pila(a) & PILA != 0 || m.toca_pila(b) & PILA != 0 {
                        return Err("lo que devuelve depende de dónde está la pila".into());
                    }
                    Ok(())
                };
                match f.ret {
                    Ret::Entero(w) => ret(self, conv.ent, w, RET)?,
                    Ret::Flotante(w) => ret(self, conv.flot.ok_or("sin registro de coma flotante")?, w, RET)?,
                    Ret::Par => { ret(self, conv.ent, 64, RET)?; ret(self, conv.seg, 64, RET2)? }
                    Ret::Nada if c.ret.is_none() && !c.par && !c.par_doble => {}
                    _ => return Err("no se sabe qué devuelve".into()),
                }
            }
            _ => return Err("solo uno de los dos retorna".into()),
        }
        // Donde escribe cualquiera de los dos, el contenido al acabar (o al cerrar una vuelta) coincide.
        let todo: [Vec<usize>; 2] = [0, 1].map(|l| (0..self.lado[l].escr.len()).collect());
        self.compara([&todo[0], &todo[1]], &Guarda::new(), false, 0, "escriben en memoria cosas distintas")?;
        self.accesos()?;
        self.entregado()?;
        // Una condición, o un puntero escrito, que salga distinto no debe poder deberse a que falta algo por mirar.
        if self.rehacer {
            return Err(String::new());
        }
        self.resuelve()
    }
    /// Tiene que haber alguna entrada con la que el original acabe, siga dando vueltas o llame a algo que no vuelve:
    /// si siempre falla, no habría nada que demostrar y todo saldría cierto.
    fn no_vacia(&mut self, fin: Option<&EstO>) -> R<()> {
        let mut casos: Vec<Guarda> = fin.iter().map(|e| e.guarda.clone()).collect();
        casos.extend(self.lazos.values().filter_map(|l| l.vuelta.as_ref()).map(|v| v.guarda.clone()));
        casos.extend(self.suc.iter().filter(|s| s.llamada.is_some()).map(|s| s.guarda.clone()));
        let (mut a, nunca) = (self.alguna(&casos), self.k(0, 1));
        // En ese caso no puede fallar ninguna división por el camino, ni usarse una de las primeras direcciones, en
        // las que no hay memoria.
        let mut fallos: Vec<Guarda> = vec![];
        for x in self.lado[ORIG].lect.iter().chain(&self.lado[ORIG].escr) {
            if x.capa.is_none() && x.dir.base.is_empty() && x.dir.off < 0x1000 {
                fallos.push(x.guarda.clone());
            }
        }
        for ((hi, lo, d, signo), guarda, ..) in self.lado[ORIG].divs.clone() {
            let c = self.no_falla(hi, lo, d, signo);
            let mut g = guarda;
            g.insert(self.no(c));
            fallos.push(g);
        }
        let f = self.alguna(&fallos);
        let f = self.no(f);
        a = self.bin(B::And, a, f);
        if a == nunca {
            return Err("el original falla con cualquier entrada".into());
        }
        match demostrar_hasta(&self.g, a, nunca, &[], &self.efectos, 100, &mut self.queda) {
            Ok(Veredicto::Contraejemplo(_)) => Ok(()),
            Ok(Veredicto::Demostrado) => Err("el original falla con cualquier entrada".into()),
            _ => Err("no se sabe si hay alguna entrada con la que el original no falle".into()),
        }
    }
    /// Valor de un registro del original.
    fn reg(&mut self, e: &EstO, r: Reg) -> Id {
        e.v.get(&r).map_or_else(|| self.g.reg(r), |x| x.0)
    }
    /// En x86, la bandera de dirección está a cero.
    fn sin_df(&mut self, v: &BTreeMap<Reg, (Id, Ty)>, en: &Guarda) {
        if let Some(x) = v.get(&Reg::DF) {
            let cero = self.k(0, 1);
            self.igual(en, x.0, cero, "deja cambiada la bandera de dirección");
        }
    }
    /// Los dos lados pasan por los mismos sucesos y en el mismo orden.
    fn sucesos(&mut self) -> R<()> {
        let mut copias: Vec<(usize, Guarda, usize)> = vec![];
        for s in 0..self.suc.len() {
            let (g, c) = (self.suc[s].guarda.clone(), self.suc[s].copias.clone());
            let gs: Vec<Guarda> = c.iter().map(|x| x.0.clone()).collect();
            let (a, b) = (self.todas(g), self.alguna(&gs));
            let que = if self.suc[s].llamada.is_some() { "no hacen las mismas llamadas" } else { "no entran en los mismos bucles" };
            self.iguales.push((que, a, b));
            copias.extend(c.into_iter().map(|(g, o)| (s, g, o)));
        }
        copias.sort_by_key(|x| x.2);
        for (i, a) in copias.iter().enumerate() {
            for b in &copias[i + 1..] {
                // En el original van por número de suceso; el mismo no ocurre dos veces.
                if a.0 < b.0 || self.ajenas(&a.1, &b.1) {
                    continue;
                }
                let (x, y) = (self.todas(a.1.iter().copied()), self.todas(b.1.iter().copied()));
                let (z, nunca) = (self.bin(B::And, x, y), self.k(0, 1));
                self.iguales.push(("hacen llamadas o bucles en otro orden", z, nunca));
                self.cabe()?;
            }
        }
        // Cada vuelta acaba en los mismos casos, y con la misma parte del marco en memoria.
        for h in self.lazos.keys().copied().collect::<Vec<_>>() {
            let l = &self.lazos[&h];
            let (s, o, c) = (l.suceso, l.vuelta.clone(), l.vuelta_c.clone());
            let go: Vec<Guarda> = o.iter().map(|x| x.guarda.clone()).collect();
            let gc: Vec<Guarda> = c.iter().map(|x| x.guarda.clone()).collect();
            let (a, b) = (self.alguna(&go), self.alguna(&gc));
            self.iguales.push(("no dan las mismas vueltas", a, b));
            if let (Some(o), Some(c), true) = (o, c, self.suc[s].marco) {
                let en: Guarda = o.guarda.union(&c.guarda).copied().collect();
                self.compara([&o.mem, &c.mem], &en, true, self.suc[s].muerto, "dejan distinto el marco tras una vuelta")?;
            }
        }
        Ok(())
    }
    /// Por encima del puntero más bajo que se entrega, lo que el C no guarda en memoria solo pueden ser registros
    /// guardados: si fuera una variable, la función llamada podría verla o cambiarla.
    fn entregado(&mut self) -> R<()> {
        if !self.hip.escapa {
            return Ok(());
        }
        for x in self.lado[ORIG].escr.clone() {
            let Zona::Propia(o) = self.zona(&x.dir, x.bytes) else { continue };
            if x.capa.is_some() || !(o..o + x.bytes as i64).any(|o| o >= self.desde && o < 0 && self.oculto(o)) {
                continue;
            }
            let guardado = matches!(self.g.n(x.val), Nodo::Reg(r) if r == Reg::CANARIO || self.conv.guardados.contains(&r));
            if !guardado {
                return Err("hay una variable por encima de un puntero que se entrega".into());
            }
        }
        Ok(())
    }
    fn resuelve(&mut self) -> R<Prueba> {
        let mut r = Prueba::default();
        let uno = self.k(1, 1);
        let mut iguales = std::mem::take(&mut self.iguales);
        iguales.extend(std::mem::take(&mut self.pedidas).into_iter().map(|(q, c)| (q, c, uno)));
        iguales.sort_by_key(|x| x.0 != FALTA);
        let mut hechas = FxHashSet::default();
        for (q, a, b) in iguales {
            if a == b || !hechas.insert((a, b)) {
                r.inmediatas += 1;
                continue;
            }
            r.obligaciones += 1;
            if self.queda == 0 {
                return Err("se agotó el trabajo previsto".into());
            }
            // Un intento corto; después, por casos, que suele bastar cuando estorba lo de alrededor; y al final, lo
            // que quede de trabajo para el motor.
            let mut v = demostrar_hasta(&self.g, a, b, &[], &self.efectos, 100, &mut self.queda);
            if matches!(v, Ok(Veredicto::SinDecidir(_))) {
                if self.por_partes(a, b, None, &mut 40) {
                    continue;
                }
                v = demostrar_hasta(&self.g, a, b, &[], &self.efectos, self.esf.conflictos, &mut self.queda);
            }
            match v {
                Ok(Veredicto::Demostrado) => {}
                Ok(Veredicto::Contraejemplo(_)) if q == FALTA => return Err(q.into()),
                Ok(Veredicto::Contraejemplo(_)) => return Err(format!("{POSIBLE}{q}")),
                Ok(Veredicto::SinDecidir(x)) => return Err(format!("sin decidir si {q}: {x:?}")),
                Err(x) => return Err(format!("fallo interno del demostrador: {}", x.0)),
            }
        }
        Ok(r)
    }
    /// El C solo toca memoria que el original también toca en el mismo caso: así, si uno no falla, el otro tampoco.
    /// Lo que escribe el C debe escribirlo el original, porque una página puede ser de solo lectura, y al revés:
    /// ni siquiera se admite que falte una escritura que deja lo que había.
    fn accesos(&mut self) -> R<()> {
        let m = self;
        let (escritas, del_c) = (m.lado[ORIG].escr.clone(), m.lado[COPIA].escr.clone());
        let mut tocadas = m.lado[ORIG].lect.clone();
        tocadas.extend(escritas.iter().cloned());
        let mut vistos = FxHashSet::default();
        let casos = [
            (m.lado[COPIA].lect.clone(), &tocadas, "el C toca memoria que el original no toca"),
            (del_c.clone(), &escritas, "el C escribe donde el original no escribe"),
            (escritas.clone(), &del_c, "el original escribe donde el C no escribe"),
        ];
        for (lista, sitio, que) in casos {
            vistos.clear();
            for x in lista {
                if x.capa.is_some() || !matches!(m.zona(&x.dir, x.bytes), Zona::Ajena | Zona::Dudosa) || !vistos.insert((x.dir.clone(), x.bytes, x.guarda.clone(), x.suc.clone())) {
                    continue;
                }
                // Un acceso hecho antes de una llamada no dice que siga siendo posible después, ni uno hecho después de algo
                // que quizá no acabe, que lo fuera antes.
                let sitio: Vec<Acceso> = sitio.iter().filter(|o| o.capa.is_none()).filter_map(|o| {
                    let mut o = o.clone();
                    let fuera: Vec<usize> = o.suc.difference(&x.suc).copied().chain(x.suc.difference(&o.suc).copied().filter(|s| m.suc[*s].borra)).collect();
                    for s in fuera {
                        let g = m.suc[s].guarda.clone();
                        let g = m.todas(g);
                        let n = m.no(g);
                        match m.g.constante(n) { Some(0) => return None, Some(_) => {} None => { o.guarda.insert(n); } }
                    }
                    Some(o)
                }).collect();
                for j in 0..x.bytes {
                    let mut vale = m.k(0, 1);
                    // Primero los que coinciden a simple vista.
                    let mut resto = vec![];
                    for o in &sitio {
                        if o.dir.base != x.dir.base {
                            resto.push(o);
                        } else if x.dir.off.wrapping_add(j).wrapping_sub(o.dir.off) < o.bytes {
                            let falta: Vec<Id> = o.guarda.difference(&x.guarda).copied().collect();
                            let g = m.todas(falta);
                            vale = m.bin(B::Or, vale, g);
                        }
                    }
                    if m.g.constante(vale) == Some(1) {
                        continue;
                    }
                    for o in resto {
                        if !matches!(m.zona(&o.dir, o.bytes), Zona::Ajena | Zona::Dudosa) {
                            continue;
                        }
                        let d = m.distancia(&Dir { base: x.dir.base.clone(), off: x.dir.off.wrapping_add(j) }, &o.dir);
                        let n = m.k(o.bytes, 64);
                        let dentro = m.bin(B::Ult, d, n);
                        let g = m.todas(o.guarda.iter().copied());
                        let c = m.bin(B::And, g, dentro);
                        vale = m.bin(B::Or, vale, c);
                        m.cabe()?;
                    }
                    m.pide(&x.guarda, vale, que);
                }
            }
        }
        Ok(())
    }
}
