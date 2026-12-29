//! Del código intermedio a sentencias de GML. El compilador de GameMaker emite cada estructura siempre
//! de la misma manera: aquí se reconoce esa forma. Si algo no encaja, la función entera se da por no
//! traducida y se entrega desensamblada; nunca se completa a ojo.
use super::bytecode::*;
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
pub enum E {
    /// Número u otro literal ya escrito.
    Lit(String),
    Texto(String),
    Funcion(String),
    Recurso(u32),
    /// Instancia por su número: -1 self, -5 global, 0 o más un objeto.
    Dueno(i64),
    Var(i16, String),
    Campo(Box<E>, String),
    Indice(Box<E>, Vec<E>),
    Llama(Box<E>, Vec<E>),
    Bin(&'static str, Box<E>, Box<E>),
    Un(&'static str, Box<E>),
    /// Varias condiciones unidas por el mismo operador.
    Junta(&'static str, Vec<E>),
    Si(Box<E>, Box<E>, Box<E>),
    /// `a ?? b`.
    Nulo(Box<E>, Box<E>),
    /// Función escrita en el sitio: número de código y si es constructora.
    Codigo(usize, bool),
    /// `new f(…)`, o una estructura literal si la función es un código sin nombre propio.
    Nuevo(Box<E>, Vec<E>),
    Lista(Vec<E>),
    /// Valor duplicado en la pila: el mismo número es la misma evaluación.
    Dup(usize, Box<E>),
    Asigna(Box<E>, &'static str, Box<E>),
    Suma1(Box<E>, &'static str, bool),
}
#[derive(Clone, Debug, PartialEq)]
pub enum S {
    Expr(E),
    Asigna(E, &'static str, E),
    Si(E, Vec<S>, Vec<S>),
    Mientras(E, Vec<S>),
    Para(E, Vec<S>, Vec<S>),
    Hasta(Vec<S>, E),
    Repite(E, Vec<S>),
    Con(E, Vec<S>),
    Segun(E, Vec<(Vec<Option<E>>, Vec<S>)>),
    Prueba(Vec<S>, E, Vec<S>, Vec<S>),
    Estatico(Vec<S>),
    Rompe,
    Sigue,
    Devuelve(E),
    Sale,
}
pub enum Mal {
    Texto(String),
    /// Salto hacia delante sin explicar dentro de un bucle: ahí empieza su incremento.
    Sigue(usize),
}
impl From<&str> for Mal {
    fn from(t: &str) -> Self {
        Mal::Texto(t.into())
    }
}
impl From<String> for Mal {
    fn from(t: String) -> Self {
        Mal::Texto(t)
    }
}
type R<T> = Result<T, Mal>;

#[derive(Clone, Debug)]
struct Val {
    e: E,
    t: Tipo,
    /// Altura del árbol en la mitad alta y nodos en la baja, para acotar la recursión y la memoria.
    h: u64,
    /// Valor de un `switch` o contador de un `repeat`: solo se quita al salir.
    marca: bool,
}
const ALTO: u64 = 300;
/// Un nivel más, de un nodo.
const NIVEL: u64 = (1 << 32) + 1;
/// Nodos de una sola expresión: solo los superan los valores duplicados una y otra vez.
const NODOS: u64 = 1 << 18;
const HONDO: usize = 120;

#[derive(Clone, Default)]
struct Ctx {
    rompe: Option<usize>,
    sigue: Option<usize>,
    /// Salto que cierra la condición de un `&&` o un `||`.
    corto: Option<usize>,
    /// Fin del bucle cuya condición se está leyendo.
    salida: Option<usize>,
    /// Leyendo los casos de un `switch`.
    casos: bool,
    /// Bucles ya abiertos: principio y salto de vuelta.
    abiertos: Vec<(usize, usize)>,
    hondo: usize,
}
#[derive(Default)]
struct Fin {
    s: Vec<S>,
    pila: Vec<Val>,
    /// Dónde se detuvo y con qué condición.
    corte: Option<(usize, E)>,
}
pub struct Funcion<'a> {
    ins: &'a [Ins],
    /// Índice de la instrucción de cada posición.
    en: HashMap<usize, usize>,
    /// Saltos hacia atrás que llegan a cada instrucción.
    vueltas: HashMap<usize, Vec<usize>>,
    /// Principio de cada función hija y su número de código.
    hijas: &'a HashMap<usize, usize>,
    nombres: &'a HashMap<String, usize>,
    /// Funciones hijas encontradas: código, principio y fin.
    pub vistas: Vec<(usize, usize, usize)>,
    temporal: Option<Val>,
    dups: usize,
    /// Última instrucción leída, para decir dónde falla.
    donde: usize,
    pasos: usize,
}
fn junta(a: u64, b: u64) -> u64 {
    (a >> 32).max(b >> 32) << 32 | (a & 0xffff_ffff) + (b & 0xffff_ffff)
}
fn alto(v: &[&Val]) -> R<u64> {
    cabe(v.iter().fold(0, |h, v| junta(h, v.h)) + NIVEL)
}
fn cabe(h: u64) -> R<u64> {
    if h >> 32 > ALTO || h & 0xffff_ffff > NODOS { Err("expresión demasiado grande".into()) } else { Ok(h) }
}
/// Un cero o un uno de tipo lógico.
fn cierto(e: &mut E) {
    if let E::Lit(t) = e && let Some(x) = match &**t { "0" => Some("false"), "1" => Some("true"), _ => None } {
        *e = E::Lit(x.into());
    }
}
fn caja(e: E) -> Box<E> {
    Box::new(e)
}
/// La expresión sin las marcas de duplicado de fuera.
pub fn limpio(e: &E) -> &E {
    match e { E::Dup(_, x) => limpio(x), e => e }
}
fn quita(e: E) -> E {
    match e { E::Dup(_, x) => quita(*x), e => e }
}
pub fn numero(e: &E) -> Option<i64> {
    match limpio(e) { E::Lit(t) => t.parse().ok(), E::Dueno(n) => Some(*n), _ => None }
}
fn dueno(e: E) -> E {
    match numero(&e) { Some(n) => E::Dueno(n), None => e }
}
impl<'a> Funcion<'a> {
    pub fn nueva(ins: &'a [Ins], hijas: &'a HashMap<usize, usize>, nombres: &'a HashMap<String, usize>) -> Self {
        let en: HashMap<_, _> = ins.iter().enumerate().map(|(i, x)| (x.pos, i)).collect();
        let mut vueltas: HashMap<usize, Vec<usize>> = HashMap::new();
        for (j, x) in ins.iter().enumerate() {
            if let Op::Salta(p) | Op::SaltaSi(p) | Op::SaltaNo(p) = x.op && p <= x.pos && let Some(i) = en.get(&p) {
                vueltas.entry(*i).or_default().push(j);
            }
        }
        Funcion { ins, en, vueltas, hijas, nombres, vistas: vec![], temporal: None, dups: 0, donde: 0, pasos: 200_000 + 400 * ins.len() }
    }
    /// Sentencias de `[i, f)`, que es una función completa.
    pub fn sentencias(&mut self, i: usize, f: usize) -> Result<Vec<S>, String> {
        match self.bloque(i, f, &Ctx::default(), vec![]) {
            Ok(x) if x.pila.is_empty() => {
                let mut s = x.s;
                if s.last() == Some(&S::Sale) {
                    s.pop();
                }
                Ok(s)
            }
            Ok(_) => Err("quedan valores en la pila".into()),
            Err(Mal::Texto(t)) => Err(format!("{t} (cerca de {})", self.pos(self.donde))),
            Err(Mal::Sigue(i)) => Err(format!("salto a {} sin estructura conocida", self.pos(i))),
        }
    }
    fn pos(&self, i: usize) -> usize {
        self.ins.get(i).or(self.ins.last()).map_or(0, |x| x.pos)
    }
    fn destino(&self, p: usize) -> R<usize> {
        // El final del código también es un destino.
        self.en.get(&p).copied().or_else(|| (self.ins.last().is_some_and(|x| p > x.pos)).then_some(self.ins.len())).ok_or_else(|| "salto a mitad de una instrucción".into())
    }
    fn op(&self, i: usize) -> Option<&'a Op> {
        self.ins.get(i).map(|x| &x.op)
    }
    fn salta_a(&self, i: usize) -> Option<usize> {
        match self.op(i)? { Op::Salta(p) => self.destino(*p).ok(), _ => None }
    }
    fn saca(&self, p: &mut Vec<Val>) -> R<Val> {
        match p.pop() { Some(v) if !v.marca => Ok(v), _ => Err("falta un valor en la pila".into()) }
    }
    /// Instancia (y su expresión si está en la pila) de un acceso.
    fn instancia(&self, p: &mut Vec<Val>) -> R<Val> {
        let v = self.saca(p)?;
        if numero(&v.e) == Some(-9) {
            return self.saca(p);
        }
        Ok(Val { e: match v.e { E::Dup(k, x) => E::Dup(k, caja(dueno(*x))), e => dueno(e) }, ..v })
    }
    fn lugar(&self, v: &Var, p: &mut Vec<Val>) -> R<(E, u64)> {
        Ok(match v.acceso {
            Acceso::Normal => (E::Var(v.dueno, v.nombre.clone()), 1),
            Acceso::Instancia => (E::Campo(caja(E::Dueno(v.dueno as i64 + 100_000)), v.nombre.clone()), 2),
            Acceso::Pila => {
                let i = self.instancia(p)?;
                (campo(i.e.clone(), &v.nombre), alto(&[&i])? + NIVEL)
            }
            Acceso::Lista | Acceso::ListaLeer | Acceso::ListaPoner => {
                let k = self.saca(p)?;
                let i = self.instancia(p)?;
                let h = alto(&[&k, &i])? + 2 * NIVEL;
                let base = campo(i.e, &v.nombre);
                // Antes de 2.3, los dos índices van en un solo número: i * 32000 + j.
                let k = match k.e {
                    E::Bin("+", a, b) if matches!(&*a, E::Bin("*", _, m) if numero(m) == Some(32000)) => match *a { E::Bin(_, a, _) => vec![E::Junta(",", vec![*a, *b])], _ => return Err("índice doble".into()) },
                    e => vec![e],
                };
                (E::Indice(caja(base), k), h)
            }
        })
    }
    fn hija(&self, f: &str) -> Option<usize> {
        self.nombres.get(f).copied()
    }
    fn bloque(&mut self, mut i: usize, fin: usize, c: &Ctx, mut p: Vec<Val>) -> R<Fin> {
        if c.hondo > HONDO {
            return Err("estructuras demasiado anidadas".into());
        }
        let dentro = || Ctx { hondo: c.hondo + 1, corto: None, salida: None, casos: false, ..c.clone() };
        let inicial = p.clone();
        let mut suelo = p.len();
        let mut s: Vec<S> = vec![];
        while i < fin {
            self.pasos = self.pasos.checked_sub(1).ok_or("demasiadas vueltas para encontrar la estructura")?;
            self.donde = i;
            // Un bucle empieza donde llega un salto hacia atrás.
            let j = self.vueltas.get(&i).and_then(|v| v.iter().copied().filter(|j| *j < fin && !c.abiertos.contains(&(i, *j)) && self.abre(i, *j, c)).max());
            if let Some(j) = j && p.len() == suelo {
                let (x, k) = self.bucle(i, j, c, &p)?;
                self.sentencia(x, &mut s)?;
                i = k;
                continue;
            }
            let op = &self.ins[i].op;
            let mut pon = |e: E, t: Tipo, h: u64| p.push(Val { e, t, h, marca: false });
            i += 1;
            match op {
                Op::Entero(n) => pon(E::Lit(n.to_string()), if i16::try_from(*n).is_ok() { Tipo::Int } else { Tipo::Largo }, 1),
                Op::Real(n) => pon(E::Lit(real(*n)), Tipo::Doble, 1),
                Op::Logico(b) => pon(E::Lit(b.to_string()), Tipo::Logico, 1),
                Op::Texto(t) => pon(E::Texto(t.clone()), Tipo::Texto, 1 + t.len() as u64 / 32),
                Op::Funcion(f) => pon(E::Funcion(f.clone()), Tipo::Int, 1),
                Op::Referencia(n) => pon(E::Recurso(*n), Tipo::Variable, 1),
                Op::Conv(a, b) => {
                    let mut v = self.saca(&mut p)?;
                    if *a == Tipo::Logico {
                        cierto(&mut v.e);
                    }
                    p.push(Val { t: *b, ..v });
                }
                Op::Bin(o, a, _) => {
                    let (y, x) = (self.saca(&mut p)?, self.saca(&mut p)?);
                    let h = alto(&[&x, &y])?;
                    let t = if y.t == Tipo::Variable || x.t == Tipo::Variable { Tipo::Variable } else if x.t.ancho() >= y.t.ancho() { x.t } else { y.t };
                    let logico = *a == Tipo::Logico && y.t == Tipo::Logico;
                    let o = match o { Bin::Y if logico => "&&", Bin::O if logico => "||", Bin::Xor if logico => "^^", o => o.signo() };
                    p.push(Val { e: E::Bin(o, caja(x.e), caja(y.e)), t, h, marca: false });
                }
                Op::Cmp(o, a, b) => {
                    let (mut y, mut x) = (self.saca(&mut p)?, self.saca(&mut p)?);
                    let h = alto(&[&x, &y])?;
                    [(&mut x, a), (&mut y, b)].into_iter().filter(|v| *v.1 == Tipo::Logico).for_each(|v| cierto(&mut v.0.e));
                    p.push(Val { e: E::Bin(o.signo(), caja(x.e), caja(y.e)), t: Tipo::Logico, h, marca: false });
                }
                Op::Neg(_) | Op::No(_) => {
                    let v = self.saca(&mut p)?;
                    let h = alto(&[&v])?;
                    let o = match op { Op::Neg(_) => "-", Op::No(Tipo::Logico) => "!", _ => "~" };
                    p.push(Val { e: E::Un(o, caja(v.e)), t: v.t, h, marca: false });
                }
                Op::Lee(v) if v.nombre == "$$$$temp$$$$" => {
                    let v = self.temporal.take().ok_or("valor temporal perdido")?;
                    p.push(v);
                }
                Op::Lee(v) => {
                    // La función de `x.f()` se lee con la instancia encima de la pila.
                    if v.dueno == -9 && v.acceso == Acceso::Normal {
                        let x = self.saca(&mut p)?;
                        let h = alto(&[&x])?;
                        p.push(Val { e: campo(x.e, &v.nombre), t: Tipo::Variable, h, marca: false });
                        continue;
                    }
                    let (e, h) = self.lugar(v, &mut p)?;
                    p.push(Val { e, t: Tipo::Variable, h, marca: false });
                }
                Op::Pon(v, t, arriba) => {
                    if v.nombre == "$$$$temp$$$$" {
                        self.temporal = Some(self.saca(&mut p)?);
                        continue;
                    }
                    let previo = if *arriba { Some(self.saca(&mut p)?) } else { None };
                    let (l, h) = self.lugar(v, &mut p)?;
                    let x = match previo { Some(x) => x, None => self.saca(&mut p)? };
                    alto(&[&x, &Val { h, ..x.clone() }])?;
                    self.asigna(l, x, *t, *arriba, h, &mut p, &mut s, suelo)?;
                }
                Op::Especial(-3) => {
                    // a[i][j]… = v
                    let (k, a) = (self.saca(&mut p)?, self.saca(&mut p)?);
                    let x = self.saca(&mut p)?;
                    let h = alto(&[&k, &a, &x])?;
                    let l = indice(a.e, k.e)?;
                    self.asigna(l, x, Tipo::Variable, false, h, &mut p, &mut s, suelo)?;
                }
                Op::Especial(-2 | -4) => {
                    let (k, a) = (self.saca(&mut p)?, self.saca(&mut p)?);
                    let h = alto(&[&k, &a])?;
                    p.push(Val { e: indice(a.e, k.e)?, t: Tipo::Variable, h, marca: false });
                }
                // Comprueba que el índice esté dentro de la lista: no cambia la pila.
                Op::Especial(-1) => {}
                Op::Especial(-5) => {
                    // Dueño de las listas que se crean después.
                    self.saca(&mut p)?;
                }
                Op::Especial(-6) => {
                    // static: bt L; …; setstatic; L:
                    let Some(Op::SaltaSi(d)) = self.op(i) else { return Err("inicio de static sin salto".into()) };
                    let d = self.destino(*d)?;
                    if d <= i || d > fin {
                        return Err("static fuera de su bloque".into());
                    }
                    let x = self.bloque(i + 1, d, &dentro(), p.clone())?;
                    if x.pila.len() != p.len() {
                        return Err("static deja valores en la pila".into());
                    }
                    if !x.s.is_empty() {
                        s.push(S::Estatico(x.s));
                    }
                    i = d;
                }
                Op::Especial(-7) => {}
                Op::Especial(-10) => {
                    // a ?? b: bf L; popz; b; L:
                    let (Some(Op::SaltaNo(d)), Some(Op::Tira(_))) = (self.op(i), self.op(i + 1)) else { return Err("?? sin su forma habitual".into()) };
                    let d = self.destino(*d)?;
                    if d <= i + 2 || d > fin {
                        return Err("?? fuera de su bloque".into());
                    }
                    let a = self.saca(&mut p)?;
                    let b = self.valor(i + 2, d, &dentro(), &p)?;
                    let h = alto(&[&a, &b])?;
                    p.push(Val { e: E::Nulo(caja(a.e), caja(b.e)), t: Tipo::Variable, h, marca: false });
                    i = d;
                }
                Op::Especial(n) => return Err(format!("instrucción especial {n} sin traducción").into()),
                Op::Dup(t, n) => {
                    // repeat: el contador se compara con cero antes de empezar.
                    if *t == Tipo::Int && *n == 0 && let (Some(Op::Entero(0)), Some(Op::Cmp(Cmp::MenorIgual, ..)), Some(Op::SaltaSi(d))) = (self.op(i), self.op(i + 1), self.op(i + 2)) {
                        let d = self.destino(*d)?;
                        let (x, k) = self.repite(i + 3, d, fin, c, &mut p)?;
                        if p.len() != suelo {
                            return Err("repeat en medio de una expresión".into());
                        }
                        self.sentencia(x, &mut s)?;
                        i = k;
                        continue;
                    }
                    let mut faltan = (*n as usize + 1) * t.ancho();
                    let mut k = p.len();
                    while faltan > 0 {
                        k = k.checked_sub(1).ok_or("duplica más de lo que hay")?;
                        faltan = faltan.checked_sub(p[k].t.ancho()).ok_or("duplica medio valor")?;
                    }
                    for x in k..p.len() {
                        if p[x].marca {
                            return Err("duplica el valor de una estructura".into());
                        }
                        if !matches!(p[x].e, E::Dup(..)) {
                            self.dups += 1;
                            let e = std::mem::replace(&mut p[x].e, E::Dueno(0));
                            p[x].e = E::Dup(self.dups, caja(e));
                        }
                        p[x].h = alto(&[&p[x]])?;
                        // Copiar también cuesta: cuenta como trabajo hecho.
                        self.pasos = self.pasos.checked_sub((p[x].h as u32 / 16) as usize).ok_or("demasiados valores duplicados")?;
                        let v = p[x].clone();
                        p.push(v);
                    }
                }
                Op::Cambia(t, a, b) => {
                    let parte = |p: &[Val], n: usize| -> R<usize> {
                        let (mut n, mut k) = (n * t.ancho(), p.len());
                        while n > 0 {
                            k = k.checked_sub(1).ok_or("cambia más de lo que hay")?;
                            n = n.checked_sub(p[k].t.ancho()).ok_or("cambia medio valor")?;
                        }
                        Ok(k)
                    };
                    let k = parte(&p, *a as usize)?;
                    let j = parte(&p[..k], *b as usize)?;
                    if p[j..].iter().any(|v| v.marca) {
                        return Err("cambia de sitio el valor de una estructura".into());
                    }
                    let n = p.len();
                    p[j..].rotate_right(n - k);
                }
                Op::PonE(n) => {
                    let (a, b) = (self.saca(&mut p)?, self.saca(&mut p)?);
                    for _ in 4..*n {
                        if !matches!(self.saca(&mut p)?.e, E::Dup(..)) {
                            return Err("intercambio que descarta un valor".into());
                        }
                    }
                    p.extend([b, a]);
                }
                Op::Llama(f, n) => match &**f {
                    "@@try_hook@@" => {
                        let (x, k) = self.prueba(i, fin, c, &mut p)?;
                        if p.len() != suelo {
                            return Err("try en medio de una expresión".into());
                        }
                        s.push(x);
                        i = k;
                    }
                    "@@SetStatic@@" | "@@CopyStatic@@" if !matches!(self.op(i), Some(Op::Tira(_))) => {
                        for _ in 0..*n {
                            self.saca(&mut p)?;
                        }
                    }
                    _ => {
                        let mut a = Vec::with_capacity(*n);
                        let mut h = 0u64;
                        for _ in 0..*n {
                            let v = self.saca(&mut p)?;
                            h = cabe(junta(h, v.h) + NIVEL)?;
                            a.push(v.e);
                        }
                        let e = self.llamada(f, a)?;
                        p.push(Val { e, t: Tipo::Variable, h: h + NIVEL, marca: false });
                    }
                },
                Op::LlamaValor(n) => {
                    let (f, o) = (self.saca(&mut p)?, self.saca(&mut p)?);
                    let mut h = alto(&[&f, &o])?;
                    let mut a = vec![];
                    for _ in 0..*n {
                        let v = self.saca(&mut p)?;
                        h = cabe(junta(h, v.h) + NIVEL)?;
                        a.push(v.e);
                    }
                    let e = match (f.e, o.e) {
                        // x.f(…): la instancia se evalúa una sola vez.
                        (E::Campo(b, n), E::Dup(k, x)) if matches!(&*b, E::Dup(j, _) if *j == k) => campo(*x, &n),
                        (f, o) if matches!(limpio(&o), E::Dueno(-1 | -2 | -5)) => f,
                        _ => return Err("llamada con una instancia inesperada".into()),
                    };
                    p.push(Val { e: E::Llama(caja(e), a), t: Tipo::Variable, h: h + NIVEL, marca: false });
                }
                Op::Tira(_) => {
                    match p.pop() {
                        None => return Err("tira un valor que no hay".into()),
                        // Limpieza antes de salir de un `switch` o un `repeat`.
                        Some(v) if v.marca => suelo = suelo.min(p.len()),
                        Some(v) => {
                            if p.len() != suelo {
                                return Err("sentencia en medio de una expresión".into());
                            }
                            match v.e {
                                // Avisos internos del compilador.
                                E::Llama(f, _) if matches!(&*f, E::Funcion(f) if matches!(&**f, "@@try_unhook@@" | "@@finish_catch@@" | "@@finish_finally@@" | "@@SetStatic@@" | "@@CopyStatic@@")) => {}
                                E::Asigna(l, o, x) => self.sentencia(S::Asigna(*l, o, *x), &mut s)?,
                                e => self.sentencia(S::Expr(e), &mut s)?,
                            }
                        }
                    }
                }
                Op::Devuelve => {
                    let v = self.saca(&mut p)?;
                    if p.len() > suelo {
                        return Err("return en medio de una expresión".into());
                    }
                    self.sentencia(S::Devuelve(v.e), &mut s)?;
                    p.clone_from(&inicial);
                    suelo = p.len();
                }
                Op::Sale => {
                    if p.len() > suelo {
                        return Err("exit en medio de una expresión".into());
                    }
                    s.push(S::Sale);
                    p.clone_from(&inicial);
                    suelo = p.len();
                }
                Op::Suelta => {}
                Op::Entra(d) => {
                    let d = self.destino(*d)?;
                    if d < i || d >= fin || !matches!(self.op(d), Some(Op::Repite(x)) if self.destino(*x).ok() == Some(i)) {
                        return Err("with sin su final".into());
                    }
                    let o = self.instancia(&mut p)?;
                    if p.len() != suelo {
                        return Err("with en medio de una expresión".into());
                    }
                    let (mut k, mut rompe) = (d + 1, None);
                    if let Some(x) = self.salta_a(d + 1) && x == d + 3 && self.op(d + 2) == Some(&Op::Suelta) && x <= fin {
                        (k, rompe) = (x, Some(d + 2));
                    }
                    let x = self.bloque(i, d, &Ctx { rompe, sigue: Some(d), ..dentro() }, p.clone())?;
                    if x.pila.len() != p.len() {
                        return Err("with deja valores en la pila".into());
                    }
                    self.sentencia(S::Con(o.e, x.s), &mut s)?;
                    i = k;
                }
                Op::Repite(_) => return Err("final de with suelto".into()),
                Op::Salta(d) => {
                    let d = self.destino(*d)?;
                    // Cuerpo de una función escrita en el sitio.
                    if let Some(k) = self.op(i).and_then(|_| self.hijas.get(&self.ins[i].pos)) && d > i {
                        if p.len() != suelo && !p.is_empty() && d > fin {
                            return Err("función fuera de su bloque".into());
                        }
                        self.vistas.push((*k, i, d));
                        i = d;
                        continue;
                    }
                    if p.len() > suelo {
                        return Err("salto en medio de una expresión".into());
                    }
                    if Some(d) == c.rompe {
                        s.push(S::Rompe);
                    } else if Some(d) == c.sigue {
                        s.push(S::Sigue);
                    } else if d != i {
                        return Err(if d > i { Mal::Sigue(d) } else { "salto hacia atrás sin estructura conocida".into() });
                    }
                    p.clone_from(&inicial);
                    suelo = p.len();
                }
                Op::SaltaNo(d) | Op::SaltaSi(d) => {
                    let no = matches!(op, Op::SaltaNo(_));
                    let d = self.destino(*d)?;
                    if c.corto == Some(d) {
                        // El operando se queda en la pila hasta que acabe el grupo.
                        self.logico(&mut p);
                        continue;
                    }
                    let v = self.saca(&mut p)?;
                    if no && c.salida == Some(d) && s.is_empty() && p.len() == suelo {
                        return Ok(Fin { s, pila: p, corte: Some((i, v.e)) });
                    }
                    if d < i {
                        return Err("salto condicional hacia atrás sin bucle".into());
                    }
                    // a && b: el salto llega a un cero; a || b, a un uno.
                    if self.op(d) == Some(&Op::Entero(!no as i64)) && d < fin && d > i && self.salta_a(d - 1) == Some(d + 1) {
                        p.push(v);
                        self.logico(&mut p);
                        let n = p.len() - 1;
                        let x = self.bloque(i, d - 1, &Ctx { corto: Some(d), ..dentro() }, p.clone())?;
                        if !x.s.is_empty() || x.pila.len() < n + 2 {
                            return Err("condición compuesta con sentencias".into());
                        }
                        let mut v = x.pila;
                        self.logico(&mut v);
                        let v = v.split_off(n);
                        p.truncate(n);
                        let h = alto(&v.iter().collect::<Vec<_>>())?;
                        p.push(Val { e: E::Junta(if no { "&&" } else { "||" }, v.into_iter().map(|v| v.e).collect()), t: Tipo::Logico, h, marca: false });
                        i = d + 1;
                        continue;
                    }
                    if !no {
                        // Un caso de `switch` compara con el valor duplicado.
                        let E::Bin("==", a, b) = v.e else { return Err("bt sin estructura conocida".into()) };
                        if !matches!((&*a, p.last()), (E::Dup(k, _), Some(Val { e: E::Dup(j, _), .. })) if j == k) {
                            return Err("bt sin estructura conocida".into());
                        }
                        if c.casos {
                            return Ok(Fin { s, pila: p, corte: Some((d, *b)) });
                        }
                        let v = self.saca(&mut p)?;
                        if p.len() != suelo {
                            return Err("switch en medio de una expresión".into());
                        }
                        let (x, k) = self.segun(i, fin, (d, *b), v, c, &p)?;
                        self.sentencia(x, &mut s)?;
                        i = k;
                        continue;
                    }
                    if d > fin {
                        return Err("if que sale de su bloque".into());
                    }
                    // if / else, o el operador ?: si cada rama deja un valor.
                    let mut otro = (d > i).then(|| self.salta_a(d - 1)).flatten().filter(|e| *e > d && *e <= fin && !(Some(*e) == c.rompe && *e != fin) && !self.hijas.contains_key(&self.pos(d)));
                    let mut ramas = |otro: Option<usize>| -> R<(Fin, Fin)> {
                        let a = self.bloque(i, if otro.is_some() { d - 1 } else { d }, &dentro(), p.clone())?;
                        let b = match otro {
                            Some(e) => self.bloque(d, e, &dentro(), p.clone())?,
                            None => Fin { pila: p.clone(), ..Default::default() },
                        };
                        Ok((a, b))
                    };
                    // Al final de un bucle, el mismo salto puede ser un else o un continue.
                    let (a, b) = match ramas(otro) {
                        Err(_) if otro.is_some_and(|e| Some(e) == c.sigue || Some(e) == c.rompe) => {
                            otro = None;
                            ramas(None)?
                        }
                        x => x?,
                    };
                    i = otro.unwrap_or(d);
                    let n = p.len();
                    if (a.pila.len(), b.pila.len()) == (n, n) {
                        if n != suelo {
                            return Err("if en medio de una expresión".into());
                        }
                        self.sentencia(S::Si(v.e, a.s, b.s), &mut s)?;
                    } else if (a.pila.len(), b.pila.len()) == (n + 1, n + 1) && a.s.is_empty() && b.s.is_empty() {
                        let (Some(x), Some(y)) = ({ a.pila }.pop(), { b.pila }.pop()) else { return Err("?: sin valores".into()) };
                        let h = alto(&[&v, &x, &y])?;
                        p.push(Val { e: E::Si(caja(v.e), caja(x.e), caja(y.e)), t: x.t, h, marca: false });
                    } else {
                        return Err("las dos ramas de un if no dejan lo mismo en la pila".into());
                    }
                }
            }
        }
        Ok(Fin { s, pila: p, corte: None })
    }
    /// Un número que se usa como condición.
    fn logico(&self, p: &mut [Val]) {
        if let Some(v) = p.last_mut() {
            v.t = Tipo::Logico;
        }
    }
    /// Un solo valor calculado en `[i, f)`.
    fn valor(&mut self, i: usize, f: usize, c: &Ctx, p: &[Val]) -> R<Val> {
        let x = self.bloque(i, f, c, p.to_vec())?;
        if !x.s.is_empty() || x.pila.len() != p.len() + 1 {
            return Err("se esperaba un solo valor".into());
        }
        let mut v = x.pila;
        v.pop().ok_or_else(|| "sin valor".into())
    }
    /// ¿El salto de `j` a `i` cierra un bucle, y no es un `continue` del que ya está abierto?
    fn abre(&self, i: usize, j: usize, c: &Ctx) -> bool {
        let fuera: Vec<usize> = c.abiertos.iter().filter(|x| x.0 == i).map(|x| x.1 + 1).collect();
        if fuera.is_empty() || !matches!(self.ins[j].op, Op::Salta(_)) {
            return true;
        }
        // La primera salida que aparece dice de qué bucle es la condición.
        self.ins[i..j].iter().find_map(|x| match x.op { Op::SaltaNo(p) => self.en.get(&p).filter(|d| **d == j + 1 || fuera.contains(d)), _ => None }) == Some(&(j + 1))
    }
    fn bucle(&mut self, i: usize, j: usize, c: &Ctx, p: &[Val]) -> R<(S, usize)> {
        let mut abiertos = c.abiertos.clone();
        abiertos.push((i, j));
        let base = Ctx { rompe: Some(j + 1), sigue: None, corto: None, salida: None, casos: false, abiertos, hondo: c.hondo + 1 };
        let mide = |x: Fin| if x.pila.len() == p.len() { Ok(x.s) } else { Err(Mal::from("un bucle deja valores en la pila")) };
        match self.ins[j].op {
            Op::Salta(_) => {
                // while (c) { … }, o for si el cuerpo salta hacia delante al incremento.
                let x = self.bloque(i, j, &Ctx { sigue: Some(i), salida: Some(j + 1), ..base.clone() }, p.to_vec());
                let (k, cond) = match x {
                    Ok(Fin { corte: Some(x), .. }) => x,
                    Ok(x) => return Ok((S::Mientras(E::Lit("true".into()), mide(x)?), j + 1)),
                    Err(Mal::Sigue(t)) if t > i && t < j => (i, E::Lit("true".into())),
                    Err(e) => return Err(e),
                };
                match self.bloque(k, j, &Ctx { sigue: Some(i), ..base.clone() }, p.to_vec()) {
                    Ok(x) => Ok((S::Mientras(cond, mide(x)?), j + 1)),
                    Err(Mal::Sigue(t)) if t > k && t < j => {
                        let a = self.bloque(k, t, &Ctx { sigue: Some(t), ..base.clone() }, p.to_vec())?;
                        let b = self.bloque(t, j, &Ctx { rompe: None, ..base }, p.to_vec())?;
                        Ok((S::Para(cond, mide(b)?, mide(a)?), j + 1))
                    }
                    Err(e) => Err(e),
                }
            }
            Op::SaltaNo(_) => {
                // do { … } until (c): la condición queda en la pila.
                let mut partes = |t: Option<usize>| -> R<(S, usize)> {
                    let (mut a, i) = match t {
                        Some(t) => (mide(self.bloque(i, t, &Ctx { sigue: Some(t), ..base.clone() }, p.to_vec())?)?, t),
                        None => (vec![], i),
                    };
                    let mut x = self.bloque(i, j, &base, p.to_vec())?;
                    if x.pila.len() != p.len() + 1 {
                        return Err("do sin condición".into());
                    }
                    let v = self.saca(&mut x.pila)?;
                    a.append(&mut x.s);
                    Ok((S::Hasta(a, v.e), j + 1))
                };
                match partes(None) {
                    Err(Mal::Sigue(t)) if t > i && t < j => partes(Some(t)),
                    x => x,
                }
            }
            _ => Err("bucle de forma desconocida".into()),
        }
    }
    /// repeat (n) { … }: cuerpo en `[i, …)`, salida en `d`.
    fn repite(&mut self, i: usize, d: usize, fin: usize, c: &Ctx, p: &mut Vec<Val>) -> R<(S, usize)> {
        let n = self.saca(p)?;
        if d < i + 4 || d >= fin || !matches!(self.op(d), Some(Op::Tira(_))) || !matches!(self.op(d - 1), Some(Op::SaltaSi(x)) if self.destino(*x).ok() == Some(i)) {
            return Err("repeat sin su final".into());
        }
        // … ; push 1; sub; dup; [conv.i.b]; bt
        let k = d - 1 - matches!(self.op(d - 2), Some(Op::Conv(..))) as usize;
        if k < i + 3 || !matches!((self.op(k - 3), self.op(k - 2), self.op(k - 1)), (Some(Op::Entero(1)), Some(Op::Bin(Bin::Res, ..)), Some(Op::Dup(Tipo::Int, 0)))) {
            return Err("repeat sin su cuenta atrás".into());
        }
        let mut q = p.clone();
        q.push(Val { marca: true, ..n.clone() });
        let mut abiertos = c.abiertos.clone();
        abiertos.push((i, d - 1));
        let x = self.bloque(i, k - 3, &Ctx { rompe: Some(d), sigue: Some(k - 3), corto: None, salida: None, casos: false, abiertos, hondo: c.hondo + 1 }, q.clone())?;
        if x.pila.len() != q.len() {
            return Err("repeat deja valores en la pila".into());
        }
        Ok((S::Repite(quita(n.e), x.s), d + 1))
    }
    /// Tras el primer `bt` de un `switch`, con su destino y su caso.
    fn segun(&mut self, mut i: usize, fin: usize, uno: (usize, E), v: Val, c: &Ctx, p: &[Val]) -> R<(S, usize)> {
        let mut casos = vec![uno];
        let E::Dup(id, x) = v.e else { return Err("switch sin valor".into()) };
        let mut q = p.to_vec();
        q.push(Val { e: E::Dup(id, x.clone()), marca: false, ..v });
        let hondo = Ctx { hondo: c.hondo + 1, corto: None, salida: None, casos: true, ..c.clone() };
        while matches!(self.op(i), Some(Op::Dup(_, 0))) {
            let r = self.bloque(i, fin, &hondo, q.clone())?;
            let Some(x) = r.corte.filter(|_| r.s.is_empty()) else { return Err("caso de switch sin salto".into()) };
            i = (i..fin).find(|k| matches!(self.op(*k), Some(Op::SaltaSi(d)) if self.destino(*d).ok() == Some(x.0))).ok_or("caso de switch sin salto")? + 1;
            casos.push(x);
        }
        let defecto = self.salta_a(i).ok_or("switch sin salto final")?;
        let (inicio, final_) = match self.salta_a(i + 1).filter(|_| casos.iter().all(|c| c.0 != i + 1)) {
            Some(e) => (i + 2, e),
            None => (i + 1, defecto),
        };
        if final_ >= fin || !matches!(self.op(final_), Some(Op::Tira(_))) || casos.iter().any(|c| c.0 < inicio || c.0 > final_) || defecto < inicio || defecto > final_ {
            return Err("switch sin su final".into());
        }
        let mut cortes: Vec<usize> = casos.iter().map(|c| c.0).chain([defecto]).filter(|x| *x < final_).collect();
        cortes.sort_unstable();
        cortes.dedup();
        if cortes.first().is_some_and(|x| *x != inicio) {
            return Err("switch con código fuera de sus casos".into());
        }
        if let Some(v) = q.last_mut() {
            v.marca = true;
        }
        let ctx = Ctx { rompe: Some(final_), casos: false, ..hondo };
        let mut v = vec![];
        for (k, a) in cortes.iter().enumerate() {
            let b = cortes.get(k + 1).copied().unwrap_or(final_);
            let x = self.bloque(*a, b, &ctx, q.clone())?;
            if x.pila.len() != q.len() {
                return Err("un caso deja valores en la pila".into());
            }
            let mut n: Vec<Option<E>> = casos.iter().filter(|c| c.0 == *a).map(|c| Some(c.1.clone())).collect();
            if defecto == *a && defecto != final_ {
                n.push(None);
            }
            v.push((n, x.s));
        }
        // Casos vacíos al final: saltan directamente a la salida.
        let n: Vec<_> = casos.iter().filter(|c| c.0 == final_).map(|c| Some(c.1.clone())).collect();
        if !n.is_empty() {
            v.push((n, vec![S::Rompe]));
        }
        Ok((S::Segun(quita(*x), v), final_ + 1))
    }
    /// try, desde detrás de la llamada que lo prepara.
    fn prueba(&mut self, i: usize, fin: usize, c: &Ctx, p: &mut Vec<Val>) -> R<(S, usize)> {
        let (a, b) = (self.saca(p)?, self.saca(p)?);
        let d = |s: &Self, v: &Val| numero(&v.e).and_then(|n| usize::try_from(n).ok()).ok_or(Mal::from("try sin destinos")).and_then(|n| s.destino(n));
        let (k, f) = (d(self, &a)?, d(self, &b)?);
        let avisa = |s: &Self, i: usize, n: &str| matches!((s.op(i), s.op(i + 1)), (Some(Op::Llama(f, _)), Some(Op::Tira(_))) if f == n);
        let dentro = Ctx { hondo: c.hondo + 1, corto: None, salida: None, casos: false, ..c.clone() };
        let forma = matches!(self.op(i), Some(Op::Tira(_))) && k > i + 1 && f > k + 5 && f + 2 <= fin && self.salta_a(k - 1) == Some(f) && avisa(self, f, "@@try_unhook@@") && avisa(self, k + 1, "@@try_unhook@@") && avisa(self, f - 3, "@@finish_catch@@");
        let (true, Some(Op::Pon(e, ..)), Some(fuera)) = (forma, self.op(k), self.salta_a(f - 1)) else { return Err("try de forma desconocida".into()) };
        if fuera < f + 2 || fuera > fin {
            return Err("try de forma desconocida".into());
        }
        let mide = |x: Fin| if x.pila.len() == p.len() { Ok(x.s) } else { Err(Mal::from("try deja valores en la pila")) };
        let cuerpo = mide(self.bloque(i + 1, k - 1, &dentro, p.clone())?)?;
        let atrapa = mide(self.bloque(k + 3, f - 3, &dentro, p.clone())?)?;
        let ultimo = if fuera > f + 2 {
            if !avisa(self, fuera - 2, "@@finish_finally@@") {
                return Err("finally de forma desconocida".into());
            }
            mide(self.bloque(f + 2, fuera - 2, &dentro, p.clone())?)?
        } else {
            vec![]
        };
        Ok((S::Prueba(cuerpo, E::Var(e.dueno, e.nombre.clone()), atrapa, ultimo), fuera))
    }
    fn llamada(&self, f: &str, mut a: Vec<E>) -> R<E> {
        Ok(match f {
            "@@This@@" => E::Dueno(-1),
            "@@Other@@" => E::Dueno(-2),
            "@@Global@@" => E::Dueno(-5),
            "@@NullObject@@" => E::Dueno(-4),
            "@@NewGMLArray@@" => E::Lista(a),
            "@@string@@" => E::Llama(caja(E::Funcion("string".into())), a),
            "@@throw@@" => E::Llama(caja(E::Funcion("throw".into())), a),
            "@@NewGMLObject@@" => {
                if a.is_empty() {
                    return Ok(E::Lit("{}".into()));
                }
                let c = a.remove(0);
                E::Nuevo(caja(c), a)
            }
            "method" if a.len() == 2 && matches!(&a[1], E::Funcion(f) if self.hija(f).is_some()) && matches!(numero(&a[0]), Some(-1 | -4 | -16)) => {
                let (Some(n), E::Funcion(f)) = (numero(&a[0]), &a[1]) else { return Err("función sin código".into()) };
                E::Codigo(self.hija(f).ok_or("función sin código")?, n == -4)
            }
            f => E::Llama(caja(E::Funcion(f.into())), a),
        })
    }
    #[allow(clippy::too_many_arguments)]
    fn asigna(&mut self, l: E, x: Val, t: Tipo, arriba: bool, h: u64, p: &mut Vec<Val>, s: &mut Vec<S>, suelo: usize) -> R<()> {
        let mut x = x;
        if t == Tipo::Logico {
            cierto(&mut x.e);
        }
        let uno = |e: &E| matches!(e, E::Lit(t) if t == "1");
        // x++ y ++x dentro de una expresión: queda en la pila el valor de antes o el de después.
        if let Some(Val { e: E::Dup(k, _), marca: false, .. }) = p.last() {
            let k = *k;
            let h = junta(h, x.h) + NIVEL;
            let nuevo = match &x.e {
                E::Dup(j, v) if *j == k => match &**v {
                    E::Bin(o @ ("+" | "-"), a, b) if uno(b) && **a == l => Some(E::Suma1(caja(l.clone()), if *o == "+" { "++" } else { "--" }, true)),
                    v => Some(E::Asigna(caja(l.clone()), "=", caja(v.clone()))),
                },
                E::Bin(o @ ("+" | "-"), a, b) if uno(b) && matches!(&**a, E::Dup(j, a) if *j == k && **a == l) => Some(E::Suma1(caja(l.clone()), if *o == "+" { "++" } else { "--" }, false)),
                _ => None,
            };
            if let Some(e) = nuevo {
                p.pop();
                if cabe(h).is_err() {
                    return Err("expresión demasiado anidada".into());
                }
                p.push(Val { e, t: Tipo::Variable, h, marca: false });
                return Ok(());
            }
        }
        if p.len() != suelo {
            return Err("asignación en medio de una expresión".into());
        }
        // a op= b: el destino es lo primero que se lee.
        let e = match x.e {
            E::Bin(o, a, b) if *a == l => match o {
                "+" => S::Asigna(l, "+=", *b),
                "-" => S::Asigna(l, "-=", *b),
                "*" => S::Asigna(l, "*=", *b),
                "/" => S::Asigna(l, "/=", *b),
                "mod" => S::Asigna(l, "%=", *b),
                "&" => S::Asigna(l, "&=", *b),
                "|" => S::Asigna(l, "|=", *b),
                "^" => S::Asigna(l, "^=", *b),
                _ if arriba => return Err("asignación compuesta desconocida".into()),
                o => S::Asigna(l, "=", E::Bin(o, a, b)),
            },
            E::Nulo(a, b) if *a == l => S::Asigna(l, "??=", *b),
            _ if arriba => return Err("asignación compuesta desconocida".into()),
            e => S::Asigna(l, "=", e),
        };
        self.sentencia(e, s)
    }
    /// Añade una sentencia si ningún valor duplicado obliga a calcular dos veces algo que no es constante.
    fn sentencia(&self, x: S, s: &mut Vec<S>) -> R<()> {
        let mut v = HashMap::new();
        let mut llama = false;
        let mut mira = |e: &E| recorre(e, &mut |e| match e {
            E::Dup(k, x) => v.entry(*k).or_insert_with(|| (0usize, simple(x))).0 += 1,
            E::Llama(..) | E::Asigna(..) | E::Suma1(..) | E::Nuevo(..) => llama = true,
            _ => {}
        });
        match &x {
            S::Expr(a) | S::Devuelve(a) | S::Si(a, ..) | S::Con(a, _) | S::Segun(a, _) | S::Mientras(a, _) | S::Para(a, ..) | S::Hasta(_, a) | S::Repite(a, _) => mira(a),
            S::Asigna(a, _, b) => {
                mira(a);
                mira(b);
            }
            _ => {}
        }
        if v.values().any(|(n, simple)| *n > 1 && (!simple || llama)) {
            return Err("un valor calculado una vez se usa en varios sitios".into());
        }
        s.push(x);
        Ok(())
    }
}
/// Variables sueltas y constantes: leerlas otra vez da lo mismo.
fn simple(e: &E) -> bool {
    match e {
        E::Lit(_) | E::Texto(_) | E::Funcion(_) | E::Recurso(_) | E::Dueno(_) | E::Var(..) => true,
        E::Dup(_, x) => simple(x),
        _ => false,
    }
}
pub fn recorre(e: &E, f: &mut dyn FnMut(&E)) {
    f(e);
    match e {
        E::Lit(_) | E::Texto(_) | E::Funcion(_) | E::Recurso(_) | E::Dueno(_) | E::Var(..) | E::Codigo(..) => {}
        E::Campo(a, _) | E::Un(_, a) | E::Dup(_, a) | E::Suma1(a, ..) => recorre(a, f),
        E::Bin(_, a, b) | E::Nulo(a, b) | E::Asigna(a, _, b) => {
            recorre(a, f);
            recorre(b, f);
        }
        E::Si(a, b, c) => [a, b, c].iter().for_each(|x| recorre(x, f)),
        E::Junta(_, v) | E::Lista(v) => v.iter().for_each(|x| recorre(x, f)),
        E::Indice(a, v) | E::Llama(a, v) | E::Nuevo(a, v) => {
            recorre(a, f);
            v.iter().for_each(|x| recorre(x, f));
        }
    }
}
fn campo(o: E, n: &str) -> E {
    match limpio(&o) {
        // La propia instancia y las clases de variable con nombre no se escriben delante.
        E::Dueno(d @ (-1 | -5 | -6 | -7 | -15 | -16)) => E::Var(*d as i16, n.into()),
        _ => E::Campo(caja(o), n.into()),
    }
}
fn indice(a: E, k: E) -> R<E> {
    match a {
        E::Indice(b, mut v) => {
            v.push(k);
            Ok(E::Indice(b, v))
        }
        E::Dup(..) => Err("índice sobre una lista duplicada".into()),
        a => Ok(E::Indice(caja(a), vec![k])),
    }
}
/// GML no admite exponentes: el número se escribe entero.
fn real(n: f64) -> String {
    if n.is_nan() {
        "NaN".into()
    } else if n.is_infinite() {
        if n > 0.0 { "infinity".into() } else { "-infinity".into() }
    } else {
        n.to_string()
    }
}
