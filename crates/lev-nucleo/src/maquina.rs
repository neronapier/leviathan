//! Máquina de C: qué hace exactamente el C que se escribe.
//! Los tipos que mandan son los que ve un compilador en el texto, no los anotados en el árbol: el de la
//! declaración de cada variable, el de cada literal, el de cada ayuda del preludio y el de cada prototipo.
//! Entre un tipo y el que hace falta se aplica siempre la conversión de C. Así, si el árbol quería los bits de
//! un `double` y le falta `double_bits`, aquí sale su valor convertido, como en el programa compilado.
use crate::c::*;
use crate::emular::{self, Memoria};
use crate::f80::X;
use crate::func::Ret;
use crate::ir::{masc, signo, B, U};
use rustc_hash::FxHashMap;

// ---- Tipos ----

/// Promociones enteras.
pub fn promueve(t: Ty) -> Ty {
    match t {
        Ty::Bool | Ty::I(..32) | Ty::N(..32) => Ty::I(32),
        t => t,
    }
}
/// Conversiones aritméticas habituales.
pub fn comun(a: Ty, b: Ty) -> Ty {
    match (promueve(a), promueve(b)) {
        (Ty::F(x), Ty::F(y)) => Ty::F(x.max(y)),
        (Ty::F(x), _) | (_, Ty::F(x)) => Ty::F(x),
        (a, b) if a.bits() != b.bits() => if a.bits() > b.bits() { a } else { b },
        (a @ Ty::N(_), _) => a,
        (_, b) => b,
    }
}
fn flota(t: Ty) -> bool {
    matches!(t, Ty::F(_))
}
/// Valor y tipo de una constante tal como queda escrita.
pub fn literal(v: u64, t: Ty) -> (u64, Ty) {
    match t {
        Ty::Bool => ((v != 0) as u64, Ty::I(32)),
        Ty::N(_) if v <= i32::MAX as u64 => (v, Ty::I(32)),
        Ty::N(_) if v <= u32::MAX as u64 => (v, Ty::N(32)),
        Ty::N(_) => (v, Ty::N(64)),
        Ty::I(w) => {
            let s = signo(v, w);
            if s as i32 as i64 == s { (s as u32 as u64, Ty::I(32)) } else { (s as u64, Ty::I(64)) }
        }
        t => (v, t),
    }
}
/// Tipo que declara para su resultado una función con ese retorno.
pub fn tipo_ret(r: Ret) -> Ty {
    match r {
        Ret::Entero(w) => Ty::I(w),
        Ret::Flotante(w) => Ty::F(w),
        Ret::Real80 | Ret::ParFlot => Ty::F(64),
        Ret::Nada | Ret::Par | Ret::Varios(..) | Ret::Desconocido => Ty::N(64),
    }
}
/// ¿Se recoge de la llamada algo distinto de lo que la función declara? Entonces se escribe con una conversión de la
/// propia función: el resultado se lee del registro en que está, sin convertir su valor, y los argumentos van sin
/// prototipo que los convierta.
pub fn sin_prototipo(a: &Dest, r: Option<&(String, Ty)>, r2: Option<&String>, ret: Ret) -> bool {
    if matches!(a, Dest::Puntero(_)) {
        return false;
    }
    if let Some(n) = r2 {
        return !if n.ends_with(".p.se") { ret == Ret::Real80 } else if n.ends_with("d.b") { ret == Ret::ParFlot } else { ret == Ret::Par };
    }
    match r {
        Some((_, Ty::F(_))) => !matches!(ret, Ret::Flotante(_) | Ret::ParFlot),
        Some(_) => matches!(ret, Ret::Nada | Ret::Flotante(_) | Ret::ParFlot | Ret::Real80 | Ret::Varios(..)),
        None => false,
    }
}
/// Lo mismo cuando se recogen varios resultados: ¿son otros que los que la función declara?
pub fn otros_varios(a: &Dest, mas: &[(usize, String, Ty)], ret: Ret) -> bool {
    let Some((_, n, _)) = mas.first() else { return false };
    let suyo = matches!(ret, Ret::Varios(..)).then(|| tipo_varios(ret.cuenta()));
    !matches!(a, Dest::Puntero(_)) && de_varios(n.split('.').next().unwrap_or_default()) != suyo
}
/// ¿Se guarda en 64 bits el resultado de 32 de una función del programa? El original deja a cero la mitad alta, y C
/// extendería el signo de un `int`: se escribe pasándolo antes a natural. De una importada no se sabe qué deja ahí.
pub fn sin_signo(a: &Dest, r: Option<&(String, Ty)>, ret: Ret) -> bool {
    matches!(a, Dest::Func(..)) && ret == Ret::Entero(32) && matches!(r, Some((_, Ty::I(64) | Ty::N(64))))
}
/// El tipo de una variable: el de su declaración. Las mitades de `par64`, `par_doble` y `partes80` y los campos de `varios_E_F` lo tienen fijo.
fn declarada(n: &str, t: Ty) -> Ty {
    if n.ends_with(".p.se") { Ty::N(16) } else if n.ends_with("d.a") || n.ends_with("d.b") || n.contains(".f[") { Ty::F(64) } else if n.contains('.') { Ty::N(64) } else { t }
}
/// Tipo del parámetro y del resultado de las ayudas del preludio con un argumento.
fn ayuda(op: U, t: Ty) -> Option<(Ty, Ty)> {
    let w = t.bits();
    match op {
        U::Popcnt | U::Clz | U::Ctz | U::Bswap => Some((Ty::N(w), Ty::N(w))),
        U::AInt | U::AIntRedondeo => Some((Ty::F(64), Ty::I(w))),
        U::FSqrt | U::FSuelo | U::FTecho | U::FTrunca | U::FLejos | U::FPar => { let f = Ty::F(if w == 32 { 32 } else { 64 }); Some((f, f)) }
        // No tienen forma en C: se escriben con una conversión.
        _ => None,
    }
}
fn par_de_bits(t: Ty) -> (Ty, Ty) {
    match t {
        Ty::F(32) => (Ty::N(32), t),
        Ty::F(_) => (Ty::N(64), t),
        Ty::I(32) | Ty::N(32) => (Ty::F(32), Ty::N(32)),
        _ => (Ty::F(64), Ty::N(64)),
    }
}
/// Tipo que da un compilador a la expresión, según lo que declara `var`.
pub fn tipo_de(e: &E, var: &dyn Fn(&str) -> Option<Ty>) -> Ty {
    match e {
        E::Var(n, t) => var(n).unwrap_or(*t),
        E::Num(v, t) => literal(*v, *t).1,
        E::Cast(t, _) | E::Mem(t, _) | E::Fma(t, _) => *t,
        E::Bits(t, _) => par_de_bits(*t).1,
        E::Un(U::Not, Ty::Bool, _) => Ty::I(32),
        E::Un(U::Not | U::Neg, _, a) => promueve(tipo_de(a, var)),
        E::Un(op, t, _) => ayuda(*op, *t).map_or(*t, |x| x.1),
        E::Bin(_, Ty::Bool, ..) | E::Bin(B::Eq | B::Ult | B::Slt | B::FEq | B::FLt | B::FDesord, ..) => Ty::I(32),
        E::Bin(B::MulHU, t, ..) => Ty::N(t.bits()),
        E::Bin(B::MulHS, t, ..) => Ty::I(t.bits()),
        E::Bin(B::Shl | B::Shr | B::Sar, _, a, _) => promueve(match &**a { E::Num(_, t) => *t, a => tipo_de(a, var) }),
        E::Bin(_, _, a, b) | E::Div { a, b, .. } | E::Si(_, a, b) => comun(tipo_de(a, var), tipo_de(b, var)),
        E::DivLarga { t, .. } => *t,
        E::Rotl(t, ..) => Ty::N(t.bits()),
        E::X87(op, parte, t, _) => match op {
            X::Igual | X::Menor | X::Desord => Ty::I(32),
            X::AF32 => Ty::F(32),
            X::AF64 => Ty::F(64),
            X::AEntero(_) => Ty::I(t.bits()),
            _ => if *parte == 0 { Ty::N(64) } else { Ty::N(16) },
        },
        E::Marco(_) | E::Entrada(_) | E::Dato(..) | E::Campo { .. } | E::Indice { .. } | E::Apunta(..) => Ty::N(64),
    }
}

// ---- Conversiones ----

/// Lo que da una conversión de flotante a entero que no cabe.
const FUERA: u64 = 0xbad0_bad0_bad0_bad0;
/// ¿Tiene valor en C esta conversión? La de un flotante a un entero en el que no cabe no lo tiene.
pub fn definida(v: u64, de: Ty, a: Ty) -> bool {
    // Solo las que caben vuelven al mismo número entero.
    match (de, a) {
        (Ty::F(w), Ty::I(x) | Ty::N(x)) => {
            let r = if w == 32 { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) }.trunc();
            let n = convierte(v, de, a);
            r == if matches!(a, Ty::I(_)) { signo(n, x) as f64 } else { n as f64 }
        }
        _ => true,
    }
}
pub fn convierte(v: u64, de: Ty, a: Ty) -> u64 {
    match (de, a) {
        // Sin cambio de tipo no hay conversión: hasta un NaN señalizador conserva sus bits.
        (x, y) if x == y => v,
        (Ty::F(x), Ty::F(y)) => emular::un(U::FConv, v, x, y),
        (Ty::F(w), Ty::Bool) => (v & masc(w - 1) != 0) as u64,
        (Ty::F(w), Ty::I(x) | Ty::N(x)) => {
            // Hacia cero. Lo que no cabe no está definido en C: se da un valor que no se confunde con otro.
            let r = if w == 32 { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) }.trunc();
            let (min, max) = if matches!(a, Ty::I(_)) { (-((1u64 << (x - 1)) as f64), (1u64 << (x - 1)) as f64) } else { (0.0, (1u128 << x) as f64) };
            if r >= min && r < max { r as i128 as u64 & masc(x) } else { FUERA & masc(x) }
        }
        (Ty::I(w), Ty::F(y)) => emular::un(U::DeInt, v, w, y),
        (Ty::Bool | Ty::N(_), Ty::F(y)) => if y == 32 { (v as f32).to_bits() as u64 } else { (v as f64).to_bits() },
        (_, Ty::Bool) => (v != 0) as u64,
        (Ty::I(w), t) => signo(v, w) as u64 & masc(t.bits()),
        (_, t) => v & masc(t.bits()),
    }
}
fn cierto(v: u64, t: Ty) -> bool {
    convierte(v, t, Ty::Bool) != 0
}

// ---- Ejecución ----

pub trait Mundo: Memoria {
    /// Dirección que tenía RSP al entrar.
    fn base_marco(&self) -> u64;
    /// Bytes de un puntero en el programa original.
    fn puntero(&self) -> u8 {
        8
    }
    /// Los argumentos llegan con el tipo que tienen en C, antes de la conversión que pida el prototipo.
    fn llamar(&mut self, a: &Dest, libre: bool, dir: u64, args: &[(u64, Ty)]) -> Option<Option<(u64, u64, u64)>>;
    /// Lo que quedó en el registro de resultados `k` del convenio tras la última llamada.
    fn resultado(&self, _k: usize) -> u64 {
        0
    }
}
#[derive(PartialEq, Debug)]
pub enum FinC {
    Retorna(Option<u64>),
    RetornaPar(u64, u64),
    RetornaVarios(Vec<u64>),
    /// El original también debe detenerse aquí.
    Trampa,
    /// El C hace algo que el lenguaje no define: vale cualquier cosa, así que nunca equivale a nada.
    Indefinido,
    Limite,
}
enum Sale {
    Sigue,
    Rompe,
    Continua,
    Ve(usize),
    Fin(FinC),
}
pub struct Maquina<'a, M: Mundo> {
    pub m: &'a mut M,
    /// Valor y tipo declarado.
    vars: FxHashMap<&'a str, (u64, Ty)>,
    pasos: u64,
    marco: i64,
    ret: Option<Ty>,
    /// Resultados enteros, si devuelve varios.
    enteros: usize,
    indefinido: bool,
}

pub fn ejecutar<'a, M: Mundo>(f: &'a FuncionC, args: &[u64], registros: &dyn Fn(crate::ir::Reg) -> u64, m: &'a mut M, limite: u64) -> FinC {
    let mut q = Maquina { m, vars: FxHashMap::default(), pasos: limite, marco: f.marco.map_or(0, |x| x.0), ret: f.ret, enteros: f.varios.map_or(0, |v| v.0 as usize), indefinido: false };
    for (n, t) in &f.vars {
        // Sin asignar, contiene basura.
        let t = declarada(n, *t);
        q.vars.insert(n, (0xa5a5_a5a5_a5a5_a5a5 & masc(t.bits()), t));
    }
    for ((n, t), v) in f.params.iter().zip(args) {
        q.vars.insert(n, (*v & masc(t.bits()), *t));
    }
    for (n, r) in &f.registros {
        q.vars.insert(n, (registros(*r), Ty::N(64)));
    }
    match q.lista(&f.cuerpo) {
        Some(Sale::Fin(x)) => x,
        Some(_) => FinC::Retorna(None),
        None => if q.indefinido { FinC::Indefinido } else if q.pasos == 0 { FinC::Limite } else { FinC::Trampa },
    }
}

impl<'a, M: Mundo> Maquina<'a, M> {
    fn exp_a(&mut self, e: &'a E, t: Ty) -> Option<u64> {
        let (v, de) = self.exp(e)?;
        self.pasa(v, de, t)
    }
    /// Conversión con la comprobación de que C la define.
    fn pasa(&mut self, v: u64, de: Ty, a: Ty) -> Option<u64> {
        if definida(v, de, a) { Some(convierte(v, de, a)) } else { self.nada() }
    }
    fn nada<T>(&mut self) -> Option<T> {
        self.indefinido = true;
        None
    }
    fn si(&mut self, e: &'a E) -> Option<bool> {
        let (v, t) = self.exp(e)?;
        Some(cierto(v, t))
    }
    fn tipo(&self, e: &E) -> Ty {
        tipo_de(e, &|n| self.vars.get(n).map(|x| x.1))
    }
    /// Valor y tipo de C. `None`: el programa se detiene, o hace algo que C no define.
    fn exp(&mut self, e: &'a E) -> Option<(u64, Ty)> {
        let int = |b: bool| (b as u64, Ty::I(32));
        Some(match e {
            E::Var(n, t) => self.vars.get(n.as_str()).copied().unwrap_or((0xa5a5_a5a5_a5a5_a5a5 & masc(t.bits()), *t)),
            E::Num(v, t) => literal(*v, *t),
            E::Cast(t, a) => (self.exp_a(a, *t)?, *t),
            E::Bits(t, a) => {
                let (de, a_t) = par_de_bits(*t);
                (self.exp_a(a, de)?, a_t)
            }
            E::Un(U::Not, Ty::Bool, a) => int(!self.si(a)?),
            E::Un(op @ (U::Not | U::Neg), _, a) => {
                let (v, t) = self.exp(a)?;
                let p = promueve(t);
                let v = convierte(v, t, p);
                match (op, p) {
                    (U::Neg, Ty::F(w)) => (v ^ 1 << (w - 1), p),
                    (_, Ty::F(_)) => return self.nada(),
                    _ => (emular::un(*op, v, p.bits(), p.bits()), p),
                }
            }
            E::Un(op, t, a) => {
                let Some((de, r)) = ayuda(*op, *t) else { return self.nada() };
                let v = self.exp_a(a, de)?;
                (emular::un(*op, v, de.bits(), r.bits()), r)
            }
            E::Bin(B::And, Ty::Bool, a, b) => int(self.si(a)? && self.si(b)?),
            E::Bin(B::Or, Ty::Bool, a, b) => int(self.si(a)? || self.si(b)?),
            E::Bin(op @ (B::MulHU | B::MulHS), t, a, b) => {
                let p = if *op == B::MulHU { Ty::N(t.bits()) } else { Ty::I(t.bits()) };
                (emular::bin(*op, self.exp_a(a, p)?, self.exp_a(b, p)?, t.bits()), p)
            }
            E::Bin(op @ (B::Shl | B::Shr | B::Sar), ta, a, b) if *ta != Ty::Bool => {
                // Una constante se escribe ahí con su tipo delante.
                let (x, tx) = match &**a { E::Num(v, t) => (*v & masc(t.bits()), *t), a => self.exp(a)? };
                let (y, ty) = self.exp(b)?;
                let (p, q) = (promueve(tx), promueve(ty));
                if flota(p) || flota(q) {
                    return self.nada();
                }
                let (x, y) = (convierte(x, tx, p), convierte(y, ty, q));
                // Más que el ancho, o negativo: no está definido.
                if y >= p.bits() as u64 {
                    return self.nada();
                }
                let real = match (op, p) { (B::Shl, _) => B::Shl, (_, Ty::I(_)) => B::Sar, _ => B::Shr };
                (emular::bin(real, x, y, p.bits()), p)
            }
            E::Bin(op, ta, a, b) => {
                let ((x, tx), (y, ty)) = (self.exp(a)?, self.exp(b)?);
                let c = comun(tx, ty);
                let (x, y, w, fl) = (convierte(x, tx, c), convierte(y, ty, c), c.bits(), flota(c));
                // Entre condiciones, el texto es `==` o `!=`.
                let op = match op { B::Xor | B::Add | B::Sub if *ta == Ty::Bool => { return Some(int(emular::bin(if fl { B::FEq } else { B::Eq }, x, y, w) == 0)) } _ if *ta == Ty::Bool => B::Eq, o => *o };
                match op {
                    B::Eq | B::FEq => int(emular::bin(if fl { B::FEq } else { B::Eq }, x, y, w) != 0),
                    B::Ult | B::Slt | B::FLt => int(emular::bin(if fl { B::FLt } else if matches!(c, Ty::I(_)) { B::Slt } else { B::Ult }, x, y, w) != 0),
                    B::FDesord if fl => int(emular::bin(op, x, y, w) != 0),
                    B::Add | B::FAdd => (emular::bin(if fl { B::FAdd } else { B::Add }, x, y, w), c),
                    B::Sub | B::FSub => (emular::bin(if fl { B::FSub } else { B::Sub }, x, y, w), c),
                    B::Mul | B::FMul => (emular::bin(if fl { B::FMul } else { B::Mul }, x, y, w), c),
                    B::FDiv | B::FMin | B::FMax if fl => (emular::bin(op, x, y, w), c),
                    B::And | B::Or | B::Xor if !fl => (emular::bin(op, x, y, w), c),
                    // No compila, o hace otra cosa.
                    _ => return self.nada(),
                }
            }
            E::Div { resto, a, b, .. } => {
                let ((x, tx), (y, ty)) = (self.exp(a)?, self.exp(b)?);
                let c = comun(tx, ty);
                if flota(c) {
                    return self.nada();
                }
                let (x, y, w, s) = (convierte(x, tx, c), convierte(y, ty, c), c.bits(), matches!(c, Ty::I(_)));
                let hi = if s && signo(x, w) < 0 { masc(w) } else { 0 };
                let Some((q, r)) = emular::dividir(hi, x, y, w, s) else { return self.nada() };
                (if *resto { r } else { q }, c)
            }
            E::DivLarga { resto, t, hi, lo, b } => {
                let (h, l, b) = (self.exp_a(hi, *t)?, self.exp_a(lo, Ty::N(t.bits()))?, self.exp_a(b, *t)?);
                let Some((q, r)) = emular::dividir(h, l, b, t.bits(), matches!(t, Ty::I(_))) else { return self.nada() };
                (if *resto { r } else { q }, *t)
            }
            E::Si(c, a, b) => {
                let (x, otra) = if self.si(c)? { (self.exp(a)?, b) } else { (self.exp(b)?, a) };
                // El tipo sale de las dos ramas, aunque solo se evalúe una.
                let t = comun(x.1, self.tipo(otra));
                (convierte(x.0, x.1, t), t)
            }
            E::Mem(t, d) => { let d = self.exp_a(d, Ty::N(64))?; (self.m.leer(d, t.bits() / 8)?, *t) }
            E::Marco(d) => (self.m.base_marco().wrapping_add_signed(self.marco + d), Ty::N(64)),
            E::Entrada(d) => (self.m.base_marco().wrapping_add_signed(*d), Ty::N(64)),
            E::Dato(d, _) => (*d, Ty::N(64)),
            E::Campo { base, desp, .. } => (self.exp_a(base, Ty::N(64))?.wrapping_add(*desp), Ty::N(64)),
            E::Indice { base, t, i } => {
                let b = self.exp_a(base, Ty::N(64))?;
                let (i, ti) = self.exp(i)?;
                if flota(ti) {
                    return self.nada();
                }
                (b.wrapping_add(convierte(i, ti, Ty::N(64)).wrapping_mul(t.bits() as u64 / 8)), Ty::N(64))
            }
            E::Apunta(x, _) => (self.exp_a(x, Ty::N(64))?, Ty::N(64)),
            E::Fma(t, v) => (emular::fma(self.exp_a(&v[0], *t)?, self.exp_a(&v[1], *t)?, self.exp_a(&v[2], *t)?, t.bits()), *t),
            E::X87(op, parte, t, v) => {
                let (m, se) = (Ty::N(64), Ty::N(16));
                let x = match op {
                    X::DeEntero | X::DeF32 | X::DeF64 => {
                        // `(long double)x`, con el tipo que tenga x.
                        let (a, ta) = self.exp(&v[0])?;
                        let (op, a) = match ta {
                            Ty::F(32) => (X::DeF32, a),
                            Ty::F(_) => (X::DeF64, a),
                            // De un natural de 64 bits que no cabe en un entero no se escribe la conversión.
                            Ty::N(64) if a >> 63 == 1 => return self.nada(),
                            t => (X::DeEntero, convierte(a, t, Ty::I(64))),
                        };
                        crate::f80::opera(op, *parte, [a, 0, 0, 0], 64)
                    }
                    _ => crate::f80::opera(*op, *parte, [self.exp_a(&v[0], m)?, self.exp_a(&v[1], se)?, self.exp_a(&v[2], m)?, self.exp_a(&v[3], se)?], t.bits()),
                };
                (x, tipo_de(e, &|_| None))
            }
            E::Rotl(t, a, n) => {
                let (x, n, w) = (self.exp_a(a, Ty::N(t.bits()))?, self.exp_a(n, Ty::N(64))? % t.bits() as u64, t.bits() as u64);
                (if n == 0 { x } else { (x << n | x >> (w - n)) & masc(w as u8) }, Ty::N(t.bits()))
            }
        })
    }
    fn lista(&mut self, v: &'a [S]) -> Option<Sale> {
        self.desde(v, 0)
    }
    fn desde(&mut self, v: &'a [S], mut i: usize) -> Option<Sale> {
        while i < v.len() {
            match self.uno(&v[i])? {
                Sale::Sigue => i += 1,
                Sale::Ve(l) => match busca(v, l) {
                    // Las etiquetas se emiten siempre en la lista donde están: basta con seguir desde ahí.
                    Some(k) => i = k,
                    None => return Some(Sale::Ve(l)),
                },
                s => return Some(s),
            }
        }
        Some(Sale::Sigue)
    }
    fn guarda(&mut self, n: &'a str, v: u64, de: Ty, t: Ty) -> Option<()> {
        let t = self.vars.get(n).map_or(t, |x| x.1);
        let v = self.pasa(v, de, t)?;
        self.vars.insert(n, (v, t));
        Some(())
    }
    fn uno(&mut self, s: &'a S) -> Option<Sale> {
        if self.pasos == 0 {
            return None;
        }
        self.pasos -= 1;
        Some(match s {
            S::Asigna(n, t, e, _) => {
                let (v, de) = self.exp(e)?;
                self.guarda(n, v, de, *t)?;
                Sale::Sigue
            }
            S::Guarda(t, d, e, _) => {
                let d = self.exp_a(d, Ty::N(64))?;
                let v = self.exp_a(e, *t)?;
                self.m.escribir(d, t.bits() / 8, v)?;
                Sale::Sigue
            }
            S::Llama { r, r2, mas, a, args, ret, .. } => {
                let d = match a {
                    Dest::Func(d, _) => *d,
                    Dest::Ranura(d, _) => { let n = self.m.puntero(); self.m.leer(*d, n)? },
                    Dest::Puntero(e) => self.exp_a(e, Ty::N(64))?,
                };
                let v: Option<Vec<_>> = args.iter().map(|x| self.exp(x)).collect();
                let libre = sin_prototipo(a, r.as_ref(), r2.as_ref(), *ret) || otros_varios(a, mas, *ret);
                match self.m.llamar(a, libre, d, &v?)? {
                    None => return Some(Sale::Fin(FinC::Trampa)),
                    Some((en, fl, sg)) => {
                        // Lo que llega por ST(0) es, en la prueba, un `double` ampliado.
                        let largo = r2.as_ref().is_some_and(|n| n.ends_with(".p.se"));
                        let (en, sg) = if largo { [0, 1].map(|p| crate::f80::opera(X::DeF64, p, [fl, 0, 0, 0], 64)).into() } else { (en, sg) };
                        // Las dos mitades son `double` o enteros según el tipo con que se recogen.
                        let mitad = r2.as_ref().map(|n| if n.ends_with("d.b") { Ty::F(64) } else { Ty::N(64) });
                        if let (Some(n), Some(t)) = (r2, mitad) {
                            self.guarda(n, sg, t, t)?;
                        }
                        for (k, n, t) in mas {
                            let (v, de) = (self.m.resultado(*k), declarada(n, *t));
                            self.guarda(n, v & masc(de.bits()), de, *t)?;
                        }
                        if let Some((n, t)) = r {
                            // El resultado tiene el tipo que declara la función; con un puntero, el que se escribe en su conversión.
                            let de = match a {
                                _ if mitad.is_some() => mitad.unwrap_or(*t),
                                Dest::Puntero(_) if flota(*t) => *t,
                                Dest::Puntero(_) if args.iter().any(|x| flota(crate::c::tipo(x))) => *t,
                                Dest::Puntero(_) => Ty::N(64),
                                _ if libre => if flota(*t) { Ty::F(64) } else { Ty::N(64) },
                                _ if sin_signo(a, r.as_ref(), *ret) => Ty::N(32),
                                _ => tipo_ret(*ret),
                            };
                            self.guarda(n, if flota(de) { fl } else { en } & masc(de.bits()), de, *t)?;
                        }
                    }
                }
                Sale::Sigue
            }
            S::Si(c, a, b) => { let c = self.si(c)?; return self.lista(if c { a } else { b }) }
            S::Mientras(..) | S::Hasta(..) | S::Bucle(..) => {
                let (antes, cuerpo, despues) = match s {
                    S::Mientras(c, b) => (Some(c), b, None),
                    S::Hasta(b, c) => (None, b, Some(c)),
                    S::Bucle(b) => (None, b, None),
                    _ => unreachable!(),
                };
                loop {
                    if self.pasos == 0 {
                        return None;
                    }
                    self.pasos -= 1;
                    if let Some(c) = antes {
                        if !self.si(c)? {
                            break;
                        }
                    }
                    match self.lista(cuerpo)? {
                        Sale::Sigue | Sale::Continua => {}
                        Sale::Rompe => break,
                        x => return Some(x),
                    }
                    if let Some(c) = despues {
                        if !self.si(c)? {
                            break;
                        }
                    }
                }
                Sale::Sigue
            }
            S::Para(ini, c, paso, b) => {
                self.uno(ini)?;
                loop {
                    if self.pasos == 0 {
                        return None;
                    }
                    self.pasos -= 1;
                    if !self.si(c)? {
                        break;
                    }
                    match self.lista(b)? {
                        Sale::Sigue | Sale::Continua => {}
                        Sale::Rompe => break,
                        x => return Some(x),
                    }
                    self.uno(paso)?;
                }
                Sale::Sigue
            }
            S::Conmuta(e, cs, d) => {
                let (v, t) = self.exp(e)?;
                let p = promueve(t);
                if flota(p) {
                    return self.nada();
                }
                let v = convierte(v, t, p);
                let w = tipo_caso(e);
                let mut k = cs.iter().position(|c| c.0.iter().any(|k| { let (k, t) = literal(*k, w); convierte(k, t, p) == v })).unwrap_or(cs.len());
                loop {
                    let b = if k < cs.len() { &cs[k].1 } else { d };
                    match self.lista(b)? {
                        Sale::Sigue if k < cs.len() => k += 1,
                        Sale::Sigue | Sale::Rompe => break Sale::Sigue,
                        x => break x,
                    }
                }
            }
            S::Rompe => Sale::Rompe,
            S::Continua => Sale::Continua,
            S::Ve(l) => Sale::Ve(*l),
            S::Etiqueta(_) => Sale::Sigue,
            S::Retorna(e) => Sale::Fin(FinC::Retorna(match e {
                Some(e) => { let (v, t) = self.exp(e)?; Some(self.pasa(v, t, self.ret.unwrap_or(t))?) }
                None => None,
            })),
            S::RetornaVarios(v) => {
                let v: Option<Vec<u64>> = v.iter().enumerate().map(|(k, x)| self.exp_a(x, if k < self.enteros { Ty::N(64) } else { Ty::F(64) })).collect();
                Sale::Fin(FinC::RetornaVarios(v?))
            }
            S::RetornaPar(a, b) => {
                let (t, u) = match (crate::c::tipo(a), crate::c::tipo(b)) { (Ty::F(64), _) => (Ty::F(64), Ty::F(64)), (_, Ty::N(16)) => (Ty::N(64), Ty::N(16)), _ => (Ty::N(64), Ty::N(64)) };
                Sale::Fin(FinC::RetornaPar(self.exp_a(a, t)?, self.exp_a(b, u)?))
            }
            S::Trampa => return None,
        })
    }
}
fn busca(v: &[S], l: usize) -> Option<usize> {
    v.iter().position(|s| *s == S::Etiqueta(l))
}

// ---- Coherencia ----

/// Sitios del árbol en los que C mezclaría un flotante y un entero sin que nadie lo haya pedido, o en los que
/// una variable no es lo que dice su declaración. Cada uno es un error de quien escribió el árbol.
pub fn incoherencias(f: &FuncionC) -> Vec<String> {
    let mut r = Revisor { tipos: FxHashMap::default(), punteros: f.punteros.iter().map(|p| p.0.as_str()).collect(), ret: f.ret, par_doble: f.par_doble, enteros: f.varios.map_or(0, |v| v.0 as usize), mal: vec![] };
    for (n, t) in f.params.iter().chain(&f.vars) {
        r.tipos.insert(n, declarada(n, *t));
    }
    r.tipos.extend(f.registros.iter().map(|x| (x.0.as_str(), Ty::N(64))));
    r.lista(&f.cuerpo);
    r.mal
}
struct Revisor<'a> {
    tipos: FxHashMap<&'a str, Ty>,
    punteros: Vec<&'a str>,
    ret: Option<Ty>,
    par_doble: bool,
    enteros: usize,
    mal: Vec<String>,
}
impl<'a> Revisor<'a> {
    fn anota(&mut self, que: &str, e: &E) {
        if self.mal.len() < 8 {
            let s = esc(e, 0);
            self.mal.push(format!("{que}: {}", s.chars().take(120).collect::<String>()));
        }
    }
    fn tipo(&self, e: &E) -> Ty {
        tipo_de(e, &|n| self.tipos.get(n).copied())
    }
    /// Revisa la expresión y que sea de la clase que hace falta.
    fn pide(&mut self, e: &'a E, flot: bool) {
        self.exp(e);
        if flota(self.tipo(e)) != flot {
            self.anota(if flot { "un entero donde va un flotante" } else { "un flotante donde va un entero" }, e);
        }
    }
    fn var(&mut self, n: &'a str, t: Ty) {
        match self.tipos.get(n) {
            None if !n.contains('.') => self.mal.push(format!("variable sin declarar: {n}")),
            Some(d) if flota(*d) != flota(t) || d.bits() != t.bits() => self.mal.push(format!("{n} se declara {} y se usa como {}", d.nombre(), t.nombre())),
            _ => {}
        }
    }
    fn exp(&mut self, e: &'a E) {
        match e {
            E::Var(n, t) => self.var(n, *t),
            E::Num(..) | E::Marco(_) | E::Entrada(_) | E::Dato(..) => {}
            E::Cast(t, a) => {
                self.exp(a);
                // De entero a flotante se escribe así; al revés tiene su propia ayuda.
                if !flota(*t) && flota(self.tipo(a)) { self.anota("un flotante convertido a entero sin ayuda", e) }
            }
            E::Bits(t, a) => {
                let de = par_de_bits(*t).0;
                self.pide(a, flota(de));
                if flota(de) && self.tipo(a) != de { self.anota("los bits de un flotante de otro ancho", e) }
            }
            E::Un(op, t, a) => match op {
                U::Not | U::Neg => self.pide(a, false),
                _ => match ayuda(*op, *t) {
                    Some((de, _)) => self.pide(a, flota(de)),
                    None => self.anota("una operación que no existe en C", e),
                },
            },
            E::Bin(op, t, a, b) => {
                let fl = matches!(op, B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FEq | B::FLt | B::FDesord);
                self.pide(a, fl);
                self.pide(b, fl);
                if flota(*t) != fl { self.anota("una operación con el tipo de otra clase", e) }
                if t.bits() == 64 && !matches!(op, B::Eq | B::Ult) && [a, b].iter().any(|x| matches!(&***x, E::Var(n, _) if self.punteros.contains(&n.as_str()))) {
                    self.anota("cuentas con un puntero", e);
                }
            }
            E::Div { a, b, .. } | E::Rotl(_, a, b) => { self.pide(a, false); self.pide(b, false) }
            E::DivLarga { hi, lo, b, .. } => [hi, lo, b].into_iter().for_each(|x| self.pide(x, false)),
            E::Si(c, a, b) => {
                self.pide(c, false);
                self.exp(a);
                self.exp(b);
                if flota(self.tipo(a)) != flota(self.tipo(b)) { self.anota("ramas de distinta clase", e) }
            }
            E::Fma(_, v) => v.iter().for_each(|x| self.pide(x, true)),
            E::X87(op, _, _, v) => {
                self.pide(&v[0], matches!(op, X::DeF32 | X::DeF64));
                v[1..].iter().for_each(|x| self.pide(x, false));
            }
            E::Mem(_, d) => self.pide(d, false),
            E::Campo { base, .. } => self.pide(base, false),
            E::Indice { base, i, .. } => { self.pide(base, false); self.pide(i, false) }
            E::Apunta(x, _) => self.pide(x, false),
        }
    }
    fn lista(&mut self, v: &'a [S]) {
        for s in v {
            match s {
                S::Asigna(n, t, e, _) => { self.var(n, *t); self.pide(e, flota(*t)) }
                S::Guarda(t, d, e, _) => { self.pide(d, false); self.pide(e, flota(*t)) }
                S::Llama { r, mas, a, args, .. } => {
                    args.iter().for_each(|x| self.exp(x));
                    if let Dest::Puntero(e) = a { self.pide(e, false) }
                    mas.iter().for_each(|(_, n, t)| self.var(n, *t));
                    if let Some((n, t)) = r {
                        self.var(n, *t);
                    }
                }
                S::Si(c, a, b) => { self.pide(c, false); self.lista(a); self.lista(b) }
                S::Mientras(c, b) | S::Hasta(b, c) => { self.pide(c, false); self.lista(b) }
                S::Bucle(b) => self.lista(b),
                S::Para(i, c, p, b) => {
                    self.lista(std::slice::from_ref(i));
                    self.pide(c, false);
                    self.lista(std::slice::from_ref(p));
                    self.lista(b);
                }
                S::Conmuta(e, cs, d) => { self.pide(e, false); cs.iter().for_each(|c| self.lista(&c.1)); self.lista(d) }
                S::Retorna(Some(e)) => match self.ret { Some(t) => self.pide(e, flota(t)), None => self.exp(e) },
                S::RetornaPar(a, b) => { let fl = self.par_doble; self.pide(a, fl); self.pide(b, fl) }
                S::RetornaVarios(v) => v.iter().enumerate().for_each(|(k, x)| self.pide(x, k >= self.enteros)),
                S::Rompe | S::Continua | S::Ve(_) | S::Etiqueta(_) | S::Retorna(None) | S::Trampa => {}
            }
        }
    }
}
