//! Ajuste de tipos: hace explícitas las conversiones que el IL da por supuestas, de modo que cada expresión
//! tenga en C# el mismo tipo y el mismo valor que en el IL, y que cada llamada resuelva a la misma sobrecarga.

use crate::api::{Clase, InfoMetodo, Modo, api};
use crate::ir::*;
use crate::modulo::{Modulo, RefMetodo, iguales, tipo_ext};
use crate::tipos::*;
use std::sync::Arc;

/// ¿Es `v` representable en el tipo entero `t`? Los sin signo de 64 bits se guardan con su patrón de bits.
pub fn cabe(v: i64, t: &Tipo) -> bool {
    match t {
        Tipo::Bool => v == 0 || v == 1,
        Tipo::I1 => i8::try_from(v).is_ok(),
        Tipo::U1 => u8::try_from(v).is_ok(),
        Tipo::I2 => i16::try_from(v).is_ok(),
        Tipo::U2 | Tipo::Char => u16::try_from(v).is_ok(),
        Tipo::I4 => i32::try_from(v).is_ok(),
        Tipo::U4 => u32::try_from(v).is_ok(),
        Tipo::I8 => true,
        Tipo::U8 => v >= 0,
        Tipo::IntPtr => i32::try_from(v).is_ok(),
        Tipo::UIntPtr => u32::try_from(v).is_ok(),
        _ => false,
    }
}

/// Recorta al ancho del tipo, como hace el IL al almacenar.
pub fn truncar(v: i64, t: &Tipo) -> i64 {
    match t {
        Tipo::I1 => v as i8 as i64,
        Tipo::U1 => v as u8 as i64,
        Tipo::I2 => v as i16 as i64,
        Tipo::U2 | Tipo::Char => v as u16 as i64,
        Tipo::I4 => v as i32 as i64,
        Tipo::U4 => v as u32 as i64,
        _ => v,
    }
}

/// Da a un literal el tipo del temporal que lo contenía.
pub fn adoptar(m: &Modulo, mut e: Expr, t: &Tipo) -> Expr {
    match &e.k {
        K::Int(v) => {
            let s = m.subyacente(t);
            if s == Tipo::Bool {
                e.k = K::Int((*v != 0) as i64);
                e.t = t.clone();
            } else if s.es_entero32() && e.t.es_entero32() {
                e.k = K::Int(truncar(*v, &s));
                e.t = t.clone();
            }
            e
        }
        K::Cond(..) if *t == Tipo::Bool || m.es_enum(t) == Some(true) => {
            let K::Cond(c, a, b) = e.k else { unreachable!() };
            let (a, b) = (adoptar(m, *a, t), adoptar(m, *b, t));
            crate::reducir::condicional(m, *c, a, b, t.clone())
        }
        _ => e,
    }
}

/// Primera nota de un `Sent::Bloque` que se escribe como `unsafe { … }`.
pub const MARCA_INSEGURO: &str = "\u{5}";

pub struct Ajuste<'m, 'a> {
    pub m: &'m Modulo<'a>,
    pub vars: &'m [Var],
    pub ret: Tipo,
    pub error: Option<String>,
    /// Usa punteros u otras construcciones `unsafe`.
    pub inseguro: bool,
    /// El método contiene esperas: no admite `unsafe` como modificador.
    pub espera: bool,
    pub metodo: u32,
    /// Interfaz a la que hay que convertir el receptor del `?.` en curso.
    pub hueco: Option<Tipo>,
}

fn b(e: Expr) -> Box<Expr> {
    Box::new(e)
}

pub fn llamada_unsafe(nombre: &str, gen_args: Vec<Tipo>, params: Vec<Tipo>, ret: Tipo, args: Vec<Expr>) -> Expr {
    let m = RefMetodo {
        decl: tipo_ext("System.Runtime.CompilerServices", "Unsafe"),
        nombre: nombre.into(),
        firma: Firma { conv: 0, n_gen: gen_args.len() as u32, ret: ret.clone(), params: params.clone(), centinela: None },
        gen_args,
        ret: ret.clone(),
        params,
        def: 0,
    };
    Expr { k: K::Llamar { m: Arc::new(m), virt: false, constr: None, args, forma: 0 }, t: ret }
}

impl Ajuste<'_, '_> {
    fn falla(&mut self, s: &str) {
        self.error.get_or_insert_with(|| s.to_string());
    }

    fn mat(&mut self, v: &mut [Expr], te: &Tipo) {
        for x in v {
            match &mut x.k {
                K::IniMat(w) if x.t == Tipo::Nulo => self.mat(w, te),
                _ => self.aj_a(x, te),
            }
        }
    }

    pub fn sents(&mut self, v: &mut Vec<Sent>) {
        if !self.espera {
            v.iter_mut().for_each(|s| self.sent(s));
            return;
        }
        // Un método con `await` no puede ser `unsafe`: lo no seguro va en bloques sin esperas.
        let mut marcas = Vec::with_capacity(v.len());
        for s in v.iter_mut() {
            let ya = std::mem::replace(&mut self.inseguro, false);
            self.sent(s);
            marcas.push(std::mem::replace(&mut self.inseguro, ya));
        }
        // Las variables de tipo puntero han de quedar dentro de un mismo bloque.
        let punteros: Vec<V> = (0..self.vars.len() as V).filter(|v| self.vars[*v as usize].t.alguno(&mut |t| matches!(t, Tipo::Ptr(_) | Tipo::Func(_)))).collect();
        for x in punteros {
            let usa: Vec<usize> = (0..v.len()).filter(|i| contar_en(&v[*i..*i + 1], x) > 0).collect();
            if let (Some(a), Some(z)) = (usa.first(), usa.last()) {
                marcas[*a..=*z].iter_mut().for_each(|m| *m = true);
            }
        }
        let mut i = 0;
        while i < v.len() {
            if !marcas[i] {
                i += 1;
                continue;
            }
            let mut j = i;
            while j < v.len() && marcas[j] {
                j += 1;
            }
            let mut c: Vec<Sent> = v.drain(i..j).collect();
            marcas.drain(i + 1..j);
            let mut mal = false;
            recorrer_exprs(&c, &mut |e| mal |= matches!(e.k, K::Espera(_)));
            recorrer_sents(&c, &mut |s| mal |= matches!(s, Sent::Ceder(_) | Sent::CederFin | Sent::ParaCada(.., true) | Sent::Usar(.., true) | Sent::Etiqueta(_)));
            if mal {
                self.falla("código no seguro mezclado con «await»");
            }
            c.insert(0, Sent::Nota(MARCA_INSEGURO.into()));
            v.insert(i, Sent::Bloque(c));
            i += 1;
        }
    }

    fn sent(&mut self, s: &mut Sent) {
        match s {
            Sent::Expr(e) => {
                self.aj(e);
                // Una caja o conversión sobrante al descartar el valor no aporta nada.
                while let K::CastCs(x, _) = &mut e.k {
                    if e.t == Tipo::Objeto { *e = x.tomar() } else { break }
                }
            }
            Sent::Decl(v, Some(e)) => {
                let t = self.vars[*v as usize].t.clone();
                self.aj_a(e, &t);
            }
            Sent::Si(c, ..) | Sent::HacerMientras(_, c) => self.aj_a(c, &Tipo::Bool),
            Sent::Mientras(Some(c), _) => self.aj_a(c, &Tipo::Bool),
            Sent::Para(_, c, i, _) => {
                if let Some(c) = c {
                    self.aj_a(c, &Tipo::Bool);
                }
                i.iter_mut().for_each(|e| self.aj(e));
            }
            Sent::Volver(Some(e)) => {
                let t = self.ret.clone();
                self.aj_a(e, &t);
            }
            Sent::Ceder(e) => {
                let t = self.ret.clone();
                self.aj_a(e, &t);
            }
            Sent::Cambio(e, v) => {
                self.aj(e);
                if e.t == Tipo::UIntPtr || e.t == Tipo::IntPtr {
                    let x = e.tomar();
                    *e = self.conv(x, &Tipo::I4);
                }
                let t = e.t.clone();
                for (et, _) in v.iter_mut() {
                    for x in et {
                        match x {
                            Etq::Valor(x) => self.aj_a(x, &t),
                            Etq::Rango(x, y) => {
                                self.aj_a(x, &t);
                                self.aj_a(y, &t);
                            }
                            _ => {}
                        }
                    }
                }
            }
            Sent::Intentar { capturas, .. } => {
                for c in capturas {
                    if let Some(f) = &mut c.filtro {
                        self.aj_a(f, &Tipo::Bool);
                    }
                }
            }
            Sent::Fijar(v, e, _) => {
                self.inseguro = true;
                self.aj(e);
                let _ = v;
            }
            Sent::FuncLocal(l) => {
                let ret = if l.iterador { l.lambda.ret.args().first().cloned().unwrap_or(Tipo::Objeto) } else { l.lambda.ret.clone() };
                let r = std::mem::replace(&mut self.ret, ret);
                self.sents(&mut l.lambda.cuerpo);
                self.ret = r;
            }
            _ => cada_expr_mut(s, &mut |e| self.aj(e)),
        }
        if !matches!(s, Sent::FuncLocal(_)) {
            cada_lista_mut(s, &mut |l| self.sents(l));
        }
    }

    pub fn aj_a(&mut self, e: &mut Expr, t: &Tipo) {
        self.aj(e);
        let x = e.tomar();
        *e = self.conv(x, t);
    }

    fn cast(&self, e: Expr, t: &Tipo) -> Expr {
        // (T*)stackalloc byte[n * sizeof(T)]  →  stackalloc T[n]
        if let (K::StackAllocT(Tipo::U1, n, None), Tipo::Ptr(te)) = (&e.k, t) {
            if let Some(s) = self.m.subyacente(te).tam().filter(|s| *s > 0) {
                let cuenta = match &n.k {
                    K::Int(v) if v % s as i64 == 0 => Some(Expr::int(v / s as i64)),
                    K::Bin(Op::Por, x, y, _) if y.es_int() == Some(s as i64) => Some((**x).clone()),
                    K::CastCs(q, _) => match &q.k {
                        K::Bin(Op::Por, x, y, _) if y.es_int() == Some(s as i64) => Some((**x).clone()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(c) = cuenta {
                    let c = if matches!(c.t, Tipo::I4) { c } else { Expr { k: K::CastCs(b(c), false), t: Tipo::I4 } };
                    return Expr { k: K::StackAllocT((**te).clone(), b(c), None), t: t.clone() };
                }
            }
        }
        // Dos conversiones de ancho entero seguidas: basta con la externa si no gana información.
        if let K::CastCs(x, false) = &e.k {
            let (a, m_, c) = (self.m.subyacente(&x.t), self.m.subyacente(&e.t), self.m.subyacente(t));
            let pos = |t: &Tipo| match t {
                Tipo::IntPtr | Tipo::UIntPtr => 8,
                _ => t.tam().unwrap_or(0),
            };
            if a.es_entero() && m_.es_entero() && c.es_entero() && a != Tipo::Bool && pos(&c) <= pos(&m_) {
                let K::CastCs(x, _) = e.k else { unreachable!() };
                if x.t == *t {
                    // Volver al mismo tipo tras ensanchar es la identidad.
                    if pos(&a) <= pos(&m_) {
                        return *x;
                    }
                }
                // (T)(M)x con M al menos tan ancho como T y x: mismo resultado que (T)x si el signo de la
                // extensión coincide, cosa que ocurre cuando T no es más ancho que x o M conserva el valor.
                if pos(&c) <= pos(&a) || (a.sin_signo() || !m_.sin_signo()) {
                    return Expr { k: K::CastCs(x, false), t: t.clone() };
                }
                let mt = m_.clone();
                return Expr { k: K::CastCs(b(Expr { k: K::CastCs(x, false), t: mt }), false), t: t.clone() };
            }
        }
        Expr { k: K::CastCs(b(e), false), t: t.clone() }
    }

    /// ¿Convierte C# implícitamente un numérico `a` en `c` conservando el valor?
    fn ensancha(a: &Tipo, c: &Tipo) -> bool {
        use Tipo::*;
        match a {
            I1 => matches!(c, I2 | I4 | I8 | R4 | R8 | IntPtr),
            U1 => matches!(c, I2 | U2 | I4 | U4 | I8 | U8 | R4 | R8 | IntPtr | UIntPtr),
            I2 => matches!(c, I4 | I8 | R4 | R8 | IntPtr),
            U2 => matches!(c, I4 | U4 | I8 | U8 | R4 | R8 | IntPtr | UIntPtr),
            Char => matches!(c, U2 | I4 | U4 | I8 | U8 | R4 | R8 | IntPtr | UIntPtr),
            I4 => matches!(c, I8 | R8 | IntPtr),
            U4 => matches!(c, I8 | U8 | R8 | UIntPtr),
            R4 => matches!(c, R8),
            _ => false,
        }
    }

    /// Convierte una expresión ya ajustada para usarla donde se espera `t`.
    pub fn conv(&mut self, e: Expr, t: &Tipo) -> Expr {
        let t = &t.limpio();
        if matches!(e.k, K::Defecto) && self.m.es_valor(t) == Some(false) {
            return Expr { k: K::Nulo, t: Tipo::Nulo };
        }
        if matches!(t, Tipo::Ptr(_) | Tipo::Func(_)) && matches!(e.k, K::Int(0)) {
            return Expr { k: K::Nulo, t: t.clone() };
        }
        if e.t == *t || *t == Tipo::Desconocido || *t == Tipo::Void {
            return e;
        }
        let s = self.m.subyacente(t);
        match e.k {
            K::Int(v) => {
                if s == Tipo::Bool && !e.t.es_flotante() {
                    return Expr { k: K::Int((v != 0) as i64), t: t.clone() };
                }
                if s.es_entero() {
                    let w = if matches!(s, Tipo::IntPtr | Tipo::UIntPtr) && !cabe(v, &s) {
                        let base = if s == Tipo::IntPtr { Tipo::I8 } else { Tipo::U8 };
                        return self.cast(Expr { k: K::Int(v), t: base }, t);
                    } else {
                        truncar(v, &s)
                    };
                    return Expr { k: K::Int(w), t: t.clone() };
                }
                if matches!(t, Tipo::Ptr(_) | Tipo::Func(_)) {
                    if v == 0 {
                        return Expr { k: K::Nulo, t: t.clone() };
                    }
                    return self.cast(e, t);
                }
                if let Tipo::N(n, _) = t {
                    // Estructura externa que recibe un entero: tiene que ser un enumerado que no conocemos.
                    if n.valor == Some(true) && n.def == 0 {
                        return self.cast(e, t);
                    }
                }
            }
            K::Nulo => {
                if matches!(s, Tipo::IntPtr | Tipo::UIntPtr) {
                    return Expr { k: K::Int(0), t: t.clone() };
                }
                if s.es_entero() {
                    return Expr { k: K::Int(0), t: t.clone() };
                }
                if t.es_ref() {
                    let Tipo::Ref(x) = t else { unreachable!() };
                    return llamada_unsafe("NullRef", vec![(**x).clone()], vec![], t.clone(), vec![]);
                }
                if matches!(t, Tipo::Var(_) | Tipo::MVar(_)) {
                    return Expr { k: K::Defecto, t: t.clone() };
                }
                return Expr { k: K::Nulo, t: Tipo::Nulo };
            }
            K::Cond(c, x, y) => {
                let (x, y) = (self.conv(*x, t), self.conv(*y, t));
                return crate::reducir::condicional(self.m, *c, x, y, t.clone());
            }
            K::Coalesce(x, y) if self.m.es_valor(t) == Some(false) && self.m.es_valor(&e.t) == Some(false) => {
                let y = if matches!(y.k, K::LanzarE(_)) { *y } else { self.conv(*y, t) };
                let tx = x.t.clone();
                let x = if self.m.es_subtipo(&tx, t) == Some(true) { *x } else { self.conv(*x, t) };
                let mut x = x;
                self.unir(&mut x, &y, t);
                return Expr { k: K::Coalesce(b(x), b(y)), t: t.clone() };
            }
            K::Defecto if self.m.es_valor(t) == Some(false) && self.m.es_valor(&e.t) == Some(false) => return Expr { k: K::Nulo, t: Tipo::Nulo },
            K::Lambda(_) | K::Hueco | K::LanzarE(_) => return e,
            _ => {}
        }
        let a = self.m.subyacente(&e.t);
        if a == Tipo::Bool && s.es_numero() {
            let uno = Expr { k: K::Int(1), t: t.clone() };
            let cero = Expr { k: K::Int(0), t: t.clone() };
            return Expr { k: K::Cond(b(e), b(uno), b(cero)), t: t.clone() };
        }
        if *t == Tipo::Bool && a.es_entero() {
            let cero = Expr { k: K::Int(0), t: e.t.clone() };
            return Expr { k: K::Cmp(Cmp::Dist, b(e), b(cero), true), t: Tipo::Bool };
        }
        if a.es_numero() && s.es_numero() {
            let enumerado = e.t != a || *t != s;
            if !enumerado && Self::ensancha(&a, &s) {
                return e;
            }
            return self.cast(e, t);
        }
        let punt = |x: &Tipo| matches!(x, Tipo::Ptr(_) | Tipo::Func(_));
        if punt(&a) || punt(&s) {
            self.inseguro = true;
            if let Tipo::Ref(_) = a {
                return self.a_puntero(e, t);
            }
            if a.es_ref() || s.es_ref() {
                // Puntero donde se espera una referencia: ref *p.
                if let Tipo::Ref(x) = &s {
                    let p = self.conv(e, &Tipo::Ptr(x.clone()));
                    return llamada_unsafe("AsRef", vec![(**x).clone()], vec![Tipo::Ptr(Arc::new(Tipo::Void))], t.clone(), vec![p]);
                }
            }
            if matches!(t, Tipo::Ptr(x) if **x == Tipo::Void) && matches!(a, Tipo::Ptr(_)) {
                return e;
            }
            return self.cast(e, t);
        }
        if let (Tipo::Ref(x), Tipo::Ref(y)) = (&a, &s) {
            if x == y || igual_ref(self.m, x, y) {
                return e;
            }
            let (x, y) = ((**x).clone(), (**y).clone());
            return llamada_unsafe("As", vec![x.clone(), y], vec![e.t.clone()], t.clone(), vec![e]);
        }
        if a.es_ref() && matches!(s, Tipo::IntPtr | Tipo::UIntPtr) {
            let p = self.a_puntero(e, &Tipo::Ptr(Arc::new(Tipo::Void)));
            return self.cast(p, t);
        }
        // Tipos por referencia.
        if let K::CastCs(..) = &e.k {
            if e.t == Tipo::Objeto {
                let K::CastCs(x, _) = &e.k else { unreachable!() };
                if self.m.es_valor(&x.t) != Some(false) && self.m.es_subtipo(&x.t, t) == Some(true) {
                    let K::CastCs(x, _) = e.k else { unreachable!() };
                    return *x; // Boxing implícito a la interfaz.
                }
            }
        }
        let interfaz = |x: &Tipo| self.m.info(x).is_some_and(|i| i.clase == Clase::Interfaz);
        match self.m.es_subtipo(&e.t, t) {
            Some(true) => e,
            None if self.m.es_valor(&e.t) == Some(true) && self.m.es_valor(t) == Some(true) && (e.t.es_numero() || t.es_numero()) => self.cast(e, t),
            _ if matches!(e.t, Tipo::Objeto | Tipo::Nulo) && matches!(e.k, K::Var(_)) && !matches!(t, Tipo::Var(_) | Tipo::MVar(_)) && self.m.es_valor(t) != Some(true) && *t != Tipo::Objeto && !matches!(t, Tipo::Desconocido | Tipo::Nulo) => Expr { k: K::CastCs(b(e), false), t: t.clone() },
            None if e.t != Tipo::Objeto && !interfaz(&e.t) && !matches!(e.t, Tipo::Var(_) | Tipo::MVar(_)) && !matches!(t, Tipo::Var(_) | Tipo::MVar(_)) => e,
            _ => {
                if self.m.es_valor(&e.t) == Some(true) && self.m.es_valor(t) == Some(true) {
                    // Entero en una estructura externa desconocida: enumerado.
                    return self.cast(e, t);
                }
                self.cast_ref(e, t)
            }
        }
    }

    /// Conversión explícita de referencia, pasando por `object` cuando C# no admite la directa.
    fn cast_ref(&self, e: Expr, t: &Tipo) -> Expr {
        let directa = e.t == Tipo::Objeto
            || (matches!(e.t, Tipo::Mat(..)) && (t.es("System", "ReadOnlySpan`1") || t.es("System", "Span`1")))
            || self.m.es_subtipo(t, &e.t) == Some(true)
            || (matches!(e.t, Tipo::N(..)) && matches!(t, Tipo::N(..)) && {
                let (x, y) = (self.m.info(&e.t), self.m.info(t));
                match (x, y) {
                    (Some(x), Some(y)) => (x.clase == Clase::Interfaz && !y.sellada && self.m.es_valor(t) == Some(false)) || (y.clase == Clase::Interfaz && !x.sellada && x.clase == Clase::Clase),
                    _ => false,
                }
            });
        let e = if directa { e } else { Expr { k: K::CastCs(b(e), false), t: Tipo::Objeto } };
        Expr { k: K::CastCs(b(e), false), t: t.clone() }
    }

    fn a_puntero(&mut self, e: Expr, t: &Tipo) -> Expr {
        self.inseguro = true;
        let Tipo::Ref(x) = e.t.clone() else { return e };
        let p = Tipo::Ptr(x.clone());
        if let K::DirVar(v) = e.k {
            let vv = &self.vars[v as usize];
            if matches!(vv.clase, ClaseVar::Local(_) | ClaseVar::Param(_) | ClaseVar::Pila) && !vv.t.es_ref() {
                let e = Expr { k: K::DirVar(v), t: p.clone() };
                return if *t == p { e } else { self.cast(e, t) };
            }
        }
        let vp = Tipo::Ptr(Arc::new(Tipo::Void));
        let r = llamada_unsafe("AsPointer", vec![(*x).clone()], vec![e.t.clone()], vp.clone(), vec![e]);
        if *t == vp { r } else { self.cast(r, t) }
    }

    /// Operando de una operación entera del tipo `t` (I4, U4, I8, U8, nativos o flotantes).
    fn operando(&mut self, e: Expr, t: &Tipo) -> Expr {
        let a = self.m.subyacente(&e.t);
        let e = if a != e.t && a.es_entero() && !matches!(e.k, K::Int(_)) { self.cast(e, &a) } else { e };
        if let K::Int(v) = e.k {
            if t.es_entero() {
                return self.conv(Expr { k: K::Int(v), t: if a.es_entero() { a } else { Tipo::I4 } }, t);
            }
        }
        if *t == Tipo::I4 && matches!(a, Tipo::I1 | Tipo::U1 | Tipo::I2 | Tipo::U2 | Tipo::Char) {
            return e;
        }
        self.conv(e, t)
    }

    fn binaria(&mut self, op: Op, x: Expr, y: Expr, chk: bool, t: &Tipo) -> Expr {
        let m = self.m;
        if *t == Tipo::Bool || m.es_enum(t) == Some(true) {
            let (x, y) = (self.conv(x, t), self.conv(y, t));
            return Expr { k: K::Bin(op, b(x), b(y), false), t: t.clone() };
        }
        let (a, c) = (m.subyacente(&x.t), m.subyacente(&y.t));
        // Aritmética de punteros: el IL cuenta bytes.
        if matches!(a, Tipo::Ptr(_) | Tipo::Ref(_)) || matches!(c, Tipo::Ptr(_) | Tipo::Ref(_)) {
            return self.bin_punteros(op, x, y, t);
        }
        if matches!(op, Op::Izq | Op::Der | Op::DerU) {
            let x = self.operando(x, t);
            let mut y = self.operando(y, &Tipo::I4);
            // El recorte del contador ya lo hace C#.
            let masc = if matches!(t, Tipo::I8 | Tipo::U8) { 63 } else { 31 };
            if let K::Bin(Op::Y, q, r, _) = &mut y.k {
                if r.es_int() == Some(masc) && matches!(t, Tipo::I4 | Tipo::U4 | Tipo::I8 | Tipo::U8) {
                    y = q.tomar();
                }
            }
            let op = if op == Op::DerU { Op::Der } else { op };
            return Expr { k: K::Bin(op, b(x), b(y), false), t: t.clone() };
        }
        let (mut x, mut y) = (self.operando(x, t), self.operando(y, t));
        // Dos operandos pequeños se promueven a int; si el resultado es de otro tipo, basta convertir uno.
        if !matches!(t, Tipo::I4 | Tipo::R4 | Tipo::R8) && x.t != *t && y.t != *t {
            if matches!(x.k, K::Int(_)) { y = self.cast(y, t) } else { x = self.cast(x, t) }
        }
        if matches!(t, Tipo::R4 | Tipo::R8) && x.t != *t && y.t != *t {
            x = self.cast(x, t);
        }
        Expr { k: K::Bin(op, b(x), b(y), chk), t: t.clone() }
    }

    fn bin_punteros(&mut self, op: Op, x: Expr, y: Expr, t: &Tipo) -> Expr {
        let bp = Tipo::Ptr(Arc::new(Tipo::U1));
        let es_p = |e: &Expr| matches!(e.t, Tipo::Ptr(_) | Tipo::Ref(_));
        if x.t.es_ref() || y.t.es_ref() {
            if es_p(&x) && es_p(&y) {
                let Tipo::Ref(p) = (if x.t.es_ref() { x.t.clone() } else { y.t.clone() }) else { unreachable!() };
                let rt = Tipo::Ref(p.clone());
                let (x, y) = (self.conv(x, &rt), self.conv(y, &rt));
                return llamada_unsafe("ByteOffset", vec![(*p).clone()], vec![rt.clone(), rt], Tipo::IntPtr, vec![y, x]);
            }
            let (r, d) = if x.t.es_ref() { (x, y) } else { (y, x) };
            let Tipo::Ref(p) = r.t.clone() else { unreachable!() };
            let rt = r.t.clone();
            let d = self.conv(d, &Tipo::IntPtr);
            let n = if op == Op::Menos { "SubtractByteOffset" } else { "AddByteOffset" };
            return llamada_unsafe(n, vec![(*p).clone()], vec![rt.clone(), Tipo::IntPtr], rt, vec![r, d]);
        }
        self.inseguro = true;
        if es_p(&x) && es_p(&y) {
            let (x, y) = (self.conv(x, &bp), self.conv(y, &bp));
            let r = Expr { k: K::Bin(op, b(x), b(y), false), t: Tipo::I8 };
            return self.conv(r, t);
        }
        let (p, d, izq) = if es_p(&x) { (x, y, true) } else { (y, x, false) };
        if !matches!(op, Op::Mas | Op::Menos) || (op == Op::Menos && !izq) {
            let x = self.cast(p, &Tipo::IntPtr);
            let d = self.conv(d, &Tipo::IntPtr);
            let r = Expr { k: K::Bin(op, b(x), b(d), false), t: Tipo::IntPtr };
            return self.cast(r, t);
        }
        let Tipo::Ptr(el) = p.t.clone() else { unreachable!() };
        let tam = el.tam();
        // desplazamiento = i * sizeof(T)
        let mut d = d;
        while let K::CastCs(q, _) = &mut d.k {
            if matches!(q.k, K::Bin(..) | K::Int(_) | K::TamDe(_)) && matches!(d.t, Tipo::IntPtr | Tipo::UIntPtr | Tipo::I8 | Tipo::I4) && q.t.es_entero() {
                d = q.tomar();
            } else {
                break;
            }
        }
        let es_tam = |e: &Expr| match &e.k {
            K::Int(n) => tam.is_some_and(|t| t as i64 == *n) && *n > 1,
            K::TamDe(q) => *q == *el,
            _ => false,
        };
        let idx = match &mut d.k {
            K::Bin(Op::Por, i, s, _) if es_tam(s) => Some(i.tomar()),
            K::TamDe(q) if *q == *el => Some(Expr::int(1)),
            K::Int(n) if tam.is_some_and(|t| *n % t as i64 == 0) => Some(Expr::int(*n / tam.unwrap() as i64)),
            _ if tam == Some(1) => Some(d.tomar()),
            _ => None,
        };
        let idx = match idx {
            Some(i) => i,
            None => {
                let pt = p.t.clone();
                let q = self.cast(p, &bp);
                let r = Expr { k: K::Bin(op, b(q), b(d), false), t: bp };
                return self.cast(r, &pt);
            }
        };
        let mut idx = idx;
        while let K::CastCs(q, _) = &mut idx.k {
            if matches!(idx.t, Tipo::IntPtr | Tipo::I8) && matches!(q.t, Tipo::I4 | Tipo::I1 | Tipo::U1 | Tipo::I2 | Tipo::U2) { idx = q.tomar() } else { break }
        }
        let idx = if matches!(idx.t, Tipo::IntPtr) { self.cast(idx, &Tipo::I8) } else if matches!(idx.t, Tipo::UIntPtr) { self.cast(idx, &Tipo::U8) } else { idx };
        let pt = p.t.clone();
        Expr { k: K::Bin(op, b(p), b(idx), false), t: pt }
    }

    fn comparar(&mut self, op: Cmp, x: Expr, y: Expr, un: bool) -> Expr {
        let m = self.m;
        let bo = Tipo::Bool;
        // isinst ... != null
        if let (K::EsInst(..), K::Nulo) = (&x.k, &y.k) {
            let K::EsInst(o, ti) = x.k else { unreachable!() };
            let o = self.sin_caja(*o);
            let e = Expr { k: K::Es(b(o), ti, None), t: bo };
            return if op == Cmp::Igual { crate::importar::negar(e) } else { e };
        }
        let igualdad = matches!(op, Cmp::Igual | Cmp::Dist);
        let (a, c) = (m.subyacente(&x.t), m.subyacente(&y.t));
        if a.es_ref() || c.es_ref() {
            let Tipo::Ref(p) = (if a.es_ref() { a.clone() } else { c.clone() }) else { unreachable!() };
            let rt = Tipo::Ref(p.clone());
            if matches!(y.k, K::Nulo | K::Int(0)) && igualdad {
                let e = llamada_unsafe("IsNullRef", vec![(*p).clone()], vec![rt], bo, vec![x]);
                return if op == Cmp::Igual { e } else { crate::importar::negar(e) };
            }
            let (x, y) = (self.conv(x, &rt), self.conv(y, &rt));
            let (n, x, y, neg) = match op {
                Cmp::Igual => ("AreSame", x, y, false),
                Cmp::Dist => ("AreSame", x, y, true),
                Cmp::Menor => ("IsAddressLessThan", x, y, false),
                Cmp::MayorI => ("IsAddressLessThan", x, y, true),
                Cmp::Mayor => ("IsAddressGreaterThan", x, y, false),
                Cmp::MenorI => ("IsAddressGreaterThan", x, y, true),
            };
            let e = llamada_unsafe(n, vec![(*p).clone()], vec![rt.clone(), rt], bo, vec![x, y]);
            return if neg { crate::importar::negar(e) } else { e };
        }
        if matches!(a, Tipo::Ptr(_) | Tipo::Func(_)) || matches!(c, Tipo::Ptr(_) | Tipo::Func(_)) {
            self.inseguro = true;
            let t = if matches!(a, Tipo::Ptr(_) | Tipo::Func(_)) { x.t.clone() } else { y.t.clone() };
            let t = if x.t != y.t && !matches!(x.k, K::Nulo | K::Int(0)) && !matches!(y.k, K::Nulo | K::Int(0)) { Tipo::Ptr(Arc::new(Tipo::Void)) } else { t };
            let (x, y) = (self.conv(x, &t), self.conv(y, &t));
            return Expr { k: K::Cmp(op, b(x), b(y), igualdad && op == Cmp::Dist), t: bo };
        }
        if a.es_flotante() || c.es_flotante() {
            let t = if a == Tipo::R4 && c == Tipo::R4 { Tipo::R4 } else { Tipo::R8 };
            let (x, y) = (self.conv(x, &t), self.conv(y, &t));
            return Expr { k: K::Cmp(op, b(x), b(y), un), t: bo };
        }
        if a.es_entero() && c.es_entero() {
            if x.t == y.t && (igualdad || (a.sin_signo() == un && a != Tipo::Bool)) {
                return Expr { k: K::Cmp(op, b(x), b(y), un), t: bo };
            }
            if igualdad || (a.tam() < Some(4) && a.sin_signo() && (x.t == a || m.es_enum(&x.t) == Some(true))) {
                // Literal con el tipo del otro lado.
                if let K::Int(v) = y.k {
                    if cabe(v, &a) {
                        let y = Expr { k: K::Int(v), t: x.t.clone() };
                        return Expr { k: K::Cmp(op, b(x), b(y), un), t: bo };
                    }
                } else if let K::Int(v) = x.k {
                    if cabe(v, &c) {
                        let x = Expr { k: K::Int(v), t: y.t.clone() };
                        return Expr { k: K::Cmp(op, b(x), b(y), un), t: bo };
                    }
                }
            }
            let nativo = |t: &Tipo| matches!(t, Tipo::IntPtr | Tipo::UIntPtr);
            let ancho = |t: &Tipo| matches!(t, Tipo::I8 | Tipo::U8);
            let us = if igualdad { matches!(a, Tipo::U4 | Tipo::U8 | Tipo::UIntPtr) && !matches!(x.k, K::Int(_)) || matches!(c, Tipo::U4 | Tipo::U8 | Tipo::UIntPtr) && !matches!(y.k, K::Int(_)) } else { un };
            let peq = |e: &Expr, t: &Tipo| (t.tam() < Some(4) && t.sin_signo() && *t != Tipo::Bool && t.tam().is_some()) || matches!(e.k, K::Int(v) if v >= 0 && v <= i32::MAX as i64);
            // Valores pequeños sin signo: la comparación con signo da lo mismo.
            let us = us && !(peq(&x, &a) && peq(&y, &c) && !ancho(&a) && !ancho(&c));
            let t = match (ancho(&a) || ancho(&c), nativo(&a) || nativo(&c), us) {
                (true, _, false) => Tipo::I8,
                (true, _, true) => Tipo::U8,
                (_, true, false) => Tipo::IntPtr,
                (_, true, true) => Tipo::UIntPtr,
                (_, _, false) => Tipo::I4,
                _ => Tipo::U4,
            };
            let (x, y) = (self.operando(x, &t), self.operando(y, &t));
            return Expr { k: K::Cmp(op, b(x), b(y), us), t: bo };
        }
        // Referencias. Los genéricos llegan metidos en una caja solo para compararlos con null.
        let mut x = x;
        let mut y = y;
        if matches!(y.k, K::Nulo) {
            if let K::CastCs(q, _) = &mut x.k {
                if x.t == Tipo::Objeto && matches!(q.t, Tipo::Var(_) | Tipo::MVar(_)) {
                    x = q.tomar();
                }
            }
        }
        if matches!(y.k, K::Int(0) | K::Nulo) && matches!(&x.t, Tipo::N(n, _) if n.valor == Some(true)) && self.m.info(&x.t).is_none() {
            y = Expr::int(0);
        }
        if matches!(y.k, K::Int(0)) {
            // Con un tipo valor ajeno solo puede ser un enumerado que no conocemos.
            y = if self.m.es_valor(&x.t) == Some(true) { self.cast(y, &x.t.clone()) } else { Expr::nulo() };
        } else if matches!(y.k, K::Int(_)) && self.m.es_valor(&x.t) == Some(true) {
            y = self.cast(y, &x.t.clone());
        }
        // Un operador == propio cambiaría el significado: se compara como object.
        if igualdad && !matches!(y.k, K::Nulo) && !matches!(x.k, K::Nulo) {
            let con_op = |t: &Tipo| match t {
                Tipo::Cadena => true,
                Tipo::Objeto => false,
                Tipo::N(..) => self.m.info(t).is_none_or(|i| i.clase != Clase::Interfaz),
                _ => true,
            };
            if con_op(&x.t) || con_op(&y.t) {
                if x.t != Tipo::Objeto {
                    x = Expr { k: K::CastCs(b(x), false), t: Tipo::Objeto };
                }
                if self.m.es_valor(&y.t) != Some(false) {
                    y = Expr { k: K::CastCs(b(y), false), t: Tipo::Objeto };
                }
            }
        } else if igualdad && matches!(y.k, K::Nulo) && self.nulo_con_operador(&x.t) {
            // `x == null` llamaría a un operador definido por el usuario.
            let e = Expr { k: K::EsConst(b(x), b(Expr::nulo())), t: bo };
            return if op == Cmp::Igual { e } else { crate::importar::negar(e) };
        }
        Expr { k: K::Cmp(op, b(x), b(y), un), t: bo }
    }

    fn nulo_con_operador(&self, ti: &Tipo) -> bool {
        let mut x = ti.clone();
        for _ in 0..40 {
            match self.m.info(&x) {
                Some(i) => {
                    if matches!(x, Tipo::Cadena) {
                        return false;
                    }
                    if i.metodos.contains_key("op_Equality") {
                        return i.clase != Clase::Delegado;
                    }
                    match &i.base {
                        Some(z) => x = z.sustituir(x.args(), &[]),
                        None => return false,
                    }
                }
                None => return matches!(x, Tipo::N(..)),
            }
        }
        false
    }

    /// Quita la caja a `object` cuando el uso admite el valor directamente.
    fn sin_caja(&self, e: Expr) -> Expr {
        match e.k {
            K::CastCs(x, _) if e.t == Tipo::Objeto => *x,
            _ => e,
        }
    }

    pub fn aj(&mut self, e: &mut Expr) {
        let ti = e.t.clone();
        match &mut e.k {
            K::Lambda(l) => {
                let r = std::mem::replace(&mut self.ret, l.ret.clone());
                self.sents(&mut l.cuerpo);
                self.ret = r;
                return;
            }
            K::Asig(l, v) => {
                self.aj(l);
                let t = l.t.clone();
                self.aj_a(v, &t);
                e.t = t;
                return;
            }
            // (D)Delegate.Combine(a, b) con ambos del mismo delegado: a + b.
            K::Cast(x) if matches!(&x.k, K::Llamar { m, args, .. } if m.de("System", "Delegate") && matches!(&*m.nombre, "Combine" | "Remove") && args.len() == 2 && args[0].t == ti && (args[1].t == ti || args[1].k == K::Nulo) && !matches!(args[0].k, K::Lambda(_) | K::Nuevo(..))) => {
                let K::Llamar { m, args, .. } = &mut x.k else { unreachable!() };
                let op = if &*m.nombre == "Combine" { Op::Mas } else { Op::Menos };
                let (mut p, mut q) = (args[0].tomar(), args[1].tomar());
                self.aj(&mut p);
                self.aj(&mut q);
                *e = Expr { k: K::Bin(op, b(p), b(q), false), t: ti };
                return;
            }
            K::Llamar { .. } => return self.llamada(e),
            K::Nuevo(m, args) => {
                // Delegado: new D(obj, ldftn M)
                if args.len() == 2 && matches!(args[1].k, K::DirFunc(..)) {
                    self.aj(&mut args[0]);
                    if let K::DirFunc(mm, _) = &args[1].k {
                        let (mm, decl) = (mm.clone(), mm.decl.clone());
                        if !matches!(args[0].k, K::Nulo) && mm.con_this() {
                            let o = args[0].tomar();
                            let o = if self.m.es_valor(&decl) == Some(true) { self.sin_caja(o) } else { self.conv(o, &decl) };
                            args[0] = o;
                            self.destapar(&mm, mm.con_this() && self.m.info_metodo(&mm).is_some_and(|i| i.virtual_), &mut args[..1], true);
                        }
                    }
                    return;
                }
                let m = m.clone();
                self.args(&m, args, 0);
                // Colección de solo lectura sintetizada a partir de `[a, b]`.
                if m.decl.nom().is_some_and(|n| n.def != 0 && n.padre.is_none() && matches!(&*n.nombre, "<>z__ReadOnlySingleElementList`1" | "<>z__ReadOnlyArray`1")) && args.len() == 1 {
                    let lista = match &mut args[0].k {
                        K::IniMat(v) if m.decl.nom().is_some_and(|n| n.nombre.starts_with("<>z__ReadOnlyArray")) => Some(std::mem::take(v)),
                        _ if m.decl.nom().is_some_and(|n| n.nombre.starts_with("<>z__ReadOnlySingle")) => Some(vec![args[0].tomar()]),
                        _ => None,
                    };
                    if let Some(v) = lista {
                        let n = crate::modulo::tipo_ext("System.Collections.Generic", "IReadOnlyList`1");
                        let Tipo::N(n, _) = n else { unreachable!() };
                        let t = Tipo::N(n, Arc::from(m.decl.args().to_vec()));
                        *e = Expr { k: K::CastCs(b(Expr { k: K::Lista(v), t: t.clone() }), false), t };
                        return;
                    }
                }
                // new ValueTuple<A, B>(a, b)  →  (a, b), con los tipos exactos.
                if m.decl.nom().is_some_and(|n| &*n.ns == "System" && n.nombre.starts_with("ValueTuple`")) && (2..=7).contains(&args.len()) && args.len() == m.params.len() {
                    for (a, p) in args.iter_mut().zip(&m.params) {
                        let p = p.limpio();
                        if a.t != p || matches!(a.k, K::Nulo | K::Lambda(_)) || literal_menor(a) {
                            self.fijar(a, &p);
                        }
                    }
                    e.k = K::Tupla(std::mem::take(args));
                }
                return;
            }
            K::Prop { m, args, virt, .. } => {
                let m = m.clone();
                let con_valor = m.ret == Tipo::Void;
                if m.con_this() {
                    self.receptor(&m, &mut args[0]);
                }
                let d = m.con_this() as usize;
                let n = m.params.len().saturating_sub(con_valor as usize);
                for i in 0..n.min(args.len().saturating_sub(d)) {
                    let p = m.params[i].clone();
                    self.aj_a(&mut args[i + d], &p);
                }
                if m.con_this() {
                    let v = *virt;
                    self.destapar(&m, v, args, false);
                }
                return;
            }
            K::IniObj(o, v) | K::Con(o, v) => {
                self.aj(o);
                self.inis(v);
                return;
            }
            K::Interp(v) => {
                for z in v {
                    if let Trozo::Val(x, a, _) = z {
                        self.aj(x);
                        if let Some(a) = a {
                            self.aj(a);
                        }
                        let q = x.tomar();
                        *x = self.sin_caja(q);
                    }
                }
                return;
            }
            K::IniMat(v) => {
                let te = match &ti {
                    Tipo::Mat(x, _) => (**x).clone(),
                    _ => Tipo::Desconocido,
                };
                self.mat(v, &te);
                return;
            }
            K::StackAllocT(t, n, v) => {
                self.aj_a(n, &Tipo::I4);
                if let Some(v) = v {
                    let t = t.clone();
                    v.iter_mut().for_each(|x| self.aj_a(x, &t));
                }
                return;
            }
            K::CambioE(x, v) => {
                self.aj(x);
                let tx = x.t.clone();
                for (et, r) in v {
                    for y in et {
                        if let Etq::Valor(y) = y {
                            self.aj_a(y, &tx)
                        }
                    }
                    self.aj_a(r, &ti);
                }
                return;
            }
            K::YLog(x, y) | K::OLog(x, y) => {
                self.aj_a(x, &Tipo::Bool);
                self.aj_a(y, &Tipo::Bool);
                return;
            }
            K::No(x) => {
                self.aj_a(x, &Tipo::Bool);
                return;
            }
            // (x isinst T) != null  →  x is T
            K::Cmp(op @ (Cmp::Igual | Cmp::Dist), x, y, _) if matches!(x.k, K::EsInst(..)) && matches!(y.k, K::Nulo) => {
                let op = *op;
                let K::EsInst(o, t) = &mut x.k else { unreachable!() };
                self.aj(o);
                let o = self.sin_caja(o.tomar());
                let r = Expr { k: K::Es(b(o), t.clone(), None), t: Tipo::Bool };
                *e = if op == Cmp::Dist { r } else { Expr { k: K::No(b(r)), t: Tipo::Bool } };
                return;
            }
            K::Cond(c, x, y) => {
                self.aj_a(c, &Tipo::Bool);
                self.aj(x);
                self.aj(y);
                let mut t = ti.clone();
                if t == Tipo::Desconocido || t == Tipo::Nulo {
                    t = if x.t == Tipo::Nulo { y.t.clone() } else { x.t.clone() };
                }
                let (p, q) = (x.tomar(), y.tomar());
                **x = self.conv(p, &t);
                **y = self.conv(q, &t);
                // C# necesita que alguna rama tenga el tipo exacto.
                if x.t != t && y.t != t && !matches!(x.k, K::Int(_)) {
                    let q = x.tomar();
                    **x = if matches!(q.k, K::LanzarE(_)) { q } else { Expr { k: K::CastCs(b(q), false), t: t.clone() } };
                }
                e.t = t;
                return;
            }
            K::Coalesce(x, y) => {
                self.aj(x);
                self.aj(y);
                if !matches!(y.k, K::LanzarE(_)) && self.m.es_valor(&ti) == Some(false) {
                    let q = y.tomar();
                    **y = self.conv(q, &ti);
                    let q = x.tomar();
                    **x = self.conv(q, &ti);
                    self.unir(x, y, &ti);
                }
                return;
            }
            K::LanzarE(x) => {
                self.aj(x);
                return;
            }
            // isinst T; unbox.any T  →  x as T
            K::Cast(x) if matches!(ti, Tipo::Var(_) | Tipo::MVar(_)) && matches!(&x.k, K::EsInst(_, t2) if *t2 == ti) && self.m.var_de_clase(self.metodo, &ti) => {
                let K::EsInst(o, _) = &mut x.k else { unreachable!() };
                self.aj(o);
                let o = o.tomar();
                let o = self.sin_caja(o);
                *e = Expr { k: K::EsInst(b(o), ti.clone()), t: ti };
                return;
            }
            K::CondAcc(x, r) => {
                self.aj(x);
                let ya = self.hueco.take();
                self.aj(r);
                let pide = std::mem::replace(&mut self.hueco, ya);
                if matches!((&x.k, &x.t), (K::CastCs(y, _), Tipo::Objeto) if matches!(y.t, Tipo::Var(_) | Tipo::MVar(_))) {
                    let K::CastCs(y, _) = x.tomar().k else { unreachable!() };
                    **x = *y;
                }
                if let Some(t) = pide {
                    if !matches!(x.k, K::Hueco) {
                        let q = x.tomar();
                        **x = Expr { k: K::CastCs(b(q), false), t };
                    }
                }
                return;
            }
            _ => {}
        }
        // Casos restantes: primero los hijos.
        self.hijos(e);
        let k = std::mem::replace(&mut e.k, K::Nulo);
        *e = self.nodo(k, ti);
    }

    fn hijos(&mut self, e: &mut Expr) {
        e.cada_hijo_mut(&mut |h| self.aj(h));
    }

    fn inis(&mut self, v: &mut [Ini]) {
        for i in v {
            match i {
                Ini::Campo(_, e) => {
                    let t = e.t.clone();
                    self.aj(e);
                    let _ = t;
                }
                Ini::Indice(a, e) => {
                    a.iter_mut().for_each(|x| self.aj(x));
                    self.aj(e);
                }
                Ini::Add(a) => a.iter_mut().for_each(|x| self.aj(x)),
                Ini::Anidado(_, v) => self.inis(v),
            }
        }
    }

    fn receptor(&mut self, m: &RefMetodo, o: &mut Expr) {
        self.aj(o);
        if o.t.es_ref() || matches!(o.t, Tipo::Ptr(_)) {
            if let Tipo::Ptr(x) = &o.t {
                // Puntero a estructura: p->M().
                if **x != m.decl && self.m.es_valor(&m.decl) == Some(true) {
                    let q = o.tomar();
                    *o = self.conv(q, &Tipo::Ptr(Arc::new(m.decl.clone())));
                }
                self.inseguro = true;
            }
            return;
        }
        if matches!(o.k, K::Nulo) {
            *o = Expr { k: K::CastCs(b(Expr::nulo()), false), t: m.decl.clone() };
            return;
        }
        if self.m.es_valor(&m.decl) == Some(true) {
            return;
        }
        // Llamada de interfaz sobre un tipo más concreto: sin conversión, C# elegiría el miembro propio del tipo.
        if o.t != m.decl && self.m.es_valor(&o.t) != Some(true) && matches!(o.t, Tipo::N(..) | Tipo::Mat(..) | Tipo::Cadena) && self.m.es_interfaz(&m.decl) {
            let corto = self.m.info(&o.t).is_some_and(|i| i.clase == Clase::Interfaz && !i.metodos.contains_key(&m.nombre)) && self.m.es_subtipo(&o.t, &m.decl) == Some(true) && !self.repetido(&o.t, m);
            if !corto && matches!(o.k, K::Hueco) {
                // El cambio de tipo va en el receptor de `?.`, no en mitad de la cadena.
                self.hueco = Some(m.decl.clone());
                return;
            }
            if !corto {
                let q = o.tomar();
                let q = if self.m.es_subtipo(&q.t, &m.decl) == Some(false) { return *o = self.cast_ref(q, &m.decl) } else { q };
                *o = Expr { k: K::CastCs(b(q), false), t: m.decl.clone() };
                return;
            }
        }
        let q = o.tomar();
        let era_caja = matches!(q.k, K::CastCs(..)) && q.t == Tipo::Objeto;
        *o = if era_caja && m.decl == Tipo::Objeto {
            q
        } else if era_caja {
            let K::CastCs(x, _) = q.k else { unreachable!() };
            Expr { k: K::CastCs(x, false), t: m.decl.clone() }
        } else {
            self.conv(q, &m.decl)
        };
    }

    /// Un miembro heredado al que tapa otro del tipo del receptor (`new`, o una sobrecarga más cercana que
    /// también admite los argumentos) solo se alcanza convirtiendo el receptor al tipo que lo declara.
    fn destapar(&mut self, m: &RefMetodo, virt: bool, args: &mut [Expr], grupo: bool) {
        let Some((o, resto)) = args.split_first_mut() else { return };
        if o.t == m.decl || !matches!(o.t, Tipo::N(..)) || self.m.es_valor(&o.t) != Some(false) || self.m.es_interfaz(&m.decl) {
            return;
        }
        // `base.M()`: lo escribe la emisión.
        let este = matches!(o.k, K::Var(v) if self.vars[v as usize].clase == ClaseVar::This);
        let directa = este && !virt;
        let de = if directa { self.m.supertipos(&o.t).and_then(|v| v.into_iter().next()) } else { Some(o.t.clone()) };
        let Some(de) = de else { return };
        let (n, corto) = (resto.len(), m.nombre.strip_prefix("get_").or(m.nombre.strip_prefix("set_")));
        let tapa = |i: &crate::api::InfoTipo, ta: &[Tipo]| {
            if i.campos.iter().any(|c| *c.nombre == *corto.unwrap_or(&m.nombre)) {
                return true;
            }
            i.metodos.get(&m.nombre).into_iter().flatten().any(|c| {
                let k = c.firma.params.len();
                let expandible = c.modos.last() == Some(&Modo::Params);
                let vale = k == n || (n < k && n + c.opcionales as usize >= k) || (expandible && n + 1 >= k);
                !self.m.redefine(c, ta, m) && !c.nombre.contains('.') && (grupo || vale && self.aplicable(c, ta, resto))
            })
        };
        if !self.m.tapado(&de, &m.decl, &tapa) {
            return;
        }
        if directa && self.m.info_metodo(m).is_none_or(|i| i.virtual_) {
            self.error.get_or_insert_with(|| "llamada no virtual a un método que tapa la clase base".into());
            return;
        }
        if matches!(o.k, K::Hueco) {
            self.hueco = Some(m.decl.clone());
            return;
        }
        let q = o.tomar();
        *o = Expr { k: K::CastCs(b(q), false), t: m.decl.clone() };
    }

    fn escalar(&self, t: &Tipo) -> bool {
        let s = self.m.subyacente(t);
        s.es_numero() || matches!(s, Tipo::Bool | Tipo::Char)
    }

    /// ¿Hereda la interfaz `t` ese nombre de más de una interfaz?
    fn repetido(&self, t: &Tipo, m: &RefMetodo) -> bool {
        let mut cola = vec![t.clone()];
        let mut i = 0;
        while i < cola.len() && i < 100 {
            if cola[i] != m.decl && self.m.info(&cola[i]).is_some_and(|x| x.metodos.contains_key(&m.nombre)) {
                return true;
            }
            for s in self.m.supertipos(&cola[i].clone()).into_iter().flatten() {
                if !cola.contains(&s) {
                    cola.push(s);
                }
            }
            i += 1;
        }
        false
    }

    /// En `x ?? y` uno de los dos lados ha de convertirse al otro: si no, se da el tipo a `x`.
    fn unir(&self, x: &mut Expr, y: &Expr, t: &Tipo) {
        let sub = |a: &Expr, c: &Expr| self.m.es_subtipo(&a.t, &c.t) == Some(true) || matches!(a.k, K::Nulo | K::LanzarE(_));
        if !matches!(t, Tipo::Desconocido) && self.m.es_valor(t) == Some(false) && !sub(x, y) && !sub(y, x) && x.t != *t && y.t != *t {
            self.fijar(x, t);
        }
    }

    /// Ajusta los argumentos desde `desde` y fuerza la sobrecarga correcta.
    fn args(&mut self, m: &Arc<RefMetodo>, args: &mut [Expr], desde: usize) {
        for (i, a) in args[desde..].iter_mut().enumerate() {
            let p = m.params.get(i).cloned().unwrap_or(Tipo::Desconocido);
            self.aj_a(a, &p);
        }
        let n = args.len() - desde;
        if n == 0 {
            return;
        }
        let exactos = |a: &[Expr], m: &RefMetodo| a.iter().zip(&m.params).all(|(a, p)| a.t == p.limpio() && !matches!(a.k, K::Nulo | K::Lambda(_)) && !literal_menor(a));
        if exactos(&args[desde..], m) {
            return;
        }
        let Some(rivales) = self.rivales(m, n) else {
            // No conocemos el tipo: se fija cada argumento que no coincida.
            for (i, a) in args[desde..].iter_mut().enumerate() {
                let p = m.params[i].limpio();
                if a.t != p && !matches!(a.k, K::Lambda(_) | K::Nuevo(..)) && !p.es_ref() {
                    self.fijar(a, &p);
                }
            }
            return;
        };
        let ap: Vec<&(InfoMetodo, Vec<Tipo>)> = rivales.iter().filter(|r| self.aplicable(&r.0, &r.1, &args[desde..])).collect();
        if ap.is_empty() {
            return;
        }
        // ¿Ganamos en todos los argumentos frente a cada rival?
        let gana = ap.iter().all(|r| {
            let mut mejor = false;
            for (i, a) in args[desde..].iter().enumerate() {
                let p = m.params[i].limpio();
                let q = r.0.firma.params.get(i.min(r.0.firma.params.len() - 1)).map(|x| x.sustituir(&r.1, &[]).limpio()).unwrap_or_default();
                if p == q {
                    continue;
                }
                if a.t == p && !matches!(a.k, K::Nulo) && !literal_menor(a) {
                    // Una lambda sin tipos vale para cualquier delegado con otros parámetros.
                    if matches!(a.k, K::Lambda(_)) && !self.mismos_params(&p, &q) {
                        return false;
                    }
                    mejor = true;
                    continue;
                }
                let generico = q.alguno(&mut |x| matches!(x, Tipo::MVar(_)));
                if !generico && self.m.es_subtipo(&p, &q) == Some(true) && self.m.es_subtipo(&q, &p) == Some(false) {
                    mejor = true;
                    continue;
                }
                return false;
            }
            mejor || r.0.firma.n_gen > m.firma.n_gen || r.0.firma.params.len() != m.params.len()
        });
        if gana {
            return;
        }
        for (i, a) in args[desde..].iter_mut().enumerate() {
            let p = m.params[i].limpio();
            let difiere = ap.iter().any(|r| r.0.firma.params.get(i).is_none_or(|x| x.sustituir(&r.1, &[]).limpio() != p));
            if difiere && (a.t != p || matches!(a.k, K::Nulo) || literal_menor(a) || matches!(a.k, K::Lambda(_))) && !p.es_ref() {
                self.fijar(a, &p);
            }
        }
    }

    /// ¿Tienen los dos delegados los mismos parámetros? (los genéricos por inferir se dan por iguales)
    fn mismos_params(&self, p: &Tipo, q: &Tipo) -> bool {
        let ps = |t: &Tipo| -> Option<Vec<Tipo>> {
            let i = self.m.info(t)?;
            let v = i.metodos.get("Invoke")?.first()?;
            Some(v.firma.params.iter().map(|x| x.sustituir(t.args(), &[]).limpio()).collect())
        };
        match (ps(p), ps(q)) {
            (Some(a), Some(c)) => a.len() == c.len() && a.iter().zip(&c).all(|(x, y)| x == y || y.alguno(&mut |z| matches!(z, Tipo::MVar(_)))),
            _ => true,
        }
    }

    fn fijar(&self, a: &mut Expr, p: &Tipo) {
        if p.alguno(&mut |x| es_anonimo(self.m, x)) || matches!(p, Tipo::Desconocido) {
            return;
        }
        if let K::CastCs(..) = a.k {
            if a.t == *p {
                return;
            }
        }
        *a = Expr { k: K::CastCs(b(a.tomar()), false), t: p.clone() };
    }

    /// Otros métodos del mismo nombre que admiten `n` argumentos. `None` si el tipo es desconocido.
    fn rivales(&self, m: &RefMetodo, n: usize) -> Option<Vec<(InfoMetodo, Vec<Tipo>)>> {
        let mut r = Vec::new();
        let mut x = m.decl.clone();
        if matches!(x, Tipo::Mat(..)) {
            return Some(r);
        }
        for prof in 0..40 {
            let Some(i) = self.m.info(&x) else { return if prof == 0 { None } else { Some(r) } };
            for c in i.metodos.get(&m.nombre).into_iter().flatten() {
                let k = c.firma.params.len();
                let expandible = c.modos.last() == Some(&Modo::Params);
                let vale = k == n || (n < k && n + c.opcionales as usize >= k) || (expandible && n + 1 >= k);
                let mismo = if prof == 0 { if m.def != 0 { c.fila == m.def } else { iguales(&c.firma, &m.firma) } } else { iguales(&c.firma.sustituir(x.args(), &[]), &m.firma.sustituir(m.decl.args(), &[])) };
                if vale && !mismo && !c.nombre.contains('.') || (vale && !mismo && &*m.nombre == ".ctor") {
                    r.push((c.clone(), x.args().to_vec()));
                }
            }
            if &*m.nombre == ".ctor" {
                break;
            }
            match &i.base {
                Some(z) => x = z.sustituir(x.args(), &[]),
                None => break,
            }
        }
        Some(r)
    }

    fn aplicable(&self, c: &InfoMetodo, targs: &[Tipo], args: &[Expr]) -> bool {
        let n = c.firma.params.len();
        args.iter().enumerate().all(|(i, a)| {
            let expandido = c.modos.last() == Some(&Modo::Params) && (i >= n - 1);
            let p = c.firma.params[i.min(n - 1)].sustituir(targs, &[]).limpio();
            if self.implicita(a, &p) {
                return true;
            }
            match (&p, expandido) {
                (Tipo::Mat(e, 0), true) => self.implicita(a, e),
                (Tipo::N(_, x), true) if x.len() == 1 => self.implicita(a, &x[0]),
                _ => false,
            }
        })
    }

    /// ¿Podría C# convertir implícitamente este argumento a `p`? Ante la duda, sí.
    fn implicita(&self, a: &Expr, p: &Tipo) -> bool {
        if a.t == *p || p.alguno(&mut |x| matches!(x, Tipo::MVar(_))) {
            // Con genéricos por inferir solo se descarta lo evidente.
            return match (p, &a.t) {
                (Tipo::Mat(..), t) => matches!(t, Tipo::Mat(..) | Tipo::Desconocido | Tipo::Nulo),
                (Tipo::N(n, x), Tipo::N(k, _)) if x.len() == 1 && n != k => {
                    let mut cola = vec![a.t.clone()];
                    let mut i = 0;
                    while i < cola.len() && i < 60 {
                        if cola[i].nom() == Some(n) {
                            return true;
                        }
                        match self.m.supertipos(&cola[i].clone()) {
                            Some(v) => cola.extend(v),
                            None => return true,
                        }
                        i += 1;
                    }
                    false
                }
                (Tipo::N(..), t) if t.es_numero() || *t == Tipo::Cadena && !p.es("System.Collections.Generic", "IEnumerable`1") => false,
                (Tipo::Ref(_), t) => t.es_ref(),
                (_, t) => !t.es_ref(),
            };
        }
        if p.es_ref() || a.t.es_ref() {
            return p.es_ref() == a.t.es_ref() && p == &a.t;
        }
        if let K::Lambda(l) = &a.k {
            return match self.m.info(p) {
                Some(i) if i.clase == Clase::Delegado => i.metodos.get("Invoke").and_then(|v| v.first()).is_none_or(|x| {
                    x.firma.params.len() == l.params.len() && (x.firma.ret == Tipo::Void) == (l.ret == Tipo::Void)
                }),
                Some(_) => p.es("System.Linq.Expressions", "Expression`1"),
                None => true,
            };
        }
        if matches!(a.k, K::Nulo) {
            return self.m.es_valor(p) != Some(true) || p.es("System", "Nullable`1");
        }
        let (x, y) = (self.m.subyacente(&a.t), p);
        if let K::Int(v) = a.k {
            if a.t == x && x.es_entero32() && x != Tipo::Bool && x != Tipo::Char && y.es_entero() && *y != Tipo::Bool && *y != Tipo::Char && cabe(v, y) {
                return true;
            }
            if v == 0 && self.m.es_enum(p) == Some(true) {
                return true;
            }
        }
        if y.es_numero() || *y == Tipo::Bool {
            return a.t == x && Self::ensancha(&x, y) || (a.t == Tipo::I4 || a.t == Tipo::I8) && y.es_flotante();
        }
        if let Tipo::N(n, z) = p {
            if n.es("System", "Nullable`1") && z.len() == 1 {
                return self.implicita(a, &z[0]);
            }
            // Conversiones definidas por el usuario (p. ej. a ReadOnlySpan<T>).
            if let Some(i) = self.m.info(p) {
                if i.metodos.get("op_Implicit").into_iter().flatten().any(|c| c.firma.ret.sustituir(z, &[]) == *p && c.firma.params.first().is_some_and(|q| {
                    let q = q.sustituir(z, &[]);
                    q == a.t || self.m.es_subtipo(&a.t, &q) == Some(true) || self.ensancha_(&a.t, &q)
                })) {
                    return true;
                }
            }
            if n.es("System", "ReadOnlySpan`1") && a.t == Tipo::Cadena {
                return z.first() == Some(&Tipo::Char);
            }
        }
        if let Some(i) = self.m.info(&a.t) {
            if i.metodos.get("op_Implicit").into_iter().flatten().any(|c| c.firma.ret.sustituir(a.t.args(), &[]) == *p) {
                return true;
            }
        }
        self.m.es_subtipo(&a.t, p) != Some(false)
    }
    fn ensancha_(&self, a: &Tipo, c: &Tipo) -> bool {
        Self::ensancha(a, c)
    }

    fn llamada(&mut self, e: &mut Expr) {
        let ti = e.t.clone();
        let K::Llamar { m, virt, args, forma, constr } = &mut e.k else { return };
        let m = m.clone();
        if let Some(r) = crate::expresiones::llamada_especial(self.m, &m, args, &ti) {
            *e = r;
            return self.aj(e);
        }
        let desde = m.con_this() as usize;
        if m.con_this() {
            if let Some(s) = constr {
                self.aj(&mut args[0]);
                // Miembro explícito de una estructura: solo se llega a él por la interfaz, sobre una copia en caja.
                if self.m.es_valor(s) == Some(true) && m.decl != Tipo::Objeto && self.m.info(s).is_some_and(|i| i.clase == Clase::Estructura && !i.metodos.contains_key(&m.nombre)) && self.m.info(&m.decl).is_some_and(|i| i.clase == Clase::Interfaz) {
                    if &*m.nombre != "Dispose" {
                        self.error.get_or_insert_with(|| "miembro explícito de una estructura llamado sin copiarla".into());
                    }
                    let o = args[0].tomar();
                    let o = crate::importar::lugar(self.m, o, None);
                    args[0] = Expr { k: K::CastCs(b(o), false), t: m.decl.clone() };
                    *constr = None;
                }
            } else {
                self.receptor(&m, &mut args[0]);
            }
        }
        self.args(&m, args, desde);
        if m.con_this() && constr.is_none() && &*m.nombre != ".ctor" {
            let v = *virt;
            self.destapar(&m, v, args, false);
        }
        let info = self.m.info_metodo(&m);
        // Método de extensión.
        if !m.con_this() && info.as_ref().is_some_and(|i| i.extension) && !args.is_empty() && self.como_extension(&m, &args[0]) {
            *forma |= 1;
        }
        if m.firma.n_gen > 0 && (m.gen_args.iter().any(|x| x.alguno(&mut |y| es_anonimo(self.m, y))) || self.inferible(&m, &args[desde..])) {
            *forma |= 2;
        }
        if self.inseguro_en(&m) {
            self.inseguro = true;
        }
        // Los métodos de Unsafe.As y similares ya son explícitos.
        e.t = ti;
    }

    fn inseguro_en(&self, m: &RefMetodo) -> bool {
        let mut p = |x: &Tipo| matches!(x, Tipo::Ptr(_) | Tipo::Func(_));
        m.ret.alguno(&mut p) || m.params.iter().any(|x| x.alguno(&mut p))
    }

    fn como_extension(&self, m: &RefMetodo, a: &Expr) -> bool {
        if matches!(a.k, K::Nulo | K::Int(_) | K::Lambda(_)) || matches!(a.t, Tipo::Desconocido | Tipo::Ptr(_)) || a.t.es_ref() {
            return false;
        }
        let p = m.params[0].limpio();
        if a.t != p && self.m.es_subtipo(&a.t, &p) != Some(true) {
            return false;
        }
        // Un método de instancia del mismo nombre tendría prioridad.
        let mut cola = vec![a.t.clone()];
        let mut i = 0;
        while i < cola.len() && i < 100 {
            let Some(inf) = self.m.info(&cola[i]) else {
                match &cola[i] {
                    Tipo::Mat(..) => {}
                    Tipo::Var(_) | Tipo::MVar(_) => {}
                    _ => return false,
                }
                i += 1;
                continue;
            };
            if inf.metodos.contains_key(&m.nombre) {
                return false;
            }
            let z = cola[i].clone();
            cola.extend(inf.base.iter().chain(&inf.interfaces).map(|x| x.sustituir(z.args(), &[])));
            i += 1;
        }
        let es = |n: &str| m.de("System.Linq", n);
        if es("Enumerable") {
            if a.t != p {
                let quer = tipo_ext("System.Linq", "IQueryable");
                if self.m.es_subtipo(&a.t, &quer) != Some(false) || a.t.es("System.Linq", "ParallelQuery`1") {
                    return false;
                }
            }
            if matches!(a.t, Tipo::Mat(..) | Tipo::Cadena) && api().buscar("System.MemoryExtensions").is_some_and(|i| i.metodos.contains_key(&m.nombre)) {
                return false;
            }
        }
        // Otra clase del propio módulo con una extensión del mismo nombre crearía ambigüedad.
        !crate::expresiones::extension_ambigua(self.m, m)
    }

    /// ¿Deduciría C# exactamente los mismos argumentos de tipo?
    fn inferible(&self, m: &RefMetodo, args: &[Expr]) -> bool {
        let n = m.gen_args.len();
        let mut visto = vec![false; n];
        // Como C#: primero los argumentos con tipo y después las lambdas cuyos parámetros ya se conocen.
        let (lambdas, firmes): (Vec<_>, Vec<_>) = m.firma.params.iter().zip(args).filter(|x| !matches!(x.1.k, K::Nulo | K::LanzarE(_))).partition(|x| matches!(x.1.k, K::Lambda(_)));
        for (p, a) in firmes.into_iter().chain(lambdas) {
            let p = p.sustituir(m.decl.args(), &[]).limpio();
            if matches!(p, Tipo::MVar(_)) && literal_menor(a) {
                return false;
            }
            if let K::Lambda(l) = &a.k {
                // Solo el tipo de retorno puede aportar información.
                let Some(i) = self.m.info(&p) else { continue };
                let Some(inv) = i.metodos.get("Invoke").and_then(|v| v.first()) else { continue };
                if inv.firma.params.iter().any(|x| x.sustituir(p.args(), &[]).alguno(&mut |y| matches!(y, Tipo::MVar(k) if !visto[*k as usize % n.max(1)]))) {
                    return false;
                }
                let r = inv.firma.ret.sustituir(p.args(), &[]);
                if let Tipo::MVar(k) = r {
                    let real = tipo_cuerpo(l);
                    if real.as_ref() == m.gen_args.get(k as usize) {
                        visto[k as usize] = true;
                    } else {
                        return false;
                    }
                }
                continue;
            }
            if !self.unificar(&p, &a.t, m, &mut visto, 0) {
                return false;
            }
        }
        visto.iter().all(|v| *v)
    }

    fn unificar(&self, p: &Tipo, a: &Tipo, m: &RefMetodo, visto: &mut [bool], prof: u32) -> bool {
        if prof > 30 {
            return false;
        }
        match (p, a) {
            (Tipo::MVar(k), _) => {
                let k = *k as usize;
                if m.gen_args.get(k) != Some(a) {
                    return false;
                }
                visto[k] = true;
                true
            }
            (Tipo::Mat(x, r), Tipo::Mat(y, s)) if r == s => self.unificar(x, y, m, visto, prof + 1),
            (Tipo::Ref(x), Tipo::Ref(y)) | (Tipo::Ptr(x), Tipo::Ptr(y)) => self.unificar(x, y, m, visto, prof + 1),
            (Tipo::N(n, x), _) if x.iter().any(|z| z.alguno(&mut |w| matches!(w, Tipo::MVar(_)))) => {
                // Se busca el supertipo de `a` con la misma definición; debe ser único.
                let mut cola = vec![a.clone()];
                let mut hallado: Option<Tipo> = None;
                let mut i = 0;
                while i < cola.len() && i < 100 {
                    let c = cola[i].clone();
                    i += 1;
                    if c.nom() == Some(n) {
                        if hallado.as_ref().is_some_and(|h| *h != c) {
                            return false;
                        }
                        hallado = Some(c);
                        continue;
                    }
                    match self.m.supertipos(&c) {
                        Some(v) => cola.extend(v),
                        None => return false,
                    }
                }
                let Some(h) = hallado else { return false };
                x.len() == h.args().len() && x.iter().zip(h.args()).all(|(x, y)| self.unificar(x, y, m, visto, prof + 1))
            }
            _ => true,
        }
    }

    /// Reglas por nodo, con los hijos ya ajustados.
    fn nodo(&mut self, k: K, ti: Tipo) -> Expr {
        match k {
            K::Bin(op, x, y, chk) => self.binaria(op, *x, *y, chk, &ti),
            K::Cmp(op, x, y, un) => self.comparar(op, *x, *y, un),
            K::Neg(x, c) => {
                let x = self.operando(*x, &ti);
                Expr { k: K::Neg(b(x), c), t: ti }
            }
            K::Compl(x) => {
                let x = if self.m.es_enum(&ti) == Some(true) { self.conv(*x, &ti) } else { self.operando(*x, &ti) };
                let x = if !matches!(ti, Tipo::I4) && x.t != ti { self.cast(x, &ti) } else { x };
                Expr { k: K::Compl(b(x)), t: ti }
            }
            K::Conv(x, chk, un) => self.convertir(*x, chk, un, ti),
            K::Largo(x) => Expr { k: K::Largo(x), t: Tipo::I4 },
            K::Caja(x) => {
                let x = if literal_menor(&x) { self.cast(*x.clone(), &x.t) } else { *x };
                Expr { k: K::CastCs(b(x), false), t: Tipo::Objeto }
            }
            K::Cast(x) if (x.t.es_numero() || matches!(x.t, Tipo::Ptr(_))) && (ti.es_numero() || matches!(ti, Tipo::Ptr(_))) => self.conv(*x, &ti),
            // Un entero que toma el tipo de su variable (enumerado, `bool`, `char`), nunca una caja.
            K::Cast(x) if self.escalar(&x.t) && self.escalar(&ti) => self.conv(*x, &ti),
            K::Cast(x) => {
                // isinst T; unbox.any T  →  x as T
                if let K::EsInst(o, t2) = &x.k {
                    if *t2 == ti && (ti.es("System", "Nullable`1") || matches!(ti, Tipo::Var(_) | Tipo::MVar(_))) {
                        return Expr { k: K::EsInst(o.clone(), ti.clone()), t: ti };
                    }
                }
                if x.t == ti && self.m.es_valor(&ti) == Some(false) {
                    return *x;
                }
                if let K::CastCs(q, _) = &x.k {
                    // (T)(object)valor: C# solo puede quitar la caja si la conversión directa significa lo mismo.
                    if x.t == Tipo::Objeto && q.t == ti {
                        return (**q).clone();
                    }
                }
                self.cast_ref(*x, &ti)
            }
            K::EsInst(x, t) => {
                let x = self.sin_caja(*x);
                if self.m.es_valor(&t) == Some(true) && !t.es("System", "Nullable`1") {
                    let nt = crate::expresiones::anulable(t);
                    let e = Expr { k: K::EsInst(b(x), nt.clone()), t: nt };
                    return Expr { k: K::CastCs(b(e), false), t: Tipo::Objeto };
                }
                if matches!(t, Tipo::Var(_) | Tipo::MVar(_)) && ti == Tipo::Objeto {
                    // Sin efectos en el operando: x is T ? x : null.
                    let mut o = &x;
                    while let K::CastCs(q, _) | K::Cast(q) = &o.k {
                        o = q;
                    }
                    if o.es_var().is_some() {
                        let x = if x.t == Tipo::Objeto { x } else { Expr { k: K::CastCs(b(x), false), t: Tipo::Objeto } };
                        let c = Expr { k: K::Es(b(x.clone()), t, None), t: Tipo::Bool };
                        return Expr { k: K::Cond(b(c), b(x), b(Expr::nulo())), t: ti };
                    }
                    self.falla("«isinst» sobre un parámetro genérico sin equivalente en C#");
                }
                Expr { k: K::EsInst(b(x), t), t: ti }
            }
            K::Desencajar(x) => {
                let Tipo::Ref(p) = ti.clone() else { unreachable!() };
                llamada_unsafe("Unbox", vec![(*p).clone()], vec![Tipo::Objeto], ti, vec![*x])
            }
            K::Deref(x) => {
                if let K::Llamar { m, args, .. } = &x.k {
                    // Leer lo que devuelve Unsafe.Unbox es simplemente desencajar.
                    if m.es("System.Runtime.CompilerServices", "Unsafe", "Unbox") && args.len() == 1 {
                        return self.cast_ref(args[0].clone(), &ti);
                    }
                }
                if matches!(x.t, Tipo::Ptr(_)) {
                    self.inseguro = true;
                    if matches!(&x.t, Tipo::Ptr(p) if **p == Tipo::Void) || !x.t.apuntado().is_some_and(|p| *p == ti) {
                        let x = self.conv(*x, &Tipo::Ptr(Arc::new(ti.clone())));
                        return Expr { k: K::Deref(b(x)), t: ti };
                    }
                } else if !x.t.es_ref() {
                    let x = self.conv(*x, &Tipo::Ptr(Arc::new(ti.clone())));
                    return Expr { k: K::Deref(b(x)), t: ti };
                }
                Expr { k: K::Deref(x), t: ti }
            }
            K::Campo(Some(o), f) if &*f.nombre == "FixedElementField" => {
                self.inseguro = true;
                Expr { k: K::Campo(Some(o), f), t: ti }
            }
            K::DirCampo(Some(o), f) if &*f.nombre == "FixedElementField" => {
                self.inseguro = true;
                Expr { k: K::DirCampo(Some(o), f), t: ti }
            }
            K::Campo(Some(o), f) => {
                let o = self.obj_campo(*o, &f.decl);
                Expr { k: K::Campo(Some(b(o)), f), t: ti }
            }
            K::DirCampo(Some(o), f) => {
                let o = self.obj_campo(*o, &f.decl);
                Expr { k: K::DirCampo(Some(b(o)), f), t: ti }
            }
            K::Elem(a, i) => {
                let i = i.into_iter().map(|x| self.indice(x)).collect();
                let te = match &a.t {
                    Tipo::Mat(e, _) => (**e).clone(),
                    _ => ti,
                };
                Expr { k: K::Elem(a, i), t: te }
            }
            K::DirElem(a, i) => {
                let i = i.into_iter().map(|x| self.indice(x)).collect();
                Expr { k: K::DirElem(a, i), t: ti }
            }
            K::NuevaMat(v) => {
                let v = v.into_iter().map(|x| self.indice(x)).collect();
                Expr { k: K::NuevaMat(v), t: ti }
            }
            K::AsigOp(op, l, v, c) => {
                let v = if matches!(op, Op::Izq | Op::Der) {
                    self.operando(*v, &Tipo::I4)
                } else if matches!(v.k, K::Int(_)) && self.m.subyacente(&l.t).es_entero() {
                    self.conv(*v, &l.t.clone())
                } else {
                    *v
                };
                Expr { k: K::AsigOp(op, l, b(v), c), t: ti }
            }
            K::LlamarPtr(f, p, args) => {
                self.inseguro = true;
                let ft = Tipo::Func(f.clone());
                let p = if p.t == ft { *p } else { self.cast(*p, &ft) };
                let args = args.into_iter().enumerate().map(|(i, a)| match f.params.get(i) {
                    Some(t) => self.conv(a, t),
                    None => a,
                }).collect();
                Expr { k: K::LlamarPtr(f, b(p), args), t: ti }
            }
            K::DirFunc(m, o) => {
                if o.is_some() {
                    self.falla("«ldvirtftn» fuera de un delegado");
                }
                self.inseguro = true;
                let f = Tipo::Func(Arc::new(Firma { ret: m.ret.clone(), params: m.params.clone(), ..m.firma.clone() }));
                Expr { k: K::DirFunc(m, None), t: f }
            }
            K::TokMetodo(m) => {
                if m.firma.n_gen > 0 {
                    self.falla("token de método genérico sin equivalente en C#");
                }
                Expr { k: K::TokMetodo(m), t: ti }
            }
            K::StackAlloc(x) => {
                self.inseguro = true;
                let x = self.conv(*x, &Tipo::I4);
                let p = Tipo::Ptr(Arc::new(Tipo::U1));
                Expr { k: K::StackAllocT(Tipo::U1, b(x), None), t: p }
            }
            K::Es(x, t, v) => {
                let x = self.sin_caja(*x);
                Expr { k: K::Es(b(x), t, v), t: ti }
            }
            K::TamDe(t) => {
                if !t.es_numero() && t != Tipo::Bool {
                    self.inseguro = true;
                    if matches!(t, Tipo::Ptr(_) | Tipo::Func(_)) {
                        self.inseguro = true;
                        return Expr { k: K::TamDe(t), t: Tipo::I4 };
                    }
                    return llamada_unsafe("SizeOf", vec![t], vec![], Tipo::I4, vec![]);
                }
                Expr { k: K::TamDe(t), t: ti }
            }
            K::Espera(x) => Expr { k: K::Espera(x), t: ti },
            k => Expr { k, t: ti },
        }
    }

    fn obj_campo(&mut self, o: Expr, decl: &Tipo) -> Expr {
        if o.t.es_ref() {
            return o;
        }
        if matches!(o.t, Tipo::Ptr(_) | Tipo::IntPtr | Tipo::UIntPtr) {
            self.inseguro = true;
            return self.conv(o, &Tipo::Ptr(Arc::new(decl.clone())));
        }
        if self.m.es_valor(decl) == Some(true) {
            return o;
        }
        if matches!(o.k, K::Nulo) {
            return Expr { k: K::CastCs(b(o), false), t: decl.clone() };
        }
        self.conv(o, decl)
    }

    fn indice(&mut self, e: Expr) -> Expr {
        let s = self.m.subyacente(&e.t);
        if s != e.t || matches!(s, Tipo::Bool | Tipo::N(..)) {
            return self.conv(e, &if s.tam() == Some(8) { Tipo::I8 } else { Tipo::I4 });
        }
        match (&e.k, &s) {
            (K::CastCs(x, _), Tipo::IntPtr | Tipo::I8) if matches!(x.t, Tipo::I4 | Tipo::I2 | Tipo::U2 | Tipo::U1 | Tipo::I1) => {
                let K::CastCs(x, _) = e.k else { unreachable!() };
                *x
            }
            (K::CastCs(x, _), Tipo::UIntPtr | Tipo::U8) if matches!(x.t, Tipo::U4 | Tipo::U2 | Tipo::U1) => {
                let K::CastCs(x, _) = e.k else { unreachable!() };
                *x
            }
            (_, Tipo::IntPtr) => self.cast(e, &Tipo::I8),
            (_, Tipo::UIntPtr) => self.cast(e, &Tipo::U8),
            _ => e,
        }
    }

    fn convertir(&mut self, x: Expr, chk: bool, un: bool, t: Tipo) -> Expr {
        let m = self.m;
        let s = m.subyacente(&x.t);
        if let Tipo::Ptr(_) | Tipo::Ref(_) | Tipo::Func(_) = t {
            return if x.t.es_ref() && !t.es_ref() { self.a_puntero(x, &t) } else { self.conv(x, &t) };
        }
        if s == Tipo::Bool {
            return self.conv(x, &t);
        }
        if let K::Int(v) = x.k {
            if s.es_entero() && t.es_entero() && !chk {
                let ext = match (&t, un) {
                    (Tipo::U8 | Tipo::UIntPtr, true) if s.tam().is_some_and(|n| n <= 4) => v as u32 as i64,
                    (Tipo::I8 | Tipo::IntPtr, _) if s == Tipo::U4 => v as i32 as i64,
                    _ => v,
                };
                let base = Expr { k: K::Int(ext), t: Tipo::I8 };
                return self.conv(base, &t);
            }
        }
        if !s.es_numero() && !matches!(s, Tipo::Ptr(_) | Tipo::Func(_)) {
            if x.t == t {
                return x;
            }
            if matches!(x.t, Tipo::N(..)) && m.es_valor(&x.t) == Some(true) && t.es_entero() {
                return self.cast(x, &t); // Enumerado externo desconocido.
            }
            return self.conv(x, &t);
        }
        if matches!(s, Tipo::Ptr(_) | Tipo::Func(_)) {
            self.inseguro = true;
            return self.cast(x, &t);
        }
        // Signo con el que el IL interpreta el origen.
        let origen = |us: bool| match (&s, us) {
            (Tipo::I8 | Tipo::U8, false) => Tipo::I8,
            (Tipo::I8 | Tipo::U8, true) => Tipo::U8,
            (Tipo::IntPtr | Tipo::UIntPtr, false) => Tipo::IntPtr,
            (Tipo::IntPtr | Tipo::UIntPtr, true) => Tipo::UIntPtr,
            (_, false) => Tipo::I4,
            (_, true) => Tipo::U4,
        };
        let mut x = x;
        if s.es_entero() {
            let peq_sin = s.tam().is_some_and(|n| n < 4) && s.sin_signo();
            let importa = chk || t.es_flotante() || (matches!(t, Tipo::I8 | Tipo::U8 | Tipo::IntPtr | Tipo::UIntPtr) && s.tam().is_some_and(|n| n <= 4));
            let o = origen(un);
            if importa && !peq_sin && s != o && !(o == Tipo::I4 && matches!(s, Tipo::I1 | Tipo::I2)) {
                x = self.cast(x, &o);
            }
        }
        if chk {
            let r = Expr { k: K::CastCs(b(x), true), t: t.clone() };
            return r;
        }
        if x.t == t {
            // Un flotante puede llevar más precisión en la pila; en .NET moderno no, así que sobra.
            return x;
        }
        self.cast(x, &t)
    }
}

/// Literal entero de un tipo más pequeño que int: C# lo leería como int.
pub fn literal_menor(e: &Expr) -> bool {
    matches!(e.k, K::Int(_)) && matches!(e.t, Tipo::I1 | Tipo::U1 | Tipo::I2 | Tipo::U2 | Tipo::IntPtr | Tipo::UIntPtr)
}

fn igual_ref(m: &Modulo, a: &Tipo, c: &Tipo) -> bool {
    m.es_valor(a) == Some(false) && m.es_valor(c) == Some(false)
}

pub fn es_anonimo(m: &Modulo, t: &Tipo) -> bool {
    let _ = m;
    matches!(t, Tipo::N(n, _) if n.def != 0 && n.nombre.starts_with("<>f__AnonymousType"))
}

/// Tipo de lo que devuelve el cuerpo de una lambda, si es único.
fn tipo_cuerpo(l: &Lambda) -> Option<Tipo> {
    let mut r: Option<Tipo> = None;
    let mut mal = false;
    fn ver(v: &[Sent], r: &mut Option<Tipo>, mal: &mut bool) {
        for s in v {
            if let Sent::Volver(Some(e)) = s {
                match r {
                    None => *r = Some(e.t.clone()),
                    Some(t) if *t != e.t => *mal = true,
                    _ => {}
                }
                if literal_menor(e) {
                    *mal = true;
                }
            }
            cada_lista(s, &mut |l| ver(l, r, mal));
        }
    }
    ver(&l.cuerpo, &mut r, &mut mal);
    if mal { None } else { r }
}
