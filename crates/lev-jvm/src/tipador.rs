//! Comprobación de tipos sobre el árbol final: calcula el tipo estático de cada expresión como lo haría javac,
//! añade las conversiones necesarias (también para elegir la sobrecarga correcta) y quita las que sobran.
use crate::ast::*;
use crate::azucar::{definiciones, ensancha};
use crate::ir::{KLl, OpBin, Rel};
use crate::modelo::*;
use crate::mundo::*;
use crate::ssa::Var;
use crate::tipos::*;
use std::collections::HashMap;
use std::sync::Arc;

/// Método auxiliar que lanza cualquier excepción sin que el compilador exija declararla.
pub const RELANZAR: &str = "relanzar$sinDeclarar";

pub struct Tip<'a> {
    pub mundo: &'a Mundo,
    pub vars: &'a mut Vec<Var>,
    /// Tipo propio con parámetros.
    pub este: Tipo,
    /// Clase actual y sus contenedoras, de dentro afuera.
    pub contexto: Vec<Nom>,
    /// Límites de las variables de tipo visibles.
    pub limites: HashMap<Nom, Tipo>,
    pub ret: Tipo,
    defs: HashMap<u32, u32>,
    /// Tipos devueltos por la lambda en curso.
    devueltos: Vec<Tipo>,
    /// Clases anónimas y supertipo con que se declaran sus variables (`true`: se usa algo propio y hace falta `var`).
    pub anonimas: HashMap<Nom, (Tipo, bool)>,
    /// Tipos de la cláusula `throws`.
    pub lanza: Vec<Tipo>,
    pub capt: Option<&'a crate::emisor::Capturas>,
    /// Parámetros de clase que fija el destino de `new C<>(…)`.
    fijos: Mapa,
    /// Argumentos pasados a métodos de clases ausentes sin poder comprobar la sobrecarga.
    pub dudas: usize,
    /// Tipos que capturan los `try` abiertos y variables de `catch` que se pueden relanzar tal cual.
    captan: Vec<Tipo>,
    /// Con las excepciones comprobadas que relanza cada una.
    de_catch: HashMap<u32, Vec<Tipo>>,
    /// Excepciones comprobadas que lanza el `try` (o el cuerpo) en curso.
    salen: Vec<Tipo>,
    /// Clase donde se escribe el método auxiliar para relanzar, si se permite usarlo.
    pub auxiliar: Option<Nom>,
    pub relanza: bool,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Comp {
    Si,
    No,
}

type Mapa = HashMap<Nom, Tipo>;

/// Marca en el mapa: la llamada se hizo sin genéricos y su resultado está borrado.
const CRUDO: &str = "\0crudo";

impl<'a> Tip<'a> {
    pub fn nuevo(mundo: &'a Mundo, vars: &'a mut Vec<Var>, este: Tipo, contexto: Vec<Nom>, limites: HashMap<Nom, Tipo>, ret: Tipo) -> Self {
        Tip { mundo, vars, este, contexto, limites, ret, defs: HashMap::new(), devueltos: vec![], anonimas: HashMap::new(), lanza: vec![], capt: None, fijos: Mapa::new(), dudas: 0, captan: vec![], de_catch: HashMap::new(), salen: vec![], auxiliar: None, relanza: false }
    }

    pub fn cuerpo(&mut self, v: &mut Vec<S>) {
        self.defs = definiciones(v);
        // `super(…)` y `this(…)` no pueden ir dentro de un `try`.
        let ini = v.iter().position(|s| matches!(s, S::Expr(E::Llamar(_, _, m, _)) if &*m.nombre == "<init>")).map_or(0, |i| i + 1);
        self.lista(&mut v[..ini]);
        self.salen.clear();
        self.lista(&mut v[ini..]);
        self.relanzar(v, ini);
    }

    fn comprobada(&self, t: &Tipo) -> bool {
        ["java/lang/RuntimeException", "java/lang/Error"].iter().all(|b| self.mundo.asignable(t, &Tipo::clase(b)) == Some(false))
    }
    /// ¿La recoge un `try` abierto o la declara el método?
    fn admitida(&self, t: &Tipo) -> bool {
        self.captan.iter().chain(&self.lanza).any(|x| self.mundo.asignable(t, &self.borrar(x)) != Some(false))
    }
    fn sale(&mut self, t: Tipo) {
        if !self.salen.contains(&t) {
            self.salen.push(t);
        }
    }
    /// Apunta las excepciones comprobadas que declara el método llamado.
    fn declaradas(&mut self, clase: &Tipo, nombre: &str, args: &[Tipo]) {
        let Some(n) = clase.nombre_clase() else { return };
        let Some(i) = self.mundo.metodos(n, nombre).0.into_iter().find(|x| x.desc.args == args) else { return };
        if i.firma.as_ref().is_some_and(|f| f.lanza.iter().any(|t| matches!(t, Tipo::Var(_)))) {
            return;
        }
        for t in i.lanza.iter().map(|t| Tipo::clase(t)) {
            if self.comprobada(&t) {
                self.sale(t);
            }
        }
    }
    fn con_auxiliar(&mut self, aux: &Nom, e: E) -> E {
        self.relanza = true;
        let th = Tipo::clase("java/lang/Throwable");
        let m = RefM { clase: Tipo::clase(aux), nombre: RELANZAR.into(), desc: "(Ljava/lang/Throwable;)Ljava/lang/Throwable;".into(), tipo: DescM { args: vec![th.clone()], ret: th }, interfaz: false };
        E::Llamar(KLl::Estatica, None, Arc::new(m), vec![e])
    }
    /// El bytecode puede llamar a métodos que lanzan excepciones comprobadas sin declararlas él (Kotlin no las comprueba):
    /// el cuerpo desde `ini` va en un `try` que las relanza tal cual.
    fn relanzar(&mut self, v: &mut Vec<S>, ini: usize) {
        let salen = std::mem::take(&mut self.salen);
        let Some(aux) = self.auxiliar.clone() else { return };
        let mut t: Vec<Nom> = salen.iter().filter(|t| !self.admitida(t)).filter_map(|t| t.nombre_clase().cloned()).collect();
        t.sort_unstable();
        let todas = t.clone();
        t.retain(|x| !todas.iter().any(|y| x != y && self.mundo.subclase(x, y) == Some(true)));
        if t.is_empty() {
            return;
        }
        let usado = |n: &str| self.vars.iter().any(|v| v.nombre.as_deref() == Some(n));
        let nombre = std::iter::once("sinDeclarar".to_string()).chain((2..).map(|i| format!("sinDeclarar{i}"))).find(|n| !usado(n)).unwrap_or_default();
        let x = self.vars.len() as u32;
        let tipo = Tipo::clase(if t.len() == 1 { &t[0] } else { "java/lang/Throwable" });
        self.vars.push(Var { nombre: Some(nombre.into()), tipo: tipo.clone(), declarado: Some(tipo), temp: false, param: None, este: false, inferida: false });
        let lanzar = S::Lanzar(self.con_auxiliar(&aux, E::Var(x)));
        let cuerpo = v.split_off(ini);
        v.push(S::Try(vec![], cuerpo, vec![Captura { tipos: t, var: Some(x), cuerpo: vec![lanzar] }], None));
    }

    // ---------------------------------------------------------------- tipos

    pub fn borrar(&self, t: &Tipo) -> Tipo {
        match t {
            Tipo::Var(_) | Tipo::Extiende(_) | Tipo::Comodin | Tipo::Super(_) => self.vista(t).borrado(),
            Tipo::Arreglo(e) => self.borrar(e).arreglo(),
            t => t.borrado(),
        }
    }
    /// Tipo cuyos miembros se ven a través de `t`.
    fn vista(&self, t: &Tipo) -> Tipo {
        let mut t = t.clone();
        for _ in 0..20 {
            t = match &t {
                Tipo::Var(v) => self.limites.get(v).cloned().unwrap_or_else(Tipo::objeto),
                Tipo::Extiende(e) => (**e).clone(),
                Tipo::Comodin | Tipo::Super(_) | Tipo::Desc => return Tipo::objeto(),
                _ => return t,
            };
        }
        Tipo::objeto()
    }
    /// Quita comodines del nivel superior (tras capturar).
    fn arriba(&self, t: Tipo) -> Tipo {
        match t {
            Tipo::Extiende(e) => (*e).clone(),
            Tipo::Comodin | Tipo::Super(_) => Tipo::objeto(),
            t => t,
        }
    }

    fn iguales(&self, a: &Tipo, b: &Tipo) -> bool {
        match (a, b) {
            (Tipo::Desc, _) | (_, Tipo::Desc) => true,
            (Tipo::Clase(x), Tipo::Clase(y)) => x.nombre == y.nombre && (x.args.len() == y.args.len() && x.args.iter().zip(&y.args).all(|(a, b)| self.iguales(a, b))),
            (Tipo::Arreglo(x), Tipo::Arreglo(y)) | (Tipo::Extiende(x), Tipo::Extiende(y)) | (Tipo::Super(x), Tipo::Super(y)) => self.iguales(x, y),
            _ => a == b,
        }
    }

    /// Compatibilidad entre tipos de referencia, con genéricos.
    fn compat(&self, de: &Tipo, a: &Tipo, prof: u32) -> Comp {
        use Comp::*;
        if prof > 12 || de == a || matches!(de, Tipo::Nulo | Tipo::Desc) || matches!(a, Tipo::Desc | Tipo::Comodin) || a.es_objeto() {
            return Si;
        }
        match a {
            Tipo::Extiende(x) => return self.compat(de, x, prof + 1),
            Tipo::Super(x) => return self.compat(de, x, prof + 1),
            Tipo::Var(v) => {
                let mut t = de.clone();
                for _ in 0..20 {
                    match &t {
                        Tipo::Var(w) if w == v => return Si,
                        Tipo::Var(w) => match self.limites.get(w) {
                            Some(l) => t = l.clone(),
                            None => return No,
                        },
                        Tipo::Extiende(x) => t = (**x).clone(),
                        _ => return No,
                    }
                }
                return No;
            }
            _ => {}
        }
        let d = self.vista(de);
        match (&d, a) {
            (Tipo::Arreglo(x), Tipo::Arreglo(y)) => {
                if x.es_prim() || y.es_prim() {
                    if x == y { Si } else { No }
                } else {
                    self.compat(x, y, prof + 1)
                }
            }
            (Tipo::Clase(dc), Tipo::Clase(ac)) => match self.mundo.como_super(&d, &ac.nombre) {
                None => match self.mundo.subclase(&dc.nombre, &ac.nombre) {
                    Some(false) => No,
                    None if &*dc.nombre == "java/lang/Object" => No,
                    _ => Si,
                },
                Some(Tipo::Clase(s)) => {
                    if ac.args.is_empty() || s.args.len() != ac.args.len() {
                        // Dentro de un argumento no vale la conversión no comprobada de un tipo crudo.
                        if prof > 0 && s.args.is_empty() && ac.args.iter().any(|a| !matches!(a, Tipo::Desc | Tipo::Comodin)) {
                            return No;
                        }
                        return Si;
                    }
                    let ok = s.args.iter().zip(&ac.args).all(|(x, y)| match y {
                        Tipo::Desc | Tipo::Comodin => true,
                        Tipo::Extiende(l) => match x {
                            Tipo::Comodin | Tipo::Super(_) => l.es_objeto(),
                            x => self.compat(x, l, prof + 1) == Si,
                        },
                        Tipo::Super(l) => match x {
                            Tipo::Desc => true,
                            Tipo::Super(x) => self.compat(l, x, prof + 1) == Si,
                            Tipo::Comodin | Tipo::Extiende(_) => false,
                            x => self.compat(l, x, prof + 1) == Si,
                        },
                        y => !matches!(x, Tipo::Comodin | Tipo::Extiende(_) | Tipo::Super(_)) && self.iguales(x, y),
                    });
                    if ok { Si } else { No }
                }
                _ => Si,
            },
            (Tipo::Arreglo(_), Tipo::Clase(c)) if matches!(&*c.nombre, "java/lang/Cloneable" | "java/io/Serializable") => Si,
            _ => No,
        }
    }

    /// Adapta `e`, de tipo estático `de`, a un contexto que pide `a`. En argumentos no hay estrechamiento de constantes.
    fn ajustar(&mut self, e: &mut E, de: &Tipo, a: &Tipo, arg: bool) {
        if de == a || matches!(a, Tipo::Desc | Tipo::Void) || *de == Tipo::Void {
            return;
        }
        // Las constantes de un condicional se adaptan en cada rama.
        if let E::Cond(_, x, y) = e {
            if a.es_prim() {
                let (tx, ty) = (self.tipo_simple(x), self.tipo_simple(y));
                if let (Some(tx), Some(ty)) = (tx, ty) {
                    self.ajustar(x, &tx, a, arg);
                    self.ajustar(y, &ty, a, arg);
                    if *a == Tipo::Bool || self.tipo_simple(x).as_ref() == Some(a) && self.tipo_simple(y).as_ref() == Some(a) {
                        return;
                    }
                }
            }
        }
        if a.es_prim() {
            let de = de.desencajar().unwrap_or_else(|| de.clone());
            if de == *a {
                return;
            }
            if *a == Tipo::Bool {
                match e {
                    E::Lit(Lit::Int(v)) => *e = E::bool(*v != 0),
                    _ if de.es_int() => {
                        let x = std::mem::replace(e, E::Este);
                        *e = E::Rel(Rel::No, false, b(x), b(E::int(0)));
                    }
                    _ if de.es_ref() => self.cast(e, &de, &Tipo::Bool),
                    _ => {}
                }
                return;
            }
            if de == Tipo::Bool {
                if let E::Lit(Lit::Bool(v)) = e {
                    *e = E::int(*v as i32);
                } else {
                    let x = std::mem::replace(e, E::Este);
                    *e = E::Cond(b(x), b(E::int(1)), b(E::int(0)));
                }
                return self.ajustar(e, &Tipo::Int, a, arg);
            }
            if let E::Lit(l) = e {
                let v = match l {
                    Lit::Int(v) => Some(*v),
                    Lit::Char(c) => Some(*c as i32),
                    _ => None,
                };
                if let Some(v) = v {
                    match a {
                        Tipo::Char if (0..=65535).contains(&v) => {
                            *l = Lit::Char(v as u16);
                            return;
                        }
                        Tipo::Int => {
                            *l = Lit::Int(v);
                            return;
                        }
                        Tipo::Long => {
                            *l = Lit::Long(v as i64);
                            return;
                        }
                        Tipo::Byte | Tipo::Short if !arg => {
                            let cabe = if *a == Tipo::Byte { i8::try_from(v).is_ok() } else { i16::try_from(v).is_ok() };
                            if cabe {
                                *l = Lit::Int(v);
                                return;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if de.es_num() && ensancha(&de, a) {
                return;
            }
            if de.es_num() {
                let x = std::mem::replace(e, E::Este);
                *e = E::Conv(de.clone(), a.clone(), b(x));
            } else if de.es_ref() {
                self.cast(e, &de, &a.encajado());
            }
            return;
        }
        if de.es_prim() {
            // Encajado implícito.
            let caja = Tipo::clase(de.caja().unwrap_or("java/lang/Object"));
            if self.compat(&caja, a, 0) == Comp::No {
                if let Some(p) = a.desencajar() {
                    return self.ajustar(e, de, &p, arg);
                }
            }
            return;
        }
        if self.compat(de, a, 0) == Comp::No {
            self.cast(e, de, a);
        }
    }

    fn cast(&mut self, e: &mut E, de: &Tipo, a: &Tipo) {
        let a = if a.tiene_desc() { self.borrar(a) } else { a.clone() };
        if let Tipo::Extiende(x) | Tipo::Super(x) = &a {
            let x = (**x).clone();
            return self.cast(e, de, &x);
        }
        if matches!(a, Tipo::Comodin) {
            return;
        }
        let x = std::mem::replace(e, E::Este);
        let (db, ab) = (self.borrar(de), self.borrar(&a));
        let (sube, baja) = (self.mundo.asignable(&db, &ab), self.mundo.asignable(&ab, &db));
        let interfaz = |t: &Tipo| t.nombre_clase().is_none_or(|n| self.mundo.es_interfaz(n) != Some(false));
        let directo = baja == Some(true) || sube == Some(true) || sube.is_none() || baja.is_none() || interfaz(&db) || interfaz(&ab);
        let generico = de.generico() && a.generico() && !matches!(a, Tipo::Var(_));
        // Dos parametrizaciones distintas de la misma interfaz solo se convierten pasando por el tipo crudo.
        let choca = |x: &Tipo, y: &Tipo| match y.nombre_clase() {
            Some(n) if y.generico() => self.mundo.como_super(x, n).is_some_and(|s| s.generico() && self.compat(x, y, 0) == Comp::No),
            _ => false,
        };
        let x = if !directo {
            E::Cast(Tipo::objeto(), b(x))
        } else if generico && a != ab || choca(de, &a) {
            E::Cast(ab, b(x))
        } else if choca(&a, de) {
            E::Cast(db, b(x))
        } else {
            x
        };
        *e = E::Cast(a, b(x));
    }

    /// Tipo de literales y otras expresiones cuyo tipo no depende del contexto.
    fn tipo_simple(&self, e: &E) -> Option<Tipo> {
        Some(match e {
            E::Lit(l) => tipo_lit(l),
            E::Var(v) => self.tipo_var(*v),
            E::Conv(_, a, _) => a.clone(),
            E::Rel(..) | E::Y(..) | E::O(..) | E::No(_) | E::Es(..) => Tipo::Bool,
            E::Bin(_, t, _, _) | E::Neg(t, _) if *t != Tipo::Int => t.clone(),
            E::Neg(..) | E::Longitud(_) => Tipo::Int,
            E::Bin(o, _, x, y) => {
                if matches!(o, OpBin::Y | OpBin::O | OpBin::Xor) && self.tipo_simple(x)? == Tipo::Bool && self.tipo_simple(y)? == Tipo::Bool { Tipo::Bool } else { Tipo::Int }
            }
            E::Campo(_, c) if c.tipo.es_prim() => c.tipo.clone(),
            E::Llamar(_, _, m, _) if m.tipo.ret.es_prim() => m.tipo.ret.clone(),
            E::Cond(_, x, y) => {
                let (x, y) = (self.tipo_simple(x)?, self.tipo_simple(y)?);
                if x == y { x } else { return None }
            }
            _ => return None,
        })
    }

    fn tipo_var(&self, v: u32) -> Tipo {
        let v = &self.vars[v as usize];
        v.declarado.clone().unwrap_or_else(|| v.tipo.clone())
    }

    fn a(&mut self, e: &mut E, t: &Tipo, arg: bool) {
        let de = self.ex(e, Some(t));
        // `Integer.valueOf(x)` donde ya se encaja solo.
        if !arg && t.es_ref() {
            if let Some(p) = self.caja_de(e) {
                let caja = Tipo::clase(p.caja().unwrap_or(""));
                if self.compat(&caja, t, 0) == Comp::Si && !matches!(t, Tipo::Var(_)) {
                    quitar_caja(e);
                    return;
                }
            }
        }
        if !arg && t.es_prim() {
            self.sin_desencajar(e, t);
            // Ensanchamiento implícito.
            if let E::Conv(x, y, z) = e {
                if y == t && ensancha(x, y) && self.tipo_simple(z).is_some_and(|w| w == *x || ensancha(&w, y)) {
                    let z = std::mem::replace(&mut **z, E::Este);
                    *e = z;
                    return;
                }
            }
        }
        self.ajustar(e, &de, t, arg);
    }

    /// `x.intValue()` → `x` si `x` es de tipo `Integer` y se va a usar como `int`.
    fn sin_desencajar(&mut self, e: &mut E, t: &Tipo) -> bool {
        if let E::Llamar(KLl::Virtual, Some(o), m, a) = e {
            if a.is_empty() && m.clase.desencajar().as_ref() == Some(&m.tipo.ret) && m.nombre.ends_with("Value") && (m.tipo.ret == *t || ensancha(&m.tipo.ret, t)) {
                let ok = match &**o {
                    E::Var(v) => self.tipo_var(*v) == m.clase,
                    E::Campo(_, c) => c.tipo == m.clase,
                    E::Cast(c, _) => *c == m.clase,
                    E::Llamar(_, _, k, _) => k.tipo.ret == m.clase,
                    _ => false,
                };
                if ok {
                    let o = std::mem::replace(&mut **o, E::Este);
                    *e = o;
                    return true;
                }
            }
        }
        false
    }

    /// Tipo primitivo encajado por `X.valueOf(p)`, si el argumento tiene exactamente ese tipo.
    fn caja_de(&self, e: &E) -> Option<Tipo> {
        let E::Llamar(KLl::Estatica, None, m, a) = e else { return None };
        let p = m.clase.desencajar()?;
        if &*m.nombre != "valueOf" || a.len() != 1 || m.tipo.args[0] != p || self.tipo_simple(&a[0])? != p {
            return None;
        }
        Some(p)
    }

    fn cond(&mut self, e: &mut E) {
        self.a(e, &Tipo::Bool, false);
    }

    // ---------------------------------------------------------------- expresiones

    fn ex(&mut self, e: &mut E, esp: Option<&Tipo>) -> Tipo {
        match e {
            E::Var(v) => self.tipo_var(*v),
            E::Este => self.este.clone(),
            E::EsteDe(n) => self.mundo.clase(n).map(|c| c.tipo_propio()).unwrap_or_else(|| Tipo::clase(n)),
            E::Lit(l) => {
                if let Lit::Clase(t) = l {
                    return Tipo::clase_args("java/lang/Class", vec![t.encajado()]);
                }
                tipo_lit(l)
            }
            E::Excepcion => Tipo::clase("java/lang/Throwable"),
            E::Campo(o, f) => {
                let f = f.clone();
                let mut base = Tipo::clase(&f.clase);
                if let Some(o) = o {
                    let t = self.ex(o, None);
                    base = self.receptor(o, t, &Tipo::clase(&f.clase), |m, c| m.campo(c, &f.nombre).map(|x| (x.0.nombre.clone(), x.1.acceso)));
                }
                if f.nombre.starts_with("val$") {
                    if let Some((_, Some(t))) = self.capt.and_then(|c| c.get(&(f.clase.clone(), f.nombre.clone()))) {
                        return t.clone();
                    }
                }
                match self.mundo.campo(&f.clase, &f.nombre) {
                    Some((c, i)) if i.desc == f.tipo && i.tipo != i.desc => {
                        if i.acceso & acc::STATIC != 0 {
                            return i.tipo;
                        }
                        let v = self.vista(&base);
                        self.miembro(&v, &c, &i.tipo, &f.tipo)
                    }
                    _ => f.tipo.clone(),
                }
            }
            E::Longitud(a) => {
                let t = self.ex(a, None);
                if !matches!(self.vista(&t), Tipo::Arreglo(_)) {
                    self.cast(a, &t, &Tipo::objeto().arreglo());
                }
                Tipo::Int
            }
            E::Ind(x, i) => {
                let t = self.ex(x, None);
                self.a(i, &Tipo::Int, true);
                match self.vista(&t) {
                    Tipo::Arreglo(e) => (*e).clone(),
                    _ => Tipo::Desc,
                }
            }
            E::Neg(t, x) => {
                let t = t.clone();
                self.a(x, &t, true);
                t
            }
            E::Bin(op, t, x, y) => {
                let (op, t) = (*op, t.clone());
                let mut tx = self.ex(x, None);
                let mut ty = self.ex(y, None);
                if self.sin_desencajar(x, &t) {
                    tx = tx.desencajar().unwrap_or(tx);
                }
                if self.sin_desencajar(y, &t) {
                    ty = ty.desencajar().unwrap_or(ty);
                }
                if matches!(op, OpBin::Y | OpBin::O | OpBin::Xor) && t == Tipo::Int && (tx == Tipo::Bool || ty == Tipo::Bool) {
                    let uno = |e: &E, t: &Tipo| *t == Tipo::Bool || matches!(e, E::Lit(Lit::Int(0 | 1)));
                    if uno(x, &tx) && uno(y, &ty) {
                        self.ajustar(x, &tx, &Tipo::Bool, true);
                        self.ajustar(y, &ty, &Tipo::Bool, true);
                        return Tipo::Bool;
                    }
                }
                let desp = matches!(op, OpBin::Shl | OpBin::Shr | OpBin::Ushr);
                self.operando(x, &tx, &t);
                if desp {
                    self.operando(y, &ty, &Tipo::Int);
                } else {
                    self.operando(y, &ty, &t);
                    // Basta con que un operando tenga el tipo ancho.
                    if t != Tipo::Int {
                        let (sx, sy) = (self.tipo_simple(x), self.tipo_simple(y));
                        if sx.as_ref() == Some(&t) && !matches!(**x, E::Conv(..)) || matches!(**x, E::Conv(..)) && false {
                            quitar_ensanche(y, &t);
                        } else if sy.as_ref() == Some(&t) && !matches!(**y, E::Conv(..)) {
                            quitar_ensanche(x, &t);
                        }
                    }
                }
                t
            }
            E::Cmp(t, n, x, y) => {
                let (t, n) = (t.clone(), *n);
                self.a(x, &t, true);
                self.a(y, &t, true);
                let (x, y) = (x.clone(), y.clone());
                *e = if t == Tipo::Long {
                    let m = RefM { clase: Tipo::clase("java/lang/Long"), nombre: "compare".into(), desc: "(JJ)I".into(), tipo: DescM { args: vec![Tipo::Long, Tipo::Long], ret: Tipo::Int }, interfaz: false };
                    E::Llamar(KLl::Estatica, None, Arc::new(m), vec![*x, *y])
                } else {
                    // Con NaN todas las comparaciones fallan y queda el último valor.
                    let (r, v) = if n < 0 { (Rel::Ma, 1) } else { (Rel::Me, -1) };
                    E::Cond(b(E::Rel(r, true, x.clone(), y.clone())), b(E::int(v)), b(E::Cond(b(E::Rel(Rel::Ig, true, x, y)), b(E::int(0)), b(E::int(-v)))))
                };
                Tipo::Int
            }
            E::Rel(..) => {
                self.relacion(e);
                Tipo::Bool
            }
            E::Y(x, y) | E::O(x, y) => {
                self.cond(x);
                self.cond(y);
                Tipo::Bool
            }
            E::No(x) => {
                self.cond(x);
                if let E::Rel(r, fl, p, q) = &mut **x {
                    if !*fl || matches!(r, Rel::Ig | Rel::No) {
                        *e = E::Rel(r.negar(), *fl, p.clone(), q.clone());
                    }
                } else if let E::No(y) = &mut **x {
                    *e = (**y).clone();
                }
                Tipo::Bool
            }
            E::Conv(de, a, x) => {
                let (de, a) = (de.clone(), a.clone());
                if a.es_ref() || a == Tipo::Bool || de == a {
                    // Aserción de tipo.
                    let t = self.ex(x, Some(&a));
                    if t == a || a.es_ref() && self.compat(&t, &a, 0) == Comp::Si && t != Tipo::Nulo {
                        let x = std::mem::replace(&mut **x, E::Este);
                        *e = x;
                        return t;
                    }
                    let mut y = std::mem::replace(&mut **x, E::Este);
                    if a.es_num() && matches!(y, E::Lit(_)) && !matches!(a, Tipo::Byte | Tipo::Short) || a == Tipo::Bool || a.es_ref() || t == Tipo::Bool {
                        self.ajustar(&mut y, &t, &a, true);
                        *e = y;
                        if self.tipo_simple(e).as_ref() == Some(&a) || a.es_ref() || a == Tipo::Bool {
                            return a;
                        }
                        let z = std::mem::replace(e, E::Este);
                        *e = E::Conv(a.clone(), a.clone(), b(z));
                    } else {
                        *e = E::Conv(a.clone(), a.clone(), b(y));
                    }
                    return a;
                }
                let t = self.ex(x, None);
                if t == Tipo::Bool {
                    self.ajustar(x, &t, &Tipo::Int, true);
                } else if t.es_ref() {
                    self.ajustar(x, &t, &de, true);
                } else if t.es_num() && t != de && !ensancha(&t, &de) {
                    let y = std::mem::replace(&mut **x, E::Este);
                    **x = E::Conv(t.clone(), de.clone(), b(y));
                }
                if t == a {
                    // (int) de un int: nada que hacer.
                    let y = std::mem::replace(&mut **x, E::Este);
                    *e = y;
                    return a;
                }
                match (&**x, &a) {
                    (E::Lit(Lit::Int(v)), Tipo::Long) => *e = E::Lit(Lit::Long(*v as i64)),
                    (E::Lit(Lit::Int(v)), Tipo::Char) if (0..=65535).contains(v) => *e = E::Lit(Lit::Char(*v as u16)),
                    _ => {}
                }
                a
            }
            E::Cast(t, x) => {
                let t = t.clone();
                let tx = self.ex(x, None);
                if tx.es_prim() {
                    // Conversión sobre un valor encajado implícitamente.
                    self.ajustar(x, &tx, &t, true);
                    return t;
                }
                let bx = self.borrar(&tx);
                if tx != Tipo::Nulo && !matches!(**x, E::Lambda(_)) && self.mundo.asignable(&bx, &t) == Some(true) && !self.cast_util(x) {
                    let x = std::mem::replace(&mut **x, E::Este);
                    *e = x;
                    return tx;
                }
                // Con un destino genérico de la misma clase, la conversión lo conserva.
                let destino = match esp {
                    Some(w @ (Tipo::Clase(_) | Tipo::Arreglo(_))) if w.generico() && !w.tiene_desc() && w.borrado() == t => Some(w.clone()),
                    _ => None,
                };
                if let Some(w) = destino {
                    let mut y = std::mem::replace(&mut **x, E::Este);
                    self.cast(&mut y, &tx, &w);
                    *e = y;
                    return w;
                }
                // Convertir desde un tipo ajeno exige pasar por Object.
                let mut y = std::mem::replace(&mut **x, E::Este);
                let inferido = self.baja_generica(&tx, &t);
                self.cast(&mut y, &tx, &t);
                *e = y;
                inferido.unwrap_or(t)
            }
            E::Es(x, p) => {
                let t = self.ex(x, None);
                let d = match p {
                    Patron::Tipo(t) | Patron::Var(t, _) => t.clone(),
                };
                let tb = self.borrar(&t);
                if self.mundo.asignable(&tb, &d) == Some(false) && self.mundo.asignable(&d, &tb) == Some(false) {
                    let y = std::mem::replace(&mut **x, E::Este);
                    **x = E::Cast(Tipo::objeto(), b(y));
                }
                Tipo::Bool
            }
            E::Cond(c, x, y) => {
                self.cond(c);
                let tx = self.ex(x, esp);
                let ty = self.ex(y, esp);
                if tx == ty {
                    return tx;
                }
                if tx == Tipo::Bool && matches!(**y, E::Lit(Lit::Int(0 | 1))) {
                    self.ajustar(y, &ty, &Tipo::Bool, false);
                    return Tipo::Bool;
                }
                if ty == Tipo::Bool && matches!(**x, E::Lit(Lit::Int(0 | 1))) {
                    self.ajustar(x, &tx, &Tipo::Bool, false);
                    return Tipo::Bool;
                }
                if tx.es_prim() && ty.es_prim() {
                    if let Some(p) = esp.filter(|p| p.es_prim()) {
                        self.ajustar(x, &tx, p, true);
                        self.ajustar(y, &ty, p, true);
                        return p.clone();
                    }
                    let t = if tx.es_int() && ty.es_int() { Tipo::Int } else if ensancha(&tx, &ty) { ty.clone() } else { tx.clone() };
                    for (z, tz) in [(x, &tx), (y, &ty)] {
                        self.ajustar(z, tz, &t, true);
                        if tz.es_int() && *tz != Tipo::Int && t == Tipo::Int && !matches!(**z, E::Lit(_)) {
                            let w = std::mem::replace(&mut **z, E::Este);
                            **z = E::Conv(Tipo::Int, Tipo::Int, b(w));
                        }
                    }
                    return t;
                }
                // Dos cajas distintas se desencajarían y promocionarían.
                let caja = |t: &Tipo| t.es_prim() || t.desencajar().is_some();
                if caja(&tx) && caja(&ty) {
                    let w = esp.filter(|t| t.es_ref() && !caja(t) && !t.tiene_desc() && !matches!(t, Tipo::Var(_))).cloned().unwrap_or_else(Tipo::objeto);
                    let z = std::mem::replace(&mut **x, E::Este);
                    **x = E::Cast(w.clone(), b(z));
                    return w;
                }
                if tx == Tipo::Nulo {
                    return ty;
                }
                if ty == Tipo::Nulo {
                    return tx;
                }
                if let Some(t) = esp.filter(|t| t.es_ref() && !t.es_objeto() && !matches!(t, Tipo::Desc)) {
                    self.ajustar(x, &tx, t, false);
                    self.ajustar(y, &ty, t, false);
                    return t.clone();
                }
                if self.compat(&tx, &ty, 0) == Comp::Si {
                    return ty;
                }
                if self.compat(&ty, &tx, 0) == Comp::Si {
                    return tx;
                }
                self.mundo.union(&self.borrar(&tx), &self.borrar(&ty))
            }
            E::Asig(l, r) => {
                let t = self.ex(l, None);
                if let (E::Var(v), true) = (&**l, matches!(**r, E::ArrLit(..))) {
                    let _ = v;
                }
                self.a(r, &t, false);
                t
            }
            E::AsigOp(op, l, r) => {
                let t = self.ex(l, None);
                let tr = self.ex(r, None);
                if t == Tipo::Bool {
                    self.ajustar(r, &tr, &Tipo::Bool, true);
                } else if t.es_prim() {
                    if tr == Tipo::Bool {
                        self.ajustar(r, &tr, &Tipo::Int, true);
                    }
                    // Con el mismo rango de tipo la conversión explícita sobra.
                    if !matches!(op, OpBin::Shl | OpBin::Shr | OpBin::Ushr) {
                        if let E::Conv(x, y, z) = &mut **r {
                            if *y == t && ensancha(x, y) && !matches!(**z, E::Lit(_)) {
                                let z = std::mem::replace(&mut **z, E::Este);
                                **r = z;
                            }
                        }
                    }
                }
                t
            }
            E::Inc(_, _, l) => self.ex(l, None),
            E::Concat(v) => {
                for p in v.iter_mut() {
                    let t = self.ex(p, None);
                    if t == Tipo::Nulo {
                        *p = E::Lit(Lit::Cadena("null".encode_utf16().collect::<Vec<_>>().into()));
                    } else if t.elem() == Some(&Tipo::Char) {
                        self.cast(p, &t, &Tipo::objeto());
                    }
                }
                Tipo::cadena()
            }
            E::NuevoArr(t, d) => {
                let t = t.clone();
                d.iter_mut().for_each(|x| self.a(x, &Tipo::Int, true));
                t
            }
            E::ArrLit(t, n, v) => {
                let t = t.clone();
                let el = t.elem().cloned().unwrap_or(Tipo::Desc);
                while v.len() < *n as usize {
                    v.push(crate::lineal::defecto(&el));
                }
                v.iter_mut().for_each(|x| self.a(x, &el, false));
                t
            }
            E::Llamar(..) => self.llamada(e, esp),
            E::Nuevo(m, v) => {
                let m = m.clone();
                self.declaradas(&m.clase, "<init>", &m.tipo.args);
                let c = self.mundo.metodos(m.clase.nombre_clase().map(|s| &**s).unwrap_or(""), "<init>").0;
                self.construir(&m.clase, &m.tipo.args, v, c, esp)
            }
            E::Crear(c) => {
                if let Some(o) = &mut c.externo {
                    self.ex(o, None);
                }
                c.capt.iter_mut().for_each(|x| {
                    self.ex(&mut x.1, None);
                });
                let (m, tipos) = (c.m.clone(), c.tipos.clone());
                self.declaradas(&m.clase, "<init>", &m.tipo.args);
                let n = m.clase.nombre_clase().cloned().unwrap_or_else(|| "".into());
                let mut cands: Vec<Arc<InfoMetodo>> = vec![];
                // Constructores vistos sin los parámetros sintéticos.
                let fuera = m.tipo.args.len() - tipos.len();
                for k in self.mundo.metodos(&n, "<init>").0 {
                    if k.desc.args.len() < fuera || k.es(acc::SYNTHETIC) || k.desc.args[..fuera] != m.tipo.args[..fuera] {
                        continue;
                    }
                    let quita = |v: &[Tipo]| -> Vec<Tipo> { if v.len() == k.desc.args.len() { v[fuera..].to_vec() } else { v.to_vec() } };
                    cands.push(Arc::new(InfoMetodo {
                        nombre: k.nombre.clone(),
                        clase: k.clase.clone(),
                        desc: DescM { args: quita(&k.desc.args), ret: Tipo::Void },
                        firma: k.firma.as_ref().map(|f| FirmaMetodo { args: quita(&f.args), ..f.clone() }),
                        acceso: k.acceso,
                        lanza: vec![],
                        jdk: k.jdk,
                    }));
                }
                let t = self.construir(&m.clase, &tipos, &mut c.args, cands, esp);
                self.argumentos_anonima(&n, &tipos, &mut c.args);
                t
            }
            E::Lambda(_) => self.lambda(e, esp),
            E::Switch(s) => {
                let t = self.ex(&mut s.sel, None);
                self.etiquetas(&mut s.casos, &t);
                let tipo = match esp {
                    Some(t) if !matches!(t, Tipo::Desc | Tipo::Var(_)) => t.clone(),
                    _ => s.tipo.clone(),
                };
                let (ret, dev) = (std::mem::replace(&mut self.ret, tipo.clone()), std::mem::take(&mut self.devueltos));
                for c in &mut s.casos {
                    self.lista(&mut c.cuerpo);
                }
                self.ret = ret;
                self.devueltos = dev;
                tipo
            }
            E::Din(..) | E::ConstDin(_) | E::ConstAsa(_) => Tipo::Desc,
        }
    }

    /// `new Base<Integer>(x) { … }`: el compilador comprueba los argumentos con el constructor de `Base<Integer>`.
    fn argumentos_anonima(&mut self, n: &Nom, tipos: &[Tipo], v: &mut [E]) {
        let Some((sup, _)) = self.anonimas.get(n).cloned() else { return };
        let Tipo::Clase(tc) = &sup else { return };
        let Some(i) = self.mundo.clase(&tc.nombre).filter(|i| !tc.args.is_empty() && i.params.len() == tc.args.len()) else { return };
        let ctor = i.metodos.get("<init>").into_iter().flatten().find(|m| m.desc.args == tipos).cloned();
        let Some(f) = ctor.as_ref().and_then(|m| m.firma.as_ref()).filter(|f| f.args.len() == v.len()) else { return };
        for (e, p) in v.iter_mut().zip(&f.args) {
            if let Tipo::Var(_) = p {
                let t = self.miembro(&sup, &i, p, &p.borrado());
                let de = self.tipo_sin_tocar(e);
                self.ajustar(e, &de, &t, true);
            }
        }
    }

    /// ¿La conversión cambia el significado aunque sea a un supertipo? (p. ej. para comparar o concatenar)
    fn cast_util(&self, _: &E) -> bool {
        false
    }

    /// `(ArrayList) List<String>` → `ArrayList<String>` si los parámetros se corresponden uno a uno.
    fn baja_generica(&self, de: &Tipo, a: &Tipo) -> Option<Tipo> {
        let _ = (de, a);
        None
    }

    fn operando(&mut self, e: &mut E, de: &Tipo, t: &Tipo) {
        if *de == Tipo::Char && *t == Tipo::Int || de.es_int() && *de != Tipo::Bool && *t == Tipo::Int {
            // Un literal de carácter en aritmética se lee mejor como número salvo junto a otro char.
            return;
        }
        self.ajustar(e, de, t, true);
    }

    fn relacion(&mut self, e: &mut E) {
        let E::Rel(r, _, x, y) = e else { return };
        let mut tx = self.ex(x, None);
        let mut ty = self.ex(y, None);
        // Booleano frente a 0/1.
        for k in 0..2 {
            let (p, tp, q) = if k == 0 { (&*x, &tx, &*y) } else { (&*y, &ty, &*x) };
            if *tp == Tipo::Bool && matches!(r, Rel::Ig | Rel::No) {
                let v = match **q {
                    E::Lit(Lit::Int(v)) => v != 0,
                    E::Lit(Lit::Bool(v)) => v,
                    _ => continue,
                };
                let p = (**p).clone();
                *e = if v == (*r == Rel::Ig) { p } else { negar_simple(p) };
                return;
            }
        }
        if tx == Tipo::Bool && ty == Tipo::Bool {
            return;
        }
        if tx.es_prim() || ty.es_prim() {
            for (z, t, otro) in [(&mut *x, &mut tx, ty.clone()), (&mut *y, &mut ty, Tipo::Desc)] {
                if otro.es_prim() {
                    let p = if let E::Llamar(_, _, m, _) = &**z { m.tipo.ret.clone() } else { Tipo::Void };
                    if p.es_prim() && self.sin_desencajar(z, &p) {
                        *t = p;
                    }
                }
            }
            if tx == Tipo::Bool {
                self.ajustar(x, &tx, &Tipo::Int, true);
            }
            if ty == Tipo::Bool {
                self.ajustar(y, &ty, &Tipo::Int, true);
            }
            // Un char comparado con una constante.
            for (t, z) in [(&tx, &mut *y), (&ty, &mut *x)] {
                if *t == Tipo::Char {
                    if let E::Lit(Lit::Int(v)) = **z {
                        if (32..127).contains(&v) || matches!(v, 9 | 10 | 13) || (0xa1..0xd800).contains(&v) {
                            **z = E::Lit(Lit::Char(v as u16));
                        }
                    }
                }
            }
            let ancho = |t: &Tipo| matches!(t, Tipo::Long | Tipo::Float | Tipo::Double);
            if ancho(&ty) && !matches!(**y, E::Conv(..)) && self.tipo_simple(y).is_some() {
                quitar_ensanche(x, &ty);
            } else if ancho(&tx) && !matches!(**x, E::Conv(..)) && self.tipo_simple(x).is_some() {
                quitar_ensanche(y, &tx);
            }
            return;
        }
        if tx == Tipo::Nulo || ty == Tipo::Nulo {
            return;
        }
        let (bx, by) = (self.borrar(&tx), self.borrar(&ty));
        let sin_relacion = self.mundo.asignable(&bx, &by) == Some(false) && self.mundo.asignable(&by, &bx) == Some(false);
        if sin_relacion || self.compat(&tx, &ty, 0) == Comp::No && self.compat(&ty, &tx, 0) == Comp::No {
            let z = std::mem::replace(&mut **x, E::Este);
            **x = E::Cast(Tipo::objeto(), b(z));
        }
    }

    /// Comprueba que el miembro se vea desde el tipo estático del receptor; si no, convierte.
    fn receptor(&mut self, o: &mut E, t: Tipo, clase: &Tipo, busca: impl Fn(&Mundo, &str) -> Option<(Nom, u32)>) -> Tipo {
        if matches!(clase, Tipo::Arreglo(_)) {
            if !matches!(self.vista(&t), Tipo::Arreglo(_)) {
                self.cast(o, &t, clase);
                return clase.clone();
            }
            return t;
        }
        if t.es_prim() {
            let mut p = std::mem::replace(o, E::Este);
            p = E::Cast(t.encajado(), b(p));
            *o = p;
            return clase.clone();
        }
        let v = self.vista(&t);
        if matches!(v, Tipo::Arreglo(_)) && clase.es_objeto() {
            return t;
        }
        let Some(n) = clase.nombre_clase() else { return t };
        let Some(vn) = v.nombre_clase() else {
            self.cast(o, &t, clase);
            return clase.clone();
        };
        let ok = match self.mundo.subclase(vn, n) {
            Some(true) => match busca(self.mundo, n).map(|(d, a)| {
                // Tampoco se hereda lo que es del paquete en otro paquete.
                let paq = |n: &str| n.rfind('/').map(|i| n[..i].to_string());
                let oculto = a & acc::PRIVATE != 0 || a & (acc::PUBLIC | acc::PROTECTED) == 0 && paq(&d) != paq(vn);
                (d, oculto)
            }) {
                // Un miembro privado no se hereda.
                Some((d, true)) => d == *vn && !matches!(t, Tipo::Var(_)),
                Some((d, false)) => busca(self.mundo, vn).is_none_or(|x| x.0 == d || self.mundo.subclase(&x.0, &d) == Some(true)),
                None => true,
            },
            Some(false) => false,
            None => &**vn != "java/lang/Object",
        };
        let privado = busca(self.mundo, n).is_some_and(|x| x.1 & acc::PRIVATE != 0 && x.0 != *vn);
        if ok || !privado && matches!(o, E::Este | E::EsteDe(_)) && self.mundo.subclase(vn, n) != Some(false) {
            return t;
        }
        self.cast(o, &t, clase);
        clase.clone()
    }

    /// Tipo de un miembro declarado en `c` visto desde `base`.
    fn miembro(&self, base: &Tipo, c: &InfoClase, t: &Tipo, borrado: &Tipo) -> Tipo {
        let mapa = self.mapa_clase(base, c);
        // Los miembros de un tipo crudo pierden todos los genéricos.
        if !t.tiene_var() && (mapa.is_some() || self.mundo.como_super(base, &c.nombre).is_none()) {
            return t.clone();
        }
        match mapa {
            Some(m) => self.arriba(t.sustituir(&|n| Some(m.get(n).cloned().unwrap_or(Tipo::Desc)))),
            None => borrado.clone(),
        }
        .o_borrado(borrado)
    }

    /// Argumentos de los parámetros de `c` según el tipo `base`; `None` si es un tipo crudo.
    fn mapa_clase(&self, base: &Tipo, c: &InfoClase) -> Option<Mapa> {
        let s = self.mundo.como_super(base, &c.nombre)?;
        let mut m = Mapa::new();
        let mut t = Some(s);
        let mut info = self.mundo.clase(&c.nombre);
        for _ in 0..20 {
            let (Some(Tipo::Clase(tc)), Some(i)) = (&t, &info) else { break };
            if tc.args.len() != i.params.len() {
                return None;
            }
            for (p, a) in i.params.iter().zip(&tc.args) {
                m.entry(p.nombre.clone()).or_insert_with(|| match a {
                    Tipo::Comodin => p.limites.first().filter(|l| !l.tiene_var() && !l.es_objeto()).map(|l| Tipo::Extiende(Arc::new(l.clone()))).unwrap_or(Tipo::Comodin),
                    a => a.clone(),
                });
            }
            if i.estatica {
                break;
            }
            // Contenedor implícito: el del propio contexto.
            let e = i.externa.as_ref().and_then(|e| self.mundo.clase(&e.0));
            let te = tc.externo.clone().or_else(|| e.as_ref().filter(|e| self.contexto.contains(&e.nombre)).map(|e| e.tipo_propio()));
            t = te;
            info = e;
        }
        Some(m)
    }

    // ---------------------------------------------------------------- llamadas

    fn unificar(&self, p: &Tipo, a: &Tipo, vs: &[ParamTipo], m: &mut Mapa, prof: u32) {
        if prof > 12 {
            return;
        }
        match p {
            Tipo::Var(v) if vs.iter().any(|x| x.nombre == *v) => {
                let a = match a {
                    Tipo::Desc | Tipo::Nulo | Tipo::Void | Tipo::Comodin | Tipo::Super(_) => return,
                    Tipo::Extiende(x) => (**x).clone(),
                    a => a.encajado(),
                };
                match m.get(v) {
                    None => {
                        m.insert(v.clone(), a);
                    }
                    Some(x) if *x == a => {}
                    Some(x) if x.tiene_desc() && !a.tiene_desc() && self.borrar(x) == self.borrar(&a) => {
                        m.insert(v.clone(), a);
                    }
                    Some(x) => {
                        if self.compat(x, &a, 0) == Comp::Si {
                            m.insert(v.clone(), a);
                        } else if self.compat(&a, x, 0) == Comp::No {
                            let u = self.mundo.union(&self.borrar(x), &self.borrar(&a));
                            m.insert(v.clone(), u);
                        }
                    }
                }
            }
            Tipo::Arreglo(x) => {
                if let Tipo::Arreglo(y) = self.vista(a) {
                    if y.es_ref() {
                        self.unificar(x, &y, vs, m, prof + 1);
                    }
                }
            }
            Tipo::Extiende(x) | Tipo::Super(x) => match a {
                Tipo::Extiende(y) | Tipo::Super(y) => self.unificar(x, y, vs, m, prof + 1),
                a => self.unificar(x, a, vs, m, prof + 1),
            },
            Tipo::Clase(pc) if !pc.args.is_empty() => {
                if matches!(a, Tipo::Desc | Tipo::Nulo) {
                    return;
                }
                let v = self.vista(&a.encajado());
                if let Some(Tipo::Clase(s)) = self.mundo.como_super(&v, &pc.nombre) {
                    if s.args.len() == pc.args.len() {
                        for (x, y) in pc.args.iter().zip(&s.args) {
                            self.unificar(x, y, vs, m, prof + 1);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn aplicable(&self, p: &Tipo, t: &Tipo, e: &E, fase: u32) -> bool {
        if let E::Lambda(l) = e {
            let Some(n) = p.nombre_clase() else { return false };
            let Some(f) = self.mundo.metodo_funcional(n) else { return self.mundo.clase(n).is_none() };
            if l.cuerpo.is_none() {
                return true;
            }
            if f.desc.args.len() != l.params.len() {
                return false;
            }
            // Compatible con valor o con void según el cuerpo.
            let c = l.cuerpo.as_deref().unwrap_or(&[]);
            let con_valor = busca_s(c, &|s| matches!(s, S::Ret(Some(_))));
            let expr_sent = matches!(c, [S::Ret(Some(E::Llamar(..) | E::Nuevo(..) | E::Crear(_) | E::Asig(..) | E::Inc(..) | E::AsigOp(..)))]) || matches!(c, [S::Expr(_)]);
            return if f.desc.ret == Tipo::Void { !con_valor || expr_sent } else { con_valor || no_sigue(c) || expr_sent && !matches!(c, [S::Expr(E::Llamar(_, _, m, _))] if m.tipo.ret == Tipo::Void) };
        }
        if *t == Tipo::Nulo {
            return p.es_ref();
        }
        match (t.es_prim(), p.es_prim()) {
            (true, true) => t == p || ensancha(t, p),
            (true, false) => fase > 1 && self.mundo.asignable(&t.encajado(), p) != Some(false),
            (false, true) => fase > 1 && self.borrar(t).desencajar().is_some_and(|u| u == *p || ensancha(&u, p)),
            _ => self.mundo.asignable(&self.borrar(t), p) != Some(false),
        }
    }

    /// Sobrecarga que elegiría javac; `None` si no está claro.
    fn elegir(&self, c: &[Arc<InfoMetodo>], ts: &[Tipo], es: &[E]) -> Option<usize> {
        for fase in 1..=3 {
            let mut ap: Vec<(usize, Vec<Tipo>)> = vec![];
            for (i, m) in c.iter().enumerate() {
                let var_met = |k: usize| m.firma.as_ref().is_some_and(|f| matches!(f.args.get(k), Some(Tipo::Var(v)) if f.params.iter().any(|p| p.nombre == *v)));
                let mut ps = m.desc.args.clone();
                if fase == 3 {
                    if !m.es(acc::VARARGS) || ps.is_empty() || ts.len() + 1 < ps.len() {
                        continue;
                    }
                    let Some(Tipo::Arreglo(el)) = ps.pop() else { continue };
                    while ps.len() < ts.len() {
                        ps.push((*el).clone());
                    }
                }
                if ps.len() == ts.len() && ps.iter().zip(ts).zip(es).enumerate().all(|(k, ((p, t), e))| matches!(e, E::Lambda(_)) && var_met(k) || self.aplicable(p, t, e, fase)) {
                    ap.push((i, ps));
                }
            }
            if ap.is_empty() {
                continue;
            }
            if ap.len() == 1 {
                return Some(ap[0].0);
            }
            let mejor = |a: &[Tipo], z: &[Tipo]| {
                a.iter().zip(z).zip(es).all(|((x, y), e)| {
                    x == y
                        || match (x.es_prim(), y.es_prim()) {
                            (true, true) => ensancha(x, y),
                            (false, false) => !matches!(e, E::Lambda(_)) && self.mundo.asignable(x, y) == Some(true),
                            // Entre primitivo y referencia decide el tipo del argumento.
                            _ => false,
                        }
                })
            };
            let m: Vec<usize> = ap.iter().filter(|a| ap.iter().all(|z| a.0 == z.0 || mejor(&a.1, &z.1))).map(|a| a.0).collect();
            return if m.len() == 1 { Some(m[0]) } else { None };
        }
        None
    }

    /// Comprueba y adapta los argumentos. Devuelve los parámetros de tipo del método ya resueltos.
    fn argumentos(&mut self, desc: &[Tipo], v: &mut Vec<E>, cands: &[Arc<InfoMetodo>], mapa: &Option<Mapa>, esp: Option<&Tipo>, clase_params: &[ParamTipo]) -> (Mapa, Option<Arc<InfoMetodo>>) {
        // Las sobrecargas inaccesibles desde aquí no compiten.
        let raiz = |n: &Nom| n.split('$').next().map(|s| s.to_string());
        let paq = |n: &Nom| n.rfind('/').map(|i| n[..i].to_string());
        let yo = self.contexto.last().cloned().unwrap_or_else(|| "".into());
        let cands: Vec<Arc<InfoMetodo>> = cands
            .iter()
            .filter(|c| c.desc.args == desc || if c.es(acc::PRIVATE) { raiz(&c.clase) == raiz(&yo) } else { c.es(acc::PUBLIC | acc::PROTECTED) || paq(&c.clase) == paq(&yo) })
            .cloned()
            .collect();
        let cands = &cands[..];
        let obj = cands.iter().position(|c| c.desc.args == desc);
        let info = obj.map(|i| cands[i].clone());
        let firma = info.as_ref().and_then(|i| i.firma.clone());
        let mut vs: Vec<ParamTipo> = firma.as_ref().map(|f| f.params.clone()).unwrap_or_default();
        vs.extend(clase_params.iter().cloned());
        let fijos = std::mem::take(&mut self.fijos);
        let mut m = Mapa::new();
        let crudo = mapa.is_none();
        // Tipo formal de cada parámetro con lo que ya se sabe de la clase.
        let formales: Vec<Tipo> = desc
            .iter()
            .enumerate()
            .map(|(i, d)| match firma.as_ref().and_then(|f| f.args.get(i)) {
                Some(_) if crudo => d.clone(),
                Some(t) => t.sustituir(&|n| if vs.iter().any(|v| &*v.nombre == n) { None } else { Some(mapa.as_ref().and_then(|m| m.get(n)).cloned().unwrap_or(Tipo::Desc)) }),
                // Sin conocer el método no se sabe si el parámetro era genérico.
                None if info.is_none() && d.nombre_clase().and_then(|n| self.mundo.clase(n)).is_some_and(|c| !c.params.is_empty()) => Tipo::Desc,
                None => d.clone(),
            })
            .collect();
        let resolver = |m: &Mapa, t: &Tipo| t.sustituir(&|n| if vs.iter().any(|v| &*v.nombre == n) { Some(m.get(n).cloned().unwrap_or(Tipo::Desc)) } else { None });
        let mut ts: Vec<Tipo> = vec![Tipo::Desc; v.len()];
        // Primero lo que no depende de la inferencia; después lambdas.
        for (i, e) in v.iter_mut().enumerate() {
            if matches!(e, E::Lambda(_)) {
                continue;
            }
            let f = formales.get(i).cloned().unwrap_or(Tipo::Desc);
            let pide = resolver(&m, &f);
            ts[i] = self.ex(e, Some(&pide));
            self.unificar(&f, &ts[i], &vs, &mut m, 0);
        }
        // El destino ayuda si los argumentos no bastan.
        let ret = firma.as_ref().map(|f| f.ret.clone());
        let mut con_destino = m.clone();
        con_destino.extend(fijos.iter().filter(|x| !x.1.tiene_desc()).map(|(k, v)| (k.clone(), v.clone())));
        if let (Some(r), Some(t)) = (&ret, esp) {
            if !t.es_prim() && !t.tiene_desc() {
                let mut m2 = Mapa::new();
                let r2 = r.sustituir(&|n| if vs.iter().any(|v| &*v.nombre == n) { None } else { mapa.as_ref().and_then(|m| m.get(n)).cloned() });
                self.unificar_destino(&r2, t, &vs, &mut m2);
                for (k, x) in m2 {
                    con_destino.entry(k).or_insert(x);
                }
            }
        }
        for (i, e) in v.iter_mut().enumerate() {
            if !matches!(e, E::Lambda(_)) {
                continue;
            }
            let f = formales.get(i).cloned().unwrap_or(Tipo::Desc);
            let pide = resolver(&con_destino, &f);
            ts[i] = self.lambda(e, Some(&pide));
            let t = ts[i].clone();
            self.unificar(&f, &t, &vs, &mut m, 0);
            for (k, x) in &m {
                con_destino.entry(k.clone()).or_insert_with(|| x.clone());
            }
        }
        // Conversión de cada argumento al parámetro.
        for (i, e) in v.iter_mut().enumerate() {
            let Some(d) = desc.get(i) else { continue };
            let f = resolver(&con_destino, &formales[i]);
            // Lo que se infiere del propio argumento es compatible por definición.
            let libre = matches!(&formales[i], Tipo::Var(n) if vs.iter().any(|v| v.nombre == *n) && !fijos.get(n).is_some_and(|t| !t.tiene_desc()));
            let t = ts[i].clone();
            if d.es_prim() || !libre {
                let f = if d.es_prim() { d.clone() } else { f };
                if t != Tipo::Nulo && !matches!(e, E::Lambda(_)) {
                    let antes = e.clone();
                    self.ajustar(e, &t, &f, true);
                    if *e != antes {
                        // Con un argumento convertido al tipo crudo, el resultado también es crudo.
                        if f.tiene_desc() && d.es_ref() && formales[i].generico() && !vs.is_empty() {
                            con_destino.insert(CRUDO.into(), Tipo::Desc);
                        }
                        ts[i] = if f.tiene_desc() { self.borrar(&f) } else { f };
                    }
                }
            } else if d.es_ref() && !d.es_objeto() && t.es_ref() && self.mundo.asignable(&self.borrar(&t), d) == Some(false) {
                self.cast(e, &t, d);
                ts[i] = d.clone();
            }
            // `foo(byte)` con un literal.
            if let E::Lit(l) = e {
                ts[i] = tipo_lit(l);
            }
        }
        // Un argumento de tipo que no respeta su límite solo compila sin genéricos.
        let limites: Vec<(Nom, Tipo)> = firma.iter().flat_map(|f| &f.params).filter_map(|p| p.limites.first().map(|l| (p.nombre.clone(), l.clone()))).collect();
        for (n, l) in limites {
            let l = l.sustituir(&|x| Some(m.get(x).or_else(|| mapa.as_ref().and_then(|c| c.get(x))).cloned().unwrap_or(Tipo::Desc)));
            let Some(t) = m.get(&n).cloned() else {
                // Si es el destino el que no cabe, se infiere el propio límite.
                if con_destino.get(&n).is_some_and(|t| !t.tiene_desc() && self.compat(t, &l, 0) == Comp::No) {
                    con_destino.insert(n, self.borrar(&l));
                }
                continue;
            };
            if t.tiene_desc() || l.es_objeto() || self.compat(&t, &l, 0) == Comp::Si {
                continue;
            }
            for i in 0..v.len().min(desc.len()) {
                let toca = std::cell::Cell::new(false);
                formales[i].sustituir(&|x| {
                    toca.set(toca.get() || x == &*n);
                    None
                });
                if toca.get() && ts[i].generico() && !matches!(v[i], E::Lambda(_)) {
                    let x = std::mem::replace(&mut v[i], E::Este);
                    v[i] = E::Cast(desc[i].clone(), b(x));
                    ts[i] = desc[i].clone();
                    con_destino.insert(CRUDO.into(), Tipo::Desc);
                }
            }
        }
        let antes = ts.clone();
        self.sobrecarga(desc, v, &mut ts, cands, obj);
        // Una conversión añadida para elegir la sobrecarga cambia lo inferido.
        if antes != ts && !vs.is_empty() {
            let mut n = Mapa::new();
            for i in 0..ts.len().min(formales.len()) {
                self.unificar(&formales[i], &ts[i], &vs, &mut n, 0);
            }
            for (k, x) in n {
                if m.contains_key(&k) {
                    con_destino.insert(k.clone(), x.clone());
                    m.insert(k, x);
                }
            }
        }
        self.varargs(desc, v, &mut ts, cands, obj);
        for (k, x) in con_destino {
            m.entry(k).or_insert(x);
        }
        (m, info)
    }

    /// Fuerza con conversiones la sobrecarga del bytecode y quita encajados innecesarios.
    fn sobrecarga(&mut self, desc: &[Tipo], v: &mut [E], ts: &mut [Tipo], cands: &[Arc<InfoMetodo>], obj: Option<usize>) {
        if v.len() != desc.len() {
            return;
        }
        // Encajado implícito si no cambia la elección.
        if let Some(o) = obj {
            for i in 0..v.len() {
                let mut t2 = ts.to_vec();
                if let Some(p) = self.caja_de(&v[i]) {
                    if desc[i].es_ref() {
                        t2[i] = p;
                        let mut w = v.to_vec();
                        quitar_caja(&mut w[i]);
                        if self.elegir(cands, &t2, &w) == Some(o) {
                            v[i] = w[i].clone();
                            ts[i] = t2[i].clone();
                        }
                    }
                } else if desc[i].es_prim() {
                    let mut e = v[i].clone();
                    if self.sin_desencajar(&mut e, &desc[i]) {
                        t2[i] = ts[i].encajado();
                        let mut w = v.to_vec();
                        w[i] = e;
                        if self.elegir(cands, &t2, &w) == Some(o) {
                            v[i] = w[i].clone();
                            ts[i] = t2[i].clone();
                        }
                    }
                }
            }
            if self.elegir(cands, ts, v) == Some(o) {
                return;
            }
        }
        for i in 0..v.len() {
            let bt = self.borrar(&ts[i]);
            if bt == desc[i] && !matches!(ts[i], Tipo::Nulo | Tipo::Desc) && !matches!(v[i], E::Lambda(_)) {
                continue;
            }
            // Solo interesan los parámetros en que otra candidata difiere.
            if obj.is_some() && cands.iter().filter(|c| c.desc.args.len() == desc.len()).all(|c| c.desc.args[i] == desc[i]) && !cands.iter().any(|c| c.es(acc::VARARGS) && c.desc.args.len() != desc.len()) {
                continue;
            }
            // De una clase ausente no se conocen los genéricos ni las sobrecargas: basta con que el argumento encaje.
            if obj.is_none() && desc[i].es_ref() && !matches!(v[i], E::Lambda(_)) && self.mundo.asignable(&bt, &desc[i]) != Some(false) {
                if ts[i] != Tipo::Desc {
                    self.dudas += 1;
                }
                continue;
            }
            if let E::Lambda(l) = &v[i] {
                if obj.is_some() {
                    let t = self.tipo_lambda(l, None);
                    let x = std::mem::replace(&mut v[i], E::Este);
                    v[i] = E::Cast(t, b(x));
                }
                continue;
            }
            let x = std::mem::replace(&mut v[i], E::Este);
            v[i] = match (&x, &desc[i]) {
                (E::Lit(Lit::Int(n)), Tipo::Char) if (0..=65535).contains(n) => E::Lit(Lit::Char(*n as u16)),
                (_, d) if d.es_prim() => E::Conv(bt.clone(), d.clone(), b(x)),
                (E::Cast(_, y), d) if ts[i] != Tipo::Nulo && self.mundo.asignable(&self.borrar(&ts[i]), d) == Some(true) && matches!(**y, E::Cast(..)) => E::Cast(d.clone(), b(x)),
                (_, d) => {
                    // Si el tipo estático ya es genérico de la misma clase, se conserva.
                    E::Cast(d.clone(), b(x))
                }
            };
            ts[i] = desc[i].clone();
        }
    }

    /// `f(a, new T[]{x, y})` → `f(a, x, y)` cuando se elige el mismo método.
    fn varargs(&mut self, desc: &[Tipo], v: &mut Vec<E>, ts: &mut Vec<Tipo>, cands: &[Arc<InfoMetodo>], obj: Option<usize>) {
        let Some(o) = obj else { return };
        if !cands[o].es(acc::VARARGS) || v.len() != desc.len() {
            return;
        }
        let Some(E::ArrLit(t, _, el)) = v.last() else { return };
        if Some(&t.borrado()) != desc.last() && !(t.es_ref() && desc.last().is_some_and(|d| *d == Tipo::objeto().arreglo())) || el.len() > 60 {
            return;
        }
        let mut w = v[..v.len() - 1].to_vec();
        let mut t2 = ts[..ts.len() - 1].to_vec();
        for e in el {
            let mut e = e.clone();
            let mut t = self.tipo_sin_tocar(&e);
            if let Some(p) = self.caja_de(&e) {
                quitar_caja(&mut e);
                t = p;
            }
            if el.len() == 1 && (t == Tipo::Nulo || matches!(t, Tipo::Arreglo(_) | Tipo::Desc)) {
                return;
            }
            t2.push(t);
            w.push(e);
        }
        if self.elegir(cands, &t2, &w) == Some(o) {
            *v = w;
            *ts = t2;
        }
    }

    /// Tipo de una expresión ya comprobada, sin volver a transformarla.
    fn tipo_sin_tocar(&mut self, e: &E) -> Tipo {
        if let Some(t) = self.tipo_simple(e) {
            return t;
        }
        match e {
            E::Cast(t, _) => t.clone(),
            E::Llamar(_, _, m, _) => m.tipo.ret.clone(),
            E::Campo(_, c) => c.tipo.clone(),
            E::Nuevo(m, _) => m.clase.clone(),
            E::Crear(c) => c.m.clase.clone(),
            E::Este => self.este.clone(),
            E::EsteDe(n) => Tipo::clase(n),
            E::NuevoArr(t, _) | E::ArrLit(t, _, _) => t.clone(),
            E::Concat(_) => Tipo::cadena(),
            E::Lambda(l) => l.interfaz.clone(),
            E::Ind(a, _) => self.tipo_sin_tocar(a).elem().cloned().unwrap_or(Tipo::Desc),
            E::Asig(l, _) => self.tipo_sin_tocar(l),
            _ => Tipo::Desc,
        }
    }

    /// Al revés que `unificar`: el tipo devuelto debe caber en el destino.
    fn unificar_destino(&self, r: &Tipo, t: &Tipo, vs: &[ParamTipo], m: &mut Mapa) {
        match (r, t) {
            (Tipo::Var(v), t) if vs.iter().any(|x| x.nombre == *v) => {
                if !matches!(t, Tipo::Desc | Tipo::Comodin | Tipo::Nulo) {
                    m.insert(v.clone(), self.arriba(t.clone()));
                }
            }
            (Tipo::Clase(rc), Tipo::Clase(tc)) if !rc.args.is_empty() => {
                // Se ve el tipo devuelto como la clase del destino.
                if let Some(Tipo::Clase(s)) = self.mundo.como_super(r, &tc.nombre) {
                    if s.args.len() == tc.args.len() {
                        for (x, y) in s.args.iter().zip(&tc.args) {
                            let y = match y {
                                Tipo::Extiende(y) | Tipo::Super(y) => (**y).clone(),
                                y => y.clone(),
                            };
                            match x {
                                Tipo::Extiende(x) | Tipo::Super(x) => self.unificar_destino(x, &y, vs, m),
                                x => self.unificar_destino(x, &y, vs, m),
                            }
                        }
                    }
                }
            }
            (Tipo::Arreglo(x), Tipo::Arreglo(y)) => self.unificar_destino(x, y, vs, m),
            _ => {}
        }
    }

    fn llamada(&mut self, e: &mut E, esp: Option<&Tipo>) -> Tipo {
        let E::Llamar(k, o, m, v) = e else { return Tipo::Desc };
        let (k, m) = (*k, m.clone());
        let nombre = m.nombre.clone();
        if &*nombre == "<init>" {
            // this(...) o super(...)
            self.declaradas(&m.clase, &nombre, &m.tipo.args);
            if let Some(o) = o {
                self.ex(o, None);
            }
            let c = self.mundo.metodos(m.clase.nombre_clase().map(|s| &**s).unwrap_or(""), "<init>").0;
            let base = self.mundo.como_super(&self.este, m.clase.nombre_clase().map(|s| &**s).unwrap_or(""));
            let mapa = base.and_then(|t| self.mundo.clase(m.clase.nombre_clase()?).and_then(|c| self.mapa_clase(&t, &c)));
            // Con parámetros sintéticos los candidatos no encajan: se comprueba solo por descriptor.
            self.argumentos(&m.tipo.args, v, &c, &mapa.or(Some(Mapa::new())), None, &[]);
            return Tipo::Void;
        }
        let dueno = |n: &Mundo, c: &str| -> Option<(Nom, u32)> { n.metodos(c, &nombre).0.iter().find(|x| x.desc.args == m.tipo.args).map(|x| (x.clase.clone(), x.acceso)) };
        let mut base = m.clase.clone();
        if let Some(o) = o {
            let mut t = self.ex(o, None);
            // `new C<>().m(…)`: sin destino, el diamante infiere los límites.
            if let (E::Nuevo(..) | E::Crear(_), Tipo::Clase(c), true) = (&**o, &t, t.tiene_desc()) {
                let ps = self.mundo.clase(&c.nombre).map(|i| i.params.clone()).unwrap_or_default();
                let args = c.args.iter().enumerate().map(|(i, a)| if a.tiene_desc() { ps.get(i).and_then(|p| p.limites.first()).map(|l| self.borrar(l)).unwrap_or_else(Tipo::objeto) } else { a.clone() }).collect();
                t = Tipo::clase_args(&c.nombre, args);
            }
            if matches!(**o, E::Lambda(_)) {
                let x = std::mem::replace(&mut **o, E::Este);
                **o = E::Cast(m.clase.clone(), b(x));
            }
            // Los métodos sobrescritos con otra firma no impiden la llamada.
            let priv_ = dueno(self.mundo, m.clase.nombre_clase().map(|s| &**s).unwrap_or("")).is_some_and(|x| x.1 & acc::PRIVATE != 0);
            base = if k == KLl::Especial && !priv_ {
                self.mundo.como_super(&self.este, m.clase.nombre_clase().map(|s| &**s).unwrap_or("")).unwrap_or_else(|| m.clase.clone())
            } else {
                let n = m.clase.clone();
                self.receptor(o, t, &n, |w, c| dueno(w, c))
            };
        }
        let vista = self.vista(&base);
        // El `clone()` de un arreglo no lanza nada, aunque el bytecode antiguo llame al de `Object`.
        if !matches!(vista, Tipo::Arreglo(_)) {
            self.declaradas(&m.clase, &nombre, &m.tipo.args);
        }
        let cn: Nom = match &vista {
            Tipo::Clase(c) => c.nombre.clone(),
            _ => "java/lang/Object".into(),
        };
        let (mut cands, _) = self.mundo.metodos(&cn, &nombre);
        if !cands.iter().any(|c| c.desc.args == m.tipo.args) {
            if let Some(n) = m.clase.nombre_clase() {
                cands = self.mundo.metodos(n, &nombre).0;
            }
        }
        let info = cands.iter().find(|c| c.desc.args == m.tipo.args).cloned();
        let dc = info.as_ref().and_then(|i| self.mundo.clase(&i.clase));
        let estatico = info.as_ref().is_some_and(|i| i.es(acc::STATIC));
        let mapa = match (&dc, estatico) {
            (Some(c), false) => self.mapa_clase(&vista, c),
            _ => Some(Mapa::new()),
        };
        // `invoke` de MethodHandle y VarHandle tiene firma polimórfica: el tipo de cada argumento cuenta.
        if matches!(&*cn, "java/lang/invoke/MethodHandle" | "java/lang/invoke/VarHandle") && info.is_none() {
            for (e, d) in v.iter_mut().zip(&m.tipo.args) {
                let t = self.ex(e, None);
                if self.borrar(&t) != *d {
                    let x = std::mem::replace(e, E::Este);
                    let mut x = x;
                    if d.es_prim() {
                        self.ajustar(&mut x, &t, d, false);
                    }
                    if self.tipo_simple(&x).as_ref() == Some(d) {
                        *e = x;
                        continue;
                    }
                    *e = if d.es_prim() { E::Conv(d.clone(), d.clone(), b(x)) } else { E::Cast(d.clone(), b(x)) };
                }
            }
            if m.tipo.ret != Tipo::Void && !m.tipo.ret.es_objeto() {
                let r = m.tipo.ret.clone();
                let x = std::mem::replace(e, E::Este);
                *e = if r.es_prim() { E::Conv(r.clone(), r.clone(), b(x)) } else { E::Cast(r.clone(), b(x)) };
                return r;
            }
            return m.tipo.ret.clone();
        }
        let crudo_met = mapa.is_none();
        let (mt, _) = self.argumentos(&m.tipo.args, v, &cands, &mapa, esp, &[]);
        let Some(i) = info else { return m.tipo.ret.clone() };
        if &*nombre == "getClass" && v.is_empty() {
            return Tipo::clase_args("java/lang/Class", vec![Tipo::Extiende(Arc::new(self.borrar(&base)))]);
        }
        if &*nombre == "clone" && matches!(vista, Tipo::Arreglo(_)) {
            return vista;
        }
        let Some(f) = &i.firma else { return m.tipo.ret.clone() };
        if crudo_met || mt.contains_key(CRUDO) {
            return m.tipo.ret.clone();
        }
        let mapa = mapa.unwrap_or_default();
        let t = f.ret.sustituir(&|n| Some(if f.params.iter().any(|p| &*p.nombre == n) { mt.get(n).cloned().unwrap_or(Tipo::Desc) } else { mapa.get(n).cloned().unwrap_or(Tipo::Desc) }));
        self.arriba(t).o_borrado(&m.tipo.ret)
    }

    fn construir(&mut self, clase: &Tipo, desc: &[Tipo], v: &mut Vec<E>, cands: Vec<Arc<InfoMetodo>>, esp: Option<&Tipo>) -> Tipo {
        let info = clase.nombre_clase().and_then(|n| self.mundo.clase(n));
        let params = info.as_ref().map(|i| i.params.clone()).unwrap_or_default();
        // El destino fija los parámetros: `List<String> x = new ArrayList<>()`.
        let mut dest = Mapa::new();
        if let (Some(t), Some(i)) = (esp, &info) {
            if !params.is_empty() && !t.es_prim() {
                self.unificar_destino(&i.tipo_propio(), t, &params, &mut dest);
            }
        }
        let anonima = info.as_ref().is_some_and(|i| i.externa.is_none() && !i.jdk) && params.is_empty();
        let _ = anonima;
        self.fijos = dest.clone();
        let (m, _) = self.argumentos(desc, v, &cands, &Some(Mapa::new()), None, &params);
        if params.is_empty() {
            return clase.clone();
        }
        let args = params.iter().map(|p| dest.get(&p.nombre).or(m.get(&p.nombre)).cloned().unwrap_or(Tipo::Desc)).collect();
        match clase {
            Tipo::Clase(c) => Tipo::clase_args(&c.nombre, args),
            t => t.clone(),
        }
    }

    // ---------------------------------------------------------------- lambdas

    /// Interfaz parametrizada con los tipos instanciados del bytecode.
    fn tipo_lambda(&self, l: &Lambda, ret: Option<&Tipo>) -> Tipo {
        let Some(n) = l.interfaz.nombre_clase() else { return l.interfaz.clone() };
        let (Some(c), Some(f)) = (self.mundo.clase(n), self.mundo.metodo_funcional(n)) else { return l.interfaz.clone() };
        if c.params.is_empty() {
            return l.interfaz.clone();
        }
        // Firma del método vista desde la interfaz.
        let propio = c.tipo_propio();
        let Some(dc) = self.mundo.clase(&f.clase) else { return l.interfaz.clone() };
        let mapa = self.mapa_clase(&propio, &dc).unwrap_or_default();
        let ver = |t: &Tipo| t.sustituir(&|n| mapa.get(n).cloned());
        let mut m = Mapa::new();
        for (p, a) in f.args().iter().zip(&l.inst.args) {
            self.unificar(&ver(p), a, &c.params, &mut m, 0);
        }
        if l.inst.ret != Tipo::Void {
            self.unificar(&ver(f.ret()), ret.unwrap_or(&l.inst.ret), &c.params, &mut m, 0);
        }
        let args = c.params.iter().map(|p| m.get(&p.nombre).cloned().unwrap_or_else(|| p.limites.first().filter(|l| !l.tiene_var()).cloned().unwrap_or_else(Tipo::objeto))).collect();
        Tipo::clase_args(n, args)
    }

    fn lambda(&mut self, e: &mut E, esp: Option<&Tipo>) -> Tipo {
        let E::Lambda(l) = e else { return Tipo::Desc };
        l.capturas.iter_mut().for_each(|c| {
            let t = self.ex(c, None);
            if let (Asa::Metodo(k, m), true) = (&l.impl_, l.cuerpo.is_none()) {
                if !matches!(k, 6 | 8) && self.mundo.asignable(&self.borrar(&t), &m.clase) == Some(false) {
                    self.cast(c, &t, &m.clase);
                }
            }
        });
        let n = l.interfaz.nombre_clase().cloned().unwrap_or_else(|| "".into());
        let info = self.mundo.clase(&n);
        let func = self.mundo.metodo_funcional(&n);
        // Tipo esperado, si es la misma interfaz y está parametrizado.
        let dest = esp.filter(|t| t.nombre_clase() == Some(&n)).cloned();
        let generica = info.as_ref().is_some_and(|i| !i.params.is_empty());
        let parametrizado = dest.as_ref().is_some_and(|d| matches!(d, Tipo::Clase(c) if !c.args.is_empty()));
        let (mut ps, mut ret) = (l.inst.args.clone(), l.inst.ret.clone());
        let mut convertir = false;
        let mut ret_libre = true;
        if let (Some(f), true, true) = (&func, generica, parametrizado) {
            let d = dest.clone().unwrap_or(Tipo::Desc);
            if let (Some(dc), Tipo::Clase(dt)) = (self.mundo.clase(&f.clase), &d) {
                // Los comodines del tipo esperado se resuelven a su límite.
                let sin = Tipo::clase_args(
                    &dt.nombre,
                    dt.args
                        .iter()
                        .map(|a| match a {
                            Tipo::Extiende(x) | Tipo::Super(x) => (**x).clone(),
                            Tipo::Comodin => Tipo::Desc,
                            a => a.clone(),
                        })
                        .collect(),
                );
                let mapa = self.mapa_clase(&sin, &dc).unwrap_or_default();
                let ver = |t: &Tipo| t.sustituir(&|n| Some(mapa.get(n).cloned().unwrap_or(Tipo::Desc)));
                for (i, p) in f.args().iter().enumerate() {
                    let t = ver(p);
                    let Some(ins) = l.inst.args.get(i) else { continue };
                    if t.tiene_desc() || ins.es_ref() && self.mundo.asignable(&self.borrar(&t), ins) != Some(true) {
                        // No se sabe qué inferirá javac: tipos explícitos.
                        if self.mundo.asignable(ins, &self.borrar(&t)) == Some(false) || t == Tipo::Desc || !t.tiene_desc() {
                            l.explicito = true;
                        }
                    } else {
                        ps[i] = t;
                    }
                }
                let r = ver(f.ret());
                if !r.tiene_desc() {
                    ret = r;
                    ret_libre = false;
                }
            }
        } else if generica {
            // Destino crudo o desconocido: hace falta decir la interfaz.
            convertir = true;
        } else if esp.is_none_or(|t| t.nombre_clase() != Some(&n)) && !matches!(esp, Some(Tipo::Desc)) {
            convertir = true;
        }
        if l.explicito {
            // Todos o ninguno.
            for (p, i) in ps.iter_mut().zip(&l.inst.args) {
                if p.tiene_desc() {
                    *p = i.clone();
                }
            }
            if ps.iter().zip(&l.inst.args).any(|(p, i)| self.borrar(p) != *i && self.mundo.asignable(&self.borrar(p), i) != Some(true)) {
                ps = l.inst.args.clone();
            }
        }
        for (v, t) in l.params.iter().zip(&ps) {
            let v = &mut self.vars[*v as usize];
            if v.declarado.is_none() || !l.explicito {
                v.declarado = Some(t.clone());
            }
        }
        if l.explicito && l.params.is_empty() && !l.inst.args.is_empty() {
            l.explicito = false;
        }
        let mut inferido = None;
        if let Some(c) = &mut l.cuerpo {
            let propio = match &l.impl_ {
                Asa::Metodo(_, m) if m.tipo.ret.es_prim() && m.tipo.ret != Tipo::Void => Some(m.tipo.ret.clone()),
                _ => None,
            };
            let r = if ret_libre && ret != Tipo::Void { if ret.es_prim() { ret.clone() } else { propio.unwrap_or(Tipo::Desc) } } else { ret.clone() };
            // Lo que se lanza dentro sale de la lambda, no de aquí: manda el `throws` de la interfaz.
            let deja = match self.mundo.metodo_funcional(&n) {
                Some(f) if !f.firma.as_ref().is_some_and(|f| f.lanza.iter().any(|t| matches!(t, Tipo::Var(_)))) => f.lanza.iter().map(|t| Tipo::clase(t)).collect(),
                _ => vec![Tipo::clase("java/lang/Throwable")],
            };
            let fuera = (std::mem::replace(&mut self.lanza, deja), std::mem::take(&mut self.captan), std::mem::take(&mut self.salen));
            let (vr, vd) = (std::mem::replace(&mut self.ret, r), std::mem::take(&mut self.devueltos));
            self.lista(c);
            self.relanzar(c, 0);
            (self.lanza, self.captan, self.salen) = fuera;
            self.ret = vr;
            let d = std::mem::replace(&mut self.devueltos, vd);
            inferido = d.into_iter().filter(|t| !matches!(t, Tipo::Nulo | Tipo::Desc)).reduce(|a, b| {
                if self.compat(&a, &b, 0) == Comp::Si { b } else if self.compat(&b, &a, 0) == Comp::Si { a } else { self.mundo.union(&self.borrar(&a), &self.borrar(&b)) }
            });
        } else if let Asa::Metodo(k, m) = &l.impl_ {
            // Referencia a método: su tipo de resultado genérico solo se conoce si no depende de inferencia.
            if *k == 8 {
                let c = m.clase.nombre_clase().and_then(|n| self.mundo.clase(n));
                inferido = Some(match c {
                    Some(c) if !c.params.is_empty() => Tipo::clase_args(&c.nombre, vec![Tipo::Desc; c.params.len()]),
                    _ => m.clase.clone(),
                });
            } else if let Some(i) = m.clase.nombre_clase().and_then(|n| self.mundo.metodos(n, &m.nombre).0.into_iter().find(|x| x.desc.args == m.tipo.args)) {
                let t = i.ret().sustituir(&|_| Some(Tipo::Desc));
                inferido = Some(if t == Tipo::Desc { l.inst.ret.clone() } else { t });
            }
            if l.explicito {
                l.explicito = false;
            }
        }
        let t = if generica {
            match dest.filter(|_| parametrizado && !ret_libre) {
                Some(d) if !d.tiene_desc() => d,
                _ => self.tipo_lambda(l, inferido.as_ref()),
            }
        } else {
            l.interfaz.clone()
        };
        if convertir {
            // En una conversión no caben tipos a medias.
            let c = if t.tiene_desc() { self.tipo_lambda(l, None) } else { t.clone() };
            let x = std::mem::replace(e, E::Este);
            *e = E::Cast(c.clone(), b(x));
            return c;
        }
        t
    }

    // ---------------------------------------------------------------- sentencias

    fn etiquetas(&mut self, cs: &mut [Caso], sel: &Tipo) {
        for c in cs {
            for e in &mut c.etiquetas {
                match e {
                    Etiqueta::Int(v) if *sel == Tipo::Char || sel.es_clase("java/lang/Character") => {
                        if (0..=65535).contains(v) {
                            *e = Etiqueta::Char(*v as u16);
                        }
                    }
                    Etiqueta::Patron(_, Some(g)) => self.cond(g),
                    _ => {}
                }
            }
        }
    }

    fn lista(&mut self, v: &mut [S]) {
        v.iter_mut().for_each(|s| self.sent(s));
    }

    fn sent(&mut self, s: &mut S) {
        match s {
            S::Expr(e) => {
                self.ex(e, None);
            }
            S::Decl(x, Some(e)) => {
                let i = *x as usize;
                let v = &self.vars[i];
                let anon = v.tipo.nombre_clase().is_some_and(|n| self.anonimas.contains_key(n));
                if let Some(t) = v.declarado.clone().filter(|_| !anon) {
                    self.a(e, &t, false);
                    return;
                }
                let vt = v.tipo.clone();
                if vt.es_prim() {
                    self.a(e, &vt, false);
                    return;
                }
                if matches!(e, E::Lambda(_)) {
                    // El tipo de la variable lo da la propia lambda.
                    let t = self.lambda(e, None);
                    if let E::Cast(_, x) = e {
                        let x = std::mem::replace(&mut **x, E::Este);
                        *e = x;
                    }
                    let igual = self.borrar(&t) == vt;
                    self.vars[i].declarado = Some(if igual { t } else { vt });
                    return;
                }
                let an = vt.nombre_clase().and_then(|n| self.anonimas.get(n)).cloned();
                if let Some(s) = an {
                    let unica = self.defs.get(x).copied().unwrap_or(1) <= 1;
                    match s {
                        (s, false) => {
                            self.vars[i].declarado = Some(s.clone());
                            self.a(e, &s, false);
                        }
                        _ if unica && !matches!(e, E::Lit(Lit::Nulo)) => {
                            self.ex(e, None);
                            self.vars[i].inferida = true;
                        }
                        _ => self.a(e, &vt, false),
                    }
                    return;
                }
                let t = self.ex(e, None);
                let unica = self.defs.get(x).copied().unwrap_or(1) <= 1;
                let bt = self.borrar(&t);
                if t == Tipo::Nulo || t == Tipo::Desc || t.es_prim() {
                    self.ajustar(e, &t, &vt, false);
                } else if bt == vt || unica && self.mundo.asignable(&bt, &vt) == Some(true) && t.generico() {
                    if !t.tiene_desc() {
                        self.vars[i].declarado = Some(self.arriba(t));
                    } else if unica && !matches!(e, E::ArrLit(..) | E::Nuevo(..) | E::Crear(_)) {
                        self.vars[i].declarado = Some(t);
                        self.vars[i].inferida = true;
                    }
                } else {
                    self.ajustar(e, &t, &vt, false);
                }
            }
            S::Decl(x, None) => {
                let v = &mut self.vars[*x as usize];
                if let Some((s, _)) = v.tipo.nombre_clase().and_then(|n| self.anonimas.get(n)) {
                    v.declarado = Some(s.clone());
                }
            }
            S::Break(_) | S::Continue(_) | S::Clase(_) | S::Nota(_) => {}
            S::Si(c, a, z) => {
                self.cond(c);
                self.lista(a);
                self.lista(z);
            }
            S::Bucle(_, d) | S::Etiq(_, d) => self.lista(d),
            S::Mientras(_, c, d) => {
                self.cond(c);
                self.lista(d);
            }
            S::Hacer(_, d, c) => {
                self.lista(d);
                self.cond(c);
            }
            S::Para(_, i, c, a, d) => {
                self.lista(i);
                if let Some(c) = c {
                    self.cond(c);
                }
                a.iter_mut().for_each(|e| {
                    self.ex(e, None);
                });
                self.lista(d);
            }
            S::ParaCada(_, x, c, d) => {
                let t = self.ex(c, None);
                let v = self.vista(&t);
                let el = match &v {
                    Tipo::Arreglo(e) => (**e).clone(),
                    v => match self.mundo.como_super(v, "java/lang/Iterable") {
                        Some(Tipo::Clase(i)) if !i.args.is_empty() => self.arriba(i.args[0].clone()),
                        Some(_) => Tipo::objeto(),
                        None => Tipo::Desc,
                    },
                };
                let i = *x as usize;
                let dv = self.tipo_var(*x);
                let vt = self.vars[i].tipo.clone();
                let ok = el == Tipo::Desc
                    || if dv.es_prim() {
                        let e = el.desencajar().unwrap_or(el.clone());
                        e == dv || ensancha(&e, &dv)
                    } else {
                        el.es_prim() || self.compat(&el, &dv, 0) == Comp::Si
                    };
                if ok {
                    if self.vars[i].declarado.is_none() && !el.tiene_desc() && self.borrar(&el) == vt {
                        self.vars[i].declarado = Some(el);
                    }
                } else {
                    // Elemento sin tipo conocido: se convierte dentro.
                    let n = self.vars.len() as u32;
                    let nombre = format!("{}Obj", self.vars[i].nombre.as_deref().unwrap_or("elem"));
                    self.vars.push(Var { nombre: Some(nombre.into()), tipo: self.borrar(&el), declarado: None, temp: false, param: None, este: false, inferida: false });
                    let caja = if dv.es_prim() { dv.encajado() } else { dv };
                    let mut e = E::Var(n);
                    self.cast(&mut e, &el, &caja);
                    d.insert(0, S::Decl(*x, Some(e)));
                    *x = n;
                }
                self.lista(d);
            }
            S::Switch(_, e, cs) => {
                let t = self.ex(e, None);
                if t == Tipo::Bool {
                    self.ajustar(e, &t, &Tipo::Int, true);
                } else if t == Tipo::Long {
                    self.ajustar(e, &t, &Tipo::Int, true);
                }
                self.sin_desencajar(e, &Tipo::Int);
                self.etiquetas(cs, &t);
                cs.iter_mut().for_each(|c| self.lista(&mut c.cuerpo));
            }
            S::Ret(Some(e)) => {
                let t = self.ret.clone();
                if t == Tipo::Desc {
                    let x = self.ex(e, None);
                    self.devueltos.push(x);
                } else {
                    self.a(e, &t, false);
                    self.devueltos.push(t);
                }
            }
            S::Yield(e) => {
                let t = self.ret.clone();
                self.a(e, &t, false);
            }
            S::Ret(None) => {}
            S::Lanzar(e) => {
                let t = self.ex(e, None);
                self.ajustar(e, &t, &Tipo::clase("java/lang/Throwable"), false);
                // `throw (E) e` con E variable de tipo: la conversión no deja rastro en el bytecode.
                let bt = self.borrar(&t);
                let ok = |s: &Self, x: &Tipo| s.compat(&t, x, 0) == Comp::Si;
                // Relanzar la variable de un `catch` solo lanza lo que podía salir de su `try`.
                let precisa = match e {
                    E::Var(v) => self.de_catch.get(v).cloned(),
                    _ => None,
                };
                let libre = ["java/lang/RuntimeException", "java/lang/Error"].iter().any(|n| ok(self, &Tipo::clase(n)));
                if !libre && !self.lanza.iter().any(|x| ok(self, x)) {
                    if let Some(v) = self.lanza.iter().find(|x| matches!(x, Tipo::Var(_)) && self.mundo.asignable(&bt, &self.borrar(x)) == Some(true)).cloned() {
                        self.cast(e, &t, &v);
                        return;
                    }
                    let falta = match &precisa {
                        Some(p) => !p.iter().all(|t| self.admitida(t)),
                        None => !self.captan.iter().any(|x| self.mundo.asignable(&bt, x) == Some(true)),
                    };
                    if let (Some(aux), true) = (self.auxiliar.clone(), falta) {
                        // Una excepción comprobada que el bytecode lanza sin declararla.
                        *e = self.con_auxiliar(&aux, e.clone());
                        return;
                    }
                }
                match precisa {
                    Some(p) => p.into_iter().for_each(|t| self.sale(t)),
                    None if !libre => self.sale(bt),
                    None => {}
                }
            }
            S::Try(r, d, k, f) => {
                let antes = self.captan.len();
                let fuera = std::mem::take(&mut self.salen);
                self.captan.extend(k.iter().flat_map(|k| if k.tipos.is_empty() { vec![Tipo::clase("java/lang/Throwable")] } else { k.tipos.iter().map(|t| Tipo::clase(t)).collect() }));
                // Los recursos se abren bajo los mismos `catch`.
                for r in r.iter_mut() {
                    if let Some(e) = &mut r.valor {
                        let i = r.var as usize;
                        let t = self.vars[i].declarado.clone();
                        match t {
                            Some(t) => self.a(e, &t, false),
                            None => {
                                let vt = self.vars[i].tipo.clone();
                                let t = self.ex(e, Some(&vt));
                                if self.borrar(&t) == vt && !t.tiene_desc() {
                                    self.vars[i].declarado = Some(t);
                                } else {
                                    self.ajustar(e, &t, &vt, false);
                                }
                            }
                        }
                    }
                }
                self.lista(d);
                self.captan.truncate(antes);
                for r in r.iter() {
                    let t = self.tipo_var(r.var);
                    self.declaradas(&t, "close", &[]);
                }
                let mut quedan = std::mem::replace(&mut self.salen, fuera);
                for k in k {
                    let tipos: Vec<Tipo> = if k.tipos.is_empty() { vec![Tipo::clase("java/lang/Throwable")] } else { k.tipos.iter().map(|t| Tipo::clase(t)).collect() };
                    let mut suyas: Vec<Tipo> = vec![];
                    for q in &quedan {
                        for t in &tipos {
                            // De un tipo más general que el del `catch` solo entra la parte de este.
                            let x = if self.mundo.asignable(q, t) == Some(true) { q } else if self.mundo.asignable(t, q) == Some(true) && self.comprobada(t) { t } else { continue };
                            if !suyas.contains(x) {
                                suyas.push(x.clone());
                            }
                        }
                    }
                    quedan.retain(|q| !tipos.iter().any(|t| self.mundo.asignable(q, t) == Some(true)));
                    if let Some(x) = k.var {
                        let mut reasignada = false;
                        k.cuerpo.iter().for_each(|s| s.todo_e(&mut |e| reasignada |= matches!(e, E::Asig(l, _) if **l == E::Var(x))));
                        if !reasignada {
                            self.de_catch.insert(x, suyas);
                        }
                    }
                    if let Some(x) = k.var {
                        if k.tipos.len() != 1 {
                            let u = k.tipos.iter().map(|t| Tipo::clase(t)).reduce(|a, b| self.mundo.union(&a, &b)).unwrap_or_else(|| Tipo::clase("java/lang/Throwable"));
                            self.vars[x as usize].declarado = Some(u);
                        } else {
                            self.vars[x as usize].declarado = Some(Tipo::clase(&k.tipos[0]));
                        }
                    }
                    self.lista(&mut k.cuerpo);
                }
                quedan.into_iter().for_each(|t| self.sale(t));
                if let Some(f) = f {
                    self.lista(f);
                }
            }
            S::Sync(e, d) => {
                self.ex(e, None);
                self.lista(d);
            }
            S::MonEnt(e) | S::MonSal(e) => {
                self.ex(e, None);
            }
            S::Assert(c, m) => {
                self.cond(c);
                if let Some(m) = m {
                    self.ex(m, None);
                }
            }
        }
    }
}

impl Tipo {
    /// Si no se pudo resolver el nivel superior, queda el tipo del descriptor.
    fn o_borrado(self, d: &Tipo) -> Tipo {
        if self == Tipo::Desc || matches!(self, Tipo::Nulo) { d.clone() } else { self }
    }
}

pub fn tipo_lit(l: &Lit) -> Tipo {
    match l {
        Lit::Nulo => Tipo::Nulo,
        Lit::Bool(_) => Tipo::Bool,
        Lit::Int(_) => Tipo::Int,
        Lit::Char(_) => Tipo::Char,
        Lit::Long(_) => Tipo::Long,
        Lit::Float(_) => Tipo::Float,
        Lit::Double(_) => Tipo::Double,
        Lit::Cadena(_) => Tipo::cadena(),
        Lit::Clase(_) => Tipo::clase("java/lang/Class"),
    }
}

fn quitar_caja(e: &mut E) {
    if let E::Llamar(_, _, _, a) = e {
        if let Some(x) = a.pop() {
            *e = x;
        }
    }
}

fn quitar_ensanche(e: &mut E, t: &Tipo) {
    if let E::Conv(x, y, z) = e {
        if y == t && ensancha(x, y) {
            let z = std::mem::replace(&mut **z, E::Este);
            *e = z;
        }
    }
}

fn negar_simple(e: E) -> E {
    match e {
        E::No(x) => *x,
        E::Rel(r, fl, x, y) if !fl || matches!(r, Rel::Ig | Rel::No) => E::Rel(r.negar(), fl, x, y),
        E::Lit(Lit::Bool(v)) => E::bool(!v),
        e => E::No(b(e)),
    }
}
