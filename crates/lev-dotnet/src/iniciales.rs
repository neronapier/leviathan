//! Inicializadores de matrices, objetos y colecciones, y cadenas interpoladas, acumulados sobre un temporal.

use crate::ir::*;
use crate::meta::t;
use crate::modulo::{Accesor, Modulo, RefMetodo};
use crate::tipos::*;
use std::sync::Arc;

/// Longitud máxima que se escribe elemento a elemento.
const TOPE: i64 = 1 << 20;

/// Datos de un campo incrustado (`FieldRVA`), hasta `n` octetos.
pub fn datos<'a>(m: &Modulo<'a>, campo: u32, n: usize) -> Option<&'a [u8]> {
    let p = m.pe.posicion(*m.rva_campo.get(&campo)?)?;
    m.pe.datos.get(p..p.checked_add(n)?)
}

/// `n` elementos de tipo `ti` leídos de los datos.
pub fn elementos(m: &Modulo, campo: u32, ti: &Tipo, n: usize) -> Option<Vec<Expr>> {
    let s = m.subyacente(ti);
    let tam = s.tam()? as usize;
    if tam == 0 || matches!(s, Tipo::IntPtr | Tipo::UIntPtr) {
        return None;
    }
    let d = datos(m, campo, n.checked_mul(tam)?)?;
    d.chunks_exact(tam)
        .map(|c| {
            let k = match s {
                Tipo::R4 => K::R4(f32::from_le_bytes(c.try_into().ok()?)),
                Tipo::R8 => K::R8(f64::from_le_bytes(c.try_into().ok()?)),
                _ => K::Int(crate::modulo::entero_en(c, 0, &s)?.0),
            };
            Some(Expr { k, t: ti.clone() })
        })
        .collect()
}

fn anidar(v: Vec<Expr>, dims: &[usize], ti: Tipo) -> Expr {
    if dims.len() <= 1 {
        return Expr { k: K::IniMat(v), t: ti };
    }
    let paso: usize = dims[1..].iter().product();
    let mut it = v.into_iter();
    let mut r = Vec::new();
    for _ in 0..dims[0] {
        r.push(anidar(it.by_ref().take(paso).collect(), &dims[1..], Tipo::Nulo));
    }
    Expr { k: K::IniMat(r), t: ti }
}

fn vacios(ti: &Tipo, n: usize) -> Vec<Expr> {
    (0..n).map(|_| Expr { k: K::Defecto, t: ti.clone() }).collect()
}

fn dimensiones(v: &[Expr]) -> Option<Vec<usize>> {
    let d: Vec<usize> = v.iter().map(|e| e.es_int().filter(|n| (0..=TOPE).contains(n)).map(|n| n as usize)).collect::<Option<_>>()?;
    (d.iter().try_fold(1usize, |a, b| a.checked_mul(*b))? <= TOPE as usize).then_some(d)
}

fn es_iniciador(mm: &RefMetodo) -> bool {
    mm.es("System.Runtime.CompilerServices", "RuntimeHelpers", "InitializeArray")
}

/// Setter `init` de una propiedad del módulo o de la biblioteca.
pub fn es_init(m: &Modulo, mm: &RefMetodo) -> bool {
    if matches!(&mm.firma.ret, Tipo::Mod(_, n, _) if &*n.nombre == "IsExternalInit") {
        return true;
    }
    // `m` puede ser el getter: se mira el setter de la misma propiedad.
    if let Some((_, tb, fila)) = m.accesores.get(&mm.def) {
        return m.semantica.get(&(*tb, *fila)).into_iter().flatten().any(|a| a.0 == Accesor::Set && m.firma_metodo(a.1).is_some_and(|f| matches!(&f.ret, Tipo::Mod(_, n, _) if &*n.nombre == "IsExternalInit")));
    }
    let n = mm.nombre.strip_prefix("get_").map(|n| format!("set_{n}"));
    n.is_some_and(|n| m.info(&mm.decl).is_some_and(|i| i.metodos.get(&*n).into_iter().flatten().any(|x| matches!(&x.firma.ret, Tipo::Mod(_, n, _) if &*n.nombre == "IsExternalInit"))))
}

/// Propiedad `required`: hay que darle valor en el inicializador.
pub fn obligada(m: &Modulo, mm: &RefMetodo) -> bool {
    m.accesores.get(&mm.def).is_some_and(|a| a.1 == t::PROPERTY && m.tiene_attr(t::PROPERTY, a.2, "RequiredMemberAttribute"))
}

/// Incorpora la sentencia `z`, que actúa sobre el temporal `v`, al valor `a` con el que se creó.
/// `pila`: `v` es un temporal (y no una local del programa).
pub fn acumular(m: &Modulo, a: &mut Expr, z: &mut Expr, v: V, pila: bool) -> bool {
    // Las clausuras se convierten después: sus campos deben seguir siendo asignaciones sueltas.
    if crate::clausuras::es_clausura(&a.t).is_some() {
        return false;
    }
    let toca = |e: &Expr| matches!(e.k, K::Var(x) | K::DirVar(x) if x == v);
    match &mut z.k {
        // t[i] = e
        K::Asig(l, e) => match &mut l.k {
            K::Elem(o, i) if pila && toca(o) => {
                if e.usa(v) || i.iter().any(|x| x.es_int().is_none()) {
                    return false;
                }
                let te = match &a.t {
                    Tipo::Mat(x, _) => (**x).clone(),
                    _ => return false,
                };
                if let K::NuevaMat(d) = &a.k {
                    let Some(d) = dimensiones(d) else { return false };
                    let n: usize = d.iter().product();
                    // Una matriz grande casi vacía no viene de un inicializador.
                    if n > 65536 {
                        return false;
                    }
                    *a = anidar(vacios(&te, n), &d, a.t.clone());
                }
                let mut p = &mut *a;
                let mut prim = true;
                for x in i.iter() {
                    let k = x.es_int().unwrap_or(-1);
                    let K::IniMat(w) = &mut p.k else { return false };
                    if !prim && !matches!(p.t, Tipo::Nulo) {
                        return false;
                    }
                    prim = false;
                    if k < 0 || k as usize >= w.len() {
                        return false;
                    }
                    // Los siguientes han de estar aún sin valor para conservar el orden.
                    if w[k as usize + 1..].iter().any(escrito) {
                        return false;
                    }
                    p = &mut w[k as usize];
                }
                if !matches!(p.k, K::Defecto) {
                    return false;
                }
                *p = e.tomar();
                true
            }
            K::Campo(Some(o), f) if toca(o) => {
                if e.usa(v) || !pila {
                    return false;
                }
                if !admite(m, a, false, false) {
                    return false;
                }
                let n = if f.def != 0 { crate::nombres::sanear(m.meta.texto(t::FIELD, f.def, 1)).into() } else { f.nombre.clone() };
                let e = e.tomar_como(&l.t);
                poner(m, a, Ini::Campo(n, e))
            }
            K::Prop { nombre, m: mm, args, .. } if mm.con_this() && args.first().is_some_and(&toca) => {
                if e.usa(v) || args[1..].iter().any(|x| x.usa(v)) || !(pila || es_init(m, mm)) || nombre.contains('.') {
                    return false;
                }
                if !admite(m, a, false, args.len() > 1) {
                    return false;
                }
                let i = if args.len() == 1 {
                    Ini::Campo(nombre.clone(), e.tomar_como(&l.t))
                } else {
                    if args[1..].iter().any(|x| x.t == Tipo::Desconocido) {
                        return false;
                    }
                    Ini::Indice(args.drain(1..).collect(), e.tomar_como(&l.t))
                };
                poner(m, a, i)
            }
            _ => false,
        },
        K::Llamar { m: mm, args, .. } => {
            if es_iniciador(mm) && pila {
                let [o, k0] = args.as_slice() else { return false };
                let (true, K::TokCampo(f), K::NuevaMat(d)) = (toca(o), &k0.k, &a.k) else { return false };
                let (Some(d), Tipo::Mat(te, _)) = (dimensiones(d), &a.t) else { return false };
                let Some(v) = elementos(m, f.def, te, d.iter().product()) else { return false };
                *a = anidar(v, &d, a.t.clone());
                return true;
            }
            if !args.first().is_some_and(&toca) || args[1..].iter().any(|x| x.usa(v)) {
                return false;
            }
            if mm.de("System.Runtime.CompilerServices", "DefaultInterpolatedStringHandler") {
                return interpolar(a, mm, args);
            }
            if pila && &*mm.nombre == "Add" && mm.con_this() && args.len() > 1 && mm.gen_args.is_empty() && coleccion(m, &a.t) && admite(m, a, true, false) && !mm.params.iter().any(|p| p.es_ref()) {
                let resto: Vec<Expr> = args.drain(1..).collect();
                // El ajuste de tipos necesita conocer la firma: se conserva en el tipo de cada argumento.
                let resto = resto.into_iter().zip(&mm.params).map(|(mut e, p)| e.tomar_como(p)).collect();
                return poner(m, a, Ini::Add(resto));
            }
            false
        }
        _ => false,
    }
}

fn escrito(e: &Expr) -> bool {
    match &e.k {
        K::Defecto => false,
        K::IniMat(v) if e.t == Tipo::Nulo => v.iter().any(escrito),
        _ => true,
    }
}

impl Expr {
    /// Saca la expresión, envuelta en una conversión al tipo del destino si difiere.
    fn tomar_como(&mut self, t: &Tipo) -> Expr {
        let e = self.tomar();
        if e.t == *t {
            e
        } else if matches!(e.k, K::Int(_)) && (t.es_entero() || *t == Tipo::Bool) {
            Expr { k: e.k, t: t.clone() }
        } else { Expr { k: K::Cast(Box::new(e)), t: t.clone() } }
    }
}

fn coleccion(m: &Modulo, ti: &Tipo) -> bool {
    m.supertipos(ti).is_some_and(|v| v.iter().any(|x| x.es("System.Collections", "IEnumerable")))
}

/// ¿Puede `a` llevar un inicializador más de esa clase? Se pregunta antes de desmontar la sentencia.
pub fn admite(m: &Modulo, a: &Expr, es_add: bool, indice: bool) -> bool {
    match &a.k {
        K::IniObj(_, v) => matches!(v.first(), Some(Ini::Add(_))) == es_add,
        K::Con(..) => !es_add && !indice,
        // Un delegado o `Nullable` no admite inicializador.
        K::Nuevo(mm, args) => !mm.de("System", "Nullable`1") && !args.iter().any(|x| matches!(x.k, K::DirFunc(..))),
        // Con un constructor propio sin parámetros `new T()` ya no equivale al valor por defecto.
        K::Defecto => m.es_valor(&a.t) == Some(true) && !es_add && m.info(&a.t).is_some_and(|x| !x.metodos.get(".ctor").into_iter().flatten().any(|c| c.firma.params.is_empty())),
        K::Llamar { m: mm, .. } => &*mm.nombre == "<Clone>$" && !es_add && !indice,
        _ => false,
    }
}

pub fn poner(m: &Modulo, a: &mut Expr, i: Ini) -> bool {
    if !admite(m, a, matches!(i, Ini::Add(_)), matches!(i, Ini::Indice(..))) {
        return false;
    }
    match &mut a.k {
        K::IniObj(_, v) | K::Con(_, v) => v.push(i),
        K::Nuevo(..) => {
            let o = a.tomar();
            let t = o.t.clone();
            *a = Expr { k: K::IniObj(Box::new(o), vec![i]), t };
        }
        K::Defecto => {
            let ctor = RefMetodo { decl: a.t.clone(), nombre: ".ctor".into(), firma: Firma { conv: 0x20, n_gen: 0, ret: Tipo::Void, params: vec![], centinela: None }, gen_args: vec![], ret: Tipo::Void, params: vec![], def: 0 };
            let t = a.t.clone();
            *a = Expr { k: K::IniObj(Box::new(Expr { k: K::Nuevo(Arc::new(ctor), vec![]), t: t.clone() }), vec![i]), t };
        }
        // r with { ... }
        K::Llamar { args, .. } => {
            let o = args[0].tomar();
            *a = Expr { k: K::Con(Box::new(o), vec![i]), t: a.t.clone() };
        }
        _ => return false,
    }
    true
}

fn interpolar(a: &mut Expr, mm: &RefMetodo, args: &mut Vec<Expr>) -> bool {
    if let K::Nuevo(_, x) = &a.k {
        if x.len() != 2 || x.iter().any(|x| x.es_int().is_none()) {
            return false;
        }
        a.k = K::Interp(vec![]);
    }
    let K::Interp(v) = &mut a.k else { return false };
    match &*mm.nombre {
        "AppendLiteral" => {
            let K::Cad(s) = &args[1].k else { return false };
            match v.last_mut() {
                Some(Trozo::Lit(p)) => *p = p.iter().chain(s.iter()).copied().collect::<Vec<_>>().into(),
                _ => v.push(Trozo::Lit(s.clone())),
            }
            true
        }
        "AppendFormatted" => {
            let (mut ancho, mut formato) = (None, None);
            for x in &args[2..] {
                match (&x.k, &x.t) {
                    (K::Int(_), _) => ancho = Some(x.clone()),
                    (K::Cad(s), _) => formato = Some(s.clone()),
                    (K::Nulo, _) => {}
                    _ => return false,
                }
            }
            // El formato va escrito tal cual: no puede llevar llaves.
            if formato.as_ref().is_some_and(|f| f.is_empty() || f.iter().any(|c| matches!(*c, 0x7b | 0x7d))) {
                return false;
            }
            // El tipo estático decide la sobrecarga.
            let x = args[1].tomar_como(&mm.params[0]);
            v.push(Trozo::Val(x, ancho, formato));
            true
        }
        _ => false,
    }
}

/// Formas de la biblioteca que leen datos incrustados: `ReadOnlySpan<T>` sobre un campo con RVA.
pub fn sobre_datos(m: &Modulo, e: &mut Expr) {
    let ros = |t: &Tipo| if t.es("System", "ReadOnlySpan`1") { t.args().first().cloned() } else { None };
    let Some(te) = ros(&e.t) else { return };
    let v = match &e.k {
        K::Llamar { m: mm, args, .. } if mm.es("System.Runtime.CompilerServices", "RuntimeHelpers", "CreateSpan") => {
            let [Expr { k: K::TokCampo(f), .. }] = args.as_slice() else { return };
            let Some(n) = tam_campo(m, f.def) else { return };
            let Some(tam) = m.subyacente(&te).tam().filter(|t| *t > 0) else { return };
            elementos(m, f.def, &te, n / tam as usize)
        }
        K::Nuevo(_, args) => {
            let [p, n] = args.as_slice() else { return };
            let mut p = p;
            while let K::Conv(x, ..) | K::Cast(x) = &p.k {
                p = x;
            }
            let (K::DirCampo(None, f), Some(n)) = (&p.k, n.es_int().filter(|n| *n >= 0)) else { return };
            // Con un octeto nulo detrás es un literal UTF-8.
            if te == Tipo::U1 && tam_campo(m, f.def) == Some(n as usize + 1) {
                if let Some(d) = datos(m, f.def, n as usize + 1) {
                    if d.last() == Some(&0) && std::str::from_utf8(d).is_ok() {
                        e.k = K::Utf8(d[..n as usize].into());
                        return;
                    }
                }
            }
            elementos(m, f.def, &te, n as usize)
        }
        _ => return,
    };
    if let Some(v) = v {
        let mt = Tipo::Mat(Arc::new(te), 0);
        e.k = K::Cast(Box::new(Expr { k: K::IniMat(v), t: mt }));
    }
}

/// Tamaño del tipo de un campo con datos.
fn tam_campo(m: &Modulo, campo: u32) -> Option<usize> {
    if campo == 0 {
        return None;
    }
    let ti = m.tipo_campo(campo);
    if let Some(n) = ti.tam() {
        return Some(n as usize);
    }
    let d = ti.nom()?.def;
    let me = &m.meta;
    (1..=me.filas(t::CLASSLAYOUT)).find(|f| me.celda(t::CLASSLAYOUT, *f, 2) == d).map(|f| me.celda(t::CLASSLAYOUT, f, 1) as usize)
}
