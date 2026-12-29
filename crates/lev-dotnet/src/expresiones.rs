//! Llamadas a la biblioteca que en C# se escriben con un operador o un literal.

use crate::ir::*;
use crate::modulo::{Modulo, RefMetodo, tipo_system};
use crate::tipos::Tipo;

/// `Nullable<T>`.
pub fn anulable(t: Tipo) -> Tipo {
    let Tipo::N(n, _) = tipo_system("Nullable`1") else { return t };
    Tipo::N(n, vec![t].into())
}

pub fn extension_ambigua(m: &Modulo, mm: &RefMetodo) -> bool {
    let v = m.extensiones(&mm.nombre);
    let d = mm.decl.nom().map_or(0, |n| n.def);
    v.iter().any(|x| *x != d)
}

fn b(e: Expr) -> Box<Expr> {
    Box::new(e)
}

/// Suma de cadenas equivalente a `String.Concat`.
fn concatenar(v: Vec<Expr>) -> Option<Expr> {
    if v.len() < 2 || !v[..2].iter().any(|e| e.t == Tipo::Cadena) {
        return None;
    }
    let mut it = v.into_iter();
    let mut r = it.next()?;
    for x in it {
        r = Expr { k: K::Bin(Op::Mas, b(r), b(x), false), t: Tipo::Cadena };
    }
    Some(r)
}

/// Reescribe una llamada (con argumentos aún sin ajustar) si tiene forma propia en C#.
pub fn llamada_especial(_m: &Modulo, mm: &RefMetodo, args: &mut Vec<Expr>, _ti: &Tipo) -> Option<Expr> {
    if mm.es("System", "String", "Concat") && !mm.con_this() {
        if mm.params.len() >= 2 && mm.params.iter().all(|p| *p == Tipo::Cadena) {
            return concatenar(std::mem::take(args));
        }
        if let [Expr { k: K::IniMat(v), t: Tipo::Mat(e, 0) }] = args.as_mut_slice() {
            if **e == Tipo::Cadena && v.len() >= 2 {
                return concatenar(std::mem::take(v));
            }
        }
        return None;
    }
    None
}

/// Literal decimal para `new decimal(...)` con argumentos constantes.
pub fn decimal(mm: &RefMetodo, args: &[Expr]) -> Option<String> {
    let v: Vec<i64> = args.iter().map(|a| a.es_int()).collect::<Option<_>>()?;
    let ent = match (v.as_slice(), mm.params.first()?) {
        ([lo, mid, hi, neg, esc], _) => {
            let n = (*lo as u32 as u128) | (*mid as u32 as u128) << 32 | (*hi as u32 as u128) << 64;
            return Some(texto_decimal(n, *neg != 0, *esc as u32));
        }
        ([x], Tipo::I4 | Tipo::I8) => (x.unsigned_abs() as u128, *x < 0),
        ([x], Tipo::U4) => (*x as u32 as u128, false),
        ([x], Tipo::U8) => (*x as u64 as u128, false),
        _ => return None,
    };
    Some(texto_decimal(ent.0, ent.1, 0))
}

pub fn texto_decimal(n: u128, neg: bool, esc: u32) -> String {
    let mut s = n.to_string();
    let esc = esc as usize;
    if esc > 0 {
        while s.len() <= esc {
            s.insert(0, '0');
        }
        s.insert(s.len() - esc, '.');
    }
    format!("{}{s}m", if neg { "-" } else { "" })
}

/// `((Func<T>)(() => { … }))()`: un bloque con sentencias donde C# solo admite una expresión.
pub fn invocar_lambda(cuerpo: Vec<Sent>, ret: Tipo) -> Expr {
    let Tipo::N(n, _) = tipo_system("Func`1") else { return Expr { k: K::Defecto, t: ret } };
    let td = Tipo::N(n, vec![ret.clone()].into());
    let l = Lambda { params: vec![], cuerpo, asinc: false, estatica: false, modos: vec![], ret: ret.clone() };
    let m = RefMetodo {
        decl: td.clone(),
        nombre: "Invoke".into(),
        firma: crate::tipos::Firma { conv: 0x20, n_gen: 0, ret: Tipo::Var(0), params: vec![], centinela: None },
        gen_args: vec![],
        ret: ret.clone(),
        params: vec![],
        def: 0,
    };
    let f = Expr { k: K::Lambda(Box::new(l)), t: td };
    Expr { k: K::Llamar { m: std::sync::Arc::new(m), virt: true, constr: None, args: vec![f], forma: 0 }, t: ret }
}
