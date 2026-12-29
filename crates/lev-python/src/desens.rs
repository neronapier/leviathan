//! Desensamblado legible, para lo que no se pudo reconstruir.

use crate::instr::{crudas, posiciones};
use crate::marshal::{Modulo, Valor};

fn breve(m: &Modulo, v: &Valor) -> String {
    let t = match v {
        Valor::Codigo(k) => format!("<código {}>", m.codigos[*k].nombre),
        Valor::Tupla(t) | Valor::Lista(t) | Valor::Congelado(t) | Valor::Rebanada(t) => {
            let l: Vec<String> = t.v.iter().take(12).map(|x| if x.peso() > 20 { "…".into() } else { breve(m, x) }).collect();
            format!("({}{})", l.join(", "), if t.v.len() > 12 { ", …" } else { "" })
        }
        Valor::Txt(s) => format!("{:?}", s.chars().take(80).collect::<String>()),
        Valor::TxtRaro(_) => "<texto con sustitutos>".into(),
        Valor::Bytes(b) => format!("<{} bytes>", b.len()),
        Valor::Real(b) => format!("{:?}", f64::from_bits(*b)),
        Valor::Ent(i) => i.to_string(),
        Valor::EntGrande(s, h) => format!("{}0x{h}", if *s { "-" } else { "" }),
        Valor::Nada => "None".into(),
        Valor::Si => "True".into(),
        Valor::No => "False".into(),
        x => format!("{x:?}"),
    };
    t.replace(['\n', '\r'], " ")
}

pub fn desensambla(m: &Modulo, k: usize) -> Vec<String> {
    let c = &m.codigos[k];
    let pos = posiciones(m.ver, c);
    let mut r = vec![];
    let mut previa = 0;
    let limpio = |s: &str| s.replace(['\n', '\r'], " ");
    for i in crudas(m.ver, &c.code) {
        if matches!(i.nombre, "CACHE" | "") && i.arg == 0 && i.cod == 0 {
            continue;
        }
        let l = pos.get(i.desp as usize / 2).map_or(0, |p| (p >> 16) as u32);
        let lin = if l != previa && l != 0 { format!("{l:>5}") } else { "     ".into() };
        previa = l;
        let a = i.arg as usize;
        let n = |x: usize| c.names.get(x).map(|s| limpio(s)).unwrap_or_default();
        let lo = |x: usize| c.locales.get(x).map(|s| limpio(s)).unwrap_or_default();
        let info = match i.nombre {
            _ if i.destino.is_some() => format!("→ {}", i.destino.unwrap_or(0)),
            "LOAD_CONST" | "RETURN_CONST" | "KW_NAMES" => c.consts.get(a).map(|v| breve(m, v)).unwrap_or_default(),
            "LOAD_GLOBAL" if m.ver >= 11 => n(a >> 1),
            "LOAD_ATTR" if m.ver >= 12 => n(a >> 1),
            "LOAD_SUPER_ATTR" => n(a >> 2),
            "LOAD_FAST_LOAD_FAST" | "LOAD_FAST_BORROW_LOAD_FAST_BORROW" | "STORE_FAST_LOAD_FAST" | "STORE_FAST_STORE_FAST" => format!("{}, {}", lo(a >> 4), lo(a & 15)),
            x if x.contains("_FAST") => lo(a),
            x if x.contains("DEREF") || x.contains("CLOSURE") => {
                if m.ver >= 11 {
                    lo(a)
                } else {
                    c.celdas.iter().chain(&c.libres).nth(a).map(|s| limpio(s)).unwrap_or_default()
                }
            }
            x if x.contains("NAME") || x.contains("GLOBAL") || x.contains("ATTR") || x == "LOAD_METHOD" || x == "IMPORT_FROM" => n(a),
            _ => String::new(),
        };
        let nombre = if i.nombre.is_empty() { format!("<{}>", i.cod) } else { i.nombre.into() };
        r.push(format!("{lin} {:>6} {nombre:<28} {a:<6} {info}", i.desp).trim_end().to_string());
    }
    r
}
