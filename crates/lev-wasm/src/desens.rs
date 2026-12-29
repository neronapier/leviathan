//! Desensamblado textual para lo que no se puede traducir.

use wasmparser::*;

/// Nombre textual de una instrucción con sus operandos inmediatos.
pub fn mnemonico(op: &Operator) -> String {
    let s = format!("{op:?}");
    let (n, resto) = s.split_once([' ', '(']).map_or((&*s, ""), |(a, b)| (a, b));
    let mut r = String::new();
    let mut previa = ' ';
    for c in n.chars() {
        let corte = c.is_ascii_uppercase() && !r.is_empty() && !(previa == 'x' && c == 'X');
        if corte {
            r.push('_');
        }
        r.push(c.to_ascii_lowercase());
        previa = c;
    }
    for p in ["i32", "i64", "f32", "f64", "local", "global", "memory", "table", "ref", "struct", "array", "elem", "data"] {
        if let Some(x) = r.strip_prefix(p).and_then(|x| x.strip_prefix('_')) {
            r = format!("{p}.{x}");
            break;
        }
    }
    let resto = resto.trim_matches(['{', '}', ' ', ')']);
    if resto.is_empty() { r } else { format!("{r} {resto}") }
}

pub fn desensambla(b: &FunctionBody) -> Vec<String> {
    let mut v = vec![];
    let mut h = 1usize;
    let Ok(r) = b.get_operators_reader() else { return vec!["(cuerpo ilegible)".into()] };
    for x in r.into_iter_with_offsets() {
        let Ok((op, d)) = x else {
            v.push("(instrucción ilegible)".into());
            break;
        };
        if matches!(op, Operator::End | Operator::Else | Operator::Catch { .. } | Operator::CatchAll | Operator::Delegate { .. }) {
            h = h.saturating_sub(1);
        }
        v.push(format!("{d:6x}: {}{}", "  ".repeat(h.min(40)), mnemonico(&op)));
        if matches!(op, Operator::Block { .. } | Operator::Loop { .. } | Operator::If { .. } | Operator::Else | Operator::Try { .. } | Operator::TryTable { .. } | Operator::Catch { .. } | Operator::CatchAll) {
            h += 1;
        }
    }
    v
}
