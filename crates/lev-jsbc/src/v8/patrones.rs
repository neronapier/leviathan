//! Secuencias fijas de instrucciones con que V8 escribe lo que en JavaScript es una sola cosa.
//!
//! Un patrón es una lista de instrucciones separadas por `;`. Los nombres se ligan al primer registro que
//! aparece y después han de coincidir; `_` vale para todo; `'x` es una constante de texto; `:x`, una raíz;
//! `%x`, una función interna; `#n`, un número; `@x`, el destino de un salto; y `x>` delante de una
//! instrucción exige que sea ese destino. V8 intercala copias (`Mov`) donde le conviene: se apuntan aparte.
use super::funciones::{Archivo, Codigo, Instr};
use super::memoria::Val;

#[derive(Default, Clone)]
pub struct Casado {
    regs: Vec<(&'static str, i32)>,
    saltos: Vec<(&'static str, u32)>,
    /// Copias intercaladas y número de instrucciones del patrón que las preceden.
    pub copias: Vec<(usize, i32, i32)>,
    /// Instrucción que sigue al patrón.
    pub sigue: usize,
}

impl Casado {
    pub fn r(&self, n: &str) -> i32 { self.regs.iter().find(|x| x.0 == n).map_or(0, |x| x.1) }
    pub fn a(&self, n: &str) -> u32 { self.saltos.iter().find(|x| x.0 == n).map_or(0, |x| x.1) }
    /// Copia con solo esos registros.
    pub fn solo(&self, n: &[&str]) -> Casado { Casado { regs: self.regs.iter().filter(|x| n.contains(&x.0)).copied().collect(), ..Default::default() } }
    fn liga(&mut self, n: &'static str, v: i32) -> bool { match self.regs.iter().find(|x| x.0 == n) { Some(x) => x.1 == v, None => { self.regs.push((n, v)); true } } }
    fn va(&mut self, n: &'static str, v: u32) -> bool { match self.saltos.iter().find(|x| x.0 == n) { Some(x) => x.1 == v, None => { self.saltos.push((n, v)); true } } }
}

pub fn casa(ar: &Archivo, c: &Codigo, k: usize, patron: &'static str, previo: Option<&Casado>) -> Option<Casado> {
    let mut r = previo.cloned().unwrap_or_default();
    r.copias.clear();
    let mut k = k;
    for (n, p) in patron.split(';').enumerate() {
        let mut p = p.split_whitespace().peekable();
        // Las copias intercaladas no tocan los registros del patrón.
        let quiere = p.clone().find(|x| !x.ends_with('>'))?;
        while quiere != "Mov" && quiere != "_" && c.ins.get(k)?.op == "Mov" { let i = &c.ins[k]; r.copias.push((n, i.a[0], i.a[1])); k += 1 }
        let i: &Instr = c.ins.get(k)?;
        while let Some(e) = p.peek().and_then(|x| x.strip_suffix('>')) { if !r.va(e, i.pos) { return None } p.next(); }
        let op = p.next()?;
        if op != "_" && i.op != op && !(op.starts_with("Jump") && i.op.strip_suffix("Constant") == Some(op)) { return None }
        for (j, x) in p.enumerate() {
            let v = *i.a.get(j)?;
            let con = |v: i32| c.constantes.get(v as usize).copied().unwrap_or(Val::Nada);
            let bien = match x.as_bytes()[0] {
                b'_' => true,
                b'\'' => ar.m.cadena(con(v)).is_some_and(|s| s.iter().copied().eq(x[1..].encode_utf16())),
                b':' => ar.m.raiz_de(con(v)) == &x[1..],
                b'%' => { let t = ar.m.t; let n = if op == "InvokeIntrinsic" { t.intrinsecas.get(v as usize) } else { t.internas.get(v as usize) }; n.is_some_and(|n| *n == &x[1..] || x.ends_with('*') && n.starts_with(&x[1..x.len() - 1])) }
                b'#' => x[1..].parse() == Ok(v),
                b'@' => { let d = i.salto(&c.constantes)?.ok()?; r.va(&x[1..], d) }
                _ => r.liga(x, v),
            };
            if !bien { return None }
        }
        k += 1;
    }
    // Copiar algo que el propio patrón calcula obliga a escribirlo por su nombre: no vale.
    if r.copias.iter().any(|c| r.regs.iter().any(|x| x.1 == c.1 && !["o", "it", "i", "m", "n", "d", "t"].contains(&x.0))) { return None }
    r.sigue = k;
    Some(r)
}
