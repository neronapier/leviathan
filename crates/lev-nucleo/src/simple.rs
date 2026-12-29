//! Reglas que acercan la semántica exacta a lo que escribiría una persona.
//! Cada regla es una igualdad para todas las entradas: `tests/reglas.rs` las comprueba.
use crate::ir::*;

fn hijo(g: &Grafo, i: Id, op: B) -> Option<(Id, Id)> {
    if let Nodo::Bin(o, a, b) = g.n(i) { (o == op).then_some((a, b)) } else { None }
}
fn hijo_un(g: &Grafo, i: Id, op: U) -> Option<Id> {
    if let Nodo::Un(o, a) = g.n(i) { (o == op).then_some(a) } else { None }
}

/// Si `i` es el desbordamiento de `a - b`, devuelve los operandos.
fn desborda_resta(g: &mut Grafo, i: Id) -> Option<(Id, Id)> {
    let (x, z) = hijo(g, i, B::Slt)?;
    if g.constante(z) != Some(0) {
        return None;
    }
    let (p, q) = hijo(g, x, B::And)?;
    for (p, q) in [(p, q), (q, p)] {
        // `a ^ k` con k = todo unos se guarda como negación.
        let pares = match (hijo(g, p, B::Xor), hijo_un(g, p, U::Not)) {
            (Some((a, b)), _) => vec![(a, b), (b, a)],
            (_, Some(a)) => { let m = g.k(u64::MAX, g.w(a)); vec![(a, m), (m, a)] }
            _ => vec![],
        };
        for (a, b) in pares {
            let r = bin(g, B::Sub, a, b);
            if bin(g, B::Xor, a, r) == q {
                return Some((a, b));
            }
        }
    }
    None
}
/// Signo de `a - b`.
fn es_signo_resta(g: &mut Grafo, i: Id, a: Id, b: Id) -> bool {
    let r = bin(g, B::Sub, a, b);
    let z = g.k(0, g.w(a));
    bin(g, B::Slt, r, z) == i
}
fn negada(g: &mut Grafo, i: Id) -> Id {
    un(g, U::Not, i, 1)
}

/// Lo que da `f` para ese nodo sin simplificar; si ya se hizo en este grafo, lo que dio.
fn repartir(g: &mut Grafo, n: (Nodo, u8), f: impl FnOnce(&mut Grafo) -> Id) -> Id {
    if let Some(i) = g.repartidos.get(&n) {
        return *i;
    }
    let i = f(g);
    g.repartidos.insert(n, i);
    i
}
pub fn un(g: &mut Grafo, op: U, a: Id, w: u8) -> Id {
    if op == U::Trunc && w < g.w(a) && matches!(g.n(a), Nodo::Bin(..) | Nodo::Si(..) | Nodo::Un(U::Not | U::Neg, _)) {
        return repartir(g, (Nodo::Un(op, a), w), |g| un_de(g, op, a, w));
    }
    un_de(g, op, a, w)
}
fn un_de(g: &mut Grafo, op: U, a: Id, w: u8) -> Id {
    let wa = g.w(a);
    if op == U::Trunc && w < wa {
        if w == 1 {
            // SAHF y similares toman banderas sueltas de un registro montado por partes.
            if posibles(g, a, 8) & 1 == 0 {
                return g.k(0, 1);
            }
            let x = sin_ajenos(g, a, 1, &mut 48);
            if x != a {
                return un(g, op, x, w);
            }
        }
        match g.n(a) {
            Nodo::Bin(o @ (B::Add | B::Sub | B::Mul | B::And | B::Or | B::Xor), x, y) => {
                // Los bits bajos del resultado solo dependen de los bits bajos.
                let util = |g: &Grafo, i: Id| !matches!(g.n(i), Nodo::Tmp(_) | Nodo::Phi(_) | Nodo::Reg(_) | Nodo::Indef(_));
                if util(g, x) || util(g, y) {
                    let (x, y) = (un(g, U::Trunc, x, w), un(g, U::Trunc, y, w));
                    return bin(g, o, x, y);
                }
            }
            Nodo::Bin(B::Shl, x, k) => {
                if let Some(k) = g.constante(k) {
                    let x = un(g, U::Trunc, x, w);
                    let k = g.k(k.min(w as u64), w);
                    return bin(g, B::Shl, x, k);
                }
            }
            // AH, CH: el resto del registro no cuenta.
            Nodo::Bin(B::Shr, x, k) if g.constante(k).is_some() && matches!(g.n(x), Nodo::Bin(B::Or | B::And, ..)) => {
                if posibles(g, a, 8) & masc(w) == 0 { return g.k(0, w) }
                let x = sin_ajenos(g, a, masc(w), &mut 48);
                if x != a { return un(g, op, x, w) }
            }
            Nodo::Un(o @ (U::Not | U::Neg), x) => {
                let x = un(g, U::Trunc, x, w);
                return un(g, o, x, w);
            }
            Nodo::Si(c, x, y) => {
                let (x, y) = (un(g, U::Trunc, x, w), un(g, U::Trunc, y, w));
                return si(g, c, x, y);
            }
            _ => {}
        }
    }
    if op == U::Not && w == 1 {
        // no(a < b) con a constante y similares se deja a la escritura de C.
        if let Some((x, y)) = hijo(g, a, B::Xor) {
            if g.constante(y).is_none() {
                let n = negada(g, x);
                if !matches!(g.n(n), Nodo::Un(U::Not, _)) {
                    return bin(g, B::Xor, n, y);
                }
            }
        }
    }
    g.un(op, a, w)
}

pub fn si(g: &mut Grafo, c: Id, a: Id, b: Id) -> Id {
    // Lo que sigue solo vale para condiciones de un bit.
    if g.w(c) != 1 {
        return g.si(c, a, b);
    }
    // -x < 0 ? x : -x  es  x < 0 ? -x : x
    if let (Some((p, z)), Some(x)) = (hijo(g, c, B::Slt), hijo_un(g, b, U::Neg)) {
        if p == b && x == a && g.constante(z) == Some(0) {
            let c = bin(g, B::Slt, x, z);
            return g.si(c, b, x);
        }
    }
    if let Some(x) = hijo_un(g, c, U::Not) {
        return si(g, x, b, a);
    }
    if g.w(a) == 1 {
        match (g.constante(a), g.constante(b)) {
            (Some(1), Some(0)) => return c,
            (Some(0), Some(1)) => return negada(g, c),
            (Some(1), None) => return bin(g, B::Or, c, b),
            (None, Some(0)) => return bin(g, B::And, c, a),
            _ => {}
        }
    }
    g.si(c, a, b)
}

pub fn bin(g: &mut Grafo, op: B, a: Id, b: Id) -> Id {
    if matches!(op, B::And | B::Shr) && matches!(g.n(a), Nodo::Bin(B::Or | B::Xor | B::And, ..)) && g.constante(b).is_some() {
        return repartir(g, (Nodo::Bin(op, a, b), g.w(a)), |g| bin_de(g, op, a, b));
    }
    bin_de(g, op, a, b)
}
fn bin_de(g: &mut Grafo, op: B, a: Id, b: Id) -> Id {
    let w = g.w(a);
    if w == 1 {
        // Con un bit, estas cuentas son lógica; y con signo, 1 es -1.
        match op {
            B::Mul => return bin(g, B::And, a, b),
            B::Add | B::Sub => return bin(g, B::Xor, a, b),
            B::Ult | B::Slt => {
                let (a, b) = if op == B::Ult { (a, b) } else { (b, a) };
                let a = negada(g, a);
                return bin(g, B::And, a, b);
            }
            _ => {}
        }
    }
    let kb = g.constante(b);
    // Operaciones sobre valores extendidos: se hacen en el ancho corto.
    let (za, zb) = (hijo_un(g, a, U::Zext), hijo_un(g, b, U::Zext));
    match (op, za, zb) {
        (B::And, x, y) if x.is_some() || y.is_some() => {
            // Los bits altos del extendido son cero: anulan los del otro.
            let (c, o) = match (x, y) {
                (Some(x), Some(y)) if g.w(y) < g.w(x) => (y, a),
                (Some(x), _) => (x, b),
                (_, y) => (y.unwrap(), a),
            };
            let wc = g.w(c);
            let t = un(g, U::Trunc, o, wc);
            let r = bin(g, B::And, c, t);
            return un(g, U::Zext, r, w);
        }
        (B::Or | B::Xor, Some(x), Some(y)) if g.w(x) == g.w(y) => {
            let r = bin(g, op, x, y);
            return un(g, U::Zext, r, w);
        }
        (B::Eq | B::Ult, Some(x), Some(y)) if g.w(x) == g.w(y) => return bin(g, op, x, y),
        // Un valor extendido nunca es negativo.
        (B::Slt, Some(x), Some(y)) if g.w(x) == g.w(y) => return bin(g, B::Ult, x, y),
        (B::Ult | B::Slt, Some(x), None) if kb.is_some_and(|k| op == B::Ult || signo(k, w) >= 0) => {
            let (k, wx) = (kb.unwrap(), g.w(x));
            if k > masc(wx) {
                return g.k(1, 1);
            }
            let k = g.k(k, wx);
            return bin(g, B::Ult, x, k);
        }
        _ => {}
    }
    match op {
        B::Xor if w == 1 => {
            for (s, o) in [(a, b), (b, a)] {
                if let Some((x, y)) = desborda_resta(g, o) {
                    if es_signo_resta(g, s, x, y) {
                        return bin(g, B::Slt, x, y);
                    }
                }
            }
        }
        B::Or => {
            if w == 1 {
                if let (Some((x, j)), Some((y, k))) = (hijo(g, a, B::Eq), hijo(g, b, B::Eq)) {
                    if let (true, Some(j), Some(k)) = (x == y, g.constante(j), g.constante(k)) {
                        if matches!((j, k), (0, 1) | (1, 0)) && g.w(x) > 1 {
                            let d = g.k(2, g.w(x));
                            return g.bin(B::Ult, x, d);
                        }
                    }
                }
                for (e, l) in [(a, b), (b, a)] {
                    let (Some((x, y)), Nodo::Bin(o @ (B::Slt | B::Ult), p, q)) = (hijo(g, e, B::Eq), g.n(l)) else { continue };
                    if (x, y) == (p, q) || (y, x) == (p, q) {
                        let m = bin(g, o, q, p);
                        return negada(g, m);
                    }
                }
            }
        }
        B::Sub if g.constante(a) == Some(0) => return un(g, U::Neg, b, w),
        B::Eq => {
            if let Some(k) = kb {
                if w == 1 {
                    return if k == 1 { a } else { negada(g, a) };
                }
                match g.n(a) {
                    Nodo::Bin(B::Sub, x, y) if k == 0 => return bin(g, B::Eq, x, y),
                    Nodo::Bin(B::Xor, x, y) if k == 0 => return bin(g, B::Eq, x, y),
                    Nodo::Bin(B::Add, x, y) => {
                        if let Some(c) = g.constante(y) {
                            let k = g.k(k.wrapping_sub(c), w);
                            return bin(g, B::Eq, x, k);
                        }
                    }
                    Nodo::Un(U::Zext, x) => {
                        let wx = g.w(x);
                        if k > masc(wx) {
                            return g.k(0, 1);
                        }
                        let k = g.k(k, wx);
                        return bin(g, B::Eq, x, k);
                    }
                    // Comprobar bits sueltos no necesita recortar antes el valor.
                    Nodo::Bin(B::And, x, m) if k == 0 => {
                        if let (Some(y), Some(m)) = (hijo_un(g, x, U::Trunc), g.constante(m)) {
                            let wy = g.w(y);
                            let (m, z) = (g.k(m, wy), g.k(0, wy));
                            let y = bin(g, B::And, y, m);
                            return bin(g, B::Eq, y, z);
                        }
                    }
                    Nodo::Un(U::Neg, x) if k == 0 => return bin(g, B::Eq, x, b),
                    _ => {}
                }
            }
        }
        B::Add => {
            // x·a + x·b = x·(a + b)
            let fac = |g: &Grafo, i: Id| match g.n(i) {
                Nodo::Bin(B::Mul, x, k) => g.constante(k).map(|k| (x, k)),
                Nodo::Bin(B::Shl, x, k) => g.constante(k).filter(|k| *k < w as u64).map(|k| (x, 1u64 << k)),
                Nodo::Const(_) => None,
                _ => Some((i, 1)),
            };
            if let (Some((x, j)), Some((y, k))) = (fac(g, a), fac(g, b)) {
                if x == y {
                    let k = g.k(j.wrapping_add(k), w);
                    return g.bin(B::Mul, x, k);
                }
            }
        }
        B::Ult => {
            if kb == Some(1) {
                let z = g.k(0, w);
                return bin(g, B::Eq, a, z);
            }
            if g.constante(a) == Some(0) {
                let e = bin(g, B::Eq, b, a);
                return negada(g, e);
            }
        }
        B::Shr => {
            if let Some(k) = kb {
                match g.n(a) {
                    Nodo::Un(U::Zext, x) if k >= g.w(x) as u64 => return g.k(0, w),
                    Nodo::Bin(o @ (B::Or | B::And | B::Xor), x, y) if parcial(g, x) || parcial(g, y) => {
                        let (x, y) = (bin(g, B::Shr, x, b), bin(g, B::Shr, y, b));
                        return bin(g, o, x, y);
                    }
                    Nodo::Bin(B::Shl, x, j) if g.constante(j) == kb && k < w as u64 => {
                        let m = g.k(masc(w) >> k, w);
                        return bin(g, B::And, x, m);
                    }
                    // Quedarse con 8, 16 o 32 bits y colocarlos en otro sitio: `(x << 48) >> 46`.
                    Nodo::Bin(B::Shl, x, j) if k < w as u64 && g.constante(j).is_some_and(|j| [8, 16, 32].map(|n| (w as u64).checked_sub(n)).contains(&Some(j)) && j > 0) => {
                        let j = g.constante(j).unwrap_or(0);
                        let t = un(g, U::Trunc, x, w - j as u8);
                        let t = un(g, U::Zext, t, w);
                        let s = g.k(j.abs_diff(k), w);
                        return bin(g, if j > k { B::Shl } else { B::Shr }, t, s);
                    }
                    Nodo::Bin(B::Shr, x, j) => {
                        if let Some(j) = g.constante(j) {
                            let s = g.k(j.saturating_add(k).min(w as u64), w);
                            return bin(g, B::Shr, x, s);
                        }
                    }
                    _ => {}
                }
            }
        }
        B::And => {
            if let Some(m) = kb {
                if posibles(g, a, 6) & m == 0 {
                    return g.k(0, w);
                }
                let x = sin_ajenos(g, a, m, &mut 48);
                if x != a {
                    return bin(g, B::And, x, b);
                }
                match g.n(a) {
                    Nodo::Un(U::Zext, x) => {
                        let wx = g.w(x);
                        if m & masc(wx) == masc(wx) {
                            return a;
                        }
                        let k = g.k(m, wx);
                        let y = bin(g, B::And, x, k);
                        return un(g, U::Zext, y, w);
                    }
                    Nodo::Bin(B::And, x, y) => {
                        if let Some(n) = g.constante(y) {
                            let k = g.k(m & n, w);
                            return bin(g, B::And, x, k);
                        }
                    }
                    Nodo::Bin(o @ (B::Or | B::Xor), x, y) if parcial(g, x) || parcial(g, y) => {
                        let (x, y) = (bin(g, B::And, x, b), bin(g, B::And, y, b));
                        return bin(g, o, x, y);
                    }
                    Nodo::Bin(B::Shl, _, k) if g.constante(k).is_some_and(|k| m & (masc(w) << k.min(63)) & masc(w) == 0) => return g.k(0, w),
                    // Quedarse con los bits bajos es truncar y extender.
                    _ if [8, 16, 32].contains(&m.count_ones()) && m == masc(m.count_ones() as u8) && (m.count_ones() as u8) < w => {
                        let t = un(g, U::Trunc, a, m.count_ones() as u8);
                        return un(g, U::Zext, t, w);
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
    g.bin(op, a, b)
}
/// Valor que solo ocupa una parte del ancho: conviene repartir máscaras y desplazamientos sobre él.
fn parcial(g: &Grafo, i: Id) -> bool {
    matches!(g.n(i), Nodo::Un(U::Zext, _)) || matches!(g.n(i), Nodo::Bin(B::Shl | B::And, _, k) if g.constante(k).is_some())
}
/// Bits que pueden valer 1.
fn posibles(g: &Grafo, i: Id, prof: u8) -> u64 {
    let w = g.w(i);
    let k = |x: Id| g.constante(x).filter(|k| *k < w as u64);
    let baja = |x: Id| posibles(g, x, prof - 1);
    masc(w) & match g.n(i) {
        Nodo::Const(c) => c,
        _ if prof == 0 => u64::MAX,
        Nodo::Un(U::Zext | U::Trunc, x) => baja(x),
        Nodo::Bin(B::And, x, y) => baja(x) & baja(y),
        Nodo::Bin(B::Or | B::Xor, x, y) => baja(x) | baja(y),
        Nodo::Bin(B::Shl, x, n) if k(n).is_some() => baja(x) << k(n).unwrap(),
        Nodo::Bin(B::Shr, x, n) if k(n).is_some() => baja(x) >> k(n).unwrap(),
        _ => u64::MAX,
    }
}
/// La misma expresión, si solo cuentan los bits de `m`, sin los trozos que no los tocan. Así una prueba sobre
/// AH no arrastra lo que había en el resto del registro. `queda` acota el trabajo.
fn sin_ajenos(g: &mut Grafo, i: Id, m: u64, queda: &mut u32) -> Id {
    if *queda == 0 {
        return i;
    }
    *queda -= 1;
    let w = g.w(i);
    let m = m & masc(w);
    let n = |g: &Grafo, k: Id| g.constante(k).filter(|k| *k < w as u64);
    match g.n(i) {
        Nodo::Bin(o @ (B::Or | B::Xor), x, y) => {
            if posibles(g, x, 6) & m == 0 {
                return sin_ajenos(g, y, m, queda);
            }
            if posibles(g, y, 6) & m == 0 {
                return sin_ajenos(g, x, m, queda);
            }
            let (p, q) = (sin_ajenos(g, x, m, queda), sin_ajenos(g, y, m, queda));
            if (p, q) == (x, y) { i } else { bin(g, o, p, q) }
        }
        Nodo::Un(o @ (U::Zext | U::Trunc), x) => {
            let p = sin_ajenos(g, x, m, queda);
            if p == x { i } else { un(g, o, p, w) }
        }
        Nodo::Bin(o @ (B::Shl | B::Shr), x, k) if n(g, k).is_some() => {
            let c = n(g, k).unwrap();
            let p = sin_ajenos(g, x, if o == B::Shl { m >> c } else { m << c }, queda);
            if p == x { i } else { bin(g, o, p, k) }
        }
        _ => i,
    }
}
