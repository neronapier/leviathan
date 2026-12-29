//! Mutantes del C: cambios pequeños en el árbol (los mismos de `lev-nucleo/tests/evidencia.rs`).
use lev_nucleo::{c::*, ir::{B, U}};

/// Aplica el cambio número `n` al recorrer el árbol; `n` queda negativo cuando ya se hizo.
struct Muta {
    n: i64,
    /// Bucles alrededor.
    hondo: usize,
    que: String,
}
impl Muta {
    fn toca(&mut self) -> bool {
        self.n -= 1;
        self.n == -1
    }
    fn exp(&mut self, e: &mut E) {
        if self.n < 0 {
            return;
        }
        let antes = e.clone();
        let mut alt: Vec<E> = vec![];
        match &antes {
            E::Num(v, t) if !matches!(t, Ty::F(_) | Ty::Bool) => {
                let m = lev_nucleo::ir::masc(t.bits());
                alt.extend([E::Num(v.wrapping_add(1) & m, *t), E::Num(v.wrapping_sub(1) & m, *t)]);
            }
            E::Cast(t, a) => match *t {
                Ty::I(w) => { alt.push(E::Cast(Ty::N(w), a.clone())); if w > 8 { alt.push(E::Cast(*t, Box::new(E::Cast(Ty::I(w / 2), a.clone())))) } }
                Ty::N(w) => { alt.push(E::Cast(Ty::I(w), a.clone())); if w > 8 { alt.push(E::Cast(*t, Box::new(E::Cast(Ty::N(w / 2), a.clone())))) } }
                _ => {}
            },
            E::Bin(op, t, a, b) => {
                let c = |o: B| E::Bin(o, *t, a.clone(), b.clone());
                match op {
                    B::Add => alt.push(c(B::Sub)),
                    B::Sub => alt.push(c(B::Add)),
                    B::Mul => alt.push(c(B::Add)),
                    B::And if *t != Ty::Bool => alt.push(c(B::Or)),
                    B::Or if *t != Ty::Bool => alt.extend([c(B::And), c(B::Xor)]),
                    B::And => alt.push(c(B::Or)),
                    B::Or => alt.push(c(B::And)),
                    B::Xor => alt.push(c(B::Or)),
                    B::Shl => alt.push(c(B::Shr)),
                    B::Shr => alt.push(c(B::Sar)),
                    B::Sar => alt.push(c(B::Shr)),
                    B::MulHU => alt.push(c(B::MulHS)),
                    B::MulHS => alt.push(c(B::MulHU)),
                    B::FAdd => alt.push(c(B::FSub)),
                    B::FSub => alt.push(c(B::FAdd)),
                    B::FMul => alt.push(c(B::FDiv)),
                    B::FDiv => alt.push(c(B::FMul)),
                    B::FMin => alt.extend([c(B::FMax), E::Bin(B::FMin, *t, b.clone(), a.clone())]),
                    B::FMax => alt.extend([c(B::FMin), E::Bin(B::FMax, *t, b.clone(), a.clone())]),
                    // `<` por `<=`, y con el otro criterio de signo.
                    B::Ult | B::Slt | B::FLt => {
                        alt.push(E::Un(U::Not, Ty::Bool, Box::new(E::Bin(*op, *t, b.clone(), a.clone()))));
                        if *op == B::Ult { alt.push(c(B::Slt)) }
                        if *op == B::Slt { alt.push(c(B::Ult)) }
                    }
                    B::Eq | B::FEq => alt.push(E::Un(U::Not, Ty::Bool, Box::new(antes.clone()))),
                    B::FDesord => alt.push(E::Num(0, Ty::Bool)),
                }
            }
            E::Div { resto, t, a, b } => {
                alt.push(E::Div { resto: !resto, t: *t, a: a.clone(), b: b.clone() });
                let o = match *t { Ty::I(w) => Ty::N(w), Ty::N(w) => Ty::I(w), x => x };
                alt.push(E::Div { resto: *resto, t: o, a: a.clone(), b: b.clone() });
            }
            E::Si(c, a, b) => alt.push(E::Si(c.clone(), b.clone(), a.clone())),
            E::Mem(t @ (Ty::I(w) | Ty::N(w)), a) if *w > 8 => alt.push(E::Cast(*t, Box::new(E::Mem(Ty::N(w / 2), a.clone())))),
            _ => {}
        }
        for x in alt {
            if self.toca() {
                self.que = format!("{} => {}", esc(&antes, 0), esc(&x, 0));
                *e = x;
                return;
            }
        }
        match e {
            E::Cast(_, a) | E::Bits(_, a) | E::Un(_, _, a) | E::Mem(_, a) => self.exp(a),
            E::Bin(_, _, a, b) | E::Div { a, b, .. } | E::Rotl(_, a, b) => { self.exp(a); self.exp(b) }
            E::DivLarga { hi, lo, b, .. } => { self.exp(hi); self.exp(lo); self.exp(b) }
            E::Si(a, b, c) => { self.exp(a); self.exp(b); self.exp(c) }
            _ => {}
        }
    }
    fn lista(&mut self, v: &mut Vec<S>) {
        let mut k = 0;
        while k < v.len() && self.n >= 0 {
            // Borrar una sentencia o adelantarla a la anterior.
            if matches!(v[k], S::Asigna(..) | S::Guarda(..) | S::Llama { .. }) {
                if self.toca() {
                    self.que = format!("borra {:.150}", format!("{:?}", v.remove(k)));
                    return;
                }
                if k > 0 && matches!((&v[k - 1], &v[k]), (S::Guarda(..) | S::Llama { .. }, S::Asigna(..)) | (S::Llama { .. }, S::Guarda(..) | S::Llama { .. }) | (S::Asigna(..) | S::Guarda(..), S::Guarda(..) | S::Llama { .. })) && self.toca() {
                    self.que = format!("adelanta {:.150}", format!("{:?}", v[k]));
                    v.swap(k - 1, k);
                    return;
                }
            }
            // Llamadas: repetida, o a otra función.
            if matches!(v[k], S::Llama { .. }) {
                if self.toca() {
                    self.que = "repite una llamada".into();
                    v.insert(k, v[k].clone());
                    return;
                }
                if let S::Llama { a: Dest::Func(d, _), .. } = &mut v[k] && self.toca() {
                    self.que = "llama a otra función".into();
                    *d += 16;
                    return;
                }
            }
            // Bucles: comprobar antes o después, y sacar o meter una sentencia.
            let otro = match &v[k] {
                S::Mientras(c, b) => Some(S::Hasta(b.clone(), c.clone())),
                S::Hasta(b, c) => Some(S::Mientras(c.clone(), b.clone())),
                S::Para(i, c, p, b) => Some(S::Para(p.clone(), c.clone(), i.clone(), b.clone())),
                S::Rompe if self.hondo > 0 => Some(S::Continua),
                S::Continua => Some(S::Rompe),
                _ => None,
            };
            if let Some(x) = otro && self.toca() {
                self.que = format!("cambia {:.60} por {:.60}", format!("{:?}", v[k]), format!("{x:?}"));
                v[k] = x;
                return;
            }
            let simple = |s: &S| matches!(s, S::Asigna(..) | S::Guarda(..) | S::Llama { .. });
            if matches!(v[k], S::Mientras(..) | S::Hasta(..) | S::Bucle(..) | S::Para(..)) {
                let sigue = v.get(k + 1).is_some_and(simple);
                if sigue && self.toca() {
                    let x = v.remove(k + 1);
                    self.que = format!("mete en el bucle {x:.150?}");
                    if let S::Mientras(_, b) | S::Hasta(b, _) | S::Bucle(b) | S::Para(.., b) = &mut v[k] { b.push(x) }
                    return;
                }
                let fuera = if let S::Mientras(_, b) | S::Hasta(b, _) | S::Bucle(b) | S::Para(.., b) = &v[k] { b.last().is_some_and(simple) } else { false };
                if fuera && self.toca() {
                    let x = if let S::Mientras(_, b) | S::Hasta(b, _) | S::Bucle(b) | S::Para(.., b) = &mut v[k] { b.pop() } else { None };
                    self.que = format!("saca del bucle {x:.150?}");
                    if let Some(x) = x { v.insert(k + 1, x) }
                    return;
                }
            }
            let es_bucle = matches!(v[k], S::Mientras(..) | S::Hasta(..) | S::Bucle(..) | S::Para(..)) as usize;
            self.hondo += es_bucle;
            match &mut v[k] {
                S::Asigna(_, _, e, ..) => self.exp(e),
                S::Guarda(_, a, b, ..) => { self.exp(a); self.exp(b) }
                S::Llama { args, .. } => {
                    if args.len() > 1 && args[0] != args[1] && self.toca() {
                        self.que = "cambia de orden dos argumentos".into();
                        args.swap(0, 1);
                    }
                    args.iter_mut().for_each(|a| self.exp(a))
                }
                S::Si(c, a, b) => { self.exp(c); self.lista(a); self.lista(b) }
                S::Mientras(c, b) => { self.exp(c); self.lista(b) }
                S::Hasta(b, c) => { self.lista(b); self.exp(c) }
                S::Bucle(b) => self.lista(b),
                S::Para(i, c, p, b) => {
                    self.exp(c);
                    for x in [i, p] { if let S::Asigna(_, _, e, _) = &mut **x { self.exp(e) } }
                    self.lista(b)
                }
                S::Conmuta(e, cs, d) => {
                    self.exp(e);
                    if cs.len() > 1 && self.toca() {
                        self.que = "quita un caso".into();
                        cs.pop();
                    }
                    cs.iter_mut().for_each(|c| self.lista(&mut c.1));
                    self.lista(d)
                }
                S::Retorna(Some(e)) => self.exp(e),
                S::RetornaPar(a, b) => { self.exp(a); self.exp(b) }
                S::RetornaVarios(v) => v.iter_mut().for_each(|e| self.exp(e)),
                _ => {}
            }
            self.hondo -= es_bucle;
            k += 1;
        }
    }
}
pub fn mutante(c: &FuncionC, n: i64) -> Option<(FuncionC, String)> {
    let mut g = c.clone();
    let mut m = Muta { n, hondo: 0, que: String::new() };
    m.lista(&mut g.cuerpo);
    (m.n < 0).then_some((g, m.que))
}

