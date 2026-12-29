//! Funciones de C al azar que mezclan tipos sin conversiones escritas.
#![allow(dead_code)]
use lev_nucleo::{c::*, ir::*};

pub fn mez(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
const TIPOS: [Ty; 11] = [Ty::Bool, Ty::I(8), Ty::I(16), Ty::I(32), Ty::I(64), Ty::N(8), Ty::N(16), Ty::N(32), Ty::N(64), Ty::F(32), Ty::F(64)];
pub fn es_f(t: Ty) -> bool { matches!(t, Ty::F(_)) }
pub struct Gen { pub z: u64, pub vars: Vec<(String, Ty)> }
impl Gen {
    fn n(&mut self, m: u64) -> u64 { self.z = self.z.wrapping_add(1); mez(self.z) % m }
    fn ty(&mut self) -> Ty { TIPOS[self.n(11) as usize] }
    fn c(&self, e: &E) -> Ty { tipo_de(e, &|n| self.vars.iter().find(|v| v.0 == n).map(|v| v.1)) }
    pub fn num(&mut self, t: Ty) -> E {
        let z = self.n(u64::MAX);
        match t {
            Ty::F(w) => { let x = (z as i16 as f64) / 8.0; E::Num(if w == 32 { (x as f32).to_bits() as u64 } else { x.to_bits() }, t) }
            Ty::Bool => E::Num(z & 1, t),
            _ => E::Num(masc(t.bits()) & [z & 7, z >> 8, (z >> 8 & 15).wrapping_neg(), 1 << (z >> 8 & 63), 0x9e, 0xffff_ffff][(z % 6) as usize], t),
        }
    }
    /// Una expresión cualquiera que compile: los operandos tienen el tipo que salga, y C hará lo suyo.
    fn exp(&mut self, p: u32) -> E {
        if p == 0 || self.n(6) == 0 {
            if self.n(4) == 0 { let t = self.ty(); return self.num(t) }
            let k = self.n(self.vars.len() as u64) as usize;
            let (n, t) = self.vars[k].clone();
            return E::Var(n, t);
        }
        let b = Box::new;
        let (x, y) = (self.exp(p - 1), self.exp(p - 1));
        let (tx, ty) = (self.c(&x), self.c(&y));
        let fl = es_f(tx) || es_f(ty);
        // Tipo que quien escribe el árbol cree tener: solo cambia cómo se anota.
        let t = comun(tx, ty);
        match self.n(14) {
            0 | 1 => { let t = self.ty(); E::Cast(t, b(x)) }
            2 if es_f(tx) => E::Bits(Ty::N(tx.bits()), b(x)),
            2 => E::Cast(Ty::I(tx.bits().max(8)), b(x)),
            3 if !es_f(tx) => E::Un([U::Not, U::Neg][self.n(2) as usize], promueve(tx), b(x)),
            3 => E::Un(U::Neg, tx, b(x)),
            4 => E::Un(U::Not, Ty::Bool, b(x)),
            5 => E::Bin([B::And, B::Or, B::Xor][self.n(3) as usize], Ty::Bool, b(E::Un(U::Not, Ty::Bool, b(x))), b(E::Un(U::Not, Ty::Bool, b(y)))),
            6 => { let c = self.exp(p - 1); E::Si(b(c), b(x), b(y)) }
            7 | 8 if fl => E::Bin([B::FAdd, B::FSub, B::FMul][self.n(3) as usize], t, b(x), b(y)),
            7 | 8 => E::Bin([B::Add, B::Sub, B::Mul, B::And, B::Or, B::Xor][self.n(6) as usize], t, b(x), b(y)),
            9 => E::Bin(if fl { B::FLt } else if matches!(t, Ty::I(_)) { B::Slt } else { B::Ult }, t, b(x), b(y)),
            10 => E::Bin(if fl { B::FEq } else { B::Eq }, t, b(x), b(y)),
            11 if !fl => { let k = self.n(promueve(tx).bits() as u64); E::Bin([B::Shl, B::Shr, B::Sar][self.n(3) as usize], promueve(tx), b(x), b(E::Num(k, Ty::N(8)))) }
            12 if !fl => E::Div { resto: self.n(2) == 0, t, a: b(x), b: b(y) },
            _ => { let t = [8, 16, 32, 64][self.n(4) as usize]; match self.n(5) {
                0 => E::Un(U::AInt, Ty::I(t), b(x)),
                1 => E::Un(U::Popcnt, Ty::N(t), b(x)),
                2 => E::Bin(B::MulHS, Ty::I(t), b(x), b(y)),
                3 => E::Bin(B::MulHU, Ty::N(t), b(x), b(y)),
                _ => E::Rotl(Ty::N(t), b(x), b(y)),
            } }
        }
    }
    fn asigna(&mut self, p: u32) -> S {
        let k = self.n(self.vars.len() as u64) as usize;
        let (n, t) = self.vars[k].clone();
        S::Asigna(n, t, self.exp(p), 0)
    }
    fn lista(&mut self, p: u32, bucle: bool) -> Vec<S> {
        let n = 1 + self.n(3);
        let mut v: Vec<S> = vec![];
        for _ in 0..n {
            let s = match self.n(6) {
                0 if p > 0 => S::Si(self.exp(2), self.lista(p - 1, bucle), if self.n(2) == 0 { vec![] } else { self.lista(p - 1, bucle) }),
                1 if p > 0 => {
                    let e = loop { let e = self.exp(1); if !es_f(self.c(&e)) && self.c(&e) == promueve(tipo(&e)) || matches!(e, E::Var(_, t) if !es_f(t) && t != Ty::Bool) { break e } };
                    let m = masc(tipo(&e).bits());
                    let mut ks: Vec<u64> = [0, 1, 3, 0x9e, 0xfe, 0x8001, 0xffff_fffe].into_iter().map(|k| k & m).collect();
                    ks.sort_unstable();
                    ks.dedup();
                    S::Conmuta(e, ks.chunks(2).map(|k| { let mut b = self.lista(p - 1, false); if self.n(3) > 0 { b.push(S::Rompe) } (k.to_vec(), b) }).collect(), self.lista(p - 1, false))
                }
                2 if bucle => { v.push(S::Si(self.exp(1), vec![if self.n(2) == 0 { S::Rompe } else { S::Continua }], vec![])); continue }
                _ => self.asigna(3),
            };
            v.push(s);
        }
        v
    }
}
/// Con `bucle`, también un `for`; sin él, tampoco hay parámetros `bool`.
pub fn al_azar(k: u64, bucle: bool) -> FuncionC {
    let mut g = Gen { z: mez(k) << 20, vars: vec![] };
    let params: Vec<_> = (0..4).map(|i| (format!("p{i}"), loop { let t = g.ty(); if bucle || t != Ty::Bool { break t } })).collect();
    g.vars = params.clone();
    let (mut vars, mut cuerpo) = (vec![], vec![]);
    for i in 0..3 {
        let v = (format!("v{i}"), g.ty());
        let e = g.exp(3);
        cuerpo.push(S::Asigna(v.0.clone(), v.1, e, 0));
        g.vars.push(v.clone());
        vars.push(v);
    }
    cuerpo.extend(g.lista(2, false));
    if bucle {
        let i = ("i".to_string(), Ty::I(32));
        let iv = || Box::new(E::Var("i".into(), Ty::I(32)));
        let mas = S::Asigna("i".into(), Ty::I(32), E::Bin(B::Add, Ty::I(32), iv(), Box::new(E::Num(1, Ty::I(32)))), 0);
        let b = g.lista(1, true);
        vars.push(i);
        cuerpo.push(S::Para(Box::new(S::Asigna("i".into(), Ty::I(32), E::Num(0, Ty::I(32)), 0)), E::Bin(B::Slt, Ty::I(32), iv(), Box::new(E::Num(3, Ty::I(32)))), Box::new(mas), b));
    }
    let ret = g.ty();
    let e = g.exp(3);
    cuerpo.push(S::Retorna(Some(e)));
    FuncionC { nombre: format!("f{k}"), varios: None, ret: Some(ret), par: false, par_doble: false, base_hilo: None, ptr32: false, largo: false, variadica: false, params, vars, marco: None, registros: vec![], punteros: vec![], cuerpo }
}
