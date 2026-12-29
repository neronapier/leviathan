//! Mide la evidencia que reúne el verificador y la somete a mutantes del C generado.
//! LEV_PROGRAMAS: ELF separados por `:`; LEV_CASOS; LEV_MUTANTES: cuántos por función N2 (0: ninguno);
//! LEV_SOLO: funciones elegidas; LEV_LISTA=1 enumera las que no llegan a N2 y por qué.
mod comun;
use comun::Prog;
use lev_nucleo::{c::*, func::*, generar::generar, ir::{B, U}, programa::*, verificar::*};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

/// LEV_SIN_INFLUENCIA=1 mide lo que cuesta exigir que cada decisión importe, y desglosa por lo que falta;
/// LEV_SIN_FRONTERA=1 mide qué se perdería sin exigir el valor límite de las comparaciones.
fn faltas(r: &Resultado) -> Vec<String> {
    let mut v = limitaciones(r, 30, 1.0);
    if var("LEV_SIN_INFLUENCIA", 0) > 0 {
        v.retain(|x| !x.contains("no se ha visto que importe"));
    }
    if var("LEV_SIN_FRONTERA", 0) > 0 {
        v.retain(|x| !x.contains("valor límite"));
    }
    v
}
/// Qué exigencia de influencia no se cumple: 1, alguna decisión; 2, alguna frontera; 3, ninguna falta.
fn clase(r: &Resultado) -> usize {
    r.sin_efecto.iter().map(|x| 1 + x.1 as usize).min().unwrap_or(3)
}
fn var(n: &str, d: u64) -> u64 {
    std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

/// Aplica el cambio número `n` al recorrer el árbol; `n` queda negativo cuando ya se hizo.
struct Muta {
    n: i64,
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
                if k > 0 && matches!((&v[k - 1], &v[k]), (S::Guarda(..) | S::Llama { .. }, S::Asigna(..)) | (S::Asigna(..) | S::Guarda(..), S::Guarda(..) | S::Llama { .. })) && self.toca() {
                    self.que = format!("adelanta {:.150}", format!("{:?}", v[k]));
                    v.swap(k - 1, k);
                    return;
                }
            }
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
            k += 1;
        }
    }
}
/// Sin bucles ni llamadas: se puede intentar demostrar que un mutante equivale al original.
fn recta(f: &Func) -> bool {
    !f.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Llamar { .. })) && {
        // Con un ciclo, quitar una y otra vez los bloques sin sucesores no los quita todos.
        let mut vivo = vec![true; f.b.len()];
        while let Some(k) = (0..vivo.len()).find(|k| vivo[*k] && sucesores(&f.b[*k].fin).iter().all(|s| !vivo[*s])) { vivo[k] = false }
        !vivo.contains(&true)
    }
}
fn mutante(c: &FuncionC, n: i64) -> Option<(FuncionC, String)> {
    let mut g = c.clone();
    let mut m = Muta { n, que: String::new() };
    m.lista(&mut g.cuerpo);
    (m.n < 0).then_some((g, m.que))
}

#[test]
#[ignore = "medida, no comprobación"]
fn evidencia() {
    let casos = var("LEV_CASOS", 200);
    let por_funcion = var("LEV_MUTANTES", 0) as usize;
    let solo = std::env::var("LEV_SOLO").unwrap_or_default();
    let lista = var("LEV_LISTA", 0) > 0;
    for ruta in std::env::var("LEV_PROGRAMAS").expect("LEV_PROGRAMAS").split(':') {
        let p = Prog::abrir(ruta);
        let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
        estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
        let dirs: Vec<u64> = dirs.into_iter().filter(|d| solo.is_empty() || solo.split(',').any(|s| s == p.func[d])).collect();
        let fs: Vec<_> = dirs.par_iter().filter_map(|d| {
            let f = construir_seguro(&p, *d).ok()?;
            let c = catch_unwind(AssertUnwindSafe(|| generar(&f, &p))).ok()?.ok()?;
            Some((*d, f, c))
        }).collect();
        let t = Instant::now();
        let rs: Vec<_> = fs.par_iter().map(|(d, f, c)| { let t = Instant::now(); (comparar(&p, *d, f, c, casos), t.elapsed().as_secs_f64()) }).collect();
        let total = t.elapsed();
        let mut motivos: BTreeMap<String, u32> = BTreeMap::new();
        let (mut n2, mut dif, mut sin_cob, mut pocas, mut cob) = (vec![], 0, 0, 0, 0.0);
        for ((d, f, c), (r, _)) in fs.iter().zip(&rs) {
            let l = faltas(r);
            cob += r.cobertura;
            sin_cob += (r.cobertura < 1.0) as u32;
            pocas += (r.validas < 30) as u32;
            if let Some(x) = &r.dif {
                dif += 1;
                println!("  DISTINTA {}: {x:.300}", p.func[d]);
            } else if l.is_empty() {
                n2.push((*d, f, c));
            } else if lista {
                println!("  N1 {} ({} instr., {} válidas): {} :: {:x?}", p.func[d], f.instrucciones.len(), r.validas, l.join("; "), r.sin_ver);
            }
            if !solo.is_empty() { println!("{}", c.escribir()) }
            for x in l {
                *motivos.entry(x.split(|c: char| c.is_ascii_digit()).next().unwrap().into()).or_default() += 1;
            }
        }
        let mut l: Vec<_> = fs.iter().zip(&rs).map(|(f, r)| (r.1, p.func[&f.0].clone(), r.0.trabajo, r.0.validas)).collect();
        l.sort_by(|a, b| b.0.total_cmp(&a.0));
        println!("    más lentas: {:.60?}", l.iter().take(4).collect::<Vec<_>>());
        let cpu: f64 = rs.iter().map(|r| r.1).sum();
        let max = rs.iter().map(|r| r.1).fold(0.0, f64::max);
        println!("{}: {} funciones, N2 {}, distintas {dif}, sin todas las instrucciones {sin_cob}, menos de 30 válidas {pocas}, cobertura media {:.1} %; {total:.1?} ({cpu:.0} s de hilo, la más lenta {max:.1} s)", ruta.rsplit('/').next().unwrap(), fs.len(), n2.len(), 100.0 * cob / fs.len() as f64);
        println!("    motivos de N1: {motivos:?}");
        let clases: std::collections::HashMap<u64, usize> = fs.iter().zip(&rs).map(|(f, r)| (f.0, clase(&r.0))).collect();
        let mut hay = [0; 4];
        n2.iter().for_each(|x| hay[clases[&x.0]] += 1);
        println!("    influencia, N2 por clase: {hay:?}; trabajo {} M y forzado {} M", rs.iter().map(|r| r.0.trabajo).sum::<u64>() / 1_000_000, rs.iter().map(|r| r.0.trabajo_forzado).sum::<u64>() / 1_000_000);
        if lista {
            for ((d, ..), (r, _)) in fs.iter().zip(&rs).filter(|x| faltas(&x.1.0).is_empty() && x.1.0.dif.is_none() && !x.1.0.sin_efecto.is_empty()) {
                println!("  SIN EFECTO {}: {:x?}", p.func[d], r.sin_efecto);
            }
        }
        if por_funcion == 0 {
            continue;
        }
        let ms: Vec<_> = n2.par_iter().flat_map_iter(|(d, f, c)| {
            let n = (0..).take_while(|n| mutante(c, *n).is_some()).count();
            // Repartidos por toda la función.
            let q = n.min(por_funcion);
            (0..q).map(move |k| (*d, *f, k * n / q)).map(|(d, f, k)| { let (g, q) = mutante(c, k as i64).unwrap(); (d, f, g, format!("#{k}{} {q}", if recta(f) { " recta" } else { "" })) }).collect::<Vec<_>>()
        }).collect();
        let t = Instant::now();
        let vs: Vec<_> = ms.par_iter().map(|(d, f, g, q)| {
            let r = catch_unwind(AssertUnwindSafe(|| comparar(&p, *d, f, g, casos)));
            let Ok(r) = r else { return 0u8 };
            if r.dif.is_some() { return 1 }
            if !faltas(&r).is_empty() { return 2 }
            // Segunda opinión con mucho más presupuesto y otras entradas.
            match comparar_con(&p, *d, f, g, Esfuerzo { casos: 4000, trabajo: 20_000_000, semilla: 77 }).dif {
                Some(x) => { println!("  ESCAPA {}: {q:.300} :: {x:.200}", p.func[d]); 3 }
                None => { println!("  DUDA {} {d:x} {}: {q:.300}", ruta.rsplit('/').next().unwrap(), p.func[d]); 4 }
            }
        }).collect();
        let n = |k: u8| vs.iter().filter(|v| **v == k).count();
        for k in 1..4 {
            let n = |q: u8| vs.iter().zip(&ms).filter(|(v, m)| **v == q && clases[&m.0] == k).count();
            println!("    clase {k}: detectados {}, degradados {}, escapan {}, sin distinguir {}", n(1), n(2), n(3), n(4));
        }
        println!("  mutantes {}: detectados {}, degradados a N1 {}, inválidos {}, escapan {}, sin distinguir {} ({:.1?})", vs.len(), n(1), n(2), n(0), n(3), n(4), t.elapsed());
    }
}
