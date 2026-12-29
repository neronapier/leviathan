//! Lo que N3 cree que hace el C es lo que hace al ejecutarse. La máquina con la que se compara está contrastada a su vez
//! con el código que genera un compilador (`lev-nucleo/tests/compilado.rs`), que usa estas mismas funciones al azar.
#[path = "../../lev-nucleo/tests/azar_c/mod.rs"]
mod azar_c;
use azar_c::*;
use lev_logica::funciones::resumen::formula_c;
use lev_nucleo::{c::*, convenio::*, emular::{self, Evaluador, Memoria}, func::*, ir::*};
use rayon::prelude::*;
use std::collections::BTreeMap;

struct Vacio;
impl Entorno for Vacio {
    fn codigo(&self, _: u64) -> Option<&[u8]> { None }
    fn es_funcion(&self, _: u64) -> bool { false }
    fn firma(&self, _: u64) -> Option<Firma> { None }
    fn importada(&self, _: u64) -> Option<Firma> { None }
    fn constante(&self, _: u64, _: u8) -> Option<u64> { None }
    fn convenio(&self) -> &'static Convenio { &SYSV }
}
struct Nada;
impl Memoria for Nada {
    fn leer(&mut self, _: u64, _: u8) -> Option<u64> { None }
    fn escribir(&mut self, _: u64, _: u8, _: u64) -> Option<()> { None }
}
impl Mundo for Nada {
    fn base_marco(&self) -> u64 { 0 }
    fn llamar(&mut self, _: &Dest, _: bool, _: u64, _: &[(u64, Ty)]) -> Option<Option<(u64, u64, u64)>> { None }
}
#[test]
fn las_formulas_del_c_dicen_lo_que_hace() {
    // Cada parámetro, en un registro entero; aquí solo importa su valor.
    let regs = [Reg(7), Reg(6), Reg(2), Reg(1)];
    let r: Vec<_> = (0..40_000u64).into_par_iter().map(|k| {
        let c = al_azar(k, false);
        let x = match formula_c(&Vacio, &c, &regs) { Ok(x) => x, Err(e) => return Err(e) };
        let divs: BTreeMap<u32, Efecto> = x.efectos.iter().filter_map(|e| if let Efecto::Dividir { q, .. } = e { Some((*q, *e)) } else { None }).collect();
        let mut g = Gen { z: mez(k ^ 77) << 20, vars: vec![] };
        let (mut con, mut sin) = (0, 0);
        for _ in 0..60 {
            let a: Vec<u64> = c.params.iter().map(|p| if let E::Num(v, _) = g.num(p.1) { v } else { 0 }).collect();
            let mut ini = [0u64; Reg::TOTAL];
            // Lo que sobra del registro no debe contar.
            regs.iter().zip(&a).zip(&c.params).for_each(|((r, v), p)| ini[r.0 as usize] = v | mez(*v) & !masc(p.1.bits()));
            let mut ev = Evaluador::nuevo(&x.g, &ini);
            for t in 0..x.g.tmps {
                if let Some(Efecto::Dividir { q, r, w, signo, hi, lo, d }) = divs.get(&t) {
                    let (h, l, d) = (ev.valor(*hi), ev.valor(*lo), ev.valor(*d));
                    let (a, b) = emular::dividir(h, l, d, *w, *signo).unwrap_or((0, 0));
                    ev.tmps.extend([(*q, a), (*r, b)]);
                }
            }
            let vale = x.pedidas.iter().all(|p| ev.valor(p.1) == 1);
            let dice = ev.valor(x.valor);
            match ejecutar(&c, &a, &|_| 0, &mut Nada, 10_000) {
                FinC::Retorna(Some(v)) => {
                    con += 1;
                    assert!(vale, "tiene valor y N3 lo da por indefinido: {a:x?}\n{}", c.escribir());
                    assert_eq!(dice, v, "{a:x?}\n{}", c.escribir());
                }
                FinC::Indefinido => { sin += 1; assert!(!vale, "no tiene valor y N3 no lo ve: {a:x?}\n{}", c.escribir()) }
                y => panic!("{y:?}\n{}", c.escribir()),
            }
        }
        Ok((con, sin))
    }).collect();
    let mut motivos: BTreeMap<String, u32> = BTreeMap::new();
    r.iter().filter_map(|x| x.as_ref().err()).for_each(|e| *motivos.entry(e.chars().take(60).collect()).or_default() += 1);
    let (n, con, sin) = r.iter().flatten().fold((0, 0, 0), |a, x| (a.0 + 1, a.1 + x.0, a.2 + x.1));
    println!("{n} funciones: {con} ejecuciones con valor y {sin} sin definir; rechazadas {motivos:?}");
    assert!(n > 500 && con > 10_000 && sin > 2_000);
}
