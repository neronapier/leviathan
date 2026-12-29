//! Decompilador de bytecode de Lua (5.1 a 5.5) y LuaJIT a código Lua.
//!
//! `leer` → `eleva` pasa instrucciones a sentencias → `flujo` separa variables y anida los saltos →
//! `reduce` junta expresiones → `limpia` da forma a los bucles → `declara` sitúa las locales → `imprimir`.
//! Lo que no se puede reconstruir queda desensamblado dentro de su función y anotado.
#![forbid(unsafe_code)]

mod declara;
mod eleva;
mod flujo;
mod imprimir;
mod ir;
mod leer;
mod limpia;
mod reduce;
mod relaciones;

use imprimir::{Funcion, Hecha};
use ir::*;
use leer::{Trozo, Ver};
use lev_comun::{Archivo, Hilos, Salida};
use rayon::prelude::*;

const PILA: usize = 256 << 20;
static HILOS: Hilos = Hilos::con_pila(PILA);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Recuento {
    pub recuperadas: usize,
    pub fallidas: usize,
}

pub fn decompilar(bytes: &[u8]) -> Result<Salida, String> {
    decompilar_con_recuento(bytes).map(|x| x.0)
}

pub fn decompilar_con_recuento(bytes: &[u8]) -> Result<(Salida, Recuento), String> {
    if !bytes.starts_with(b"\x1bLua") && !bytes.starts_with(b"\x1bLJ") {
        return Err("no es bytecode de Lua".into());
    }
    HILOS.ejecutar(|| interno(bytes))?
}

fn interno(bytes: &[u8]) -> Result<(Salida, Recuento), String> {
    let t = leer::leer(bytes)?;
    if t.protos.is_empty() {
        return Err("archivo sin funciones".into());
    }
    let env = entornos(&t);
    let hechas: Vec<(Funcion, usize)> = (0..t.protos.len()).into_par_iter().map(|i| {
        let mut muertas = 0;
        let f = una(&t, i, &env[i], true, &mut muertas).or_else(|e| una(&t, i, &env[i], false, &mut muertas).map_err(|_| e));
        (f, muertas)
    }).collect();
    let muertas: usize = hechas.iter().map(|h| h.1).sum();
    let mut f: Vec<Funcion> = hechas.into_iter().map(|h| h.0).collect();
    // Si los nombres de depuración no cuadran con el código, segundo intento sin ellos.
    let mut repetidas = std::collections::HashSet::new();
    loop {
        let malas: std::collections::BTreeSet<u32> = imprimir::nombra(&t, &mut f).into_iter().collect();
        if malas.is_empty() {
            break;
        }
        for i in malas {
            f[i as usize] = Err("variable fuera de su ámbito".into());
            if repetidas.insert(i) && !t.protos[i as usize].locales.is_empty()
                && let Ok(h) = una(&t, i as usize, &env[i as usize], false, &mut 0)
            {
                f[i as usize] = Ok(h);
            }
        }
    }
    let mut notas = vec![];
    for (i, x) in f.iter().enumerate() {
        if let Err(e) = x {
            let l = t.protos[i].linea;
            notas.push(if l > 0 { format!("función de la línea {l} sin reconstruir (desensamblada): {e}") } else { format!("función {i} sin reconstruir (desensamblada): {e}") });
        }
    }
    if muertas > 0 {
        notas.push(format!("{muertas} instrucciones a las que nunca se llega no se muestran"));
    }
    let origen: String = t.origen.trim_start_matches(['@', '=']).chars().take_while(|c| !c.is_control()).take(200).collect();
    let texto = format!("-- {}{}\n{}", t.ver.nombre(), if origen.is_empty() { String::new() } else { format!(", de {origen}") }, imprimir::Imp { t: &t, f: &f }.raiz());
    let fallidas = f.iter().filter(|x| x.is_err()).count();
    let grafo = relaciones::grafo(&t, &f, "principal.lua", &texto);
    let s = Salida { lenguaje: "Lua", archivos: vec![Archivo { ruta: "principal.lua".into(), texto }], notas, grafo };
    Ok((s, Recuento { recuperadas: f.len() - fallidas, fallidas }))
}

/// Qué valores superiores de cada función son la tabla de globales.
fn entornos(t: &Trozo) -> Vec<Vec<bool>> {
    let mut e: Vec<Vec<bool>> = t.protos.iter().map(|p| vec![false; p.sup.len()]).collect();
    if matches!(t.ver, Ver::L51 | Ver::Jit(..)) {
        return e;
    }
    if let Some(x) = e[t.raiz as usize].first_mut() {
        *x = true;
    }
    // Las interiores están numeradas antes que su madre.
    for i in (0..t.protos.len()).rev() {
        for h in &t.protos[i].hijos {
            for (j, (local, u)) in t.protos[*h as usize].sup.iter().enumerate() {
                e[*h as usize][j] = !local && e[i].get(*u as usize) == Some(&true);
            }
        }
    }
    e
}

fn una(t: &Trozo, i: usize, env: &[bool], nombres: bool, muertas: &mut usize) -> Funcion {
    *muertas = 0;
    let p = &t.protos[i];
    let c = eleva::eleva(t, p, env)?;
    // Solo importan los cierres que alcanzan a alguna variable `<close>`; aquí aún son registros.
    let tope = c.ops.iter().flatten().filter_map(|s| if let S::PorCerrar(r) = s { Some(*r) } else { None }).max();
    let mut g = flujo::programa(p, c, nombres, muertas)?;
    sin_cierres(&mut g.cuerpo, tope);
    if tope.is_some() && t.ver == Ver::L54 {
        adelanta(&mut g.cuerpo, &g.vars);
    }
    let (c, e) = reduce::reduce(g.cuerpo, &g.vars, g.etiquetas, matches!(t.ver, Ver::Jit(..)))?;
    let mut c = limpia::limpia(c, &mut g.vars, e, t.ver.goto())?;
    if c.last() == Some(&S::Retorna(vec![])) {
        c.pop();
    }
    let mut vistas = std::collections::HashSet::new();
    if !unicas(&c, &mut vistas) {
        return Err("función interior usada dos veces".into());
    }
    let cuerpo = declara::declara(c, &mut g.vars)?;
    Ok(Hecha { cuerpo, vars: g.vars, nombres: vec![], como_valor: Default::default() })
}

/// 5.4 cierra en el destino del salto: el cierre pasa delante de cada salto que llega allí.
fn adelanta(v: &mut [S], vars: &[flujo::Var]) {
    let mut i = 0;
    while i < v.len() {
        if let (S::Bloque(l, _), Some(S::Cierra(k))) = (&v[i], v.get(i + 1)) {
            let (l, k) = (*l, *k);
            // Solo por las variables que nacen dentro; para las de fuera vale el cierre que ya hay.
            if let S::Bloque(_, c) = &mut v[i] && por_cerrar(c, vars, k) {
                cierra_saltos(c, l, k);
            }
        }
        v[i].cuerpos_mut().into_iter().for_each(|c| adelanta(c, vars));
        i += 1;
    }
}

fn por_cerrar(v: &[S], vars: &[flujo::Var], k: u32) -> bool {
    v.iter().any(|s| matches!(s, S::PorCerrar(r) if vars[*r as usize].reg >= k) || s.cuerpos().into_iter().any(|c| por_cerrar(c, vars, k)))
}

fn cierra_saltos(v: &mut Vec<S>, l: L, k: u32) {
    if v.last() == Some(&S::Salta(l)) {
        v.insert(v.len() - 1, S::Cierra(k));
    }
    v.iter_mut().for_each(|s| s.cuerpos_mut().into_iter().for_each(|c| cierra_saltos(c, l, k)));
}

/// Quita los cierres de registros por encima de `tope`.
fn sin_cierres(v: &mut Vec<S>, tope: Option<u32>) {
    v.retain(|s| !matches!(s, S::Cierra(k) if tope.is_none_or(|t| *k > t)));
    v.iter_mut().for_each(|s| s.cuerpos_mut().into_iter().for_each(|c| sin_cierres(c, tope)));
}

fn unicas(v: &[S], vistas: &mut std::collections::HashSet<u32>) -> bool {
    fn f(e: &E, v: &mut std::collections::HashSet<u32>) -> bool {
        match e {
            E::Fn(h, _) => v.insert(*h),
            e => e.hijos().into_iter().all(|h| f(h, v)),
        }
    }
    v.iter().all(|s| s.exs().into_iter().all(|e| f(e, vistas)) && s.cuerpos().into_iter().all(|c| unicas(c, vistas)))
}

/// Resultado de comparar dos archivos compilados.
#[doc(hidden)]
#[derive(Default, Debug)]
pub struct Parecido {
    pub funciones: usize,
    /// Mismas instrucciones, con las constantes resueltas.
    pub iguales: usize,
    /// Mismas operaciones en el mismo orden por cualquier camino, sin contar saltos ni código inalcanzable.
    pub mismo_flujo: usize,
    /// Líneas de las que ni eso.
    pub distintas: Vec<u32>,
}

/// Para las pruebas: compara función a función.
#[doc(hidden)]
pub fn comparar(a: &[u8], b: &[u8]) -> Result<Parecido, String> {
    HILOS.ejecutar(|| {
        let (a, b) = (leer::leer(a)?, leer::leer(b)?);
        let (ea, eb) = (entornos(&a), entornos(&b));
        let mut r = Parecido { funciones: a.protos.len(), ..Parecido::default() };
        let mut pila = vec![(a.raiz, b.raiz)];
        while let Some((i, j)) = pila.pop() {
            let (p, q) = (&a.protos[i as usize], &b.protos[j as usize]);
            let hijos = |p: &leer::Proto| p.hijos.iter().copied().filter(|h| *h != u32::MAX).collect::<Vec<_>>();
            let (hp, hq) = (hijos(p), hijos(q));
            let lee = |t: &Trozo, p: &leer::Proto, e: &[bool], h: &[u32]| {
                eleva::eleva(t, p, e).map(|mut c| {
                    c.ops.iter_mut().flatten().for_each(|s| s.exs_mut().into_iter().for_each(|e| match e {
                        E::Fn(f, _) => *f = h.iter().position(|x| x == f).unwrap_or(0) as u32,
                        // LuaJIT vuelca las claves en un orden que cambia de una ejecución a otra.
                        E::Tab(v) => v.sort_by_cached_key(|i| if let Item::Par(k, _) = i { format!("{k:?}") } else { String::new() }),
                        _ => {}
                    }));
                    c
                })
            };
            let firma = p.params == q.params && p.vararg == q.vararg && p.sup.len() == q.sup.len();
            let (x, y) = (lee(&a, p, &ea[i as usize], &hp)?, lee(&b, q, &eb[j as usize], &hq)?);
            let igual = firma && x.ops == y.ops && format!("{:?}", x.paras) == format!("{:?}", y.paras);
            r.iguales += igual as usize;
            if igual || firma && mismo_flujo(&x, &y) { r.mismo_flujo += 1 } else { r.distintas.push(p.linea) }
            pila.extend(hp.into_iter().zip(hq));
        }
        Ok(r)
    })?
}

/// Recorre a la vez los dos programas desde el principio.
fn mismo_flujo(a: &eleva::Crudo, b: &eleva::Crudo) -> bool {
    let salta = |c: &eleva::Crudo, mut i: u32| {
        for _ in 0..c.ops.len() {
            if c.paras.iter().any(|p| p.prep == i || p.fin == i) {
                break;
            }
            match c.ops.get(i as usize).map(|v| &v[..]) {
                Some([]) => i += 1,
                Some([S::Salta(t)]) => i = *t,
                _ => break,
            }
        }
        i
    };
    let mut vistos = std::collections::HashSet::new();
    let mut pila = vec![(0, 0)];
    while let Some((i, j)) = pila.pop() {
        let (i, j) = (salta(a, i), salta(b, j));
        if !vistos.insert((i, j)) {
            continue;
        }
        let (p, q) = (a.paras.iter().find(|p| p.prep == i || p.fin == i), b.paras.iter().find(|p| p.prep == j || p.fin == j));
        match (p, q) {
            (Some(p), Some(q)) => {
                if (p.prep == i) != (q.prep == j) || p.num != q.num || p.cabeza != q.cabeza || p.vars != q.vars {
                    return false;
                }
                pila.extend([(p.prep + 1, q.prep + 1), (p.salida, q.salida)]);
                continue;
            }
            (None, None) => {}
            _ => return false,
        }
        let (Some(x), Some(y)) = (a.ops.get(i as usize), b.ops.get(j as usize)) else { return false };
        let (mut x, mut y) = (x.clone(), y.clone());
        x.iter_mut().chain(&mut y).for_each(sin_origen);
        for (v, otro) in [(&mut x, 0), (&mut y, 1)] {
            let mut saltos = vec![];
            for s in v.iter_mut() {
                match s {
                    S::Salta(t) => saltos.push(std::mem::take(t)),
                    S::Si(_, c, _) => c.iter_mut().for_each(|s| if let S::Salta(t) = s {
                        saltos.push(std::mem::take(t));
                    }),
                    _ => {}
                }
            }
            let sigue = !matches!(v.last(), Some(S::Salta(_) | S::Retorna(_)));
            if sigue {
                saltos.push(if otro == 0 { i + 1 } else { j + 1 });
            }
            if otro == 0 {
                pila.extend(saltos.iter().map(|t| (*t, u32::MAX)));
            } else {
                // Se emparejan con los del primero, que están al final de la pila.
                let n = pila.iter().rev().take_while(|p| p.1 == u32::MAX).count();
                if n != saltos.len() {
                    return false;
                }
                let k = pila.len() - n;
                pila[k..].iter_mut().zip(saltos).for_each(|(p, t)| p.1 = t);
            }
        }
        if x != y {
            return false;
        }
    }
    true
}

/// Borra de qué instrucción salió cada asignación.
fn sin_origen(s: &mut S) {
    match s {
        S::Pon(_, _, pc) | S::PonInd(_, _, _, pc) => *pc = 0,
        S::Si(_, a, _) => a.iter_mut().for_each(sin_origen),
        _ => {}
    }
}
