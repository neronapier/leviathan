//! Bytecode de Hermes (React Native).
pub mod bajar;
pub mod formato;
mod generador;
pub mod instr;

use crate::nucleo::ast::*;
use crate::nucleo::escribir::{Escritor, Fun, Modulo, Tipo};
use crate::nucleo::{estructura, finales as fin, ir, pulir};
use instr::{Instr, Tabla};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::fmt::Write;

pub fn decompilar(b: &[u8]) -> Result<(String, Vec<String>), String> {
    let ar = formato::leer(b)?;
    let t = instr::tabla(ar.version).ok_or("versión sin tabla de instrucciones")?;
    let mut notas = vec![format!("Hermes, bytecode versión {}: {} funciones y {} cadenas", ar.version, ar.funciones.len(), ar.cadenas.len())];
    notas.extend(ar.notas.iter().cloned());
    if ar.global as usize >= ar.funciones.len() { return Err("bytecode de Hermes dañado: no existe la función global".into()) }
    // Desde la versión 97 la función interior de una generadora necesita saber cómo la prepara la exterior.
    let mut de: FxHashMap<u32, u32> = FxHashMap::default();
    if ar.version >= 97 {
        let v: Vec<Vec<(u32, u32)>> = (0..ar.funciones.len() as u32).into_par_iter().map(|i| {
            let Ok(f) = &ar.funciones[i as usize] else { return vec![] };
            let Ok(ins) = instr::decodificar(t, &ar.b[f.ini..], f.ini, f.tam) else { return vec![] };
            ins.iter().filter(|x| x.op.starts_with("CreateGenerator")).map(|x| (x.r(2), i)).collect()
        }).collect();
        for (k, f) in v.into_iter().flatten() { de.entry(k).or_insert(f); }
    }
    let mut funs: Vec<Fun> = (0..ar.funciones.len() as u32).into_par_iter().map(|i| funcion(&ar, t, i, de.get(&i).copied())).collect();
    // La envoltura absorbida solo conserva la creación de la generadora.
    let mut quitar: Vec<(u32, u32)> = de.iter().filter(|(g, _)| funs.get(**g as usize).is_some_and(|f| f.absorbe)).map(|(g, f)| (*f, *g)).collect();
    quitar.sort_unstable();
    for (f, _) in quitar { if let Ok(c) = &mut funs[f as usize].cuerpo { c.retain(|s| match s { St::Ex(Ex::Asigna(_, e)) => matches!(**e, Ex::Ayuda(Ay::Generador, _)), St::Ex(Ex::Llama(..) | Ex::LlamaCon(..)) => true, s => matches!(s, St::Ambito(_) | St::Ret(_)) }) } }
    asincronas(&mut funs);
    asinc_generadoras(&mut funs);
    let limpio = |s: &str| s.split('/').filter(|x| !x.is_empty() && *x != ".").collect::<Vec<_>>().join("/");
    let modulos: Vec<(String, u32)> = ar.modulos.iter().filter(|m| (m.1 as usize) < funs.len()).map(|&(n, f)| (if ar.modulos_resueltos { n.to_string() } else { ar.cadena(n).map(|c| limpio(&String::from_utf16_lossy(&c))).unwrap_or_else(|_| n.to_string()) }, f)).collect();
    let mut m = Modulo::nuevo(funs);
    m.enlazar();
    let (texto, mas) = Escritor::nuevo(&m, b.len().saturating_mul(64).clamp(16 << 20, 256 << 20)).programa(ar.global, &modulos);
    let malas = m.funs.iter().filter(|f| f.cuerpo.is_err()).count();
    if malas > 0 { notas.push(format!("{malas} funciones no recuperadas: se muestran como desensamblado")) }
    let mut vistas = rustc_hash::FxHashSet::default();
    let mas: Vec<String> = mas.into_iter().filter(|n| vistas.insert(n.clone())).collect();
    let n = mas.len();
    notas.extend(mas.into_iter().take(40));
    if n > 40 { notas.push(format!("y {} avisos más", n - 40)) }
    Ok((texto, notas))
}

fn funcion(ar: &formato::Archivo, t: &Tabla, i: u32, de: Option<u32>) -> Fun {
    let mal = |e: String, d: String| Fun { nombre: cad(""), nparam: 0, estricta: false, tipo: Tipo::Normal, cuerpo: Err((e, d)), ambitos: vec![], cede: false, absorbe: false, asinc_gen: false, alias: FxHashMap::default(), defectos: FxHashMap::default(), nat: None };
    let f = match &ar.funciones[i as usize] { Ok(f) => f, Err(e) => return mal(e.clone(), String::new()) };
    let mut r = Fun {
        nombre: ar.cadena(f.nombre).unwrap_or_else(|_| cad("")), nparam: f.nparam.saturating_sub(1), estricta: f.estricta,
        tipo: match f.prohibe { 0 => Tipo::Constructor, 1 => Tipo::Metodo, _ => Tipo::Normal }, cuerpo: Ok(vec![]), ambitos: vec![], cede: false, absorbe: false, asinc_gen: false, alias: FxHashMap::default(), defectos: FxHashMap::default(), nat: None,
    };
    if f.tam == 0 { r.cuerpo = Ok(vec![St::Nota("El compilador vio que esta función no se llama nunca y no guardó su código".into())]); return r }
    let ins = match instr::decodificar(t, &ar.b[f.ini..], f.ini, f.tam) { Ok(v) => v, Err(e) => { r.cuerpo = Err((e, String::new())); return r } };
    // Si juntar los `finally` no deja una forma escribible, se dejan sus copias.
    let global = i == ar.global;
    let prueba = |finales, propios| {
        let r = recuperar(ar, t, f, &ins, global, de, finales, propios);
        #[cfg(feature = "traza")]
        if let Err(e) = &r { eprintln!("función {i}, finales {finales}, propios {propios}: {e}") }
        r
    };
    match prueba(true, false).or_else(|_| prueba(true, true)).or_else(|_| prueba(false, false)).or_else(|_| prueba(false, true)) {
        Ok(x) => { r.cuerpo = Ok(x.cuerpo); r.ambitos = x.ambitos; r.cede = x.cede; r.absorbe = x.absorbe }
        Err(e) => r.cuerpo = Err((e, desensamblar(ar, t, &ins))),
    }
    r
}

/// Desde la versión 97 una función asíncrona llama a una generadora guardada en una casilla del ámbito de fuera:
/// si nadie más la usa, se devuelve a su sitio.
fn asincronas(funs: &mut [Fun]) {
    let n = funs.len();
    // Quién crea cada función y en qué ámbito (`None` si hay más de uno).
    let mut creador: Vec<Option<Option<(u32, Ambito)>>> = vec![None; n];
    for (i, f) in funs.iter().enumerate() {
        if let Ok(c) = &f.cuerpo { for s in c { s.todas(&mut |e| if let Ex::Func(g, a) = e && let Ex::Entorno(a) = **a && let Some(x) = creador.get_mut(*g as usize) { *x = match x { None => Some(Some((i as u32, a))), Some(_) => Some(None) } }) } }
    }
    let sitio = |mut f: u32, mut a: Ambito| -> Option<(u32, u32)> {
        for _ in 0..n.min(4096) {
            match a {
                Ambito::Local(i) => return Some((f, i)),
                Ambito::Ninguno => return None,
                Ambito::Padre(k) => { let (g, en) = (*creador.get(f as usize)?)??; a = ir::subir(&funs[g as usize].ambitos, en, k)?; f = g }
            }
        }
        None
    };
    // Uso de cada casilla que contiene una generadora: (función que la crea, ámbito, casilla).
    let mut pide: Vec<(u32, u32, u32, u32, u32)> = vec![];
    for (i, f) in funs.iter().enumerate() {
        let Ok(c) = &f.cuerpo else { continue };
        let r: Vec<&St> = c.iter().filter(|s| !matches!(s, St::Ambito(_))).collect();
        if let [St::Ret(Some(Ex::Llama(k, a) | Ex::LlamaCon(k, _, a)))] = &r[..] && **k == Ex::Interna("$spawnAsync") && let [Ex::Casilla(Ambito::Padre(k), s), Ex::Este, Ex::Args] = &a[..]
            && let Some((o, l)) = sitio(i as u32, Ambito::Padre(*k)) { pide.push((i as u32, *k, *s, o, l)) }
    }
    if pide.is_empty() { return }
    let mut usos: FxHashMap<(u32, u32, u32), u32> = pide.iter().map(|p| ((p.3, p.4, p.2), 0)).collect();
    for (i, f) in funs.iter().enumerate() {
        let Ok(c) = &f.cuerpo else { continue };
        for s in c { s.todas(&mut |e| if let Ex::Casilla(a, s) = e && let Some((o, l)) = sitio(i as u32, *a) && let Some(u) = usos.get_mut(&(o, l, *s)) { *u += 1 }) }
    }
    for (i, k, s, o, l) in pide {
        // Una escritura y esta lectura.
        if usos.get(&(o, l, s)) != Some(&2) { continue }
        let amb = funs[o as usize].ambitos.clone();
        let Ok(c) = &mut funs[o as usize].cuerpo else { continue };
        let mut fun = None;
        fn busca(c: &mut Vec<St>, l: u32, s: u32, fun: &mut Option<(u32, Ambito)>) {
            c.retain(|x| {
                if let St::Ex(Ex::Asigna(a, v)) = x && **a == Ex::Casilla(Ambito::Local(l), s) && let Ex::Func(g, en) = &**v && let Ex::Entorno(en) = **en { *fun = Some((*g, en)); return false }
                true
            });
            if fun.is_none() { for x in c { x.listas_mut(&mut |c| if fun.is_none() { busca(c, l, s, fun) }) } }
        }
        busca(c, l, s, &mut fun);
        let Some((g, en)) = fun else { continue };
        // El ámbito de la generadora, visto desde la función asíncrona.
        let en = match (0..64).find(|t| ir::subir(&amb, Ambito::Local(l), *t) == Some(en)) { Some(t) => Ambito::Padre(k + t), None => Ambito::Ninguno };
        if let Ok(c) = &mut funs[i as usize].cuerpo { for x in c { x.cambia(&mut |e| if *e == Ex::Casilla(Ambito::Padre(k), s) { *e = Ex::Func(g, Ex::Entorno(en).b()) }) } }
    }
}

/// Las generadoras asíncronas llegan como una generadora normal envuelta por una biblioteca de Hermes.
fn asinc_generadoras(funs: &mut [Fun]) {
    let de = |e: &Ex, n: &str| matches!(e, Ex::Prop(o, k) if matches!(&**o, Ex::Global(g) if **g == *cad("HermesAsyncIteratorsInternal")) && matches!(&**k, Ex::Str(k) if **k == *cad(n)));
    for i in 0..funs.len() {
        let Ok(c) = &funs[i].cuerpo else { continue };
        let r: Vec<&St> = c.iter().filter(|s| !matches!(s, St::Ambito(_))).collect();
        let [St::Ret(Some(Ex::Llama(f, a)))] = &r[..] else { continue };
        let (Ex::Prop(w, k), [Ex::Este, Ex::Args]) = (&**f, &a[..]) else { continue };
        if !matches!(&**k, Ex::Str(k) if **k == *cad("apply")) { continue }
        let Ex::Llama(w, g) = &**w else { continue };
        let [Ex::Func(g, en)] = &g[..] else { continue };
        if !de(w, "_wrapAsyncGenerator") { continue }
        let (g, en) = (*g, en.clone());
        // La generadora exterior y, dentro, la que lleva el código.
        let dentro = match funs.get(g as usize).map(|f| &f.cuerpo) { Some(Ok(c)) => match c.last() { Some(St::Ret(Some(Ex::Ayuda(Ay::Generador, a)))) => match &a[0] { Ex::Func(h, _) => *h, _ => continue }, _ => continue }, _ => continue };
        let Some(Ok(c)) = funs.get_mut(dentro as usize).map(|f| &mut f.cuerpo) else { continue };
        for s in c { s.cambia(&mut |e| match e {
            Ex::Yield(x) => if let Ex::Llama(f, a) = &mut **x && de(f, "_awaitAsyncGenerator") && a.len() == 1 { *e = Ex::Await(a.remove(0).b()) },
            Ex::YieldDe(x) => if let Ex::Llama(f, a) = &mut **x && de(f, "_asyncGeneratorDelegate") && a.len() == 1 { *e = Ex::YieldDe(a.remove(0).b()) },
            _ => {}
        }) }
        let f = &mut funs[i];
        f.asinc_gen = true;
        if let Ok(c) = &mut f.cuerpo { for s in c { if let St::Ret(r) = s { *r = Some(Ex::Llama(Ex::Interna("$spawnAsync").b(), vec![Ex::Func(g, en.clone()), Ex::Este, Ex::Args])) } } }
    }
}

struct Recuperada { cuerpo: Vec<St>, ambitos: Vec<Ex>, cede: bool, absorbe: bool }

fn recuperar(ar: &formato::Archivo, t: &Tabla, f: &formato::Funcion, ins: &[Instr], global: bool, de: Option<u32>, finales: bool, propios: bool) -> Result<Recuperada, String> {
    let bajar::Bajada { mut cuerpo, .. } = bajar::bajar(ar, t, f, ins)?;
    let mut cede = ins.iter().any(|i| i.op == "StartGenerator");
    let mut absorbe = false;
    if let Some(d) = de && let Some(Ok(g)) = ar.funciones.get(d as usize) {
        let ins = instr::decodificar(t, &ar.b[g.ini..], g.ini, g.tam)?;
        let mut ext = bajar::bajar(ar, t, g, &ins)?.cuerpo;
        ir::separar(&mut ext);
        ir::propagar(&mut ext);
        let ini = generador::iniciales(&ext);
        ir::separar(&mut cuerpo);
        ir::propagar(&mut cuerpo);
        generador::reconstruir(&mut cuerpo, &ini, finales)?;
        absorbe = generador::absorber(&mut cuerpo, &ext);
        ir::poda(&mut cuerpo.bloques);
        cede = true;
    }
    if global { for b in &mut cuerpo.bloques { if let ir::Fin::Ret(e) = &mut b.fin { *e = Ex::Indef } b.cambia(&mut |e| if *e == Ex::NewTarget { *e = Ex::Indef }) } }
    estructura::copiar_retornos(&mut cuerpo.bloques);
    ir::poda(&mut cuerpo.bloques);
    ir::separar(&mut cuerpo);
    ir::propagar(&mut cuerpo);
    // `HermesInternal.concat` es fijo: así llega a cada plantilla aunque el código lo guarde en una variable.
    let mut hay = false;
    for b in &mut cuerpo.bloques { b.cambia(&mut |e| if matches!(e, Ex::Global(g) if **g == *cad("HermesInternal")) { *e = Ex::Interna("HermesInternal"); hay = true }) }
    if hay {
        ir::propagar(&mut cuerpo);
        for b in &mut cuerpo.bloques { b.cambia(&mut |e| if matches!(e, Ex::Prop(o, k) if **o == Ex::Interna("HermesInternal") && matches!(&**k, Ex::Str(k) if **k == *cad("concat"))) { *e = Ex::Interna("HermesInternal.concat") }) }
    }
    // Las condiciones que ya se conocen no dejan rama.
    for b in &mut cuerpo.bloques { if let ir::Fin::Si(Ex::Bool(c), x, y) = b.fin { b.fin = ir::Fin::Salta(if c { x } else { y }) } }
    ir::poda(&mut cuerpo.bloques);
    ir::propagar(&mut cuerpo);
    #[cfg(feature = "traza")]
    fin::vuelca(&cuerpo.bloques);
    let mut deja = (false, false);
    if cede {
        // Quitadas las copias muertas, algunos registros compartidos vuelven a ser variables distintas.
        ir::separar(&mut cuerpo);
        ir::propagar(&mut cuerpo);
        fin::delegar(&mut cuerpo)?;
    }
    if propios { ir::manejadores_propios(&mut cuerpo.bloques) }
    if finales && fin::finales(&mut cuerpo) { ir::propagar(&mut cuerpo) }
    if cede { deja = fin::abandonos(&mut cuerpo); ir::poda(&mut cuerpo.bloques); ir::propagar(&mut cuerpo) }
    #[cfg(feature = "traza")]
    fin::vuelca(&cuerpo.bloques);
    // Funciones internas llamadas a través de un registro.
    for b in &mut cuerpo.bloques { b.cambia(&mut |e| if let Ex::LlamaCon(f, _, a) = e && let Ex::Interna(n) = **f && n.starts_with('$') && n != "$spawnAsync" && let Ok(x) = bajar::interna(n, a.clone()) { *e = x }) }
    ir::fundir(&mut cuerpo);
    let mut l = estructura::estructurar(&mut cuerpo)?;
    let mut declara = vec![];
    if global {
        // El programa no puede llevar `return`: se sale de un bloque que lo contiene entero.
        const TODO: Eti = u32::MAX;
        fn cambia(l: &mut [St]) { for s in l { if matches!(s, St::Ret(_)) { *s = St::Rompe(Some(TODO)) } s.listas_mut(&mut |l| cambia(l)) } }
        cambia(&mut l);
        // Las declaraciones `var` suben al principio, que es donde actúan.
        let mut dec: Vec<St> = vec![];
        fn sube(l: &mut Vec<St>, dec: &mut Vec<St>) {
            for s in l.iter_mut() { if matches!(s, St::Ex(Ex::Ayuda(Ay::SinIniciar, _))) { dec.push(std::mem::replace(s, St::Bloque(0, vec![]))) } else { s.listas_mut(&mut |l| sube(l, dec)) } }
        }
        sube(&mut l, &mut dec);
        declara = dec;
        l = vec![St::Bloque(TODO, l)];
    }
    pulir::pulir(&mut l, cuerpo.nvars);
    l.splice(0..0, declara);
    if cede {
        let mut cierra = false;
        for s in &l { s.todas(&mut |e| cierra |= matches!(e, Ex::Ayuda(Ay::Cierra, _))) }
        if deja.0 || deja.1 && cierra { l.insert(0, St::Nota("Aviso: si se abandona esta generadora con `return()`, el original ejecuta antes un cierre que aquí no se ha podido recomponer".into())) }
    }
    let mut malo = false;
    for s in &l { s.todas(&mut |e| malo |= matches!(e, Ex::CasillaDe(..) | Ex::AmbitoDe(..)) || matches!(e, Ex::Func(_, a) if !matches!(**a, Ex::Entorno(_) | Ex::Indef))) }
    if malo { return Err("ámbito de cierres sin resolver".into()) }
    Ok(Recuperada { cuerpo: l, ambitos: cuerpo.ambitos, cede, absorbe })
}

pub fn desensamblar(ar: &formato::Archivo, t: &Tabla, ins: &[Instr]) -> String {
    let mut s = String::new();
    for i in ins {
        let _ = write!(s, "{:04x} {}", i.pos, i.op);
        for (k, c) in i.tipos.bytes().enumerate() {
            let x = i.a[k];
            let _ = write!(s, "{}", if k == 0 { " " } else { ", " });
            let _ = match c {
                b'r' | b'R' => write!(s, "r{x}"),
                b'a' | b'A' => write!(s, "{:04x}", (i.pos as i64 + x as i64) as u32),
                b's' | b't' | b'u' => write!(s, "{}", ar.cadena(x as u32).map(|c| crate::nucleo::escribir::comillas(&c)).unwrap_or_default()),
                b'i' => write!(s, "{}", x as i64),
                b'd' => write!(s, "{}", f64::from_bits(x)),
                _ => write!(s, "{x}"),
            };
        }
        if i.op.starts_with("CallBuiltin") || i.op == "GetBuiltinClosure" { let _ = write!(s, "  ; {}", t.internas.get(i.a[1] as usize).unwrap_or(&"?")); }
        s.push('\n');
    }
    s
}
