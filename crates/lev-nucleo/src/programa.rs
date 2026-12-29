//! Coordina la decompilación de todas las funciones de un programa.
use crate::func::*;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::RwLock;

/// Construye una función; un fallo interno se devuelve como error, no detiene el programa.
pub fn construir_seguro(e: &dyn Entorno, d: u64) -> Result<Func, String> {
    catch_unwind(AssertUnwindSafe(|| construir(e, d))).unwrap_or_else(|_| Err("fallo interno".into()))
}

/// Tope de rondas. Cada exigencia de retorno sube un nivel en la cadena de llamadas por cada vuelta a la calma,
/// y las últimas rondas rehacen muy pocas funciones.
const RONDAS: u32 = 200;

/// Lo que `estabilizar` necesita saber de una función ya construida. Solo depende de lo que la función consulta a su
/// `Entorno`: con las mismas respuestas es siempre el mismo.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Resumen {
    pub firma: Firma,
    /// Funciones a las que llama.
    pub llama: Vec<u64>,
    pub retornos_usados: Vec<(u64, Ret)>,
    pub fija_segundo: bool,
    pub pisa_real: bool,
    pub niega: Vec<(u8, Option<Vec<(u64, u8)>>)>,
}
/// `None` si no se puede construir.
pub fn resumir(e: &dyn Entorno, d: u64, nombre: String) -> Option<Resumen> {
    let f = construir_seguro(e, d).ok()?;
    let llama = f.b.iter().flat_map(|b| &b.ef).filter_map(|x| match x.1 {
        Ef::Llamar { a: Objetivo::Directo(x), .. } => Some(x),
        _ => None,
    }).collect();
    Some(Resumen { firma: f.firma(nombre), llama, retornos_usados: f.retornos_usados, fija_segundo: f.fija_segundo, pisa_real: f.pisa_real, niega: f.niega })
}

/// Deduce las firmas de todas las funciones hasta que dejan de cambiar. Devuelve las rondas.
///
/// Se parte de que ninguna función pide argumentos y se añaden los que se ven usar: así un registro
/// que solo pasa de una función recursiva a otra no acaba pareciendo un parámetro.
/// En cada ronda solo se rehacen las que dependen de algo que cambió.
pub fn estabilizar(e: &dyn Entorno, dirs: &[u64], nombre: impl Fn(u64) -> String + Sync, firmas: &RwLock<FxHashMap<u64, Firma>>, exigidos: &RwLock<FxHashMap<u64, Ret>>) -> u32 {
    estabilizar_con(e, dirs, &nombre, firmas, exigidos, &|d| resumir(e, d, nombre(d)))
}
/// Lo mismo, con otra forma de obtener el resumen de una función (por ejemplo, recordarlo).
pub fn estabilizar_con(e: &dyn Entorno, dirs: &[u64], nombre: &(dyn Fn(u64) -> String + Sync), firmas: &RwLock<FxHashMap<u64, Firma>>, exigidos: &RwLock<FxHashMap<u64, Ret>>, resumen: &(dyn Fn(u64) -> Option<Resumen> + Sync)) -> u32 {
    firmas.write().unwrap().extend(dirs.iter().map(|d| {
        (*d, Firma { nombre: nombre(*d), params: vec![], ret: Ret::Desconocido, variadica: false, no_vuelve: false, modifica: None, limpia: 0, sucia: false })
    }));
    let mut llamadores: FxHashMap<u64, FxHashSet<u64>> = FxHashMap::default();
    let mut votos: FxHashMap<u64, Vec<(u64, Ret)>> = FxHashMap::default();
    // Funciones cuyo retorno ya se decidió por votación, y con cuántos votos.
    let mut votadas: FxHashMap<u64, usize> = FxHashMap::default();
    // Funciones que en todas sus salidas dejan un valor propio en el segundo registro.
    let mut fijan: FxHashSet<u64> = FxHashSet::default();
    // Funciones que no pueden devolver un real, por mucho que lo pida quien las llama.
    let mut pisan: FxHashSet<u64> = FxHashSet::default();
    // Go: registros que cada función no puede devolver, y los que ya se sabe que no devuelve.
    let mut niegan: FxHashMap<u64, Vec<(u8, Option<Vec<(u64, u8)>>)>> = FxHashMap::default();
    let mut negados: FxHashSet<(u64, u8)> = FxHashSet::default();
    let mut pend: Vec<u64> = dirs.to_vec();
    for ronda in 1..=RONDAS {
        let res: Vec<_> = pend.par_iter().with_max_len(1).map(|&d| (d, resumen(d))).collect();
        let mut sig: FxHashSet<u64> = FxHashSet::default();
        let mut rehacer: FxHashSet<u64> = FxHashSet::default();
        let mut cambian: Vec<u64> = vec![];
        let mut fs = firmas.write().unwrap();
        for (d, r) in res {
            let nueva = r.map(|Resumen { firma: mut f, llama, retornos_usados: ret, fija_segundo: segundo, pisa_real: pisa, niega: no }| {
                if no.is_empty() { niegan.remove(&d); } else { niegan.insert(d, no); }
                if segundo { fijan.insert(d); } else { fijan.remove(&d); }
                if pisa { pisan.insert(d); } else { pisan.remove(&d); }
                llama.into_iter().for_each(|x| { llamadores.entry(x).or_default().insert(d); });
                votos.insert(d, ret);
                // Tras muchas rondas solo se admite crecer, para que siempre termine.
                if let (Some(v), true) = (fs.get(&d), ronda > 8) {
                    if v.params.len() > f.params.len() && !f.variadica {
                        f.params = v.params.clone();
                    }
                    f.modifica = v.modifica.zip(f.modifica).map(|(a, b)| a.une(b));
                    // Dos registros es lo máximo: pasar a ello también es crecer.
                    let pedido = exigidos.read().unwrap().contains_key(&d);
                    f.ret = match (v.ret, f.ret) {
                        // En Go manda lo que se exige, que ya se decide mirando a todos los que llaman.
                        (_, b) if e.convenio_de(d).go.is_some() && ronda < RONDAS / 2 => b,
                        (a, b) if e.convenio_de(d).go.is_some() => {
                            let n = a.une(b);
                            if n.cuenta() != b.cuenta() && e.resultados(d).is_none() { exigidos.write().unwrap().insert(d, n); rehacer.insert(d); n } else { b }
                        }
                        // El ancho solo crece: con el menor, quien llama perdería la mitad alta.
                        (_, n @ Ret::Entero(..64)) if f.sucia => n,
                        (Ret::Entero(a), Ret::Entero(b)) => Ret::Entero(a.max(b)),
                        // Dejar de devolver es seguro: quien use el resultado lo votará, y entonces se exige.
                        (_, n @ (Ret::Par | Ret::ParFlot | Ret::Nada)) => n,
                        (_, n) if pedido => n,
                        (a, b) if a == b => a,
                        (a @ (Ret::Entero(_) | Ret::Flotante(_) | Ret::Real80 | Ret::Nada), _) => {
                            // La definición tiene que coincidir con lo que ven quienes llaman.
                            exigidos.write().unwrap().insert(d, a);
                            rehacer.insert(d);
                            a
                        }
                        (a, _) => a,
                    };
                }
                f.sucia &= matches!(f.ret, Ret::Entero(..64));
                f
            });
            if fs.get(&d) != nueva.as_ref() {
                match nueva {
                    Some(f) => { fs.insert(d, f); }
                    // Lo que no se puede decompilar queda con firma desconocida.
                    None => { fs.remove(&d); }
                }
                cambian.push(d);
            }
        }
        drop(fs);
        sig.extend(cambian.iter().filter_map(|d| llamadores.get(d)).flatten());
        sig.extend(&rehacer);
        if sig.is_empty() {
            // Con todo estable, manda el tipo de retorno que usan quienes llaman; una vez por función.
            let mut cuenta: FxHashMap<u64, (usize, usize, usize, usize, usize)> = FxHashMap::default();
            for (x, r) in votos.values().flatten().filter(|(x, r)| e.convenio_de(*x).go.is_none() && match r { Ret::Desconocido => fijan.contains(x), Ret::Flotante(_) | Ret::ParFlot => !pisan.contains(x), Ret::Real80 if e.convenio_de(*x).copia_ent().is_some() => !pisan.contains(x), _ => true }) {
                let c = cuenta.entry(*x).or_default();
                match r { Ret::Flotante(_) => c.0 += 1, Ret::Par | Ret::Desconocido => c.2 += 1, Ret::Real80 => c.3 += 1, Ret::ParFlot => c.4 += 1, _ => c.1 += 1 }
            }
            if std::env::var("LEV_DEPURA").is_ok() {
                for (de, v) in &votos {
                    v.iter().for_each(|(x, r)| eprintln!("voto {ronda} de {} para {}: {r:?}", nombre(*de), nombre(*x)));
                }
            }
            // Donde todos están conformes no hay nada que decidir.
            let fs = firmas.read().unwrap();
            let discutidas: FxHashSet<u64> = votos.values().flatten().filter(|(x, r)| !matches!((fs.get(x).map(|f| f.ret), r), (Some(Ret::Entero(_)), Ret::Entero(_)) | (Some(Ret::Flotante(_)), Ret::Flotante(_)))).map(|x| x.0).collect();
            drop(fs);
            cuenta.retain(|d, _| discutidas.contains(d));
            let mut ex = exigidos.write().unwrap();
            // En Go cada función devuelve lo que más pida quien la llama, hasta el primer registro que no puede devolver.
            loop {
                let nuevos: Vec<(u64, u8)> = niegan.iter().flat_map(|(d, v)| v.iter().map(move |x| (*d, x))).filter(|(d, (k, de))| {
                    !negados.contains(&(*d, *k)) && de.as_ref().is_none_or(|v| v.iter().any(|x| negados.contains(x)))
                }).flat_map(|(d, (k, _))| {
                    let go = e.convenio_de(d).go;
                    let ne = go.as_ref().map_or(0, |g| g.ent.len()) as u8;
                    let fin = if *k < ne { ne } else { ne + go.as_ref().map_or(0, |g| g.flot.len()) as u8 };
                    (*k..fin).map(move |k| (d, k))
                }).collect();
                if nuevos.is_empty() { break }
                negados.extend(nuevos);
            }
            let tope = |d: u64, r: Ret| {
                let ne = e.convenio_de(d).go.as_ref().map_or(0, |g| g.ent.len()) as u8;
                let (a, b) = r.cuenta();
                Ret::de_cuenta(((0..a).take_while(|k| !negados.contains(&(d, *k))).count() as u8, (0..b).take_while(|k| !negados.contains(&(d, ne + *k))).count() as u8))
            };
            let mut pedido: FxHashMap<u64, Ret> = FxHashMap::default();
            for (d, r) in votos.values().flatten().filter(|v| e.convenio_de(v.0).go.is_some()) {
                let x = pedido.entry(*d).or_insert(Ret::Nada);
                *x = x.une(*r);
            }
            // Lo que ya nadie pide deja de exigirse; tras muchas rondas, no, para que siempre termine.
            if ronda < RONDAS / 2 {
                let sobran: Vec<u64> = ex.keys().filter(|d| e.convenio_de(**d).go.is_some() && !pedido.contains_key(d)).copied().collect();
                sobran.iter().for_each(|d| { ex.remove(d); });
                sig.extend(sobran);
            }
            for (d, r) in pedido {
                let n = tope(d, if ronda < RONDAS / 2 { r } else { ex.get(&d).map_or(r, |x| x.une(r)) });
                if ex.get(&d).map(|x| x.cuenta()) != Some(n.cuenta()) {
                    ex.insert(d, n);
                    sig.insert(d);
                }
            }
            for (d, (f, n, p, s, pf)) in cuenta {
                let r = if pf > 0 && pf + f >= n.max(p).max(s) { Ret::ParFlot } else if s > 0 && s >= f.max(n).max(p) { Ret::Real80 } else if p > 0 && p >= f { Ret::Par } else if f >= n { Ret::Flotante(64) } else { Ret::Entero(64) };
                // Se puede pasar de un registro a dos, nunca al revés. Lo fijado antes de votar era lo que se creía
                // entonces: el uso que hacen quienes llaman manda sobre ello. Y lo votado solo cede ante más votos: así se
                // cuentan también los que llegan después, y siempre termina.
                let a_favor = match r { Ret::ParFlot => pf + f, Ret::Real80 => s, Ret::Par => p, Ret::Flotante(_) => f, _ => n };
                let gana = votadas.get(&d).is_none_or(|k| a_favor > *k);
                if gana { votadas.insert(d, a_favor); }
                let doble = matches!(ex.get(&d), Some(Ret::Par | Ret::ParFlot));
                if gana && !doble && ex.get(&d) != Some(&r) || !ex.contains_key(&d) || matches!(r, Ret::Par | Ret::ParFlot) && !matches!(ex[&d], Ret::Par | Ret::ParFlot) {
                    ex.insert(d, r);
                    sig.insert(d);
                }
            }
        }
        if std::env::var("LEV_RONDAS").is_ok() { eprintln!("ronda {ronda}: {} cambian, {} siguen, {} exigidas", cambian.len(), sig.len(), rehacer.len()); }
        pend = dirs.iter().copied().filter(|d| sig.contains(d)).collect();
        if pend.is_empty() {
            return ronda;
        }
    }
    RONDAS
}
