//! Del grafo de bloques a sentencias, por el árbol de dominadores.
//!
//! Cada bloque con varias entradas se coloca detrás de un bloque etiquetado que contiene a quienes saltan a él,
//! así que cualquier grafo reducible sale exacto; el pulido quita después las etiquetas que sobran.
use super::ast::*;
use super::ir::*;
use rustc_hash::{FxHashMap, FxHashSet};

struct Cont {
    entrada: u32,
    dentro: FxHashSet<u32>,
    /// Manejador si es una zona protegida; `None` si es un bucle.
    man: Option<u32>,
}

struct E<'a> {
    b: &'a mut [Bloque],
    pr: Vec<Vec<u32>>,
    idom: Vec<u32>,
    rpo: Vec<u32>,
    cont: Vec<Cont>,
    /// Contenedores que empiezan en cada bloque, de fuera a dentro.
    en: FxHashMap<u32, Vec<usize>>,
    /// Hijos por marco: (bloque, número de contenedores abiertos).
    hijos: FxHashMap<(u32, usize), Vec<u32>>,
    etiquetado: Vec<bool>,
    cabeza: FxHashSet<u32>,
    en_linea: FxHashSet<u32>,
    /// Manejadores que son un `finally`.
    final_: FxHashSet<u32>,
    /// Variable donde deja la excepción cada manejador que no va en el propio `catch`.
    captura: FxHashMap<u32, Var>,
    libre: Var,
    prof: u32,
}

/// Entradas de cada bloque, con las de excepción.
fn entradas(b: &[Bloque]) -> Vec<Vec<u32>> {
    let mut p = preds(b);
    for (i, x) in b.iter().enumerate() { if let Some(&h) = x.man.first() { p[h as usize].push(i as u32) } }
    p
}

fn sucs(x: &Bloque) -> Vec<u32> {
    let mut v = vec![];
    x.fin.sig(&mut |s| v.push(s));
    v.extend(x.man.first());
    v
}

fn orden(b: &[Bloque]) -> Vec<u32> {
    let mut visto = vec![false; b.len()];
    let mut sal = vec![];
    let mut pila = vec![(0u32, sucs(&b[0]))];
    visto[0] = true;
    while let Some((x, s)) = pila.last_mut() {
        match s.pop() {
            Some(y) => if !visto[y as usize] { visto[y as usize] = true; pila.push((y, sucs(&b[y as usize]))) },
            None => { sal.push(*x); pila.pop(); }
        }
    }
    sal.reverse();
    sal
}

/// Dominador inmediato de cada bloque (Cooper, Harvey y Kennedy).
fn dominadores(n: usize, ord: &[u32], rpo: &[u32], pr: &[Vec<u32>]) -> Vec<u32> {
    let mut d = vec![u32::MAX; n];
    d[0] = 0;
    loop {
        let mut cambio = false;
        for &x in ord.iter().skip(1) {
            let mut n = u32::MAX;
            for &p in &pr[x as usize] {
                if d[p as usize] == u32::MAX { continue }
                if n == u32::MAX { n = p; continue }
                let (mut a, mut b) = (p, n);
                while a != b {
                    while rpo[a as usize] > rpo[b as usize] { a = d[a as usize] }
                    while rpo[b as usize] > rpo[a as usize] { b = d[b as usize] }
                }
                n = a;
            }
            if n != d[x as usize] { d[x as usize] = n; cambio = true }
        }
        if !cambio { return d }
    }
}

fn inocuo_ex(e: &Ex) -> bool {
    match e {
        Ex::Asigna(a, b) => matches!(**a, Ex::Casilla(..) | Ex::Var(_)) && inocuo_ex(b),
        Ex::Yield(_) => false,
        e => puro(e),
    }
}
/// No puede lanzar excepciones.
fn inocuo(b: &Bloque) -> bool {
    b.ops.iter().all(|o| match o { Op::Pon(_, e) | Op::Haz(e) => inocuo_ex(e), _ => true }) && !matches!(b.fin, Fin::Lanza(_) | Fin::Sale(..) | Fin::FinFinal(_)) && b.fin.ex().is_none_or(puro)
}

pub fn estructurar(c: &mut Cuerpo) -> Result<Vec<St>, String> {
    copiar_retornos(&mut c.bloques);
    poda(&mut c.bloques);
    reducir(c)?;
    let n = c.bloques.len();
    let b = &mut c.bloques[..];
    let ord = orden(b);
    let mut rpo = vec![0u32; n];
    for (i, &x) in ord.iter().enumerate() { rpo[x as usize] = i as u32 }
    let pr = entradas(b);
    let idom = dominadores(n, &ord, &rpo, &pr);
    // Profundidad en el árbol para consultar dominancia por intervalos.
    let mut hij: Vec<Vec<u32>> = vec![vec![]; n];
    for &x in ord.iter().skip(1) { hij[idom[x as usize] as usize].push(x) }
    let (mut ent, mut sal) = (vec![0u32; n], vec![0u32; n]);
    let mut t = 0;
    let mut pila = vec![(0u32, 0usize)];
    while let Some((x, i)) = pila.last_mut() {
        if *i == 0 { ent[*x as usize] = t; t += 1 }
        if let Some(&h) = hij[*x as usize].get(*i) { *i += 1; pila.push((h, 0)) } else { sal[*x as usize] = t; pila.pop(); }
    }
    let domina = |a: u32, b: u32| ent[a as usize] <= ent[b as usize] && ent[b as usize] < sal[a as usize];

    // Bucles naturales.
    let mut bucles: FxHashMap<u32, FxHashSet<u32>> = FxHashMap::default();
    for &x in &ord {
        let mut malo = false;
        for s in sucs(&b[x as usize]) {
            if rpo[s as usize] > rpo[x as usize] { continue }
            if !domina(s, x) { malo = true; continue }
            let l = bucles.entry(s).or_insert_with(|| FxHashSet::from_iter([s]));
            let mut p = vec![x];
            while let Some(y) = p.pop() { if l.insert(y) { p.extend(&pr[y as usize]) } }
        }
        if malo { return Err("flujo de control irreducible".into()) }
    }
    if bucles.values().map(|l| l.len()).sum::<usize>() > 20_000_000 { return Err("demasiados bucles anidados".into()) }
    let nucleo = bucles.clone();
    let final_: FxHashSet<u32> = b.iter().filter_map(|x| if let Fin::FinFinal(h) = x.fin { Some(h) } else { None }).collect();
    ampliar_bucles(b, &final_, &mut bucles, &hij, &pr, &rpo);
    // Bucle más interior de cada bloque (por el núcleo del bucle).
    let mut cab: Vec<u32> = bucles.keys().copied().collect();
    cab.sort_by_key(|h| (std::cmp::Reverse(bucles[h].len()), rpo[*h as usize]));

    // A lo que se llega pasando por un `finally` va después de él: solo puede entrar en la zona un valor fijo.
    let antes_del_final = |h: u32, y: u32| !final_.contains(&h) || !pr[y as usize].iter().any(|p| matches!(b[*p as usize].fin, Fin::Sale(..))) || b[y as usize].ops.is_empty() && matches!(&b[y as usize].fin, Fin::Ret(e) if e.constante());
    // Zonas protegidas.
    let mut zonas: Vec<Cont> = vec![];
    let mut tareas: Vec<(FxHashSet<u32>, Vec<u32>)> = vec![((0..n as u32).collect(), vec![])];
    let mut coste = 0usize;
    while let Some((s, hechos)) = tareas.pop() {
        let mut grupos: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut lista: Vec<u32> = s.iter().copied().collect();
        lista.sort_by_key(|x| rpo[*x as usize]);
        for &x in &lista { if let Some(&h) = b[x as usize].man.iter().rev().find(|h| !hechos.contains(h)) { grupos.entry(h).or_default().push(x) } }
        let mut hs: Vec<u32> = grupos.keys().copied().collect();
        hs.sort_unstable();
        for h in hs {
            let g = &grupos[&h];
            let conj: FxHashSet<u32> = g.iter().copied().collect();
            let mut hecho: FxHashSet<u32> = FxHashSet::default();
            for &t in g {
                if hecho.contains(&t) { continue }
                // El bucle más interior que contiene a `t`, y si `t` lo encabeza, también los exteriores.
                let mut cercos: Vec<&FxHashSet<u32>> = cab.iter().rev().filter(|c| bucles[c].contains(&t)).map(|c| &bucles[c]).collect();
                let propio = cab.iter().any(|c| *c == t);
                let mut r;
                loop {
                    let cerco = if propio && !cercos.is_empty() { cercos.get(1).copied() } else { cercos.first().copied() };
                    let vale = |x: u32| s.contains(&x) && !hecho.contains(&x) && domina(t, x) && cerco.is_none_or(|c| c.contains(&x)) && x != h;
                    r = FxHashSet::from_iter([t]);
                    let mut p = vec![t];
                    while let Some(x) = p.pop() {
                        coste += 1;
                        for y in sucs(&b[x as usize]) { if !r.contains(&y) && vale(y) && (conj.contains(&y) || inocuo(&b[y as usize]) && antes_del_final(h, y)) { r.insert(y); p.push(y) } }
                    }
                    loop {
                        let antes = r.len();
                        // Entrada única.
                        let q: Vec<u32> = r.iter().copied().filter(|&x| x != t && pr[x as usize].iter().any(|p| !r.contains(p))).collect();
                        for x in q { r.remove(&x); }
                        // Lo inocuo solo entra si lleva a algo protegido o termina la función.
                        let mut util: FxHashSet<u32> = r.iter().copied().filter(|x| conj.contains(x) || matches!(b[*x as usize].fin, Fin::Ret(_))).collect();
                        let mut p: Vec<u32> = util.iter().copied().collect();
                        while let Some(x) = p.pop() { for &y in &pr[x as usize] { if r.contains(&y) && util.insert(y) { p.push(y) } } }
                        util.insert(t);
                        r.retain(|x| util.contains(x));
                        coste += r.len();
                        if r.len() == antes { break }
                    }
                    if coste > 50_000_000 { return Err("zonas protegidas demasiado complejas".into()) }
                    // Si encabeza un bucle que no cabe entero, la zona queda dentro de él.
                    if propio && !cercos.is_empty() && !cercos[0].is_subset(&r) && !(cercos.len() == 1 && r.is_subset(cercos[0])) {
                        let c0 = cercos[0];
                        if r.is_subset(c0) { break }
                        cercos.insert(0, c0);
                        cercos.truncate(2);
                        // Con `cercos[1] == cercos[0]` la siguiente vuelta se limita al propio bucle.
                        cercos[1] = c0;
                        continue;
                    }
                    break;
                }
                hecho.extend(&r);
                let mut he = hechos.clone();
                he.push(h);
                tareas.push((r.clone(), he));
                // Si dentro todo lo recoge antes otro manejador, este `catch` no se alcanza.
                if final_.contains(&h) || r.iter().any(|x| b[*x as usize].man.first() == Some(&h)) { zonas.push(Cont { entrada: t, dentro: r, man: Some(h) }) }
            }
        }
    }
    // Un `finally` solo vale si toda su zona cabe en un único `try`.
    for h in &final_ {
        let mut z = zonas.iter().filter(|z| z.man == Some(*h));
        #[cfg(feature = "traza")]
        if zonas.iter().filter(|z| z.man == Some(*h)).count() != 1 { let v = |s: &FxHashSet<u32>| { let mut v: Vec<u32> = s.iter().copied().collect(); v.sort_unstable(); v }; eprintln!("repartido {h}"); for (h, l) in &bucles { eprintln!("bucle {h} {:?}", v(l)) } for z in &zonas { eprintln!("zona {:?} entrada {} {:?}", z.man, z.entrada, v(&z.dentro)) } crate::nucleo::finales::vuelca(b) }
        let (Some(u), None) = (z.next(), z.next()) else { return Err("`finally` repartido en varias zonas".into()) };
        if ord.iter().any(|&x| b[x as usize].man.contains(h) && !u.dentro.contains(&x)) { return Err("`finally` con zona incompleta".into()) }
    }
    let mut cont = zonas;
    for h in &cab { cont.push(Cont { entrada: *h, dentro: bucles[h].clone(), man: None }) }
    let mut en: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
    for (i, c) in cont.iter().enumerate() { en.entry(c.entrada).or_default().push(i) }
    for v in en.values_mut() {
        // De mayor a menor; las zonas del mismo tamaño ya están de fuera a dentro.
        v.sort_by_key(|&i| (std::cmp::Reverse(cont[i].dentro.len()), cont[i].man.is_none()));
        // Un bucle que excede su zona por salidas añadidas sigue siendo exterior a ella; si la zona abarca el núcleo, es al revés.
        for w in v.windows(2) { if !cont[w[1]].dentro.is_subset(&cont[w[0]].dentro) { return Err("zonas protegidas cruzadas".into()) } }
    }
    let _ = nucleo;
    // Contenedores de cada bloque.
    let mut de: Vec<Vec<usize>> = vec![vec![]; n];
    for (i, c) in cont.iter().enumerate() { for &x in &c.dentro { de[x as usize].push(i) } }
    let mut hijos: FxHashMap<(u32, usize), Vec<u32>> = FxHashMap::default();
    let mut etiquetado = vec![false; n];
    let mut en_linea = FxHashSet::default();
    for &y in ord.iter().skip(1) {
        let mut p = idom[y as usize];
        let mut k = en.get(&p).map_or(0, |v| v.len());
        let mut sube = false;
        // El contenedor más exterior que contiene al dominador y no a `y`.
        if let Some(&c) = de[p as usize].iter().filter(|&&c| !cont[c].dentro.contains(&y)).max_by_key(|&&c| (cont[c].dentro.len(), en[&cont[c].entrada].iter().position(|&x| x == c).map(std::cmp::Reverse))) {
            p = cont[c].entrada;
            k = en[&p].iter().position(|&x| x == c).unwrap_or(0);
            sube = true;
        }
        let normales = pr[y as usize].iter().filter(|&&q| rpo[q as usize] < rpo[y as usize] || !domina(y, q)).count();
        let exc = cont.iter().filter(|c| c.man == Some(y)).count();
        // Manejador de una sola zona, colocado justo donde ella: su código va en el propio `catch`.
        let directo = exc == 1 && b.iter().all(|x| { let mut s = false; x.fin.sig(&mut |t| s |= t == y); !s })
            && en.get(&p).and_then(|v| v.get(k)).is_some_and(|&c| cont[c].man == Some(y));
        #[cfg(feature = "traza")]
        if !directo && final_.contains(&y) { let v = |s: &FxHashSet<u32>| { let mut v: Vec<u32> = s.iter().copied().collect(); v.sort_unstable(); v }; eprintln!("final {y} desde {p} orden {k}"); for (h, l) in &bucles { eprintln!("bucle {h} {:?}", v(l)) } for z in &cont { eprintln!("zona {:?} entrada {} {:?}", z.man, z.entrada, v(&z.dentro)) } crate::nucleo::finales::vuelca(b) }
        if !directo && final_.contains(&y) { return Err("`finally` fuera de su zona".into()) }
        if directo { en_linea.insert(y); } else { etiquetado[y as usize] = sube || exc > 0 || normales > 1 }
        hijos.entry((p, k)).or_default().push(y);
    }
    let mut e = E { b, pr, idom, rpo, cont, en, hijos, etiquetado, cabeza: cab.into_iter().collect(), en_linea, final_, captura: FxHashMap::default(), libre: c.nvars, prof: 0 };
    let r = e.arbol(0)?;
    c.nvars = e.libre;
    let _ = (&e.pr, &e.idom);
    if !encierra(&r, &mut vec![]) { return Err("salto fuera de su bloque".into()) }
    Ok(r)
}

/// Cada salto ha de estar dentro del bloque del que sale, y nada sale de un `finally`.
fn encierra(l: &[St], ab: &mut Vec<Eti>) -> bool {
    l.iter().all(|s| match s {
        St::Rompe(Some(e)) | St::Sigue(Some(e)) => ab.contains(e),
        St::Bloque(e, c) | St::Bucle(Some(e), _, c) => { ab.push(*e); let r = encierra(c, ab); ab.pop(); r }
        St::Intenta(a, b, f) => encierra(a, ab) && b.as_ref().is_none_or(|b| encierra(&b.1, ab)) && f.as_ref().is_none_or(|f| encierra(f, &mut vec![])),
        s => { let mut r = true; s.listas(&mut |l| r = r && encierra(l, ab)); r }
    })
}

/// Componentes fuertemente conexas (Kosaraju) de los bloques de `s`.
fn componentes(b: &[Bloque], pr: &[Vec<u32>], s: &FxHashSet<u32>) -> Vec<Vec<u32>> {
    let mut lista: Vec<u32> = s.iter().copied().collect();
    lista.sort_unstable();
    let mut visto: FxHashSet<u32> = FxHashSet::default();
    let mut ord = vec![];
    for &x in &lista {
        if !visto.insert(x) { continue }
        let mut p = vec![(x, sucs(&b[x as usize]))];
        while let Some((x, v)) = p.last_mut() {
            match v.pop() { Some(y) => if s.contains(&y) && visto.insert(y) { p.push((y, sucs(&b[y as usize]))) }, None => { ord.push(*x); p.pop(); } }
        }
    }
    let mut libre = s.clone();
    let mut r = vec![];
    for x in ord.into_iter().rev() {
        if !libre.remove(&x) { continue }
        let mut v = vec![x];
        let mut k = 0;
        while k < v.len() { for y in &pr[v[k] as usize] { if libre.remove(y) { v.push(*y) } } k += 1 }
        r.push(v);
    }
    r
}

/// Un bucle con varias entradas no se puede escribir: se entra siempre por un `switch` que lleva a la que toca.
fn reducir(c: &mut Cuerpo) -> Result<(), String> {
    'otra: for _ in 0..40 {
        let pr = entradas(&c.bloques);
        let mut tareas: Vec<FxHashSet<u32>> = vec![(0..c.bloques.len() as u32).collect()];
        let mut coste = 0;
        while let Some(s) = tareas.pop() {
            coste += s.len();
            if coste > 20_000_000 { return Err("demasiados bucles anidados".into()) }
            for v in componentes(&c.bloques, &pr, &s) {
                if v.len() < 2 { continue }
                let mut d: FxHashSet<u32> = v.iter().copied().collect();
                let mut en: Vec<u32> = v.iter().copied().filter(|x| *x == 0 || pr[*x as usize].iter().any(|p| !d.contains(p))).collect();
                en.sort_unstable();
                if en.len() < 2 { for x in &en { d.remove(x); } tareas.push(d); continue }
                let b = &mut c.bloques;
                // A un manejador se llega por la excepción: se deja aparte la captura.
                for e in &mut en {
                    if *e != 0 && !b.iter().any(|x| x.man.first() == Some(e)) { continue }
                    let k = b.len() as u32;
                    let q = &mut b[*e as usize];
                    let corte = usize::from(matches!(q.ops.first(), Some(Op::Pon(_, Ex::Capturada))));
                    let resto = Bloque { ops: q.ops.split_off(corte), fin: std::mem::replace(&mut q.fin, Fin::Salta(k)), man: q.man.clone(), pos: q.pos };
                    b.push(resto);
                    *e = k;
                }
                let v = c.nvars;
                c.nvars += 1;
                let comun = b[en[0] as usize].man.clone();
                let man = if en.iter().all(|e| b[*e as usize].man == comun) { comun } else { vec![] };
                let n = b.len();
                let sw = n as u32;
                let casos = en.iter().enumerate().skip(1).map(|(i, e)| (Ex::num(i as f64), *e)).collect();
                b.push(Bloque { ops: vec![], fin: Fin::Elige(Ex::Var(v), casos, en[0]), man: man.clone(), pos: 0 });
                for i in 0..n {
                    let (mut fin, m) = (std::mem::replace(&mut b[i].fin, Fin::Nada), b[i].man.clone());
                    fin.sig_mut(&mut |t| if let Some(k) = en.iter().position(|e| e == t) {
                        *t = b.len() as u32;
                        b.push(Bloque { ops: vec![Op::Pon(v, Ex::num(k as f64))], fin: Fin::Salta(sw), man: m.clone(), pos: 0 });
                    });
                    b[i].fin = fin;
                }
                continue 'otra;
            }
        }
        return Ok(());
    }
    Err("flujo de control irreducible".into())
}

/// Un `return` sin cálculo se copia en cada sitio que salta a él.
pub fn copiar_retornos(b: &mut Vec<Bloque>) {
    let simple = |x: &Bloque| x.ops.is_empty() && matches!(&x.fin, Fin::Ret(e) if e.constante() || matches!(e, Ex::Var(_)));
    let pr = preds(b);
    let n = b.len();
    for y in 1..n {
        if !simple(&b[y]) || pr[y].len() < 2 || pr[y].len() > 64 || b.iter().any(|x| x.man.contains(&(y as u32))) { continue }
        for &p in &pr[y][1..] {
            let k = b.len() as u32;
            let mut q = b[y].clone();
            q.man = vec![];
            b.push(q);
            b[p as usize].fin.sig_mut(&mut |s| if *s == y as u32 { *s = k });
        }
    }
}

/// Mete en cada bucle las salidas que terminan por sí solas (`if (x) return y`), menos la principal.
fn ampliar_bucles(b: &[Bloque], final_: &FxHashSet<u32>, bucles: &mut FxHashMap<u32, FxHashSet<u32>>, hij: &[Vec<u32>], pr: &[Vec<u32>], rpo: &[u32]) {
    // Una zona protegida que empieza dentro del bucle se queda entera dentro, aunque desde ella se salga.
    for (h, l) in bucles.iter_mut() {
        let fuera = &b[*h as usize].man;
        let mut zonas: FxHashSet<u32> = l.iter().flat_map(|x| b[*x as usize].man.iter().copied()).filter(|m| !fuera.contains(m) && final_.contains(m)).collect();
        if zonas.is_empty() { continue }
        let mut p: Vec<u32> = l.iter().copied().collect();
        p.sort_unstable();
        while let Some(x) = p.pop() {
            for s in sucs(&b[x as usize]) {
                let q = &b[s as usize];
                if !l.contains(&s) && q.man.iter().any(|m| zonas.contains(m)) && pr[s as usize].iter().all(|y| l.contains(y) || rpo[*y as usize] >= rpo[s as usize]) {
                    l.insert(s);
                    zonas.extend(q.man.iter().filter(|m| !fuera.contains(m) && final_.contains(m)));
                    p.push(s);
                }
            }
        }
    }
    let mut cab: Vec<u32> = bucles.keys().copied().collect();
    cab.sort_by_key(|h| (bucles[h].len(), rpo[*h as usize]));
    let todos: Vec<(u32, FxHashSet<u32>)> = cab.iter().map(|h| (*h, bucles[h].clone())).collect();
    for (h, l) in &todos {
        let mut sal: Vec<u32> = vec![];
        for &x in l { for s in sucs(&b[x as usize]) { if !l.contains(&s) && !sal.contains(&s) { sal.push(s) } } }
        sal.sort_by_key(|x| rpo[*x as usize]);
        let mut cerradas = vec![];
        let mut hay_abierta = false;
        let prueba = |s: u32, cerradas: &mut Vec<FxHashSet<u32>>| {
            // Todo lo dominado por `s` acaba sin salir de ahí.
            let mut v = vec![s];
            let mut k = 0;
            while k < v.len() && v.len() <= 64 { v.extend(&hij[v[k] as usize]); k += 1 }
            let set: FxHashSet<u32> = v.iter().copied().collect();
            // Una excepción puede ir a un manejador que también cubre al bucle, o a parte de él.
            let sale = v.iter().any(|x| matches!(b[*x as usize].fin, Fin::Sale(..)));
            let recoge = |x: u32, t: &u32| !sale && b[x as usize].man.contains(t) && l.iter().any(|y| b[*y as usize].man.contains(t));
            let cerrada = v.len() <= 64 && pr[s as usize].iter().all(|p| l.contains(p)) && pr[s as usize].len() == 1
                && v.iter().all(|&x| sucs(&b[x as usize]).iter().all(|t| set.contains(t) || recoge(x, t)))
                && !v.iter().any(|x| bucles.contains_key(x) && *x == *h);
            if cerrada { cerradas.push(set) }
            cerrada
        };
        for &s in sal.iter().filter(|s| !final_.contains(s)) { hay_abierta |= !prueba(s, &mut cerradas) }
        // La principal: la de la cabecera o, si no, la mayor.
        let quita_principal = |cerradas: &mut Vec<FxHashSet<u32>>| {
            let desde = |s: &FxHashSet<u32>| s.iter().any(|x| pr[*x as usize].contains(h));
            let i = cerradas.iter().position(desde).unwrap_or_else(|| (0..cerradas.len()).max_by_key(|&i| cerradas[i].len()).unwrap_or(0));
            cerradas.remove(i)
        };
        let principal = if !hay_abierta && !cerradas.is_empty() { Some(quita_principal(&mut cerradas)) } else { None };
        // El código de un `finally` cuya zona está en el bucle va con ella, salvo que la zona abarque el bucle entero.
        let mut finales: Vec<Vec<u32>> = vec![];
        let mut abierta_f = false;
        // Primero los interiores: su código está en la zona de los de fuera.
        let mut fs: Vec<u32> = sal.iter().copied().filter(|s| final_.contains(s)).collect();
        fs.sort_by_key(|s| std::cmp::Reverse(b[*s as usize].man.len()));
        for s in fs {
            let dentro = |x: u32| l.contains(&x) || cerradas.iter().any(|c| c.contains(&x)) || finales.iter().any(|c| c.contains(&x));
            if !b.iter().enumerate().all(|(i, x)| !x.man.contains(&s) || dentro(i as u32)) || l.iter().all(|x| b[*x as usize].man.contains(&s)) { abierta_f |= !prueba(s, &mut cerradas); continue }
            let mut v = vec![s];
            let mut k = 0;
            while k < v.len() { v.extend(&hij[v[k] as usize]); k += 1 }
            finales.push(v);
        }
        // Si todas las salidas se cierran solas, la principal se queda fuera.
        if !hay_abierta && abierta_f { hay_abierta = true }
        if let Some(p) = principal { if hay_abierta { cerradas.push(p) } }
        else if !hay_abierta && !cerradas.is_empty() { quita_principal(&mut cerradas); }
        for (g, m) in todos.iter() {
            // También en los bucles que contienen a este.
            if m.contains(h) && m.len() >= l.len() && let Some(x) = bucles.get_mut(g) { for c in &cerradas { x.extend(c) } for c in &finales { x.extend(c) } }
        }
    }
}

impl E<'_> {
    fn arbol(&mut self, x: u32) -> Result<Vec<St>, String> {
        self.prof += 1;
        if self.prof > 6000 { return Err("anidamiento excesivo".into()) }
        let r = self.marco(x, 0);
        self.prof -= 1;
        r
    }

    /// Código de `x` con sus contenedores a partir del `k`-ésimo, seguido de los bloques que cuelgan de ese marco.
    fn marco(&mut self, x: u32, k: usize) -> Result<Vec<St>, String> {
        let abre = self.en.get(&x).and_then(|v| v.get(k)).copied();
        let mut v = match abre {
            Some(c) => {
                let dentro = self.marco(x, k + 1)?;
                match self.cont[c].man {
                    None => vec![St::Bucle(Some(self.etq_bucle(x)), Clase_::Siempre, dentro)],
                    Some(h) if self.final_.contains(&h) => {
                        let f = self.arbol(h)?;
                        vec![St::Intenta(dentro, None, Some(vec![St::Bloque(self.etq_final(h), f)]))]
                    }
                    Some(h) => {
                        let p = self.libre;
                        self.libre += 1;
                        let mano = if self.en_linea.contains(&h) {
                            self.capturar(h, p);
                            self.arbol(h)?
                        } else {
                            // El manejador está más abajo: se deja la excepción en su variable y se salta.
                            match self.b[h as usize].ops.first() {
                                Some(Op::Pon(d, Ex::Capturada)) => { self.captura.insert(h, *d); }
                                _ if self.b[h as usize].ops.iter().any(|o| matches!(o, Op::Pon(_, Ex::Capturada))) => return Err("manejador que no empieza por la captura".into()),
                                _ => {}
                            }
                            match self.captura.get(&h) { Some(d) => vec![St::Ex(Ex::Asigna(Ex::Var(*d).b(), Ex::Var(p).b())), St::Rompe(Some(h))], None => vec![St::Rompe(Some(h))] }
                        };
                        vec![St::Intenta(dentro, Some((Some(p), mano)), None)]
                    }
                }
            }
            None => self.bloque(x)?,
        };
        let Some(mut hs) = self.hijos.get(&(x, k)).cloned() else { return Ok(v) };
        hs.retain(|&y| self.etiquetado[y as usize]);
        hs.sort_by_key(|&y| self.rpo[y as usize]);
        for y in hs {
            let mut w = vec![St::Bloque(y, v)];
            if self.cont.iter().any(|c| c.man == Some(y)) && matches!(self.b[y as usize].ops.first(), Some(Op::Pon(_, Ex::Capturada))) { self.b[y as usize].ops.remove(0); }
            w.extend(self.arbol(y)?);
            v = w;
        }
        Ok(v)
    }

    fn capturar(&mut self, h: u32, p: Var) {
        for o in &mut self.b[h as usize].ops { if let Op::Pon(_, e @ Ex::Capturada) = o { *e = Ex::Var(p) } }
    }

    fn etq_bucle(&self, x: u32) -> Eti { self.b.len() as u32 + x }

    fn etq_final(&self, h: u32) -> Eti { self.b.len() as u32 * 2 + h }

    fn ir(&mut self, de: u32, a: u32) -> Result<Vec<St>, String> {
        if self.cabeza.contains(&a) && self.rpo[a as usize] <= self.rpo[de as usize] { return Ok(vec![St::Sigue(Some(self.etq_bucle(a)))]) }
        if self.etiquetado[a as usize] { return Ok(vec![St::Rompe(Some(a))]) }
        self.arbol(a)
    }

    fn bloque(&mut self, x: u32) -> Result<Vec<St>, String> {
        let ops = std::mem::take(&mut self.b[x as usize].ops);
        let mut v: Vec<St> = Vec::with_capacity(ops.len() + 1);
        for o in ops {
            v.push(match o {
                Op::Pon(_, Ex::Capturada) => return Err("captura fuera de un manejador".into()),
                Op::Pon(r, e) => St::Ex(Ex::Asigna(Ex::Var(r).b(), e.b())),
                Op::Haz(e) => St::Ex(e),
                Op::Ambito(n, _) => St::Ambito(n),
                Op::Depura => St::Depura,
            });
        }
        match std::mem::replace(&mut self.b[x as usize].fin, Fin::Nada) {
            Fin::Salta(a) | Fin::Sale(_, a) => v.extend(self.ir(x, a)?),
            Fin::FinFinal(h) => v.push(St::Rompe(Some(self.etq_final(h)))),
            Fin::Cede(..) => return Err("`yield` sin resolver".into()),
            Fin::Si(e, a, b) if a == b => { v.push(St::Ex(e)); v.extend(self.ir(x, a)?) }
            Fin::Si(e, a, b) => { let (p, q) = (self.ir(x, a)?, self.ir(x, b)?); v.push(St::Si(e, p, q)) }
            Fin::Elige(e, c, d) => {
                let mut g: Vec<(Vec<Option<Ex>>, u32)> = vec![];
                for (e, t) in c {
                    match g.iter_mut().find(|g| g.1 == t) { Some(g) => g.0.push(Some(e)), None => g.push((vec![Some(e)], t)) }
                }
                match g.iter_mut().find(|g| g.1 == d) { Some(g) => g.0 = vec![None], None => g.push((vec![None], d)) }
                let mut s = vec![];
                for (e, t) in g { s.push((e, self.ir(x, t)?)) }
                v.push(St::Elige(None, e, s));
            }
            Fin::Ret(e) => v.push(St::Ret(Some(e))),
            Fin::Lanza(e) => v.push(St::Lanza(e)),
            Fin::Nada => v.push(St::Nota("inalcanzable".into())),
        }
        Ok(v)
    }
}
