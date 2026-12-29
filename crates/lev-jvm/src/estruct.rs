//! Del grafo de flujo a sentencias. Se recorre el árbol de dominadores: cada nodo de confluencia va detrás de un
//! bloque etiquetado y se llega a él con `break`; cada retroceso es un `continue`. Bucles y zonas de excepción son
//! ámbitos con una sola entrada, siempre anidados entre sí. El resultado es correcto por construcción y
//! `limpieza` lo convierte después en `if`/`while`/`for` normales.
use crate::pasos::gastar;
use crate::ast::*;
use crate::grafo::Grafo;
use crate::ir::ClaseZona;
use crate::lineal::*;
use crate::tipos::Nom;
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, PartialEq, Debug)]
struct Cj(Vec<u64>);
impl Cj {
    fn nuevo(n: usize) -> Cj {
        Cj(vec![0; n.div_ceil(64)])
    }
    fn tiene(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }
    fn poner(&mut self, i: usize) -> bool {
        let v = self.tiene(i);
        self.0[i / 64] |= 1 << (i % 64);
        !v
    }
    fn quitar(&mut self, i: usize) {
        self.0[i / 64] &= !(1 << (i % 64));
    }
    fn sub(&self, o: &Cj) -> bool {
        self.0.iter().zip(&o.0).all(|(a, b)| a & !b == 0)
    }
    fn corta(&self, o: &Cj) -> bool {
        self.0.iter().zip(&o.0).any(|(a, b)| a & b != 0)
    }
    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, w)| (0..64).filter(move |b| w >> b & 1 == 1).map(move |b| i * 64 + b))
    }
    fn n(&self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).sum()
    }
    fn vacio(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }
    fn unir(&mut self, o: &Cj) {
        self.0.iter_mut().zip(&o.0).for_each(|(a, b)| *a |= b);
    }
}

/// Cláusulas `catch`/`finally` de un mismo tramo protegido.
#[derive(Clone, Debug)]
struct Grupo {
    clausulas: Vec<(Vec<Nom>, usize)>,
    clase: ClaseZona,
    m: Cj,
}

#[derive(Clone, Debug)]
enum Que {
    Bucle,
    Zona(usize),
}

struct Ambito {
    que: Que,
    ent: usize,
    m: Cj,
}

const K_NODO: u32 = 0;
const K_BUCLE: u32 = 1;
const K_SWITCH: u32 = 2;
const K_FIN: u32 = 3;
fn et(n: usize, k: u32) -> Et {
    n as u32 * 4 + k
}

struct Est {
    st: Vec<Vec<S>>,
    term: Vec<T>,
    pos: Vec<u32>,
    g: Grafo,
    grupos: Vec<Grupo>,
    amb: Vec<Ambito>,
    /// Ámbitos que se abren en cada nodo, de fuera adentro.
    abre: Vec<Vec<usize>>,
    hijos: Vec<Vec<usize>>,
    despues: Vec<Vec<usize>>,
    fin_act: Vec<u32>,
    n_fin: u32,
    presupuesto: usize,
    puesto: Vec<bool>,
}

pub fn estructurar(c: &mut Cuerpo2) -> Result<Vec<S>, String> {
    // Renumera los bloques vivos.
    let mut nuevo = vec![usize::MAX; c.bl.len()];
    let mut k = 0;
    for (i, b) in c.bl.iter().enumerate() {
        if b.vivo {
            nuevo[i] = k;
            k += 1;
        }
    }
    let mut st = vec![];
    let mut term = vec![];
    let mut pos = vec![];
    let mut fin = vec![];
    let mut lanza = vec![];
    let mut cubre = vec![];
    for b in c.bl.iter_mut().filter(|b| b.vivo) {
        let ef = |e: &E| efectos(e).lanza;
        lanza.push(
            b.st.iter().any(|s| if let S::Expr(e) = s { ef(e) } else { true })
                || match &b.term {
                    T::Lanzar(_) => true,
                    T::Si(e, _, _) | T::Switch(e, _, _) | T::Ret(Some(e)) => ef(e),
                    _ => false,
                },
        );
        st.push(std::mem::take(&mut b.st));
        let mut t = b.term.clone();
        match &mut t {
            T::Ir(x) => *x = nuevo[*x],
            T::Si(_, x, y) => {
                *x = nuevo[*x];
                *y = nuevo[*y];
            }
            T::Switch(_, v, d) => {
                v.iter_mut().for_each(|x| x.1 = nuevo[x.1]);
                *d = nuevo[*d];
            }
            _ => {}
        }
        if t.suc().contains(&usize::MAX) {
            return Err("salto a un bloque eliminado".into());
        }
        term.push(t);
        pos.push(b.pos);
        fin.push(b.fin);
        cubre.push(b.cubre.clone());
    }
    let mut n = st.len();
    if n > 20_000 {
        return Err("demasiados bloques para estructurar".into());
    }
    // Grupos por conjunto protegido idéntico.
    let mut grupos: Vec<Grupo> = vec![];
    for (z, zn) in c.zonas.iter().enumerate() {
        let mut m = Cj::nuevo(n);
        let mut util = false;
        for i in 0..n {
            if cubre[i].contains(&z) {
                m.poner(i);
                util |= lanza[i];
            }
        }
        if m.vacio() || !util && zn.clase == ClaseZona::Captura {
            continue;
        }
        let h = nuevo[zn.manejador];
        if h == usize::MAX {
            return Err("manejador eliminado".into());
        }
        match grupos.last_mut() {
            Some(g) if g.m == m && g.clase == ClaseZona::Captura && zn.clase == ClaseZona::Captura => g.clausulas.push((zn.tipos.clone(), h)),
            _ => grupos.push(Grupo { clausulas: vec![(zn.tipos.clone(), h)], clase: zn.clase.clone(), m }),
        }
    }
    // Cada grupo debe acabar siendo una región de entrada única y anidada con las demás.
    let mut vueltas = 0;
    let (g, amb) = 'otra: loop {
        vueltas += 1;
        if vueltas > 300 || n > 40_000 {
            return Err("las zonas de excepción no se pueden anidar".into());
        }
        gastar(n * (1 + grupos.len()))?;
        // Un manejador que empieza dentro de otro `try`: la excepción se recoge antes de entrar en él.
        for gi in 0..grupos.len() {
            for ci in 0..grupos[gi].clausulas.len() {
                let h = grupos[gi].clausulas[ci].1;
                let entra: Vec<usize> = (0..grupos.len()).filter(|z| *z != gi && grupos[*z].m.tiene(h) && !grupos[*z].m.corta(&grupos[gi].m)).collect();
                if entra.is_empty() || !matches!(st[h].first(), Some(S::Expr(E::Asig(_, r))) if *r == b(E::Excepcion)) {
                    continue;
                }
                let resto = st[h].split_off(1);
                st.push(resto);
                let t = std::mem::replace(&mut term[h], T::Ir(n));
                term.push(t);
                pos.push(pos[h]);
                fin.push(fin[h]);
                lanza.push(lanza[h]);
                lanza[h] = false;
                n += 1;
                for (z, g) in grupos.iter_mut().enumerate() {
                    g.m.0.resize(n.div_ceil(64), 0);
                    if g.m.tiene(h) {
                        g.m.poner(n - 1);
                        if entra.contains(&z) {
                            g.m.quitar(h);
                        }
                    }
                }
            }
        }
        let suc: Vec<Vec<usize>> = (0..n)
            .map(|b| {
                let mut v = term[b].suc();
                for z in &grupos {
                    if z.m.tiene(b) && (lanza[b] || z.clase != ClaseZona::Captura) {
                        v.extend(z.clausulas.iter().map(|c| c.1));
                    }
                }
                v
            })
            .collect();
        let g = Grafo::nuevo(suc);
        let vivo = |b: usize| g.num[b] != usize::MAX;
        for z in &mut grupos {
            for b in 0..n {
                if !vivo(b) {
                    z.m.quitar(b);
                }
            }
        }
        // Una captura sobre código que no lanza sobra: su manejador es inalcanzable.
        grupos.retain(|z| !z.m.vacio() && (z.clase != ClaseZona::Captura || z.m.iter().any(|b| lanza[b])));
        // Un manejador compartido por dos grupos se duplica: solo contiene la captura.
        let mut dueno: HashMap<usize, usize> = HashMap::new();
        for gi in 0..grupos.len() {
            for ci in 0..grupos[gi].clausulas.len() {
                let h = grupos[gi].clausulas[ci].1;
                if dueno.insert(h, gi).is_none() {
                    continue;
                }
                let corte = matches!(st[h].first(), Some(S::Expr(E::Asig(_, r))) if *r == b(E::Excepcion)) as usize;
                if st[h].len() > corte || !matches!(term[h], T::Ir(_)) {
                    // Separa el resto en un bloque propio.
                    let resto = st[h].split_off(corte);
                    st.push(resto);
                    let t = std::mem::replace(&mut term[h], T::Ir(n));
                    term.push(t);
                    pos.push(pos[h]);
                    fin.push(fin[h]);
                    lanza.push(lanza[h]);
                    lanza[h] = false;
                    n += 1;
                    grupos.iter_mut().for_each(|z| {
                        z.m.0.resize(n.div_ceil(64), 0);
                        if z.m.tiene(h) {
                            z.m.poner(n - 1);
                        }
                    });
                }
                st.push(st[h].clone());
                term.push(term[h].clone());
                pos.push(pos[h]);
                fin.push(fin[h]);
                lanza.push(false);
                n += 1;
                grupos.iter_mut().for_each(|z| {
                    z.m.0.resize(n.div_ceil(64), 0);
                    if z.m.tiene(h) {
                        z.m.poner(n - 1);
                    }
                });
                grupos[gi].clausulas[ci].1 = n - 1;
                continue 'otra;
            }
        }
        // Bucles naturales.
        let mut bucles: BTreeMap<usize, Cj> = BTreeMap::new();
        for &x in &g.rpo {
            for &s in &g.suc[x] {
                if g.num[s] > g.num[x] {
                    continue;
                }
                if !g.domina(s, x) {
                    return Err("flujo irreducible (saltos al interior de un bucle)".into());
                }
                let m = bucles.entry(s).or_insert_with(|| {
                    let mut m = Cj::nuevo(n);
                    m.poner(s);
                    m
                });
                let mut p = vec![x];
                while let Some(y) = p.pop() {
                    if m.poner(y) {
                        p.extend(&g.pred[y]);
                    }
                }
            }
        }
        // Entrada única de cada grupo.
        for gi in 0..grupos.len() {
            let cab = grupos[gi].m.iter().min_by_key(|b| g.num[*b]).unwrap_or(0);
            let mut separar: Option<usize> = None;
            let mut pend: Vec<usize> = grupos[gi].m.iter().collect();
            while let Some(x) = pend.pop() {
                if x == cab {
                    continue;
                }
                if !g.domina(cab, x) {
                    separar = Some(x);
                    break;
                }
                for &p in &g.pred[x] {
                    if !grupos[gi].m.tiene(p) {
                        if !lanza[p] && grupos[gi].clase == ClaseZona::Captura && g.domina(cab, p) && !grupos[gi].clausulas.iter().any(|c| g.domina(c.1, p)) {
                            grupos[gi].m.poner(p);
                            pend.push(p);
                        } else {
                            separar = Some(x);
                            break;
                        }
                    }
                }
                if separar.is_some() {
                    break;
                }
            }
            if let Some(x) = separar {
                // La parte dominada por `x` pasa a otro `try` con las mismas cláusulas.
                let mut otro = Cj::nuevo(n);
                let x = if g.domina(x, cab) { cab } else { x };
                for y in grupos[gi].m.iter() {
                    if g.domina(x, y) {
                        otro.poner(y);
                    }
                }
                partir(&mut grupos, gi, otro)?;
                continue 'otra;
            }
        }
        // Anidamiento entre grupos: el de menor índice es el interior.
        for i in 0..grupos.len() {
            for j in i + 1..grupos.len() {
                if !grupos[i].m.corta(&grupos[j].m) || grupos[i].m.sub(&grupos[j].m) {
                    continue;
                }
                let faltan: Vec<usize> = grupos[i].m.iter().filter(|b| !grupos[j].m.tiene(*b)).collect();
                if grupos[j].clase == ClaseZona::Captura && faltan.iter().all(|b| !lanza[*b]) {
                    faltan.into_iter().for_each(|b| {
                        grupos[j].m.poner(b);
                    });
                } else {
                    let mut otro = grupos[i].m.clone();
                    for (a, b) in otro.0.iter_mut().zip(&grupos[j].m.0) {
                        *a &= b;
                    }
                    partir(&mut grupos, i, otro)?;
                }
                continue 'otra;
            }
        }
        let mut amb: Vec<Ambito> = bucles.into_iter().map(|(h, m)| Ambito { que: Que::Bucle, ent: h, m }).collect();
        let nb = amb.len();
        for (i, z) in grupos.iter().enumerate() {
            let ent = z.m.iter().min_by_key(|b| g.num[*b]).unwrap_or(0);
            amb.push(Ambito { que: Que::Zona(i), ent, m: z.m.clone() });
        }
        match anidar(&g, &mut amb, nb, &grupos, &lanza, &pos, &fin, &term)? {
            Some(Cambio::Partir(gi, otro)) => {
                partir(&mut grupos, gi, otro)?;
                continue 'otra;
            }
            Some(Cambio::Unir(i, j)) => {
                let c = grupos.remove(j).clausulas;
                grupos[i].clausulas.extend(c);
                continue 'otra;
            }
            None => break (g, amb),
        }
    };
    let mut e = Est {
        st,
        term,
        pos,
        abre: vec![vec![]; n],
        hijos: vec![vec![]; n],
        despues: vec![vec![]; amb.len()],
        g,
        grupos,
        amb,
        fin_act: vec![],
        n_fin: 0,
        presupuesto: n * 4 + 100,
        puesto: vec![false; n],
    };
    e.colocar()?;
    let v = e.emitir(0)?;
    if e.puesto.iter().enumerate().any(|(i, s)| e.g.num[i] != usize::MAX && !s) {
        return Err("quedaron bloques sin colocar".into());
    }
    Ok(v)
}

fn partir(gs: &mut Vec<Grupo>, i: usize, otro: Cj) -> Result<(), String> {
    if gs[i].clase != ClaseZona::Captura {
        return Err("un finally o synchronized tiene varias entradas".into());
    }
    if gs.len() > 2000 {
        return Err("demasiadas zonas de excepción".into());
    }
    let mut n = gs[i].clone();
    for (a, b) in gs[i].m.0.iter_mut().zip(&otro.0) {
        *a &= !b;
    }
    n.m = otro;
    if n.m.vacio() || gs[i].m.vacio() {
        return Err("zona de excepción sin partición posible".into());
    }
    gs.insert(i + 1, n);
    Ok(())
}

/// Lo que hay que rehacer en los grupos para poder anidarlos.
enum Cambio {
    /// El tramo pasa a otro `try` con las mismas cláusulas.
    Partir(usize, Cj),
    /// Las cláusulas del segundo pasan al primero, detrás de las suyas.
    Unir(usize, usize),
}

/// Amplía los conjuntos de cada ámbito con lo que conviene dejar dentro y comprueba que todos estén anidados.
/// Devuelve un grupo que hay que partir, si hace falta.
#[allow(clippy::too_many_arguments)]
fn anidar(g: &Grafo, amb: &mut [Ambito], nb: usize, grupos: &[Grupo], lanza: &[bool], pos: &[u32], fin: &[u32], term: &[T]) -> Result<Option<Cambio>, String> {
    let limite: Vec<u32> = amb.iter().map(|a| a.m.iter().map(|b| fin[b].max(pos[b])).max().unwrap_or(0)).collect();
    let clase_ok = |a: &Ambito, n: usize| match a.que {
        Que::Bucle => true,
        Que::Zona(z) => !lanza[n] && (grupos[z].clase == ClaseZona::Captura || matches!(term[n], T::Ret(None | Some(E::Lit(_))))),
    };
    let captura = |a: &Ambito| matches!(a.que, Que::Zona(z) if grupos[z].clase == ClaseZona::Captura);
    let mut vueltas = 0;
    loop {
        vueltas += 1;
        if vueltas > 2000 {
            return Err("no se pudieron anidar los ámbitos".into());
        }
        gastar(amb.len() * amb.len() * (1 + lanza.len() / 64))?;
        let mut cambio = false;
        // Los manejadores van donde esté su `try`.
        for i in nb..amb.len() {
            let Que::Zona(z) = amb[i].que else { continue };
            for (_, h) in &grupos[z].clausulas {
                for j in 0..amb.len() {
                    if j == i || amb[j].m.tiene(*h) || !amb[i].m.sub(&amb[j].m) || amb[i].m == amb[j].m && j < i {
                        continue;
                    }
                    // El de `synchronized` no se escribe: su `throw` es la salida normal de la excepción.
                    let escrito = !matches!(grupos[z].clase, ClaseZona::Sync(_));
                    if escrito && !clase_ok(&amb[j], *h) {
                        // El `catch` interior no está protegido por el exterior: en ese tramo son cláusulas
                        // del mismo `try`. Si el exterior abarca más, se separa el tramo.
                        let y = match amb[j].que {
                            Que::Zona(y) if captura(&amb[i]) && captura(&amb[j]) && z < y => Some(y),
                            _ => None,
                        };
                        if let Some(y) = y {
                            if grupos[z].m == grupos[y].m {
                                return Ok(Some(Cambio::Unir(z, y)));
                            }
                            if grupos[z].m.sub(&grupos[y].m) {
                                return Ok(Some(Cambio::Partir(y, grupos[z].m.clone())));
                            }
                        }
                        return Err("un manejador queda fuera de la zona que lo contiene".into());
                    }
                    amb[j].m.poner(*h);
                    cambio = true;
                }
            }
        }
        for i in 0..amb.len() {
            for j in 0..amb.len() {
                if i == j || !amb[i].m.corta(&amb[j].m) || amb[i].m.sub(&amb[j].m) || amb[j].m.sub(&amb[i].m) {
                    continue;
                }
                let (bi, bj) = (i < nb, j < nb);
                if bi && (amb[i].m.tiene(amb[j].ent)) {
                    // El bucle abarca léxicamente todo lo que empieza dentro.
                    let m = amb[j].m.clone();
                    amb[i].m.unir(&m);
                    cambio = true;
                } else if bi && !bj {
                    // El try empieza antes del bucle y no lo cubre entero.
                    let faltan: Vec<usize> = amb[i].m.iter().filter(|b| !amb[j].m.tiene(*b)).collect();
                    if captura(&amb[j]) && faltan.iter().all(|b| !lanza[*b]) {
                        faltan.into_iter().for_each(|b| {
                            amb[j].m.poner(b);
                        });
                        cambio = true;
                    } else {
                        let Que::Zona(z) = amb[j].que else { continue };
                        let mut otro = grupos[z].m.clone();
                        for (a, b) in otro.0.iter_mut().zip(&amb[i].m.0) {
                            *a &= b;
                        }
                        return Ok(Some(Cambio::Partir(z, otro)));
                    }
                } else if !bi && !bj {
                    let faltan: Vec<usize> = amb[i].m.iter().filter(|b| !amb[j].m.tiene(*b)).collect();
                    if i < j && captura(&amb[j]) && faltan.iter().all(|b| !lanza[*b]) {
                        faltan.into_iter().for_each(|b| {
                            amb[j].m.poner(b);
                        });
                        cambio = true;
                    } else if i < j {
                        return Err("zonas de excepción cruzadas".into());
                    }
                }
            }
        }
        if cambio {
            continue;
        }
        // Ampliaciones opcionales.
        for i in 0..amb.len() {
            for &x in &g.rpo {
                if amb[i].m.tiene(x) || x == amb[i].ent || !g.pred[x].iter().all(|p| amb[i].m.tiene(*p)) {
                    continue;
                }
                let es_manejador = grupos.iter().any(|z| z.clausulas.iter().any(|c| c.1 == x));
                if es_manejador {
                    continue;
                }
                let conviene = match amb[i].que {
                    // En un switch con patrones el bucle solo sirve para seguir probando: los casos van dentro.
                    Que::Bucle if matches!(&term[amb[i].ent], T::Switch(E::Din(..), _, _)) => {
                        let h = amb[i].ent;
                        if g.suc[h].contains(&x) { g.pred[x].len() == 1 } else { g.idom[x] != h && g.domina(h, x) }
                    }
                    // Todo lo que solo se alcanza desde un manejador interior va con él.
                    Que::Bucle if grupos.iter().any(|z| z.clausulas.iter().any(|c| c.1 != x && amb[i].m.tiene(c.1) && g.domina(c.1, x) && g.domina(amb[i].ent, c.1))) => true,
                    Que::Bucle => pos[x] > pos[amb[i].ent] && pos[x] < limite[i] || terminal(g, x) && salidas_utiles(g, &amb[i].m, amb[i].ent, x),
                    Que::Zona(_) => clase_ok(&amb[i], x) && g.suc[x].is_empty(),
                };
                if !conviene {
                    continue;
                }
                let sup: Vec<usize> = (0..amb.len()).filter(|j| *j != i && !amb[*j].m.tiene(x) && amb[i].m.sub(&amb[*j].m)).collect();
                if sup.iter().any(|j| !clase_ok(&amb[*j], x)) {
                    continue;
                }
                amb[i].m.poner(x);
                sup.into_iter().for_each(|j| {
                    amb[j].m.poner(x);
                });
                cambio = true;
            }
        }
        if !cambio {
            break;
        }
    }
    // Comprobación final: anidados y con una sola entrada.
    for (i, a) in amb.iter().enumerate() {
        for b in &amb[i + 1..] {
            if a.m.corta(&b.m) && !a.m.sub(&b.m) && !b.m.sub(&a.m) {
                return Err("ámbitos cruzados".into());
            }
        }
        if let Que::Zona(z) = a.que {
            let menor = amb.iter().any(|l| matches!(l.que, Que::Bucle) && l.ent == a.ent && l.m.n() > a.m.n());
            if grupos[z].clase != ClaseZona::Captura && menor && g.pred[a.ent].iter().any(|p| a.m.tiene(*p)) {
                return Err("un bucle vuelve al principio de un finally sin salir de él".into());
            }
        }
        for x in a.m.iter().filter(|x| *x != a.ent) {
            if g.pred[x].iter().any(|p| !a.m.tiene(*p)) {
                return Err("ámbito con varias entradas".into());
            }
        }
    }
    Ok(None)
}

/// ¿Todo lo que domina `x` termina el método?
fn terminal(g: &Grafo, x: usize) -> bool {
    let mut p = vec![x];
    let mut n = 0;
    while let Some(y) = p.pop() {
        n += 1;
        if n > 30 || !g.domina(x, y) {
            return false;
        }
        p.extend(&g.suc[y]);
    }
    true
}

/// ¿Quedaría otra salida del bucle aparte de `x`? La que parte de la cabecera es la natural.
fn salidas_utiles(g: &Grafo, m: &Cj, cab: usize, x: usize) -> bool {
    if g.pred[x].contains(&cab) {
        return false;
    }
    m.iter().any(|b| g.suc[b].iter().any(|s| !m.tiene(*s) && *s != x))
}

impl Est {
    fn colocar(&mut self) -> Result<(), String> {
        let manej: Vec<usize> = self.grupos.iter().flat_map(|z| z.clausulas.iter().map(|c| c.1)).collect();
        let mut orden: Vec<usize> = (0..self.amb.len()).collect();
        // De mayor a menor; a igualdad, los bucles fuera y entre zonas la de mayor índice fuera.
        let rango = |a: &Ambito| match a.que {
            // Repetir el bucle no sale de un `synchronized` o un `finally` que lo abarca.
            Que::Zona(z) if self.grupos[z].clase != ClaseZona::Captura => 0,
            Que::Bucle => 1,
            Que::Zona(_) => 2,
        };
        orden.sort_by_key(|i| (std::cmp::Reverse(self.amb[*i].m.n()), rango(&self.amb[*i]), std::cmp::Reverse(*i)));
        for &i in &orden {
            self.abre[self.amb[i].ent].push(i);
        }
        for &y in self.g.rpo.iter().skip(1) {
            if manej.contains(&y) {
                continue;
            }
            let d = self.g.idom[y];
            match orden.iter().find(|i| self.amb[**i].m.tiene(d) && !self.amb[**i].m.tiene(y)) {
                Some(&i) => self.despues[i].push(y),
                None => self.hijos[d].push(y),
            }
        }
        Ok(())
    }

    fn emitir(&mut self, x: usize) -> Result<Vec<S>, String> {
        self.presupuesto = self.presupuesto.checked_sub(1).ok_or("estructura repetida")?;
        self.nivel(x, 0)
    }

    fn nivel(&mut self, x: usize, k: usize) -> Result<Vec<S>, String> {
        let Some(&a) = self.abre[x].get(k) else { return self.contenido(x) };
        let dentro = self.nivel(x, k + 1)?;
        let s = match self.amb[a].que {
            Que::Bucle => S::Bucle(et(x, K_BUCLE), dentro),
            Que::Zona(z) => {
                let gr = self.grupos[z].clone();
                let h = gr.clausulas[0].1;
                match gr.clase {
                    ClaseZona::Captura => {
                        let mut cs = vec![];
                        for (tipos, h) in gr.clausulas {
                            let mut c = self.emitir(h)?;
                            let var = toma_excepcion(&mut c);
                            cs.push(Captura { tipos, var, cuerpo: c });
                        }
                        S::Try(vec![], dentro, cs, None)
                    }
                    ClaseZona::Finally => {
                        self.n_fin += 1;
                        let f = et(self.n_fin as usize, K_FIN);
                        self.fin_act.push(f);
                        let mut c = self.emitir(h)?;
                        self.fin_act.pop();
                        toma_excepcion(&mut c);
                        S::Try(vec![], dentro, vec![], Some(vec![S::Etiq(f, c)]))
                    }
                    ClaseZona::Sync(_) => {
                        self.descartar(h);
                        S::Sync(E::Lit(crate::modelo::Lit::Nulo), dentro)
                    }
                    ClaseZona::Recurso(v) => {
                        self.descartar(h);
                        S::Try(vec![Recurso { var: v, valor: None }], dentro, vec![], None)
                    }
                }
            }
        };
        let mut v = vec![s];
        for y in std::mem::take(&mut self.despues[a]) {
            v = vec![S::Etiq(et(y, K_NODO), v)];
            v.extend(self.emitir(y)?);
        }
        Ok(v)
    }

    /// El manejador sintético de `synchronized` o de un recurso no se escribe.
    fn descartar(&mut self, h: usize) {
        for y in 0..self.st.len() {
            if self.g.num[y] != usize::MAX && self.g.domina(h, y) {
                self.puesto[y] = true;
            }
        }
    }

    fn contenido(&mut self, x: usize) -> Result<Vec<S>, String> {
        self.puesto[x] = true;
        let mut v = std::mem::take(&mut self.st[x]);
        let mut hijos = std::mem::take(&mut self.hijos[x]);
        // Un hijo con una sola entrada, desde aquí, se escribe en el sitio del salto.
        let mut directo: Vec<usize> = vec![];
        hijos.retain(|y| {
            let unico = self.g.pred[*y].len() == 1 && self.g.pred[*y][0] == x;
            if unico {
                directo.push(*y);
            }
            !unico
        });
        let base = v.len();
        match std::mem::replace(&mut self.term[x], T::Ret(None)) {
            T::Ir(y) => v.extend(self.salto(x, y, &directo)?),
            T::Si(c, y, z) => {
                // La rama que sigue en el código es casi siempre el «entonces» del fuente.
                let a = self.salto(x, y, &directo)?;
                let b = self.salto(x, z, &directo)?;
                v.push(S::Si(negar(c), b, a));
            }
            T::Switch(e, casos, d) => {
                let s = self.conmutar(x, e, casos, d, directo, &mut hijos)?;
                v.push(s);
            }
            T::Ret(e) => v.push(S::Ret(e)),
            T::Lanzar(e) => v.push(S::Lanzar(e)),
            T::FinFinally => {
                let f = *self.fin_act.last().ok_or("fin de finally fuera de lugar")?;
                v.push(S::Break(f));
            }
        }
        if !hijos.is_empty() {
            let mut cola = v.split_off(base);
            for y in hijos {
                cola = vec![S::Etiq(et(y, K_NODO), cola)];
                cola.extend(self.emitir(y)?);
            }
            v.extend(cola);
        }
        Ok(v)
    }

    fn salto(&mut self, x: usize, y: usize, directo: &[usize]) -> Result<Vec<S>, String> {
        if directo.contains(&y) {
            return self.emitir(y);
        }
        if self.g.num[y] <= self.g.num[x] {
            return Ok(vec![S::Continue(et(y, K_BUCLE))]);
        }
        Ok(vec![S::Break(et(y, K_NODO))])
    }

    fn conmutar(&mut self, x: usize, e: E, casos: Vec<(i32, usize)>, d: usize, mut directo: Vec<usize>, hijos: &mut Vec<usize>) -> Result<S, String> {
        let mut destinos: Vec<usize> = casos.iter().map(|c| c.1).chain([d]).collect();
        destinos.sort_by_key(|b| (self.pos[*b], *b));
        destinos.dedup();
        // Confluencias que son destinos y solo reciben además la caída de otro caso.
        let duenos = |s: &Self, t: usize, cand: &[usize]| -> Option<usize> {
            let mut o = None;
            for p in &s.g.pred[t] {
                if *p == x {
                    continue;
                }
                let q = cand.iter().copied().find(|c| *c != t && s.g.domina(*c, *p))?;
                if o.is_some_and(|o| o != q) {
                    return None;
                }
                o = Some(q);
            }
            o
        };
        let mut dentro: Vec<usize> = directo.iter().copied().filter(|y| destinos.contains(y)).collect();
        let cand: Vec<usize> = hijos.iter().copied().filter(|y| destinos.contains(y)).collect();
        let otras = hijos.iter().any(|y| !destinos.contains(y));
        let todos: Vec<usize> = dentro.iter().chain(&cand).copied().collect();
        let mut sigue: HashMap<usize, usize> = HashMap::new();
        for t in cand {
            let Some(s) = duenos(self, t, &todos) else { continue };
            // Sin otra salida, el destino por defecto es la continuación del switch.
            let resto = hijos.iter().filter(|y| **y != t && destinos.contains(y)).any(|y| duenos(self, *y, &todos).is_none());
            if t == d && !otras && !resto || sigue.contains_key(&s) {
                continue;
            }
            sigue.insert(s, t);
            dentro.push(t);
        }
        // El dueño de una caída tiene que estar dentro.
        loop {
            let malos: Vec<usize> = sigue.iter().filter(|(s, _)| !dentro.contains(s)).map(|(s, _)| *s).collect();
            if malos.is_empty() {
                break;
            }
            for s in malos {
                if let Some(t) = sigue.remove(&s) {
                    dentro.retain(|y| *y != t);
                }
            }
        }
        hijos.retain(|y| !dentro.contains(y));
        directo.retain(|y| !destinos.contains(y));
        let mut orden = vec![];
        let con_previo: Vec<usize> = sigue.values().copied().collect();
        for t in &destinos {
            if con_previo.contains(t) {
                continue;
            }
            let mut c = Some(*t);
            while let Some(y) = c {
                if orden.contains(&y) {
                    break;
                }
                orden.push(y);
                c = sigue.get(&y).copied();
            }
        }
        if orden.len() != destinos.len() {
            return Err("casos de switch encadenados en círculo".into());
        }
        let mut v = vec![];
        for y in orden {
            let mut etiquetas: Vec<Etiqueta> = casos.iter().filter(|c| c.1 == y).map(|c| Etiqueta::Int(c.0)).collect();
            if y == d {
                etiquetas.push(Etiqueta::Defecto);
            }
            let mut cuerpo = if dentro.contains(&y) { self.emitir(y)? } else { self.salto(x, y, &[])? };
            let cae = sigue.get(&y).copied();
            if let Some(t) = cae {
                cuerpo = vec![S::Etiq(et(t, K_NODO), cuerpo)];
            }
            v.push(Caso { etiquetas, cuerpo, cae: cae.is_some() });
        }
        Ok(S::Switch(et(x, K_SWITCH), e, v))
    }
}

/// Saca `v = excepción` del comienzo de un manejador.
fn toma_excepcion(c: &mut Vec<S>) -> Option<u32> {
    // Puede haber quedado dentro de los bloques etiquetados que envuelven el principio.
    match c.first_mut()? {
        S::Expr(E::Asig(l, r)) if **r == E::Excepcion => {
            let v = if let E::Var(v) = **l { Some(v) } else { None };
            if v.is_some() {
                c.remove(0);
            }
            v
        }
        S::Expr(E::Excepcion) => {
            c.remove(0);
            None
        }
        S::Etiq(_, d) => toma_excepcion(d),
        _ => None,
    }
}
