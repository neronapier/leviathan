//! Bucles con varias entradas (máquinas de estados de las corrutinas, código ofuscado): se les pone una única
//! cabecera que reparte según una variable, de modo que el flujo queda estructurable sin duplicar código.
use crate::grafo::Grafo;
use crate::ir::*;
use crate::modelo::Lit;
use crate::pasos::gastar;

const FALLO: &str = "flujo irreducible (saltos al interior de un bucle)";

pub fn reducir(ir: &mut Ir) -> Result<(), String> {
    for vuelta in 0..200 {
        let n = ir.bloques.len();
        gastar(n * 4)?;
        let g = Grafo::nuevo((0..n).map(|b| ir.suc(b)).collect());
        // Arista de retroceso cuyo destino no domina al origen.
        let malo = g.rpo.iter().any(|&x| g.suc[x].iter().any(|&s| g.num[s] <= g.num[x] && !g.domina(s, x)));
        if !malo {
            return Ok(());
        }
        if vuelta == 0 {
            crate::ssa::separar(ir)?;
        }
        let Some((entradas, dentro)) = componente(&g) else { return Err(FALLO.into()) };
        if vuelta == 199 || n > 50_000 {
            break;
        }
        repartidor(ir, &g, &entradas, &dentro)?;
    }
    Err(FALLO.into())
}

/// Componente fuertemente conexa más externa con más de una entrada.
fn componente(g: &Grafo) -> Option<(Vec<usize>, Vec<bool>)> {
    let n = g.suc.len();
    let mut pend: Vec<Vec<usize>> = vec![g.rpo.clone()];
    while let Some(nodos) = pend.pop() {
        for c in conexas(g, &nodos) {
            let mut dentro = vec![false; n];
            c.iter().for_each(|b| dentro[*b] = true);
            // Las entradas se miran en el grafo completo: también cuenta la cabecera del bucle exterior.
            let mut e: Vec<usize> = c.iter().copied().filter(|b| *b == 0 || g.pred[*b].iter().any(|p| !dentro[*p])).collect();
            e.sort_by_key(|b| g.num[*b]);
            if e.len() > 1 {
                return Some((e, dentro));
            }
            if let Some(&h) = e.first() {
                pend.push(c.into_iter().filter(|b| *b != h).collect());
            }
        }
    }
    None
}

/// Componentes fuertemente conexas con ciclos dentro de `nodos` (Tarjan sin recursión).
fn conexas(g: &Grafo, nodos: &[usize]) -> Vec<Vec<usize>> {
    let n = g.suc.len();
    let mut vale = vec![false; n];
    nodos.iter().for_each(|b| vale[*b] = true);
    let (mut idx, mut bajo, mut en) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut t, mut pila, mut r) = (0, vec![], vec![]);
    for &raiz in nodos {
        if idx[raiz] != usize::MAX {
            continue;
        }
        let mut marcos = vec![(raiz, 0usize)];
        while let Some((b, i)) = marcos.last_mut() {
            let b = *b;
            if *i == 0 {
                (idx[b], bajo[b], en[b]) = (t, t, true);
                t += 1;
                pila.push(b);
            }
            if let Some(&s) = g.suc[b].get(*i) {
                *i += 1;
                if vale[s] && idx[s] == usize::MAX {
                    marcos.push((s, 0));
                } else if vale[s] && en[s] {
                    bajo[b] = bajo[b].min(idx[s]);
                }
                continue;
            }
            marcos.pop();
            if let Some((p, _)) = marcos.last() {
                bajo[*p] = bajo[*p].min(bajo[b]);
            }
            if bajo[b] == idx[b] {
                let mut c = vec![];
                while let Some(x) = pila.pop() {
                    en[x] = false;
                    c.push(x);
                    if x == b {
                        break;
                    }
                }
                if c.len() > 1 || g.suc[b].contains(&b) {
                    c.reverse();
                    r.push(c);
                }
            }
        }
    }
    r
}

/// Registros vivos a la entrada de cada bloque, en bits.
fn vivos(ir: &Ir, g: &Grafo) -> Result<Vec<Vec<u64>>, String> {
    let n = ir.bloques.len();
    let pal = (ir.nregs as usize).div_ceil(64);
    if n.saturating_mul(pal) > 20_000_000 {
        return Err("método demasiado grande para analizarlo".into());
    }
    let pon = |v: &mut Vec<u64>, r: Reg| v[r as usize / 64] |= 1 << (r % 64);
    let hay = |v: &[u64], r: Reg| v[r as usize / 64] >> (r % 64) & 1 == 1;
    let (mut vivo, mut mata) = (vec![vec![0u64; pal]; n], vec![vec![0u64; pal]; n]);
    for &b in &g.rpo {
        let bl = &ir.bloques[b];
        let mut lee = |rs: &[Reg], mata: &Vec<u64>| rs.iter().for_each(|r| if !hay(mata, *r) { pon(&mut vivo[b], *r) });
        for z in &bl.cubre {
            if let ClaseZona::Recurso(r) | ClaseZona::Sync(r) = ir.zonas[*z].clase {
                lee(&[r], &mata[b]);
            }
        }
        for i in &bl.insts {
            lee(&i.args, &mata[b]);
            i.dst.iter().for_each(|d| pon(&mut mata[b], *d));
        }
        lee(&bl.term.regs(), &mata[b]);
    }
    let mut cambio = true;
    while std::mem::take(&mut cambio) {
        gastar(g.rpo.len() * pal)?;
        for &b in g.rpo.iter().rev() {
            for &s in &g.suc[b] {
                let exc = ir.bloques[b].cubre.iter().any(|z| ir.zonas[*z].manejador == s);
                for w in 0..pal {
                    let x = vivo[s][w] & if exc { !0 } else { !mata[b][w] };
                    cambio |= x & !vivo[b][w] != 0;
                    vivo[b][w] |= x;
                }
            }
        }
    }
    Ok(vivo)
}

fn repartidor(ir: &mut Ir, g: &Grafo, entradas: &[usize], dentro: &[bool]) -> Result<(), String> {
    // A un manejador se llega por excepción: esa arista no se puede desviar.
    if entradas.iter().any(|e| ir.zonas.iter().any(|z| z.manejador == *e)) {
        return Err(FALLO.into());
    }
    // La mejor cabecera es la que, quitada del ciclo, deja menos entradas en otros ciclos.
    let resto = |e: usize| {
        let nodos: Vec<usize> = g.rpo.iter().copied().filter(|b| dentro[*b] && *b != e).collect();
        conexas(g, &nodos).iter().flatten().filter(|b| entradas.contains(b)).count()
    };
    gastar(entradas.len() * dentro.len())?;
    let cab = entradas.iter().copied().take(64).min_by_key(|e| resto(*e)).unwrap_or(entradas[0]);
    // Lo que solo necesita una entrada no debe mezclarse con los restos que traen los caminos a las demás.
    let vivo = vivos(ir, g)?;
    let sobra = |e: usize| -> Vec<Reg> {
        (0..ir.nregs).filter(|r| {
            let hay = |b: usize| vivo[b][*r as usize / 64] >> (r % 64) & 1 == 1;
            !hay(e) && entradas.iter().any(|x| hay(*x))
        }).collect()
    };
    let sobran: Vec<Vec<Reg>> = entradas.iter().map(|e| sobra(*e)).collect();
    let sel = ir.nregs;
    ir.nregs += 1;
    // El repartidor no lanza: solo lo cubren las zonas comunes a todas las entradas.
    let mut cubre = ir.bloques[cab].cubre.clone();
    cubre.retain(|z| entradas.iter().all(|e| ir.bloques[*e].cubre.contains(z)));
    let pos = ir.bloques[cab].pos;
    let rep = ir.bloques.len();
    let casos: Vec<(i32, usize)> = entradas.iter().filter(|e| **e != cab).enumerate().map(|(i, e)| (i as i32 + 1, *e)).collect();
    let insts = vec![];
    ir.bloques.push(BloqueIr { insts, term: Term::Switch(sel, casos.clone(), cab), pos, cubre: cubre.clone() });
    for (&e, sobra) in entradas.iter().zip(&sobran) {
        let v = casos.iter().find(|c| c.1 == e).map_or(0, |c| c.0);
        for fuera in [true, false] {
            // Desde dentro solo se desvía la vuelta a la cabecera.
            if !fuera && e != cab {
                continue;
            }
            let previos: Vec<usize> = g.pred[e].iter().copied().filter(|p| dentro[*p] != fuera).collect();
            for p in previos {
                let k = ir.bloques.len();
                let c: Vec<usize> = ir.bloques[p].cubre.iter().copied().filter(|z| cubre.contains(z)).collect();
                let pos = ir.bloques[p].insts.last().map_or(ir.bloques[p].pos, |i| i.pos);
                let mut insts = vec![Inst { dst: Some(sel), op: Op::Const(Lit::Int(v)), args: vec![], pos }];
                insts.extend(sobra.iter().map(|r| Inst { dst: Some(*r), op: Op::Indef, args: vec![], pos }));
                ir.bloques.push(BloqueIr { insts, term: Term::Ir(rep), pos, cubre: c });
                ir.bloques[p].term.cambiar(&mut |s| if s == e { k } else { s });
            }
        }
    }
    Ok(())
}
