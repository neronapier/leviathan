//! `synchronized` a partir de los monitores que hay tomados en cada punto, no de la forma del código.
//!
//! D8 y R8 reparten, recortan y comparten los manejadores que sueltan el monitor. Lo que define el bloque
//! es dónde está tomado: toda salida, normal o por excepción, lo suelta, que es lo que hace `synchronized`.

use crate::ir::*;
use std::collections::{BTreeSet, HashMap, HashSet};

/// Monitor tomado: dónde se tomó y qué registros contienen el objeto.
#[derive(Clone, PartialEq)]
struct Tomado {
    sitio: usize,
    alias: BTreeSet<Reg>,
}
type Estado = Vec<Tomado>;

const DESIGUAL: &str = "monitores que no se toman y sueltan de forma anidada";

/// Convierte cada `monitor-enter` en una zona `Sync`. Si algo no cuadra no toca nada.
pub fn estructurar(ir: &mut Ir) -> Result<(), String> {
    let viva = ir.alcanzables();
    let hay = ir.bloques.iter().zip(&viva).any(|(b, v)| *v && b.insts.iter().any(|i| i.op == Op::MonEnt));
    if !hay {
        return Ok(());
    }
    let este = este(ir);
    let mut sitios: HashMap<(usize, usize), usize> = HashMap::new();
    for (b, bl) in ir.bloques.iter().enumerate().filter(|x| viva[x.0]) {
        for (k, _) in bl.insts.iter().enumerate().filter(|x| x.1.op == Op::MonEnt) {
            let n = sitios.len();
            sitios.insert((b, k), n);
        }
    }
    let n = sitios.len();
    if n > 500 {
        return Err("demasiados monitores".into());
    }
    let entrada = flujo(ir, &sitios)?;

    // Manejadores que no hacen más que soltar monitores y relanzar, con el bloque que relanza. Los que los
    // sueltan y siguen son un `catch` interior que después sale del `synchronized`.
    let mut limpia: HashMap<usize, usize> = HashMap::new();
    for z in (0..ir.zonas.len()).filter(|z| ir.zonas[*z].tipos.is_empty()) {
        let h = ir.zonas[z].manejador;
        // Si no le llega nada (otro `catch` de todo se adelanta), saber qué hay detrás solo sirve para anidar bien.
        let sin_uso = || ir.bloques.iter().zip(&entrada).find_map(|(b, e)| e.as_ref().filter(|e| !e.is_empty() && b.cubre.contains(&z)));
        if let Some(e) = entrada[h].as_ref().or_else(sin_uso).filter(|e| !e.is_empty()) {
            limpia.extend(manejador(ir, h, e.clone()).map(|b| (z, b)));
        }
    }
    // Lo que puede lanzar con un monitor tomado tiene que acabar soltándolo.
    for (b, bl) in ir.bloques.iter().enumerate() {
        let Some(e) = &entrada[b] else { continue };
        let protegido = bl.cubre.iter().any(|z| ir.zonas[*z].tipos.is_empty() || ir.zonas[*z].tipos.iter().any(|t| &**t == "java/lang/Throwable"));
        if protegido {
            continue;
        }
        let mut e = e.clone();
        for (k, i) in bl.insts.iter().enumerate() {
            if !e.is_empty() && i.lanza() && !matches!(i.op, Op::MonSal | Op::MonEnt) && !inocua(i, bl, k, &este) {
                return Err("código que puede lanzar una excepción sin soltar el monitor".into());
            }
            paso(&mut e, bl, k, sitios.get(&(b, k)).copied())?;
        }
        if !e.is_empty() && matches!(bl.term, Term::Lanzar(_)) {
            return Err("código que lanza una excepción sin soltar el monitor".into());
        }
    }

    // Zonas a las que llega una excepción que pasa por un manejador de limpieza: las que cubren su `throw`.
    let resuelve = |lista: &[usize]| -> Result<Vec<usize>, String> {
        let (mut v, mut lista, mut vueltas) = (vec![], lista.to_vec(), 0);
        while let Some(p) = lista.iter().position(|z| limpia.contains_key(z)) {
            vueltas += 1;
            if vueltas > limpia.len() {
                return Err("manejadores de monitores en círculo".into());
            }
            v.extend(&lista[..p]);
            lista = ir.bloques[limpia[&lista[p]]].cubre.clone();
        }
        v.extend(lista);
        v.dedup();
        // El orden de la lista es la prioridad.
        if v.windows(2).any(|w| w[0] >= w[1]) { Err("zonas de excepción en distinto orden".into()) } else { Ok(v) }
    };

    // Trozos de cada bloque, partidos donde se toma o se suelta un monitor.
    struct Trozo {
        b: BloqueIr,
        sitios: Vec<usize>,
    }
    let mut trozos: Vec<Vec<Trozo>> = vec![];
    for (b, bl) in ir.bloques.iter().enumerate() {
        let mut v = vec![];
        if let Some(e) = &entrada[b] {
            let mut e = e.clone();
            let cubre = resuelve(&bl.cubre)?;
            let tomados = |e: &Estado| -> Vec<usize> { e.iter().map(|t| t.sitio).collect() };
            let nuevo = |pos: u32, e: &Estado| Trozo { b: BloqueIr { insts: vec![], term: Term::Ret(None), pos, cubre: cubre.clone() }, sitios: tomados(e) };
            let mut t = nuevo(bl.pos, &e);
            for (k, i) in bl.insts.iter().enumerate() {
                paso(&mut e, bl, k, sitios.get(&(b, k)).copied())?;
                if matches!(i.op, Op::MonEnt | Op::MonSal) {
                    v.push(std::mem::replace(&mut t, nuevo(i.pos, &e)));
                }
                if i.op != Op::MonSal {
                    t.b.insts.push(i.clone());
                }
            }
            t.b.term = bl.term.clone();
            v.push(t);
        }
        trozos.push(v);
    }
    // Un `catch` que no recoge `NullPointerException` da igual para la toma: se le pone si está fuera del bloque y
    // protege todo lo que lanza en él, que es como lo escribe javac, y si no se le quita. D8 a veces la deja fuera o le da un
    // manejador aparte que nunca se usa.
    let mut cambios: Vec<(usize, usize, usize, bool)> = vec![];
    for (b, v) in trozos.iter().enumerate() {
        for (k, t) in v.iter().enumerate().filter(|x| x.1.b.solo_toma()) {
            let Some(s) = t.sitios.last() else { continue };
            let dentro: Vec<&Trozo> = trozos.iter().flatten().filter(|d| d.sitios.contains(s) && d.b.lanza() && !d.b.solo_toma()).collect();
            let Some(uno) = dentro.first() else { continue };
            for z in t.b.cubre.iter().chain(&uno.b.cubre).copied().filter(|z| !ir.zonas[*z].atrapa_nulo()) {
                // Si el manejador sigue con el monitor tomado, el `try` está dentro del bloque.
                let interior = trozos[ir.zonas[z].manejador].first().is_some_and(|t| t.sitios.contains(s));
                let todos = !interior && dentro.iter().all(|d| d.b.cubre.contains(&z));
                if todos != t.b.cubre.contains(&z) {
                    cambios.push((b, k, z, todos));
                }
            }
        }
    }
    for (b, k, z, poner) in cambios {
        let c = &mut trozos[b][k].b.cubre;
        c.retain(|x| *x != z);
        if poner {
            c.push(z);
            c.sort_unstable();
        }
    }
    // Una zona a la que ya no puede llegar ninguna excepción no protege nada.
    let mut lanzan: HashSet<usize> = HashSet::new();
    trozos.iter().flatten().filter(|t| t.b.lanza()).for_each(|t| lanzan.extend(alcanzan(ir, &t.b.cubre)));
    trozos.iter_mut().flatten().for_each(|t| t.b.cubre.retain(|z| lanzan.contains(z)));
    // Lo que cubre la toma cubre todo el bloque; lo que no lanza se puede incluir sin cambiar nada.
    let tomas: Vec<(usize, Vec<usize>)> = trozos.iter().flatten().filter(|t| t.b.insts.first().is_some_and(|i| i.op == Op::MonEnt)).filter_map(|t| t.sitios.last().map(|s| (*s, t.b.cubre.clone()))).collect();
    for (s, c) in &tomas {
        for t in trozos.iter_mut().flatten().filter(|t| t.sitios.contains(s) && !t.b.lanza()) {
            t.b.cubre.extend(c);
            t.b.cubre.sort_unstable();
            t.b.cubre.dedup();
        }
    }

    // A partir de aquí ya no se falla: una zona nueva por monitor, con un manejador que solo relanza.
    let nz = ir.zonas.len();
    let mut de_sitio = vec![0; n];
    let mut lock = vec![0; n];
    sitios.iter().for_each(|((b, k), s)| lock[*s] = ir.bloques[*b].insts[*k].args[0]);
    for s in 0..n {
        de_sitio[s] = ir.zonas.len();
        let r = ir.nregs;
        ir.nregs += 1;
        ir.zonas.push(ZonaIr { tipos: vec![], manejador: ir.bloques.len(), clase: ClaseZona::Sync(lock[s]) });
        ir.bloques.push(BloqueIr { insts: vec![Inst { dst: Some(r), op: Op::Excepcion, args: vec![], pos: 0 }], term: Term::Lanzar(r), pos: 0, cubre: vec![] });
    }
    for (b, v) in trozos.into_iter().enumerate() {
        // El primero ocupa el sitio del original; los demás van al final, encadenados.
        let total = v.len();
        let mut sig = ir.bloques.len();
        for (j, t) in v.into_iter().enumerate() {
            let mut x = t.b;
            x.cubre.extend(t.sitios.iter().map(|s| de_sitio[*s]));
            if j + 1 < total {
                x.term = Term::Ir(sig);
            }
            if j == 0 {
                ir.bloques[b] = x;
            } else {
                ir.bloques.push(x);
                sig += 1;
            }
        }
    }
    crate::zonas::limpiar(ir);
    ordenar(ir, nz);
    Ok(())
}

/// Las zonas van por prioridad: cada `Sync` detrás de las que contiene y delante de las que la contienen.
fn ordenar(ir: &mut Ir, nz: usize) {
    let total = ir.zonas.len();
    let mut cub: Vec<HashSet<usize>> = vec![HashSet::new(); total];
    for (b, bl) in ir.bloques.iter().enumerate() {
        bl.cubre.iter().for_each(|z| {
            cub[*z].insert(b);
        });
    }
    let mut orden: Vec<usize> = (0..nz).collect();
    let mut nuevas: Vec<usize> = (nz..total).collect();
    nuevas.sort_by_key(|z| (cub[*z].len(), *z));
    for z in nuevas {
        let p = orden.iter().rposition(|x| cub[*x].len() < cub[z].len() && cub[*x].iter().all(|b| cub[z].contains(b)) && !cub[*x].is_empty()).map(|p| p + 1);
        // Sin nada dentro, justo antes de la primera que la contiene.
        let p = p.unwrap_or_else(|| orden.iter().position(|x| cub[z].iter().all(|b| cub[*x].contains(b))).unwrap_or(orden.len()));
        orden.insert(p, z);
    }
    let mut pos = vec![0; total];
    orden.iter().enumerate().for_each(|(i, z)| pos[*z] = i);
    ir.zonas = orden.iter().map(|z| ir.zonas[*z].clone()).collect();
    for b in &mut ir.bloques {
        b.cubre.iter_mut().for_each(|z| *z = pos[*z]);
        b.cubre.sort_unstable();
        if let Term::FinFinally(z) = &mut b.term {
            *z = pos[*z];
        }
    }
}

/// Registros que siempre contienen `this`.
fn este(ir: &Ir) -> HashSet<Reg> {
    let mut si = HashSet::new();
    let mut no = HashSet::new();
    for i in ir.bloques.iter().flat_map(|b| &b.insts) {
        if let Some(d) = i.dst {
            if i.op == Op::Este { si.insert(d) } else { no.insert(d) };
        }
    }
    &si - &no
}

/// Instrucciones que el modelo da por peligrosas y aquí no pueden lanzar: los campos de `this`.
fn inocua(i: &Inst, b: &BloqueIr, k: usize, este: &HashSet<Reg>) -> bool {
    matches!(i.op, Op::CampoLee(_, false) | Op::CampoEsc(_, false)) && i.args.first().is_some_and(|r| este.contains(&crate::zonas::origen(b, k, *r)))
}

/// Registros del bloque con el mismo valor que `r` justo antes de la instrucción `k`.
fn copias(b: &BloqueIr, k: usize, r: Reg) -> BTreeSet<Reg> {
    // Número de valor: el registro y cuántas veces se había escrito.
    let mut val: HashMap<Reg, (Reg, usize)> = HashMap::new();
    for (j, i) in b.insts[..k].iter().enumerate() {
        let Some(d) = i.dst else { continue };
        let v = if i.op == Op::Mover { val.get(&i.args[0]).copied().unwrap_or((i.args[0], 0)) } else { (d, j + 1) };
        val.insert(d, v);
    }
    let v = val.get(&r).copied().unwrap_or((r, 0));
    let mut s: BTreeSet<Reg> = val.iter().filter(|x| *x.1 == v).map(|x| *x.0).collect();
    if v.1 == 0 && !val.contains_key(&v.0) {
        s.insert(v.0);
    }
    s.insert(r);
    s
}

fn paso(e: &mut Estado, b: &BloqueIr, k: usize, sitio: Option<usize>) -> Result<(), String> {
    let i = &b.insts[k];
    match &i.op {
        Op::MonEnt => {
            let sitio = sitio.ok_or(DESIGUAL)?;
            if e.iter().any(|t| t.sitio == sitio) {
                return Err(DESIGUAL.into());
            }
            e.push(Tomado { sitio, alias: copias(b, k, i.args[0]) });
        }
        Op::MonSal => match e.pop() {
            Some(t) if t.alias.contains(&i.args[0]) => {}
            _ => return Err(DESIGUAL.into()),
        },
        _ => {}
    }
    if let Some(d) = i.dst {
        for t in e {
            if i.op == Op::Mover && t.alias.contains(&i.args[0]) {
                t.alias.insert(d);
            } else {
                t.alias.remove(&d);
            }
        }
    }
    Ok(())
}

/// Zonas a las que puede llegar una excepción: un `catch` de todo no deja pasar nada a las siguientes.
fn alcanzan(ir: &Ir, cubre: &[usize]) -> Vec<usize> {
    let todo = |z: &usize| ir.zonas[*z].tipos.is_empty() || ir.zonas[*z].tipos.iter().any(|t| &**t == "java/lang/Throwable");
    let n = cubre.iter().position(todo).map_or(cubre.len(), |p| p + 1);
    cubre[..n].to_vec()
}

/// Estado a la entrada de cada bloque; `None` si no se alcanza.
fn flujo(ir: &Ir, sitios: &HashMap<(usize, usize), usize>) -> Result<Vec<Option<Estado>>, String> {
    fn unir(ent: &mut [Option<Estado>], pend: &mut Vec<usize>, b: usize, e: &Estado) -> Result<(), String> {
        match &mut ent[b] {
            Some(v) => {
                if v.len() != e.len() || v.iter().zip(e).any(|(a, b)| a.sitio != b.sitio) {
                    return Err(DESIGUAL.into());
                }
                let mut cambia = false;
                for (a, b) in v.iter_mut().zip(e) {
                    let n = a.alias.len();
                    a.alias.retain(|r| b.alias.contains(r));
                    cambia |= a.alias.len() != n;
                }
                if cambia {
                    pend.push(b);
                }
            }
            v => {
                *v = Some(e.clone());
                pend.push(b);
            }
        }
        Ok(())
    }
    let mut ent: Vec<Option<Estado>> = vec![None; ir.bloques.len()];
    let mut pend = vec![];
    unir(&mut ent, &mut pend, 0, &vec![])?;
    while let Some(b) = pend.pop() {
        crate::pasos::gastar(1 + ir.bloques[b].insts.len())?;
        let Some(mut e) = ent[b].clone() else { continue };
        let bl = &ir.bloques[b];
        for k in 0..bl.insts.len() {
            // Tomar el monitor de un nulo lanza antes de tomarlo; soltarlo no lanza si está bien anidado.
            if bl.insts[k].lanza() && bl.insts[k].op != Op::MonSal {
                for z in alcanzan(ir, &bl.cubre) {
                    unir(&mut ent, &mut pend, ir.zonas[z].manejador, &e)?;
                }
            }
            paso(&mut e, bl, k, sitios.get(&(b, k)).copied())?;
        }
        match &bl.term {
            Term::Lanzar(_) => {
                for z in alcanzan(ir, &bl.cubre) {
                    unir(&mut ent, &mut pend, ir.zonas[z].manejador, &e)?;
                }
            }
            Term::Ret(_) if !e.is_empty() => return Err("método que termina sin soltar un monitor".into()),
            _ => {}
        }
        for s in bl.term.suc() {
            unir(&mut ent, &mut pend, s, &e)?;
        }
    }
    Ok(ent)
}

/// Si un manejador solo suelta monitores y relanza la misma excepción, el bloque del `throw`. No lo es si por el
/// camino mueve algo que luego lee el manejador que recibe la excepción.
fn manejador(ir: &Ir, h: usize, mut e: Estado) -> Option<usize> {
    let mut exc: HashSet<Reg> = HashSet::new();
    let mut suelta = false;
    let mut escritos: HashSet<Reg> = HashSet::new();
    let (mut b, mut k) = (h, 0);
    for _ in 0..200 {
        let bl = &ir.bloques[b];
        let Some(i) = bl.insts.get(k) else {
            match &bl.term {
                Term::Ir(n) => {
                    (b, k) = (*n, 0);
                    continue;
                }
                Term::Lanzar(r) if suelta && exc.contains(r) => {
                    let leido = bl.cubre.iter().any(|z| crate::zonas::vivos_en(ir, (ir.zonas[*z].manejador, 0), &escritos));
                    return if leido { None } else { Some(b) };
                }
                _ => return None,
            }
        };
        escritos.extend(i.dst);
        match i.op {
            Op::MonSal => suelta = true,
            Op::Excepcion => exc.extend(i.dst),
            Op::Mover => {
                let d = i.dst?;
                if exc.contains(&i.args[0]) { exc.insert(d) } else { exc.remove(&d) };
            }
            _ => return None,
        }
        paso(&mut e, bl, k, None).ok()?;
        k += 1;
    }
    None
}
