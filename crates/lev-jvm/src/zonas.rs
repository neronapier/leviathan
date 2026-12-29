//! Reconocimiento de `finally`, `synchronized` y try-with-resources sobre la representación intermedia.
//! Los compiladores copian el código de `finally` en cada salida; aquí se comprueba copia a copia antes de unificarlas.
//! Si una sola no coincide, la zona queda como `catch (Throwable)` que relanza, que es exactamente equivalente.
use crate::ir::*;
use crate::modelo::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

type Cursor = (usize, usize);

/// Con `nivel` 1 solo se reconocen los `synchronized`.
pub fn normalizar(ir: &mut Ir, nivel: u32) {
    fusionar(ir);
    if crate::monitores::estructurar(ir).is_err() {
        recortar_monitores(ir);
    }
    recortar_propias(ir);
    abarcar_capturas(ir);
    let mut hechas: HashSet<usize> = HashSet::new();
    for _ in 0..12 {
        let mut cambio = false;
        for z in 0..ir.zonas.len() {
            if hechas.contains(&z) || ir.bloques.len() > 100_000 {
                continue;
            }
            if try_finally(ir, z, nivel > 0) || nivel == 0 && recurso(ir, z) {
                hechas.insert(z);
                cambio = true;
            }
        }
        if !cambio {
            break;
        }
        limpiar(ir);
    }
    limpiar(ir);
}

/// Vacía los bloques inalcanzables y los saca de sus zonas.
pub fn limpiar(ir: &mut Ir) {
    let v = ir.alcanzables();
    for (b, viva) in ir.bloques.iter_mut().zip(v) {
        if !viva {
            b.insts.clear();
            b.term = Term::Ret(None);
            b.cubre.clear();
        }
    }
}

fn cubiertos(ir: &Ir) -> Vec<Vec<usize>> {
    let viva = ir.alcanzables();
    let mut v = vec![vec![]; ir.zonas.len()];
    for (i, b) in ir.bloques.iter().enumerate() {
        if viva[i] {
            for z in &b.cubre {
                v[*z].push(i);
            }
        }
    }
    v
}

/// Une entradas de la tabla que son la misma cláusula partida en trozos o un multi-catch.
fn fusionar(ir: &mut Ir) {
    let mut cub = cubiertos(ir);
    let destino = |ir: &Ir, z: usize| match ir.bloques.get(ir.zonas[z].manejador).map(|b| &b.term) {
        Some(Term::Ir(h)) => Some(*h),
        _ => None,
    };
    let n = ir.zonas.len();
    if n > 3000 {
        return;
    }
    // Primero los trozos de una misma cláusula; con ellos completos, los multi-catch.
    for (pasada, i) in (0..n).map(|i| (0, i)).chain((0..n).map(|i| (1, i))) {
        if cub[i].is_empty() {
            continue;
        }
        for j in i + 1..n {
            if cub[j].is_empty() || destino(ir, i).is_none() || destino(ir, i) != destino(ir, j) {
                continue;
            }
            let mismo = ir.zonas[i].tipos == ir.zonas[j].tipos;
            let multi = !mismo && !ir.zonas[i].tipos.is_empty() && !ir.zonas[j].tipos.is_empty() && cub[i] == cub[j];
            // Adelantar j hasta i no debe saltar por encima de otra zona que cubra lo mismo.
            let libre = (i + 1..j).all(|k| !cub[k].iter().any(|b| cub[j].binary_search(b).is_ok()));
            if !(pasada == 0 && mismo || pasada == 1 && multi) || !libre {
                continue;
            }
            for b in std::mem::take(&mut cub[j]) {
                let c = &mut ir.bloques[b].cubre;
                c.retain(|z| *z != j);
                if !c.contains(&i) {
                    c.push(i);
                    c.sort_unstable();
                    cub[i].push(b);
                }
            }
            cub[i].sort_unstable();
            if multi {
                let t = ir.zonas[j].tipos.clone();
                ir.zonas[i].tipos.extend(t);
            }
        }
    }
}

/// Registro original del que es copia `r` en la posición `k` del bloque.
pub fn origen(b: &BloqueIr, k: usize, mut r: Reg) -> Reg {
    for i in b.insts[..k].iter().rev() {
        if i.dst == Some(r) {
            if i.op != Op::Mover {
                break;
            }
            r = i.args[0];
        }
    }
    r
}

/// Avanza el cursor por saltos incondicionales al llegar al final de un bloque.
fn avanzar(ir: &Ir, mut c: Cursor) -> Cursor {
    for _ in 0..64 {
        let b = &ir.bloques[c.0];
        match b.term {
            Term::Ir(n) if c.1 >= b.insts.len() => c = (n, 0),
            _ => break,
        }
    }
    c
}

/// Salta el guardado de la excepción al comienzo de un manejador. Devuelve el cursor y los registros que la contienen.
fn tras_excepcion(ir: &Ir, z: usize) -> (Cursor, HashSet<Reg>) {
    let mut c = (ir.zonas[z].manejador, 0);
    let mut e = HashSet::new();
    for _ in 0..64 {
        c = avanzar(ir, c);
        let Some(i) = ir.bloques[c.0].insts.get(c.1) else { break };
        let es = i.op == Op::Excepcion || i.op == Op::Mover && e.contains(&i.args[0]);
        if !es {
            break;
        }
        e.extend(i.dst);
        c.1 += 1;
    }
    (c, e)
}

/// javac incluye `monitorexit` en el tramo protegido: se separa para que la copia quede fuera.
fn recortar_monitores(ir: &mut Ir) {
    let cub = cubiertos(ir);
    for z in 0..ir.zonas.len() {
        if !ir.zonas[z].tipos.is_empty() || cub[z].is_empty() {
            continue;
        }
        let (c, _) = tras_excepcion(ir, z);
        let b = &ir.bloques[c.0];
        let Some(k) = b.insts.iter().position(|i| i.op == Op::MonSal) else { continue };
        if b.insts[c.1.min(k)..k].iter().any(|i| i.op != Op::Mover) {
            continue;
        }
        let lock = origen(b, k, b.insts[k].args[0]);
        for &bl in &cub[z] {
            let b = &ir.bloques[bl];
            let Some(k) = b.insts.iter().rposition(|i| i.op == Op::MonSal) else { continue };
            if origen(b, k, b.insts[k].args[0]) != lock || b.insts[k + 1..].iter().any(|i| i.lanza()) || matches!(b.term, Term::Lanzar(_)) {
                continue;
            }
            let mut ini = k;
            while ini > 0 && b.insts[ini - 1].op == Op::Mover && b.insts[ini - 1].dst == Some(b.insts[k].args[0]) {
                ini -= 1;
            }
            let nuevo = ir.bloques.len();
            let b = &mut ir.bloques[bl];
            let cola = b.insts.split_off(ini);
            let pos = cola.first().map(|i| i.pos).unwrap_or(b.pos);
            let cubre: Vec<usize> = b.cubre.iter().copied().filter(|x| *x != z).collect();
            let term = std::mem::replace(&mut b.term, Term::Ir(nuevo));
            ir.bloques.push(BloqueIr { insts: cola, term, pos, cubre });
        }
    }
}

/// Un manejador que se protege a sí mismo (tramos de javac sobre su propio `astore`/`monitorexit`).
fn recortar_propias(ir: &mut Ir) {
    for z in 0..ir.zonas.len() {
        if ir.zonas[z].clase != ClaseZona::Captura || !ir.zonas[z].tipos.is_empty() {
            continue;
        }
        let (c, _) = tras_excepcion(ir, z);
        let mut b = ir.zonas[z].manejador;
        for _ in 0..8 {
            let bl = &mut ir.bloques[b];
            if !bl.lanza() || bl.insts.iter().all(|i| !i.lanza() || i.op == Op::MonSal) {
                bl.cubre.retain(|x| *x != z);
            }
            match bl.term {
                Term::Ir(n) if b != c.0 || bl.insts.iter().any(|i| i.op == Op::MonSal) => b = n,
                _ => break,
            }
        }
    }
}

/// Un `catch` vacío no aparece protegido por el `finally` de su mismo `try`. Guardar la excepción no lanza,
/// así que se puede incluir en la zona sin cambiar nada.
fn abarcar_capturas(ir: &mut Ir) {
    let cub = cubiertos(ir);
    for z in 0..ir.zonas.len() {
        if ir.zonas[z].clase != ClaseZona::Captura || !ir.zonas[z].tipos.is_empty() || cub[z].is_empty() || ir.zonas.len() > 3000 {
            continue;
        }
        for k in 0..z {
            let h = ir.zonas[k].manejador;
            if ir.zonas[k].clase != ClaseZona::Captura || cub[k].is_empty() || h == ir.zonas[z].manejador || ir.bloques[h].cubre.contains(&z) || ir.bloques[h].lanza() || !cub[k].iter().all(|b| cub[z].binary_search(b).is_ok()) {
                continue;
            }
            let c = &mut ir.bloques[h].cubre;
            c.push(z);
            c.sort_unstable();
        }
    }
}

struct Casador<'a> {
    ir: &'a Ir,
    exc: HashSet<Reg>,
    mapa: HashMap<Reg, Reg>,
    pares: HashMap<usize, Cursor>,
    pend: Vec<(Cursor, Cursor)>,
    fin: Option<Cursor>,
    /// Registros locales propios de la copia.
    propios: HashSet<Reg>,
    /// Registros que el manejador escribe donde la copia usa otro, o el mismo.
    distintos: HashSet<Reg>,
    iguales: HashSet<Reg>,
    /// Zonas que cubren el inicio del manejador y el bloque de salida.
    base_f: Vec<usize>,
    base_c: Vec<usize>,
    zona: usize,
    pasos: usize,
}

impl Casador<'_> {
    fn usa(&self, f: Reg, c: Reg) -> bool {
        !self.exc.contains(&f) && self.mapa.get(&f).copied().unwrap_or(f) == c
    }
    fn define(&mut self, f: Option<Reg>, c: Option<Reg>) -> bool {
        match (f, c) {
            (None, None) => true,
            (Some(f), Some(c)) => {
                let t = self.ir.ncanon;
                if (f < t) != (c < t) {
                    return false;
                }
                if f != c {
                    self.propios.insert(c);
                    self.distintos.insert(f);
                } else {
                    self.iguales.insert(f);
                }
                self.mapa.insert(f, c);
                self.exc.remove(&f);
                true
            }
            _ => false,
        }
    }
    fn entrar(&mut self, bf: usize, bc: usize) -> bool {
        let (f, c) = (&self.ir.bloques[bf], &self.ir.bloques[bc]);
        if !f.lanza() || !c.lanza() {
            return true;
        }
        let ext = |v: &[usize]| -> Vec<usize> { v.iter().copied().filter(|z| *z > self.zona && self.base_f.contains(z)).collect() };
        if ext(&f.cubre) != ext(&c.cubre) {
            return false;
        }
        let a: Vec<usize> = f.cubre.iter().copied().filter(|z| !self.base_f.contains(z) && *z != self.zona).collect();
        let b: Vec<usize> = c.cubre.iter().copied().filter(|z| !self.base_c.contains(z) && !self.base_f.contains(z)).collect();
        if a.len() != b.len() {
            return false;
        }
        for (x, y) in a.into_iter().zip(b) {
            let (zx, zy) = (&self.ir.zonas[x], &self.ir.zonas[y]);
            let clase = match (&zx.clase, &zy.clase) {
                (ClaseZona::Sync(p), ClaseZona::Sync(q)) | (ClaseZona::Recurso(p), ClaseZona::Recurso(q)) => self.usa(*p, *q),
                (p, q) => p == q,
            };
            if zx.tipos != zy.tipos || !clase {
                return false;
            }
            if !matches!(zx.clase, ClaseZona::Sync(_) | ClaseZona::Recurso(_)) && !self.pares.contains_key(&zx.manejador) {
                self.pend.push(((zx.manejador, 0), (zy.manejador, 0)));
            }
        }
        true
    }

    fn casar(&mut self, f: Cursor, c: Cursor) -> bool {
        self.pend.push((f, c));
        while let Some((mut f, mut c)) = self.pend.pop() {
            if f.1 == 0 {
                if let Some(x) = self.pares.get(&f.0) {
                    if *x != avanzar(self.ir, c) {
                        return false;
                    }
                    continue;
                }
                self.pares.insert(f.0, avanzar(self.ir, c));
            }
            // Las zonas se comparan solo donde de verdad hay código que casar.
            let mut comparado = None;
            loop {
                self.pasos += 1;
                crate::pasos::sumar(1);
                if self.pasos > 20_000 {
                    return false;
                }
                let bf = &self.ir.bloques[f.0];
                if f.1 >= bf.insts.len() {
                    match &bf.term {
                        Term::Ir(n) => {
                            c = avanzar(self.ir, c);
                            if let Some(x) = self.pares.get(n) {
                                if *x != c {
                                    return false;
                                }
                                break;
                            }
                            self.pares.insert(*n, c);
                            f = (*n, 0);
                            continue;
                        }
                        Term::Lanzar(r) if self.exc.contains(r) => {
                            c = avanzar(self.ir, c);
                            if self.fin.is_some_and(|x| x != c) {
                                return false;
                            }
                            self.fin = Some(c);
                            break;
                        }
                        tf => {
                            c = avanzar(self.ir, c);
                            let bc = &self.ir.bloques[c.0];
                            if c.1 < bc.insts.len() || comparado != Some((f.0, c.0)) && !self.entrar(f.0, c.0) {
                                return false;
                            }
                            let (rf, rc) = (tf.regs(), bc.term.regs());
                            if rf.len() != rc.len() || !rf.iter().zip(&rc).all(|(a, b)| self.usa(*a, *b)) {
                                return false;
                            }
                            match (tf, &bc.term) {
                                (Term::Si(a, _, _, s1, n1), Term::Si(b, _, _, s2, n2)) if a == b => {
                                    self.pend.push(((*s1, 0), (*s2, 0)));
                                    self.pend.push(((*n1, 0), (*n2, 0)));
                                }
                                (Term::Switch(_, c1, d1), Term::Switch(_, c2, d2)) if c1.len() == c2.len() && c1.iter().zip(c2).all(|(a, b)| a.0 == b.0) => {
                                    self.pend.extend(c1.iter().zip(c2).map(|(a, b)| ((a.1, 0), (b.1, 0))));
                                    self.pend.push(((*d1, 0), (*d2, 0)));
                                }
                                (Term::Ret(_), Term::Ret(_)) | (Term::Lanzar(_), Term::Lanzar(_)) | (Term::FinFinally(_), Term::FinFinally(_)) => {}
                                _ => return false,
                            }
                            break;
                        }
                    }
                }
                let i = &bf.insts[f.1];
                // Recarga de la excepción para relanzarla: no existe en la copia.
                if i.op == Op::Mover && self.exc.contains(&i.args[0]) {
                    self.exc.extend(i.dst);
                    f.1 += 1;
                    continue;
                }
                c = avanzar(self.ir, c);
                if comparado != Some((f.0, c.0)) && !self.entrar(f.0, c.0) {
                    return false;
                }
                comparado = Some((f.0, c.0));
                let Some(j) = self.ir.bloques[c.0].insts.get(c.1) else { return false };
                if i.op != j.op || i.args.len() != j.args.len() || !i.args.iter().zip(&j.args).all(|(a, b)| self.usa(*a, *b)) || !self.define(i.dst, j.dst) {
                    return false;
                }
                f.1 += 1;
                c.1 += 1;
            }
        }
        true
    }
}

/// Salidas normales de la zona: (bloque de salida, destino).
pub fn salidas(ir: &Ir, z: usize) -> Option<Vec<(usize, usize)>> {
    let viva = ir.alcanzables();
    let mut v = vec![];
    for (i, b) in ir.bloques.iter().enumerate() {
        if !viva[i] || !b.cubre.contains(&z) {
            continue;
        }
        if matches!(b.term, Term::Ret(_)) {
            return None;
        }
        v.extend(b.term.suc().into_iter().filter(|s| !ir.bloques[*s].cubre.contains(&z)).map(|s| (i, s)));
    }
    Some(v)
}

/// Crea (o reutiliza) un bloque que empieza en el cursor.
fn partir(ir: &mut Ir, c: Cursor, hechos: &mut HashMap<Cursor, usize>) -> usize {
    if c.1 == 0 {
        return c.0;
    }
    *hechos.entry(c).or_insert_with(|| {
        let b = &ir.bloques[c.0];
        let n = BloqueIr { insts: b.insts[c.1..].to_vec(), term: b.term.clone(), pos: b.insts.get(c.1).map(|i| i.pos).unwrap_or(b.pos), cubre: b.cubre.clone() };
        ir.bloques.push(n);
        ir.bloques.len() - 1
    })
}

pub fn vivos_en(ir: &Ir, c: Cursor, regs: &HashSet<Reg>) -> bool {
    // ¿Algún registro de `regs` se lee desde `c` antes de escribirse?
    let mut pend = vec![(c, regs.clone())];
    let mut visto: HashMap<usize, HashSet<Reg>> = HashMap::new();
    let mut pasos = 0;
    while let Some(((b, i), mut r)) = pend.pop() {
        pasos += 1;
        crate::pasos::sumar(1);
        if pasos > 5000 {
            return true;
        }
        let bl = &ir.bloques[b];
        // Una excepción sale con lo que había antes de las escrituras del bloque.
        if bl.lanza() {
            for z in ir.llegan(b) {
                let h = ir.zonas[z].manejador;
                let v = visto.entry(h).or_default();
                let n: HashSet<Reg> = r.iter().copied().filter(|x| v.insert(*x)).collect();
                if !n.is_empty() {
                    pend.push(((h, 0), n));
                }
            }
        }
        for x in &bl.insts[i.min(bl.insts.len())..] {
            if x.args.iter().any(|a| r.contains(a)) {
                return true;
            }
            if let Some(d) = x.dst {
                r.remove(&d);
            }
        }
        if bl.term.regs().iter().any(|a| r.contains(a)) {
            return true;
        }
        if !r.is_empty() {
            for s in bl.term.suc() {
                let v = visto.entry(s).or_default();
                let n: HashSet<Reg> = r.iter().copied().filter(|x| v.insert(*x)).collect();
                if !n.is_empty() {
                    pend.push(((s, 0), n));
                }
            }
        }
    }
    false
}

/// Aplica la eliminación de copias: cada salida `u -> v` pasa a `u -> prefijo de v -> continuación`.
fn aplicar(ir: &mut Ir, plan: Vec<(usize, usize, usize, Cursor)>) {
    let mut hechos = HashMap::new();
    for (u, v, k, fin) in plan {
        let w = partir(ir, fin, &mut hechos);
        let destino = if k == 0 {
            w
        } else {
            let b = &ir.bloques[v];
            let n = BloqueIr { insts: b.insts[..k].to_vec(), term: Term::Ir(w), pos: b.pos, cubre: b.cubre.clone() };
            ir.bloques.push(n);
            ir.bloques.len() - 1
        };
        ir.bloques[u].term.cambiar(&mut |x| if x == v { destino } else { x });
    }
}

/// Comienzos posibles de la copia dentro de `v`: tras instrucciones que no lanzan.
fn comienzos(ir: &Ir, v: usize) -> Vec<usize> {
    let mut r = vec![0];
    for (k, i) in ir.bloques[v].insts.iter().enumerate().take(6) {
        if i.lanza() {
            break;
        }
        r.push(k + 1);
    }
    r
}

/// Bloques del manejador que terminan relanzando la excepción original; `None` si no es un `finally`.
fn relanzados(ir: &Ir, ini: Cursor, exc: &HashSet<Reg>, externas: &HashSet<usize>) -> Option<(Vec<usize>, Vec<Cursor>)> {
    let mut v = vec![];
    let mut pend = vec![(ini, exc.clone())];
    // Registros que contienen la excepción al entrar en cada bloque.
    let mut visto: HashMap<usize, HashSet<Reg>> = HashMap::new();
    while let Some(((b, i), mut e)) = pend.pop() {
        match visto.get_mut(&b) {
            Some(x) => {
                let n = x.len();
                x.retain(|r| e.contains(r));
                if x.len() == n {
                    continue;
                }
                e = x.clone();
            }
            None => {
                visto.insert(b, e.clone());
            }
        }
        if visto.len() > 2000 {
            return None;
        }
        let bl = &ir.bloques[b];
        for x in &bl.insts[i.min(bl.insts.len())..] {
            let usa = x.args.iter().any(|a| e.contains(a));
            // La excepción solo puede usarse para relanzarla.
            if x.op != Op::Mover && usa {
                return None;
            }
            if let Some(d) = x.dst {
                if usa {
                    e.insert(d);
                } else {
                    e.remove(&d);
                }
            }
        }
        if bl.term.regs().iter().any(|r| e.contains(r)) {
            if !matches!(bl.term, Term::Lanzar(_)) {
                return None;
            }
            v.push(b);
            continue;
        }
        pend.extend(ir.suc(b).into_iter().filter(|s| !ir.bloques[b].cubre.iter().any(|z| ir.zonas[*z].manejador == *s && externas.contains(z))).map(|s| ((s, 0), e.clone())));
    }
    v.sort_unstable();
    v.dedup();
    // Copias de la excepción, con los registros ya definitivos de cada bloque.
    let mut copias = vec![];
    for (&b, e) in &visto {
        let mut e = e.clone();
        let desde = if b == ini.0 { ini.1 } else { 0 };
        for (k, x) in ir.bloques[b].insts.iter().enumerate().skip(desde) {
            let usa = x.args.iter().any(|a| e.contains(a));
            if usa {
                copias.push((b, k));
            }
            if let Some(d) = x.dst {
                if usa {
                    e.insert(d);
                } else {
                    e.remove(&d);
                }
            }
        }
    }
    copias.sort_unstable_by(|a, b| b.cmp(a));
    if v.is_empty() { None } else { Some((v, copias)) }
}

/// El `finally` se queda con el código del manejador: si escribe en registros que tras las copias conservan otro
/// valor, pasa a usar registros propios. `false` si no se puede hacer con seguridad.
fn apartar(ir: &mut Ir, ini: Cursor, fines: &[usize], externas: &HashSet<usize>, pisa: &HashSet<Reg>, sale: &HashSet<Reg>) -> bool {
    if pisa.iter().any(|r| sale.contains(r)) || vivos_en(ir, ini, pisa) {
        return false;
    }
    let mut dentro: HashSet<usize> = HashSet::new();
    let mut pend = vec![ini.0];
    while let Some(b) = pend.pop() {
        if !dentro.insert(b) || fines.contains(&b) {
            continue;
        }
        pend.extend(ir.suc(b).into_iter().filter(|s| !ir.bloques[b].cubre.iter().any(|z| ir.zonas[*z].manejador == *s && externas.contains(z))));
    }
    let viva = ir.alcanzables();
    if (0..ir.bloques.len()).any(|b| viva[b] && !dentro.contains(&b) && ir.suc(b).iter().any(|s| *s != ini.0 && dentro.contains(s))) {
        return false;
    }
    let mut pisa: Vec<Reg> = pisa.iter().copied().collect();
    pisa.sort_unstable();
    let mapa: HashMap<Reg, Reg> = pisa.into_iter().zip(ir.nregs..).collect();
    ir.nregs += mapa.len() as u32;
    let cambia = |r: Reg| mapa.get(&r).copied().unwrap_or(r);
    for b in dentro {
        let desde = if b == ini.0 { ini.1 } else { 0 };
        let bl = &mut ir.bloques[b];
        for i in bl.insts.iter_mut().skip(desde) {
            i.args.iter_mut().chain(&mut i.dst).for_each(|r| *r = cambia(*r));
        }
        bl.term.cambiar_regs(&cambia);
    }
    true
}

fn try_finally(ir: &mut Ir, z: usize, solo_sync: bool) -> bool {
    if ir.zonas[z].clase != ClaseZona::Captura || !ir.zonas[z].tipos.is_empty() {
        return false;
    }
    let Some(sal) = salidas(ir, z) else { return false };
    let externas: HashSet<usize> = ir.bloques.iter().filter(|b| b.cubre.contains(&z)).flat_map(|b| b.cubre.iter().copied()).collect();
    if externas.is_empty() {
        return false;
    }
    let (ini, exc) = tras_excepcion(ir, z);
    let Some((fines, copias)) = relanzados(ir, ini, &exc, &externas) else { return false };
    let mut plan = vec![];
    // Lo que el manejador escribe y sigue vivo, con otro valor, tras la copia de una salida; y lo que sale de él.
    let (mut pisa, mut sale): (HashSet<Reg>, HashSet<Reg>) = Default::default();
    for (u, v) in sal {
        let mut ok = None;
        for k in comienzos(ir, v) {
            let mut c = Casador {
                ir,
                exc: exc.clone(),
                mapa: HashMap::new(),
                pares: HashMap::new(),
                pend: vec![],
                fin: None,
                propios: HashSet::new(),
                distintos: HashSet::new(),
                iguales: HashSet::new(),
                base_f: ir.bloques[ini.0].cubre.iter().copied().filter(|x| ir.bloques[ir.zonas[z].manejador].cubre.contains(x) || ir.bloques[u].cubre.contains(x)).collect(),
                base_c: ir.bloques[u].cubre.clone(),
                zona: z,
                pasos: 0,
            };
            if c.casar(ini, (v, k)) {
                if let Some(fin) = c.fin {
                    if !vivos_en(ir, fin, &c.propios) {
                        let vive = |r: &&Reg| vivos_en(ir, fin, &HashSet::from([**r]));
                        pisa.extend(c.distintos.iter().filter(vive));
                        sale.extend(c.iguales.iter().filter(vive));
                        ok = Some((u, v, k, fin));
                        break;
                    }
                }
            }
        }
        match ok {
            Some(x) => plan.push(x),
            None => return false,
        }
    }
    // ¿Es un `synchronized`? El cuerpo del manejador es solo `monitorexit`.
    let b = &ir.bloques[ini.0];
    let sync = b.insts.iter().enumerate().skip(ini.1).find(|(_, i)| i.op != Op::Mover).filter(|(_, i)| i.op == Op::MonSal).map(|(k, i)| origen(b, k, i.args[0]));
    if solo_sync && sync.is_none() {
        return false;
    }
    if !pisa.is_empty() && !apartar(ir, ini, &fines, &externas, &pisa, &sale) {
        return false;
    }
    // En un `finally` la excepción no tiene nombre: guardarla en una variable que luego se reutiliza
    // haría creer que el `finally` la modifica.
    if sync.is_none() {
        for (b, k) in copias {
            ir.bloques[b].insts.remove(k);
        }
    }
    aplicar(ir, plan);
    ir.zonas[z].clase = match sync {
        Some(l) => ClaseZona::Sync(l),
        None => ClaseZona::Finally,
    };
    for b in fines {
        ir.bloques[b].term = Term::FinFinally(z);
    }
    if sync.is_none() {
        // El guardado inicial se quita entero o nada: solo si nadie más entra por el camino.
        let viva = ir.alcanzables();
        let mut entradas = vec![0; ir.bloques.len()];
        ir.bloques.iter().zip(viva).filter(|x| x.1).for_each(|(b, _)| b.term.suc().into_iter().for_each(|s| entradas[s] += 1));
        let mut camino = vec![ir.zonas[z].manejador];
        while let Some(&b) = camino.last().filter(|b| **b != ini.0 && camino.len() < 64) {
            match ir.bloques[b].term {
                Term::Ir(s) if entradas[s] == 1 => camino.push(s),
                _ => break,
            }
        }
        if camino.last() == Some(&ini.0) {
            for b in camino {
                let n = if b == ini.0 { ini.1 } else { usize::MAX }.min(ir.bloques[b].insts.len());
                let guarda = ir.bloques[b].insts[..n].iter().filter(|i| i.op == Op::Excepcion).cloned().collect::<Vec<_>>();
                ir.bloques[b].insts.splice(..n, guarda);
            }
        }
    }
    true
}

/// Mira la instrucción en el cursor saltando saltos incondicionales.
fn ver(ir: &Ir, c: &mut Cursor) -> Option<Inst> {
    *c = avanzar(ir, *c);
    ir.bloques[c.0].insts.get(c.1).cloned()
}

fn es_cierre(m: &Arc<RefM>) -> bool {
    &*m.nombre == "close" && &*m.desc == "()V"
}

/// `if (r != null) r.close();` en el cursor. Devuelve la continuación.
fn cierre(ir: &Ir, mut c: Cursor, r: Reg, nulo: bool) -> Option<Cursor> {
    let mut salida = None;
    if nulo {
        let i = ver(ir, &mut c)?;
        if i.op != Op::Mover || i.args[0] != r {
            return None;
        }
        let b = &ir.bloques[c.0];
        let (Term::Si(rel, a, None, si, no), true) = (&b.term, c.1 + 1 == b.insts.len()) else { return None };
        if Some(*a) != i.dst {
            return None;
        }
        let (s, n) = match rel {
            Rel::Ig => (*si, *no),
            Rel::No => (*no, *si),
            _ => return None,
        };
        salida = Some(avanzar(ir, (s, 0)));
        c = (n, 0);
    }
    let i = ver(ir, &mut c)?;
    if i.op != Op::Mover || i.args[0] != r {
        return None;
    }
    c.1 += 1;
    let j = ver(ir, &mut c)?;
    match &j.op {
        Op::Llamar(KLl::Virtual, m) if es_cierre(m) && Some(j.args[0]) == i.dst => {}
        _ => return None,
    }
    c.1 += 1;
    let c = avanzar(ir, c);
    if salida.is_some_and(|s| s != c) { None } else { Some(c) }
}

/// try-with-resources de javac 11 en adelante.
fn recurso(ir: &mut Ir, z: usize) -> bool {
    let zn = &ir.zonas[z];
    if zn.clase != ClaseZona::Captura || zn.tipos.len() != 1 || &*zn.tipos[0] != "java/lang/Throwable" {
        return false;
    }
    let (ini, exc) = tras_excepcion(ir, z);
    let mut c = ini;
    let Some(i) = ver(ir, &mut c) else { return false };
    if i.op != Op::Mover {
        return false;
    }
    let r = i.args[0];
    let nulo = c.1 + 1 == ir.bloques[c.0].insts.len() && matches!(ir.bloques[c.0].term, Term::Si(..));
    let Some(fin) = cierre(ir, c, r, nulo) else { return false };
    // Tras cerrar se relanza la excepción original.
    let relanza = |c: Cursor| -> bool {
        let b = &ir.bloques[c.0];
        b.insts[c.1..].iter().all(|i| i.op == Op::Mover) && matches!(b.term, Term::Lanzar(x) if exc.contains(&origen(b, b.insts.len(), x)))
    };
    if !relanza(fin) {
        return false;
    }
    // El cierre está protegido por `catch (Throwable t2) { t.addSuppressed(t2); }`.
    let mut c2 = c;
    if nulo {
        if let Term::Si(rel, _, _, si, no) = ir.bloques[c.0].term {
            c2 = (if rel == Rel::Ig { no } else { si }, 0);
        }
    }
    let base = &ir.bloques[ini.0].cubre;
    let Some(&zi) = ir.bloques[c2.0].cubre.iter().find(|x| nulo && !base.contains(x) || !nulo && ir.zonas[**x].tipos.first().is_some_and(|t| &**t == "java/lang/Throwable") && **x != z) else { return false };
    if ir.zonas[zi].tipos.first().is_none_or(|t| &**t != "java/lang/Throwable") {
        return false;
    }
    let (mut h, exc2) = tras_excepcion(ir, zi);
    let mut suprimida = false;
    for _ in 0..8 {
        let Some(i) = ver(ir, &mut h) else { break };
        match &i.op {
            Op::Mover => {}
            Op::Llamar(_, m) if &*m.nombre == "addSuppressed" && !suprimida => {
                let b = &ir.bloques[h.0];
                suprimida = exc.contains(&origen(b, h.1, i.args[0])) && exc2.contains(&origen(b, h.1, i.args[1]));
                if !suprimida {
                    return false;
                }
            }
            _ => return false,
        }
        h.1 += 1;
        if suprimida {
            break;
        }
    }
    if !suprimida || !relanza(avanzar(ir, h)) {
        return false;
    }
    let Some(sal) = salidas(ir, z) else { return false };
    let mut plan = vec![];
    for (u, v) in sal {
        let ok = comienzos(ir, v).into_iter().find_map(|k| cierre(ir, (v, k), r, nulo).map(|f| (u, v, k, f)));
        match ok {
            Some(x) => plan.push(x),
            None => return false,
        }
    }
    aplicar(ir, plan);
    ir.zonas[z].clase = ClaseZona::Recurso(r);
    true
}
