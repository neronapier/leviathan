//! Forma SSA podada, unión de versiones en variables e inferencia de tipos.
use crate::pasos::gastar;
use crate::grafo::Grafo;
use crate::ir::*;
use crate::modelo::*;
use crate::mundo::Mundo;
use crate::tipos::*;
use std::collections::HashMap;

/// Función φ. En los manejadores hay un argumento por cada estado visible desde el código protegido.
#[derive(Debug)]
pub struct Phi {
    pub reg: Reg,
    pub val: u32,
    pub args: Vec<u32>,
}

/// Tras `construir`, los registros de `ir` son versiones SSA.
pub struct Ssa {
    pub phis: Vec<Vec<Phi>>,
    /// Registro original y posición de definición de cada versión.
    pub valores: Vec<(Reg, u32)>,
    pub zona_val: Vec<Option<u32>>,
}

/// Lo que un `finally` escribe llega a lo que se ejecuta tras él: por cada bloque final, los registros
/// escritos y los destinos de las salidas de su `try`.
fn finales(ir: &Ir, g: &Grafo) -> std::collections::BTreeMap<usize, (std::collections::BTreeSet<Reg>, Vec<usize>)> {
    let mut r = std::collections::BTreeMap::new();
    for (z, zn) in ir.zonas.iter().enumerate() {
        if zn.clase != ClaseZona::Finally || g.num[zn.manejador] == usize::MAX {
            continue;
        }
        let mut dest: Vec<usize> = crate::zonas::salidas(ir, z).unwrap_or_default().into_iter().map(|x| x.1).collect();
        dest.sort_unstable();
        dest.dedup();
        let (mut regs, mut fines) = (std::collections::BTreeSet::new(), vec![]);
        for &b in g.rpo.iter().filter(|b| g.domina(zn.manejador, **b)) {
            regs.extend(ir.bloques[b].insts.iter().filter_map(|i| i.dst).filter(|d| *d < ir.ncanon || ir.origen.contains_key(d)));
            if ir.bloques[b].term == Term::FinFinally(z) {
                fines.push(b);
            }
        }
        for f in fines {
            r.insert(f, (regs.clone(), dest.clone()));
        }
    }
    r
}

pub fn construir(ir: &mut Ir) -> Result<Ssa, String> {
    let n = ir.bloques.len();
    let g = Grafo::nuevo((0..n).map(|b| ir.suc(b)).collect());
    let zreg = |z: &ZonaIr| match z.clase {
        ClaseZona::Recurso(r) => Some(r),
        _ => None,
    };
    let fines = finales(ir, &g);
    // Registros leídos en algún bloque antes de definirse en él.
    let mut denso: HashMap<Reg, usize> = HashMap::new();
    let mut lee: Vec<Vec<usize>> = vec![vec![]; n];
    let mut def: Vec<Vec<Reg>> = vec![vec![]; n];
    for &b in &g.rpo {
        let bl = &ir.bloques[b];
        let mut d: std::collections::HashSet<Reg> = Default::default();
        let mut usa = |r: Reg, d: &std::collections::HashSet<Reg>| {
            if !d.contains(&r) {
                let k = denso.len();
                let k = *denso.entry(r).or_insert(k);
                if !lee[b].contains(&k) {
                    lee[b].push(k);
                }
            }
        };
        for z in &bl.cubre {
            if let Some(r) = zreg(&ir.zonas[*z]) {
                usa(r, &d);
            }
        }
        for i in &bl.insts {
            i.args.iter().for_each(|a| usa(*a, &d));
            if let Some(x) = i.dst {
                d.insert(x);
            }
        }
        bl.term.regs().into_iter().for_each(|a| usa(a, &d));
        let mut d: Vec<Reg> = d.into_iter().collect();
        d.sort_unstable();
        def[b] = d;
    }
    let k = denso.len();
    let pal = k.div_ceil(64);
    if n.saturating_mul(pal) > 20_000_000 {
        return Err("método demasiado grande para analizarlo".into());
    }
    let mut vivo = vec![0u64; n * pal];
    let mut mata = vec![0u64; n * pal];
    for b in 0..n {
        for r in &def[b] {
            if let Some(i) = denso.get(r) {
                mata[b * pal + i / 64] |= 1 << (i % 64);
            }
        }
        for i in &lee[b] {
            vivo[b * pal + i / 64] |= 1 << (i % 64);
        }
    }
    let mut cambio = true;
    while cambio {
        cambio = false;
        gastar(g.rpo.len() * pal)?;
        for &b in g.rpo.iter().rev() {
            // Una excepción sale con lo que había antes de las escrituras del bloque, salvo si es su final quien la lanza.
            let bl = &ir.bloques[b];
            let en_medio = bl.insts.iter().any(|i| i.lanza());
            let al_final = matches!(bl.term, Term::Lanzar(_) | Term::FinFinally(_));
            let normales = bl.term.suc();
            for &s in &g.suc[b] {
                let es_exc = bl.cubre.iter().any(|z| ir.zonas[*z].manejador == s);
                if es_exc && !en_medio && !al_final && !normales.contains(&s) {
                    continue;
                }
                for w in 0..pal {
                    let x = vivo[s * pal + w] & if es_exc && en_medio { !0 } else { !mata[b * pal + w] };
                    if x & !vivo[b * pal + w] != 0 {
                        vivo[b * pal + w] |= x;
                        cambio = true;
                    }
                }
            }
            if let Some((regs, dest)) = fines.get(&b) {
                for i in regs.iter().filter_map(|r| denso.get(r)) {
                    let (w, m) = (i / 64, 1u64 << (i % 64));
                    if mata[b * pal + w] & m == 0 && vivo[b * pal + w] & m == 0 && dest.iter().any(|d| vivo[d * pal + w] & m != 0) {
                        vivo[b * pal + w] |= m;
                        cambio = true;
                    }
                }
            }
        }
    }
    let vive = |b: usize, r: Reg| denso.get(&r).is_some_and(|i| vivo[b * pal + i / 64] >> (i % 64) & 1 == 1);
    // Colocación de φ.
    let df = g.fronteras();
    let mut phis: Vec<Vec<Phi>> = (0..n).map(|_| vec![]).collect();
    let mut defs: std::collections::BTreeMap<Reg, Vec<usize>> = Default::default();
    for &b in &g.rpo {
        for r in &def[b] {
            if denso.contains_key(r) {
                defs.entry(*r).or_default().push(b);
            }
        }
    }
    let mut marca = vec![u32::MAX; n];
    for (r, bs) in &defs {
        let mut pend: Vec<usize> = vec![];
        let mut poner = |x: usize, pend: &mut Vec<usize>, phis: &mut Vec<Vec<Phi>>| {
            if marca[x] != *r && vive(x, *r) {
                marca[x] = *r;
                phis[x].push(Phi { reg: *r, val: 0, args: vec![] });
                pend.push(x);
            }
        };
        for &b in bs {
            for z in ir.llegan(b) {
                poner(ir.zonas[z].manejador, &mut pend, &mut phis);
            }
        }
        for (regs, dest) in fines.values() {
            if regs.contains(r) {
                dest.iter().for_each(|d| poner(*d, &mut pend, &mut phis));
            }
        }
        pend.extend(bs);
        while let Some(b) = pend.pop() {
            for &x in &df[b] {
                poner(x, &mut pend, &mut phis);
            }
        }
    }
    // Renombrado por el árbol de dominadores.
    let mut hijos = vec![vec![]; n];
    for &b in g.rpo.iter().skip(1) {
        hijos[g.idom[b]].push(b);
    }
    let mut valores: Vec<(Reg, u32)> = vec![];
    let mut cur: HashMap<Reg, u32> = HashMap::new();
    let mut zona_val = vec![None; ir.zonas.len()];
    enum Paso {
        Entrar(usize),
        Deshacer(Vec<(Reg, Option<u32>)>),
    }
    let mut pila = vec![Paso::Entrar(0)];
    while let Some(p) = pila.pop() {
        let b = match p {
            Paso::Deshacer(v) => {
                for (r, x) in v.into_iter().rev() {
                    match x {
                        Some(x) => cur.insert(r, x),
                        None => cur.remove(&r),
                    };
                }
                continue;
            }
            Paso::Entrar(b) => b,
        };
        let mut log = vec![];
        for p in &mut phis[b] {
            p.val = valores.len() as u32;
            valores.push((p.reg, ir.bloques[b].pos));
            log.push((p.reg, cur.insert(p.reg, p.val)));
        }
        let cubre = ir.bloques[b].cubre.clone();
        for z in &cubre {
            if let Some(r) = zreg(&ir.zonas[*z]) {
                zona_val[*z] = zona_val[*z].or(cur.get(&r).copied());
            }
        }
        let manej: Vec<usize> = ir.llegan(b).map(|z| ir.zonas[z].manejador).collect();
        let visible = |cur: &HashMap<Reg, u32>, phis: &mut Vec<Vec<Phi>>| {
            for &h in &manej {
                for p in &mut phis[h] {
                    if let Some(v) = cur.get(&p.reg) {
                        if !p.args.contains(v) {
                            p.args.push(*v);
                        }
                    }
                }
            }
        };
        let mut sucio = true;
        let mut insts = std::mem::take(&mut ir.bloques[b].insts);
        for i in &mut insts {
            if sucio && !manej.is_empty() && i.lanza() {
                visible(&cur, &mut phis);
                sucio = false;
            }
            if i.op == Op::Indef {
                if let Some(d) = i.dst {
                    log.push((d, cur.remove(&d)));
                }
                sucio = true;
                continue;
            }
            for a in &mut i.args {
                *a = *cur.get(a).ok_or("lectura de un registro sin valor")?;
            }
            if let Some(d) = i.dst {
                let v = valores.len() as u32;
                valores.push((d, i.pos));
                log.push((d, cur.insert(d, v)));
                i.dst = Some(v);
                sucio = true;
            }
        }
        insts.retain(|i| i.op != Op::Indef);
        ir.bloques[b].insts = insts;
        let t = &mut ir.bloques[b].term;
        // El final de un `finally` relanza con lo que este haya escrito.
        if sucio && matches!(t, Term::Lanzar(_) | Term::FinFinally(_)) {
            visible(&cur, &mut phis);
        }
        let f = |r: &mut Reg| -> Result<(), String> {
            *r = *cur.get(r).ok_or("lectura de un registro sin valor")?;
            Ok(())
        };
        match t {
            Term::Si(_, a, c, _, _) => {
                f(a)?;
                if let Some(c) = c {
                    f(c)?;
                }
            }
            Term::Switch(a, _, _) | Term::Ret(Some(a)) | Term::Lanzar(a) => f(a)?,
            _ => {}
        }
        // Al salir de un `try` con `finally` se pasa por él.
        for z in &cubre {
            let z = &ir.zonas[*z];
            let sale = ir.bloques[b].term.suc().iter().any(|s| !ir.bloques[*s].cubre.iter().any(|y| ir.zonas[*y].manejador == z.manejador));
            if z.clase == ClaseZona::Finally && sale {
                for p in &mut phis[z.manejador] {
                    if let Some(v) = cur.get(&p.reg) {
                        if !p.args.contains(v) {
                            p.args.push(*v);
                        }
                    }
                }
            }
        }
        if let Some((regs, dest)) = fines.get(&b) {
            for d in dest {
                for p in phis[*d].iter_mut().filter(|p| regs.contains(&p.reg)) {
                    if let Some(v) = cur.get(&p.reg) {
                        if !p.args.contains(v) {
                            p.args.push(*v);
                        }
                    }
                }
            }
        }
        for s in ir.bloques[b].term.suc() {
            for p in &mut phis[s] {
                if let Some(v) = cur.get(&p.reg) {
                    if !p.args.contains(v) {
                        p.args.push(*v);
                    }
                }
            }
        }
        pila.push(Paso::Deshacer(log));
        pila.extend(hijos[b].iter().rev().map(|h| Paso::Entrar(*h)));
    }
    if !ir.origen.is_empty() {
        valores.iter_mut().for_each(|v| v.0 = ir.origen.get(&v.0).copied().unwrap_or(v.0));
    }
    Ok(Ssa { phis, valores, zona_val })
}

/// Da un registro propio a cada valor independiente (versiones SSA unidas por φ) que compartía el mismo.
pub fn separar(ir: &mut Ir) -> Result<(), String> {
    let mut k = ir.clone();
    crate::zonas::limpiar(&mut k);
    let s = construir(&mut k)?;
    let mut uf: Vec<u32> = (0..s.valores.len() as u32).collect();
    for p in s.phis.iter().flatten() {
        for a in &p.args {
            let (x, y) = (raiz(&mut uf, p.val), raiz(&mut uf, *a));
            uf[x.max(y) as usize] = x.min(y);
        }
    }
    let mut dado: HashMap<u32, Reg> = HashMap::new();
    let mut usados: std::collections::HashSet<Reg> = Default::default();
    let mut nuevos: Vec<Reg> = Vec::with_capacity(uf.len());
    for v in 0..uf.len() as u32 {
        let x = raiz(&mut uf, v);
        let base = s.valores[x as usize].0;
        nuevos.push(*dado.entry(x).or_insert_with(|| {
            if usados.insert(base) {
                return base;
            }
            k.nregs += 1;
            k.origen.insert(k.nregs - 1, base);
            k.nregs - 1
        }));
    }
    let cambia = |r: Reg| nuevos.get(r as usize).copied().unwrap_or(r);
    let viva = k.alcanzables();
    for (b, _) in k.bloques.iter_mut().zip(viva).filter(|x| x.1) {
        for i in &mut b.insts {
            i.args.iter_mut().chain(&mut i.dst).for_each(|a| *a = cambia(*a));
        }
        b.term.cambiar_regs(&cambia);
    }
    for (z, v) in k.zonas.iter_mut().zip(&s.zona_val) {
        if let (ClaseZona::Recurso(r), Some(v)) = (&mut z.clase, v) {
            *r = cambia(*v);
        }
    }
    *ir = k;
    Ok(())
}

fn raiz(uf: &mut [u32], mut x: u32) -> u32 {
    while uf[x as usize] != x {
        uf[x as usize] = uf[uf[x as usize] as usize];
        x = uf[x as usize];
    }
    x
}

/// Dalvik comparte un registro constante entre usos de tipos distintos (`0`, `false`, `null`, `0f`):
/// cada uso recibe su propia copia, que no cuesta nada ni puede lanzar.
pub fn repartir_constantes(ir: &mut Ir, s: &mut Ssa) {
    let mut cte: HashMap<u32, Op> = HashMap::new();
    for i in ir.bloques.iter().flat_map(|b| &b.insts) {
        let (Some(d), Op::ConstAmb(..)) = (i.dst, &i.op) else { continue };
        let (r, pos) = s.valores[d as usize];
        if !ir.vars.iter().any(|v| v.idx == r && v.ini <= pos && pos < v.fin) {
            cte.insert(d, i.op.clone());
        }
    }
    if cte.is_empty() {
        return;
    }
    let reg = ir.ncanon;
    for b in &mut ir.bloques {
        let mut o = Vec::with_capacity(b.insts.len());
        let copia = |r: &mut Reg, pos: u32, o: &mut Vec<Inst>, valores: &mut Vec<(Reg, u32)>| {
            if let Some(op) = cte.get(r) {
                *r = valores.len() as u32;
                valores.push((reg, pos));
                o.push(Inst { dst: Some(*r), op: op.clone(), args: vec![], pos });
            }
        };
        for mut i in std::mem::take(&mut b.insts) {
            let pos = i.pos;
            i.args.iter_mut().for_each(|a| copia(a, pos, &mut o, &mut s.valores));
            o.push(i);
        }
        let pos = b.pos;
        match &mut b.term {
            Term::Si(_, a, c, _, _) => {
                copia(a, pos, &mut o, &mut s.valores);
                if let Some(c) = c {
                    copia(c, pos, &mut o, &mut s.valores);
                }
            }
            Term::Switch(a, _, _) | Term::Ret(Some(a)) | Term::Lanzar(a) => copia(a, pos, &mut o, &mut s.valores),
            _ => {}
        }
        b.insts = o;
    }
}

#[derive(Clone, Debug)]
pub struct Var {
    pub nombre: Option<Nom>,
    /// Tipo de trabajo (sin genéricos).
    pub tipo: Tipo,
    /// Tipo genérico declarado en la información de depuración o la firma.
    pub declarado: Option<Tipo>,
    /// Resultado intermedio, sin variable en el código original.
    pub temp: bool,
    pub param: Option<u32>,
    pub este: bool,
    /// Se declara con `var`: el tipo exacto lo sabe el compilador.
    pub inferida: bool,
}

/// Tipo de las versiones que contienen con seguridad una referencia conocida.
fn tipos_ref(ir: &Ir, s: &Ssa, mundo: &Mundo, este: &Nom, params: &[Tipo]) -> HashMap<u32, Tipo> {
    let mut t: HashMap<u32, Tipo> = HashMap::new();
    for _ in 0..3 {
        // Una φ vale lo que el más general de sus argumentos, si está claro cuál es.
        for p in s.phis.iter().flatten() {
            let v: Vec<&Tipo> = p.args.iter().filter(|a| **a != p.val).filter_map(|a| t.get(a)).collect();
            if v.is_empty() {
                continue;
            }
            match v.iter().find(|x| v.iter().all(|y| mundo.asignable(y, x) == Some(true))).map(|x| (*x).clone()) {
                Some(x) => t.insert(p.val, x),
                None => t.remove(&p.val),
            };
        }
        for (b, i) in ir.bloques.iter().enumerate().flat_map(|(k, b)| b.insts.iter().map(move |i| (k, i))) {
            let Some(d) = i.dst else { continue };
            let x = match &i.op {
                Op::Excepcion => ir.zonas.iter().find(|z| z.manejador == b).map(|z| Tipo::clase(z.tipos.first().map_or("java/lang/Throwable", |t| t))),
                Op::Mover => t.get(&i.args[0]).cloned(),
                Op::Este => Some(Tipo::clase(este)),
                Op::Param(k) => params.get(*k as usize).cloned(),
                Op::Const(Lit::Cadena(_)) => Some(Tipo::cadena()),
                Op::Const(Lit::Clase(_)) => Some(Tipo::clase("java/lang/Class")),
                Op::NuevoObj(m) => Some(m.clase.clone()),
                Op::NuevoArr(x) | Op::ArrLit(x) | Op::Cast(x) => Some(x.clone()),
                Op::CampoLee(f, _) => Some(f.tipo.clone()),
                Op::Llamar(_, m) => Some(m.tipo.ret.clone()),
                _ => None,
            };
            if let Some(x) = x.filter(|x| x.es_ref()) {
                t.insert(d, x);
            }
        }
    }
    t
}

/// D8 reutiliza el registro de un parámetro para un valor de otro tipo (`x ?: "nada"`, con `x: Int?`). El parámetro no
/// puede cambiar de tipo: lo que se mezcla con ese valor es una copia suya.
pub fn apartar_parametros(ir: &mut Ir, s: &mut Ssa, mundo: &Mundo, este: &Nom, params: &[Tipo]) {
    let mut uf: Vec<u32> = (0..s.valores.len() as u32).collect();
    for p in s.phis.iter().flatten() {
        for a in &p.args {
            let (x, y) = (raiz(&mut uf, p.val), raiz(&mut uf, *a));
            uf[x.max(y) as usize] = x.min(y);
        }
    }
    let mut de_param: HashMap<u32, Vec<(u32, u32)>> = HashMap::new();
    for i in ir.bloques.iter().flat_map(|b| &b.insts) {
        if let (Some(d), Op::Param(k)) = (i.dst, &i.op) {
            if params.get(*k as usize).is_some_and(|t| t.es_ref()) {
                de_param.entry(raiz(&mut uf, d)).or_default().push((d, *k));
            }
        }
    }
    if s.phis.iter().flatten().all(|p| !de_param.contains_key(&raiz(&mut uf, p.val))) {
        return;
    }
    let tipos = tipos_ref(ir, s, mundo, este, params);
    let mut copias: std::collections::BTreeMap<u32, u32> = Default::default();
    for d in ir.bloques.iter().flat_map(|b| &b.insts).filter_map(|i| i.dst) {
        let (Some(t), Some(ps)) = (tipos.get(&d), de_param.get(&raiz(&mut uf, d))) else { continue };
        for (p, k) in ps {
            if d != *p && mundo.asignable(t, &params[*k as usize]) == Some(false) {
                copias.entry(*p).or_insert(0);
            }
        }
    }
    for (p, c) in &mut copias {
        *c = s.valores.len() as u32;
        s.valores.push((ir.ncanon, s.valores[*p as usize].1));
    }
    if copias.is_empty() {
        return;
    }
    s.phis.iter_mut().flatten().flat_map(|p| &mut p.args).for_each(|a| *a = copias.get(a).copied().unwrap_or(*a));
    for b in &mut ir.bloques {
        let mut k = 0;
        while k < b.insts.len() {
            let i = &b.insts[k];
            if let (Some(c), Op::Param(_)) = (i.dst.and_then(|d| copias.get(&d)), &i.op) {
                let n = Inst { dst: Some(*c), op: Op::Mover, args: vec![i.dst.unwrap_or(0)], pos: i.pos };
                // Los parámetros van seguidos al principio.
                let fin = (k + 1..b.insts.len()).find(|j| !matches!(b.insts[*j].op, Op::Param(_))).unwrap_or(b.insts.len());
                b.insts.insert(fin, n);
            }
            k += 1;
        }
    }
}

/// Deshace la SSA: une las versiones enlazadas por φ (y las de una misma variable de depuración).
/// Los registros de `ir` pasan a ser índices de variable.
pub fn a_variables(ir: &mut Ir, s: &Ssa, mundo: &Mundo, este: &Nom, params: &[Tipo]) -> (Vec<Var>, Vec<Option<u32>>) {
    let n = s.valores.len();
    let mut uf: Vec<u32> = (0..n as u32).collect();
    for p in s.phis.iter().flatten() {
        for a in &p.args {
            let (x, y) = (raiz(&mut uf, p.val), raiz(&mut uf, *a));
            uf[x.max(y) as usize] = x.min(y);
        }
    }
    // Variable de depuración vigente en cada definición.
    let mut por_reg: HashMap<Reg, Vec<usize>> = HashMap::new();
    for (i, v) in ir.vars.iter().enumerate() {
        por_reg.entry(v.idx).or_default().push(i);
    }
    let es_phi: std::collections::HashSet<u32> = s.phis.iter().flatten().map(|p| p.val).collect();
    let mut lvt: Vec<Option<usize>> = vec![None; n];
    // Definiciones de Dalvik que son números con seguridad, y si son anchas.
    let mut ajenos: HashMap<u32, bool> = HashMap::new();
    for _ in 0..if ir.dex { 2 } else { 0 } {
        for p in s.phis.iter().flatten() {
            if let Some(a) = p.args.iter().find_map(|a| ajenos.get(a)).copied() {
                ajenos.insert(p.val, a);
            }
        }
        for i in ir.bloques.iter().flat_map(|b| &b.insts) {
            let Some(d) = i.dst else { continue };
            match &i.op {
                Op::Mover => ajenos.get(&i.args[0]).copied().and_then(|a| ajenos.insert(d, a)),
                Op::ConstAmb(v, a) if *v != 0 || *a => ajenos.insert(d, *a),
                Op::Bin(_, t) | Op::Neg(t) | Op::Conv(_, t) => ajenos.insert(d, t.ancho()),
                Op::Param(k) => params.get(*k as usize).filter(|t| t.es_prim()).and_then(|t| ajenos.insert(d, t.ancho())),
                Op::Cmp(..) | Op::Longitud | Op::Es(_) => ajenos.insert(d, false),
                Op::CampoLee(f, _) if f.tipo.es_prim() => ajenos.insert(d, f.tipo.ancho()),
                Op::Llamar(_, m) if m.tipo.ret.es_prim() => ajenos.insert(d, m.tipo.ret.ancho()),
                _ => None,
            };
        }
    }
    let refs = if ir.dex && !ir.vars.is_empty() { tipos_ref(ir, s, mundo, este, params) } else { HashMap::new() };
    let mut primera: HashMap<usize, u32> = HashMap::new();
    for i in 0..n {
        let (r, pos) = s.valores[i];
        if r >= ir.nloc || es_phi.contains(&(i as u32)) {
            continue;
        }
        let Some(k) = por_reg.get(&r).and_then(|v| v.iter().copied().find(|k| ir.vars[*k].ini <= pos && pos < ir.vars[*k].fin)) else { continue };
        // El registro ya se reutiliza para otra cosa aunque la variable siga anotada.
        if ajenos.get(&(i as u32)).is_some_and(|ancho| ir.vars[k].desc.es_ref() || *ancho != ir.vars[k].desc.ancho()) {
            continue;
        }
        if refs.get(&(i as u32)).is_some_and(|t| ir.vars[k].desc.es_prim() || mundo.asignable(t, &ir.vars[k].desc) == Some(false)) {
            continue;
        }
        lvt[i] = Some(k);
        match primera.get(&k) {
            Some(x) => {
                let (x, y) = (raiz(&mut uf, *x), raiz(&mut uf, i as u32));
                uf[x.max(y) as usize] = x.min(y);
            }
            None => {
                primera.insert(k, i as u32);
            }
        }
    }
    let mut ids: HashMap<u32, u32> = HashMap::new();
    let mut vars: Vec<Var> = vec![];
    let mut mapa = vec![0u32; n];
    for i in 0..n {
        let r = raiz(&mut uf, i as u32);
        let id = *ids.entry(r).or_insert_with(|| {
            vars.push(Var { nombre: None, tipo: Tipo::Desc, declarado: None, temp: true, param: None, este: false, inferida: false });
            vars.len() as u32 - 1
        });
        mapa[i] = id;
        let v = &mut vars[id as usize];
        if s.valores[i].0 < ir.nloc && !ir.dex {
            v.temp = false;
        }
        if let Some(k) = lvt[i] {
            if v.nombre.is_none() {
                v.nombre = Some(ir.vars[k].nombre.clone());
                v.tipo = ir.vars[k].desc.clone();
                v.declarado = Some(ir.vars[k].tipo.clone());
                v.temp = false;
            }
        }
    }
    // Con información de depuración, lo que no tiene nombre lo creó el compilador.
    if !ir.vars.is_empty() {
        vars.iter_mut().filter(|v| v.nombre.is_none()).for_each(|v| v.temp = true);
    }
    for b in &mut ir.bloques {
        for i in &mut b.insts {
            i.args.iter_mut().for_each(|a| *a = mapa.get(*a as usize).copied().unwrap_or(0));
            i.dst = i.dst.map(|d| mapa[d as usize]);
            if let (Some(d), Op::Param(k)) = (i.dst, &i.op) {
                vars[d as usize].param = Some(*k);
                vars[d as usize].temp = false;
            }
            if let (Some(d), Op::Este) = (i.dst, &i.op) {
                vars[d as usize].este |= i.pos == 0;
            }
        }
        match &mut b.term {
            Term::Si(_, a, c, _, _) => {
                *a = mapa[*a as usize];
                *c = c.map(|c| mapa[c as usize]);
            }
            Term::Switch(a, _, _) | Term::Ret(Some(a)) | Term::Lanzar(a) => *a = mapa[*a as usize],
            _ => {}
        }
    }
    let zv = s.zona_val.iter().map(|v| v.map(|v| mapa[v as usize])).collect();
    (vars, zv)
}

#[derive(Clone, Debug, PartialEq)]
enum Inf {
    Nada,
    /// Constantes enteras en ese rango.
    K(i32, i32),
    /// Constante de Dalvik sin tipo; `true` si todas son cero.
    Amb(bool),
    AmbAncha,
    Nulo,
    T(Tipo),
}

fn cabe(a: i32, b: i32, t: &Tipo) -> bool {
    let (lo, hi) = match t {
        Tipo::Bool => (0, 1),
        Tipo::Byte => (-128, 127),
        Tipo::Short => (-32768, 32767),
        Tipo::Char => (0, 65535),
        Tipo::Int => (i32::MIN, i32::MAX),
        _ => return false,
    };
    a >= lo && b <= hi
}

fn unir(m: &Mundo, a: &Inf, b: &Inf) -> Option<Inf> {
    use Inf::*;
    Some(match (a, b) {
        (Nada, x) | (x, Nada) => x.clone(),
        (x, y) if x == y => x.clone(),
        (K(a, b), K(c, d)) => K(*a.min(c), *b.max(d)),
        (K(a, b), T(t)) | (T(t), K(a, b)) if t.es_int() => T(if cabe(*a, *b, t) { t.clone() } else { Tipo::Int }),
        (Amb(x), Amb(y)) => Amb(*x && *y),
        (Amb(true), Nulo) | (Nulo, Amb(true)) => Nulo,
        (Amb(_), K(a, b)) | (K(a, b), Amb(_)) => K((*a).min(0), (*b).max(1)),
        (Amb(z), T(t)) | (T(t), Amb(z)) if t.es_int() || *t == Tipo::Float || *z && t.es_ref() => T(t.clone()),
        (AmbAncha, T(t)) | (T(t), AmbAncha) if t.ancho() => T(t.clone()),
        (Nulo, T(t)) | (T(t), Nulo) if t.es_ref() => T(t.clone()),
        (T(x), T(y)) if x.es_int() && y.es_int() => T(match (x, y) {
            (Tipo::Byte, Tipo::Short) | (Tipo::Short, Tipo::Byte) => Tipo::Short,
            _ => Tipo::Int,
        }),
        (T(x), T(y)) if x.es_ref() && y.es_ref() => T(m.union(x, y)),
        _ => return None,
    })
}

/// Lo que un uso exige de cada argumento.
fn demandas(i: &Inst, tipos: &[Inf], met_ret: &Tipo, f: &mut dyn FnMut(u32, Tipo)) {
    let _ = met_ret;
    let t = |r: u32| match &tipos[r as usize] {
        Inf::T(t) => Some(t.clone()),
        _ => None,
    };
    match &i.op {
        Op::Mover => {
            if let Some(x) = i.dst.and_then(t) {
                f(i.args[0], x);
            }
        }
        Op::Bin(o, ti) => {
            if matches!(o, OpBin::Y | OpBin::O | OpBin::Xor) && *ti == Tipo::Int {
                if i.args.iter().any(|a| t(*a) == Some(Tipo::Bool)) {
                    i.args.iter().for_each(|a| f(*a, Tipo::Bool));
                    return;
                }
            }
            f(i.args[0], ti.clone());
            f(i.args[1], if matches!(o, OpBin::Shl | OpBin::Shr | OpBin::Ushr) { Tipo::Int } else { ti.clone() });
        }
        Op::Neg(x) | Op::Conv(x, _) => f(i.args[0], x.clone()),
        Op::Cmp(x, _) => i.args.iter().for_each(|a| f(*a, x.clone())),
        Op::ArrLee(_) => f(i.args[1], Tipo::Int),
        Op::ArrEsc(e) => {
            f(i.args[1], Tipo::Int);
            match (t(i.args[0]).and_then(|t| t.elem().cloned()), e) {
                (Some(e), _) => f(i.args[2], e),
                (None, Some(e)) => f(i.args[2], e.clone()),
                _ => f(i.args[2], Tipo::objeto()),
            }
        }
        Op::CampoLee(c, false) => f(i.args[0], Tipo::clase(&c.clase)),
        Op::CampoEsc(c, est) => {
            if !est {
                f(i.args[0], Tipo::clase(&c.clase));
            }
            if let Some(v) = i.args.last() {
                f(*v, c.tipo.clone());
            }
        }
        Op::Llamar(k, m) => {
            let s = if *k == KLl::Estatica { 0 } else { 1 };
            if s == 1 {
                f(i.args[0], m.clase.clone());
            }
            m.tipo.args.iter().zip(&i.args[s..]).for_each(|(t, a)| f(*a, t.clone()));
        }
        Op::NuevoObj(m) => m.tipo.args.iter().zip(&i.args).for_each(|(t, a)| f(*a, t.clone())),
        Op::Din(d) => {
            if let Some(t) = metodo_desc(&d.desc) {
                t.args.iter().zip(&i.args).for_each(|(t, a)| f(*a, t.clone()));
            }
        }
        Op::NuevoArr(_) => i.args.iter().for_each(|a| f(*a, Tipo::Int)),
        Op::ArrLit(t) => {
            if let Some(e) = t.elem() {
                i.args.iter().for_each(|a| f(*a, e.clone()));
            }
        }
        Op::MonEnt | Op::MonSal => f(i.args[0], Tipo::objeto()),
        _ => {}
    }
}

/// Asigna un tipo (sin genéricos) a cada variable.
pub fn tipar(ir: &Ir, vars: &mut [Var], m: &Metodo, clase: &str, mundo: &Mundo) -> Result<(), String> {
    let n = vars.len();
    let fijo: Vec<bool> = vars.iter().map(|v| v.tipo != Tipo::Desc).collect();
    let mut semilla: Vec<Option<Tipo>> = vars.iter().map(|v| if v.tipo != Tipo::Desc { Some(v.tipo.clone()) } else { None }).collect();
    let mut capt: HashMap<usize, Tipo> = HashMap::new();
    for z in &ir.zonas {
        let t = z.tipos.iter().map(|t| Tipo::clase(t)).reduce(|a, b| mundo.union(&a, &b)).unwrap_or_else(|| Tipo::clase("java/lang/Throwable"));
        let t = if t.es_objeto() { Tipo::clase("java/lang/Throwable") } else { t };
        capt.entry(z.manejador).and_modify(|x| *x = mundo.union(x, &t)).or_insert(t);
    }
    let mut tipos: Vec<Inf> = vec![];
    for ronda in 0..8 {
        tipos = semilla.iter().map(|s| s.clone().map(Inf::T).unwrap_or(Inf::Nada)).collect();
        for vuelta in 0..60 {
            let mut cambio = false;
            for (bi, b) in ir.bloques.iter().enumerate() {
                for i in &b.insts {
                    let Some(d) = i.dst else { continue };
                    if semilla[d as usize].is_some() {
                        continue;
                    }
                    let a = |k: usize| &tipos[i.args[k] as usize];
                    let t = match &i.op {
                        Op::Indef => continue,
                        Op::Const(l) => match l {
                            Lit::Nulo => Inf::Nulo,
                            Lit::Int(v) => Inf::K(*v, *v),
                            Lit::Bool(_) => Inf::T(Tipo::Bool),
                            Lit::Char(_) => Inf::T(Tipo::Char),
                            Lit::Long(_) => Inf::T(Tipo::Long),
                            Lit::Float(_) => Inf::T(Tipo::Float),
                            Lit::Double(_) => Inf::T(Tipo::Double),
                            Lit::Cadena(_) => Inf::T(Tipo::cadena()),
                            Lit::Clase(_) => Inf::T(Tipo::clase("java/lang/Class")),
                        },
                        Op::ConstAmb(v, false) => Inf::Amb(*v == 0),
                        Op::ConstAmb(_, true) => Inf::AmbAncha,
                        Op::Este => Inf::T(Tipo::clase(clase)),
                        Op::Param(k) => Inf::T(m.tipo.args.get(*k as usize).cloned().unwrap_or(Tipo::Desc)),
                        Op::Excepcion => Inf::T(capt.get(&bi).cloned().unwrap_or_else(|| Tipo::clase("java/lang/Throwable"))),
                        Op::Mover => a(0).clone(),
                        Op::Bin(o, t) => {
                            if matches!(o, OpBin::Y | OpBin::O | OpBin::Xor) && *t == Tipo::Int {
                                let es = |x: &Inf| matches!(x, Inf::T(Tipo::Bool));
                                let puede = |x: &Inf| es(x) || matches!(x, Inf::K(0, 0) | Inf::K(0, 1) | Inf::K(1, 1) | Inf::Nada | Inf::Amb(_));
                                if (es(a(0)) || es(a(1))) && puede(a(0)) && puede(a(1)) {
                                    Inf::T(Tipo::Bool)
                                } else if *a(0) == Inf::Nada || *a(1) == Inf::Nada {
                                    Inf::Nada
                                } else {
                                    Inf::T(Tipo::Int)
                                }
                            } else {
                                Inf::T(t.clone())
                            }
                        }
                        Op::Neg(t) | Op::Conv(_, t) => Inf::T(t.clone()),
                        Op::Cmp(..) | Op::Longitud => Inf::T(Tipo::Int),
                        Op::ArrLee(e) => match (a(0), e) {
                            (Inf::T(Tipo::Arreglo(x)), None) => Inf::T((**x).clone()),
                            (Inf::T(Tipo::Arreglo(x)), Some(Tipo::Byte)) => Inf::T((**x).clone()),
                            (_, Some(e)) => Inf::T(e.clone()),
                            (Inf::Nada, None) => Inf::Nada,
                            (Inf::Nulo | Inf::Amb(_), None) => Inf::Nulo,
                            _ => Inf::T(Tipo::objeto()),
                        },
                        Op::CampoLee(c, _) => Inf::T(c.tipo.clone()),
                        Op::Llamar(_, m) => {
                            // clone() de un arreglo conserva el tipo.
                            if &*m.nombre == "clone" && matches!(m.clase, Tipo::Arreglo(_)) { Inf::T(m.tipo.ret.clone()) } else { Inf::T(m.tipo.ret.clone()) }
                        }
                        Op::NuevoObj(m) => Inf::T(m.clase.clone()),
                        Op::Din(x) => Inf::T(metodo_desc(&x.desc).map(|d| d.ret).unwrap_or(Tipo::Desc)),
                        Op::ConstDin(x) => Inf::T(tipo_desc(&x.desc).unwrap_or(Tipo::Desc)),
                        Op::ConstAsa(Constante::TipoMetodo(_)) => Inf::T(Tipo::clase("java/lang/invoke/MethodType")),
                        Op::ConstAsa(_) => Inf::T(Tipo::clase("java/lang/invoke/MethodHandle")),
                        Op::NuevoArr(t) | Op::ArrLit(t) | Op::Cast(t) => Inf::T(t.clone()),
                        Op::Es(_) => Inf::T(Tipo::Bool),
                        Op::ArrEsc(_) | Op::CampoEsc(..) | Op::ArrDatos(_) | Op::MonEnt | Op::MonSal => Inf::Nada,
                    };
                    let nuevo = unir(mundo, &tipos[d as usize], &t).ok_or_else(|| format!("tipos incompatibles en un registro: {:?} y {:?}", tipos[d as usize], t))?;
                    if nuevo != tipos[d as usize] {
                        tipos[d as usize] = nuevo;
                        cambio = true;
                    }
                }
            }
            if !cambio || vuelta == 59 {
                break;
            }
        }
        // Constantes sin tipo propio: deciden los usos.
        let mut dem: Vec<Vec<Tipo>> = vec![vec![]; n];
        let mut pedir = |r: u32, t: Tipo| {
            let v = &mut dem[r as usize];
            if v.len() < 12 && !v.contains(&t) {
                v.push(t);
            }
        };
        for b in &ir.bloques {
            for i in &b.insts {
                demandas(i, &tipos, &m.tipo.ret, &mut pedir);
            }
            match &b.term {
                Term::Ret(Some(r)) => pedir(*r, m.tipo.ret.clone()),
                Term::Lanzar(r) => pedir(*r, Tipo::clase("java/lang/Throwable")),
                Term::Switch(r, _, _) => pedir(*r, Tipo::Int),
                Term::Si(_, a, Some(c), _, _) => {
                    if let Inf::T(t) = &tipos[*c as usize] {
                        pedir(*a, t.clone());
                    }
                    if let Inf::T(t) = &tipos[*a as usize] {
                        pedir(*c, t.clone());
                    }
                }
                _ => {}
            }
        }
        let mut cambio = false;
        for v in 0..n {
            if semilla[v].is_some() {
                continue;
            }
            let d = &dem[v];
            let elegido = match &tipos[v] {
                Inf::K(a, b) => {
                    if d.contains(&Tipo::Int) {
                        None
                    } else {
                        [Tipo::Bool, Tipo::Char, Tipo::Byte, Tipo::Short].into_iter().find(|t| d.contains(t) && cabe(*a, *b, t))
                    }
                }
                Inf::Amb(cero) => {
                    if *cero && d.iter().any(|t| t.es_ref()) {
                        d.iter().find(|t| t.es_ref()).cloned()
                    } else {
                        [Tipo::Float, Tipo::Bool, Tipo::Char, Tipo::Byte, Tipo::Short, Tipo::Int].into_iter().find(|t| d.contains(t)).or(if ronda > 2 { Some(Tipo::Int) } else { None })
                    }
                }
                Inf::AmbAncha => [Tipo::Double, Tipo::Long].into_iter().find(|t| d.contains(t)).or(if ronda > 2 { Some(Tipo::Long) } else { None }),
                _ => None,
            };
            if let Some(t) = elegido {
                semilla[v] = Some(t);
                cambio = true;
            }
        }
        if !cambio && ronda > 2 || !cambio && !tipos.iter().any(|t| matches!(t, Inf::Amb(_) | Inf::AmbAncha)) {
            // Uniones demasiado generales: si un uso pide un tipo que todas las definiciones cumplen, se elige ese.
            let mut defs: HashMap<u32, Vec<Tipo>> = HashMap::new();
            for i in ir.bloques.iter().flat_map(|b| &b.insts) {
                let Some(d) = i.dst else { continue };
                if fijo[d as usize] {
                    continue;
                }
                let t = match &i.op {
                    Op::Mover => match &tipos[i.args[0] as usize] {
                        Inf::T(t) => t.clone(),
                        _ => continue,
                    },
                    Op::NuevoObj(m) => m.clase.clone(),
                    Op::Llamar(_, m) => m.tipo.ret.clone(),
                    Op::CampoLee(c, _) => c.tipo.clone(),
                    Op::Cast(t) => t.clone(),
                    _ => continue,
                };
                let v = defs.entry(d).or_default();
                if !v.contains(&t) {
                    v.push(t);
                }
            }
            for (v, ds) in defs {
                let Inf::T(t) = &tipos[v as usize] else { continue };
                if ds.len() < 2 || !t.es_ref() {
                    continue;
                }
                let mut mejor: Option<Tipo> = None;
                for x in dem[v as usize].iter().filter(|x| x.es_ref() && mundo.asignable(t, x) != Some(true)) {
                    if ds.iter().all(|d| mundo.asignable(d, x) == Some(true)) && mejor.as_ref().is_none_or(|m| mundo.asignable(x, m) == Some(true)) {
                        mejor = Some(x.clone());
                    }
                }
                if let Some(x) = mejor {
                    tipos[v as usize] = Inf::T(x);
                }
            }
            break;
        }
    }
    for (v, t) in vars.iter_mut().zip(tipos) {
        v.tipo = match t {
            Inf::T(t) => t,
            Inf::K(..) | Inf::Amb(_) => Tipo::Int,
            Inf::AmbAncha => Tipo::Long,
            Inf::Nulo => Tipo::objeto(),
            Inf::Nada => Tipo::objeto(),
        };
    }
    Ok(())
}
