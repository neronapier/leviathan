//! Forma SSA de las variables locales: dominadores, φ en la frontera de dominancia y renombrado.
//! Las versiones unidas por φ forman una red; cada red pasa a ser una variable independiente.

use crate::ir::*;
use crate::modulo::Modulo;
use crate::tipos::Tipo;

/// Dominadores inmediatos (Cooper, Harvey y Kennedy). `idom[raíz] == raíz`; inalcanzable = `u32::MAX`.
pub fn dominadores(n: usize, raiz: N, sucs: &[Vec<N>]) -> (Vec<N>, Vec<N>) {
    let rpo = rpo(n, raiz, sucs);
    let mut orden = vec![u32::MAX; n];
    for (i, b) in rpo.iter().enumerate() {
        orden[*b as usize] = i as u32;
    }
    let mut preds: Vec<Vec<N>> = vec![vec![]; n];
    for b in &rpo {
        for s in &sucs[*b as usize] {
            preds[*s as usize].push(*b);
        }
    }
    let mut idom = vec![u32::MAX; n];
    idom[raiz as usize] = raiz;
    let mut cambio = true;
    while cambio {
        cambio = false;
        for b in &rpo[1..] {
            let mut nuevo = u32::MAX;
            for &p in &preds[*b as usize] {
                if idom[p as usize] == u32::MAX {
                    continue;
                }
                if nuevo == u32::MAX {
                    nuevo = p;
                    continue;
                }
                let (mut x, mut y) = (p, nuevo);
                while x != y {
                    while orden[x as usize] > orden[y as usize] {
                        x = idom[x as usize];
                    }
                    while orden[y as usize] > orden[x as usize] {
                        y = idom[y as usize];
                    }
                }
                nuevo = x;
            }
            if idom[*b as usize] != nuevo {
                idom[*b as usize] = nuevo;
                cambio = true;
            }
        }
    }
    (idom, rpo)
}

pub fn rpo(n: usize, raiz: N, sucs: &[Vec<N>]) -> Vec<N> {
    let mut visto = vec![false; n];
    let mut post = Vec::new();
    let mut pila = vec![(raiz, 0usize)];
    visto[raiz as usize] = true;
    while let Some((x, i)) = pila.last_mut() {
        if let Some(s) = sucs[*x as usize].get(*i) {
            *i += 1;
            if !std::mem::replace(&mut visto[*s as usize], true) {
                pila.push((*s, 0));
            }
        } else {
            post.push(*x);
            pila.pop();
        }
    }
    post.reverse();
    post
}

/// Sucesores contando las aristas de excepción y la salida de los `finally`.
pub fn sucesores_totales(f: &Func) -> Vec<Vec<N>> {
    let mut salidas: Vec<Vec<N>> = vec![vec![]; f.intentos.len()];
    for b in f.bloques.iter().filter(|b| b.vivo) {
        for s in b.term.sucesores() {
            let rs = f.bloques[s as usize].region;
            let mut r = b.region;
            while r != 0 && !f.dentro(rs, r) {
                if let ClaseRegion::Try(i) = f.regiones[r as usize].clase {
                    if !salidas[i as usize].contains(&s) {
                        salidas[i as usize].push(s);
                    }
                }
                r = f.regiones[r as usize].padre;
            }
        }
    }
    let con_filtro: std::collections::HashSet<N> = f.intentos.iter().flat_map(|i| &i.mans).filter(|m| m.filtro.is_some()).map(|m| f.regiones[m.region as usize].entrada).collect();
    let mut mans: Vec<Vec<N>> = Vec::with_capacity(f.regiones.len());
    for r in 0..f.regiones.len() {
        let mut v = f.manejadores_de(r as u32);
        // A un manejador con filtro solo se llega desde el propio filtro.
        v.retain(|e| !con_filtro.contains(e));
        mans.push(v);
    }
    f.bloques
        .iter()
        .map(|b| {
            if !b.vivo {
                return vec![];
            }
            let mut v = b.term.sucesores();
            v.extend(&mans[b.region as usize]);
            if let (Term::FinFiltro(_), ClaseRegion::Filtro(i, j)) = (&b.term, f.regiones[b.region as usize].clase) {
                v.push(f.regiones[f.intentos[i as usize].mans[j as usize].region as usize].entrada);
            }
            if matches!(b.term, Term::FinFinally) {
                let mut r = b.region;
                while r != 0 {
                    if let ClaseRegion::Man(i, _) = f.regiones[r as usize].clase {
                        v.extend(&salidas[i as usize]);
                        break;
                    }
                    r = f.regiones[r as usize].padre;
                }
            }
            v
        })
        .collect()
}

fn raiz(g: &mut [u32], mut x: u32) -> u32 {
    while g[x as usize] != x {
        g[x as usize] = g[g[x as usize] as usize];
        x = g[x as usize];
    }
    x
}

/// Marca las variables cuya dirección puede sobrevivir a la expresión que la toma. Una llamada que no
/// devuelve ni guarda referencias solo lee o modifica la variable en su sitio.
fn escapes(m: &Modulo, e: &Expr, a_salvo: bool, dirs: &mut [bool]) {
    let por_ref = |t: &Tipo| m.info(t).is_some_and(|i| i.por_ref);
    match &e.k {
        K::DirVar(v) => dirs[*v as usize] |= !a_salvo,
        K::Campo(Some(o), _) => escapes(m, o, true, dirs),
        K::DirCampo(Some(o), _) => escapes(m, o, a_salvo, dirs),
        K::Llamar { m: mm, args, .. } | K::Prop { m: mm, args, .. } | K::Nuevo(mm, args) => {
            let guarda = |t: &Tipo| t.es_ref() || por_ref(t);
            let ret = if &*mm.nombre == ".ctor" { &mm.decl } else { &mm.ret };
            let ok = !guarda(ret) && !(mm.con_this() && por_ref(&mm.decl)) && !mm.params.iter().any(|p| p.limpio().apuntado().is_some_and(por_ref));
            args.iter().for_each(|a| escapes(m, a, ok, dirs));
        }
        K::Lambda(l) => recorrer_exprs(&l.cuerpo, &mut |x| {
            if let K::DirVar(v) = x.k {
                dirs[v as usize] = true
            }
        }),
        _ => e.cada_hijo(&mut |h| escapes(m, h, false, dirs)),
    }
}

/// Separa cada local (y ranura de pila) en redes SSA independientes.
pub fn separar(m: &Modulo, f: &mut Func) {
    let nb = f.bloques.len();
    let nv = f.vars.len();
    let mut cand: Vec<bool> = f.vars.iter().map(|v| matches!(v.clase, ClaseVar::Local(_) | ClaseVar::Pila | ClaseVar::Captada) && !v.dir && !v.fijada).collect();
    let mut dirs = vec![false; nv];
    f.cada_expr(&mut |e| escapes(m, e, false, &mut dirs));
    for v in 0..nv {
        if dirs[v] {
            f.vars[v].dir = true;
            cand[v] = false;
        }
    }
    let mut defs: Vec<Vec<N>> = vec![vec![]; nv];
    let mut n_defs = vec![0u32; nv];
    let mut def_try: std::collections::HashSet<(V, u32)> = Default::default();
    let ancestros: Vec<Vec<ClaseRegion>> = (0..f.regiones.len())
        .map(|r| {
            let mut v = vec![];
            let mut r = r as u32;
            while r != 0 {
                v.push(f.regiones[r as usize].clase);
                r = f.regiones[r as usize].padre;
            }
            v
        })
        .collect();
    for (i, b) in f.bloques.iter().enumerate().filter(|b| b.1.vivo) {
        let anc = &ancestros[b.region as usize];
        let mut mencion = |e: &Expr, defs: &mut Vec<Vec<N>>| {
            e.recorrer(&mut |x| {
                if let K::Asig(l, _) = &x.k {
                    if let K::Var(v) = l.k {
                        n_defs[v as usize] += 1;
                        if defs[v as usize].last() != Some(&(i as N)) {
                            defs[v as usize].push(i as N);
                        }
                        for a in anc {
                            if let ClaseRegion::Try(t) = a {
                                def_try.insert((v, *t));
                            }
                        }
                    }
                }
            });
        };
        for s in &b.sents {
            cada_expr(s, &mut |e| mencion(e, &mut defs));
        }
        if let Some(e) = b.term.expr() {
            mencion(e, &mut defs);
        }
    }
    // Temporales de una sola definición: ya están en SSA.
    for v in 0..nv {
        if f.vars[v].clase == ClaseVar::Pila && n_defs[v] <= 1 {
            cand[v] = false;
        }
    }
    let lista: Vec<V> = (0..nv as V).filter(|v| cand[*v as usize]).collect();
    if lista.is_empty() || lista.len().saturating_mul(nb) > 400_000_000 {
        return;
    }
    let mut num = vec![u32::MAX; nv];
    for (i, v) in lista.iter().enumerate() {
        num[*v as usize] = i as u32;
    }
    let sucs = sucesores_totales(f);
    let (idom, orden) = dominadores(nb, 0, &sucs);

    // Viveza (para φ podadas).
    let pal = lista.len().div_ceil(64);
    let mut usa = vec![0u64; pal * nb];
    let mut mata = vec![0u64; pal * nb];
    for &b in &orden {
        let base = b as usize * pal;
        let bl = &f.bloques[b as usize];
        let mut ver = |e: &Expr| {
            let (destino, resto) = match &e.k {
                K::Asig(l, r) if l.es_var().is_some() => (l.es_var(), &**r),
                _ => (None, e),
            };
            resto.recorrer(&mut |x| {
                if let K::Var(v) | K::DirVar(v) = x.k {
                    let i = num[v as usize];
                    if i != u32::MAX && mata[base + i as usize / 64] >> (i % 64) & 1 == 0 {
                        usa[base + i as usize / 64] |= 1 << (i % 64);
                    }
                }
            });
            if let Some(v) = destino {
                let i = num[v as usize];
                if i != u32::MAX {
                    mata[base + i as usize / 64] |= 1 << (i % 64);
                }
            }
        };
        bl.sents.iter().for_each(|s| cada_expr(s, &mut ver));
        if let Some(e) = bl.term.expr() {
            ver(e);
        }
    }
    let mut viva = usa.clone();
    let mut cambio = true;
    while cambio {
        cambio = false;
        for &b in orden.iter().rev() {
            for p in 0..pal {
                let mut s = 0;
                for x in &sucs[b as usize] {
                    s |= viva[*x as usize * pal + p];
                }
                let i = b as usize * pal + p;
                let n = usa[i] | (s & !mata[i]);
                if n != viva[i] {
                    viva[i] = n;
                    cambio = true;
                }
            }
        }
    }

    // Definidas en un cuerpo protegido y vivas al entrar en su manejador: la excepción puede llegar tras
    // cualquiera de sus definiciones, así que no se separan.
    for (v, i) in &def_try {
        let n = num[*v as usize] as usize;
        if n == u32::MAX as usize {
            continue;
        }
        let it = &f.intentos[*i as usize];
        let entra = it.mans.iter().flat_map(|m| m.filtro.into_iter().chain([m.region])).any(|r| {
            let e = f.regiones[r as usize].entrada as usize;
            viva[e * pal + n / 64] >> (n % 64) & 1 == 1
        });
        if entra {
            num[*v as usize] = u32::MAX;
        }
    }

    // Fronteras de dominancia y colocación de φ.
    let mut front: Vec<Vec<N>> = vec![vec![]; nb];
    let mut n_preds = vec![0u32; nb];
    for &b in &orden {
        for s in &sucs[b as usize] {
            n_preds[*s as usize] += 1;
        }
    }
    for &b in &orden {
        for &s in &sucs[b as usize] {
            if n_preds[s as usize] < 2 && s != 0 {
                continue;
            }
            let mut x = b;
            while x != idom[s as usize] || (s == 0 && x == 0) {
                if !front[x as usize].contains(&s) {
                    front[x as usize].push(s);
                }
                if x == idom[x as usize] {
                    break;
                }
                x = idom[x as usize];
            }
        }
    }
    // Identificadores: 0..lista = valor inicial de cada variable; luego φ y definiciones.
    let mut ids: Vec<u32> = lista.iter().map(|v| *v).collect(); // variable original de cada versión
    let mut phi: Vec<Vec<(u32, u32)>> = vec![vec![]; nb]; // (índice de variable, versión)
    let mut puesto = vec![u32::MAX; nb];
    for (i, v) in lista.iter().enumerate() {
        if num[*v as usize] == u32::MAX {
            continue;
        }
        let mut cola = defs[*v as usize].clone();
        while let Some(b) = cola.pop() {
            for &d in &front[b as usize] {
                if puesto[d as usize] == i as u32 || viva[d as usize * pal + i / 64] >> (i % 64) & 1 == 0 {
                    continue;
                }
                puesto[d as usize] = i as u32;
                phi[d as usize].push((i as u32, ids.len() as u32));
                ids.push(*v);
                cola.push(d);
            }
        }
    }
    // Renombrado por el árbol de dominadores. Las versiones se escriben como variables nv + id.
    let mut hijos: Vec<Vec<N>> = vec![vec![]; nb];
    for &b in &orden[1..] {
        hijos[idom[b as usize] as usize].push(b);
    }
    let mut pilas: Vec<Vec<u32>> = (0..lista.len() as u32).map(|i| vec![i]).collect();
    let mut union_: Vec<(u32, u32)> = Vec::new();
    enum A {
        Entra(N),
        Sale(Vec<u32>),
    }
    let base = nv as u32;
    let mut trabajo = vec![A::Entra(0)];
    while let Some(a) = trabajo.pop() {
        let b = match a {
            A::Sale(v) => {
                for i in v {
                    pilas[i as usize].pop();
                }
                continue;
            }
            A::Entra(b) => b,
        };
        let mut apiladas = Vec::new();
        for (i, id) in &phi[b as usize] {
            pilas[*i as usize].push(*id);
            apiladas.push(*i);
        }
        let bl = &mut f.bloques[b as usize];
        let mut ver = |e: &mut Expr| {
            fn leer(e: &mut Expr, num: &[u32], pilas: &[Vec<u32>], base: u32) {
                e.recorrer_mut(&mut |x| {
                    if let K::Var(v) | K::DirVar(v) = &mut x.k {
                        if let Some(&i) = num.get(*v as usize) {
                            if i != u32::MAX {
                                *v = base + pilas[i as usize].last().copied().unwrap_or(i);
                            }
                        }
                    }
                });
            }
            if let K::Asig(l, r) = &mut e.k {
                if let K::Var(v) = &mut l.k {
                    leer(r, &num, &pilas, base);
                    let i = num[*v as usize];
                    if i != u32::MAX {
                        let id = ids.len() as u32;
                        ids.push(*v);
                        pilas[i as usize].push(id);
                        apiladas.push(i);
                        *v = base + id;
                    }
                    return;
                }
            }
            leer(e, &num, &pilas, base);
        };
        for s in &mut bl.sents {
            cada_expr_mut(s, &mut ver);
        }
        if let Some(e) = bl.term.expr_mut() {
            ver(e);
        }
        for s in &sucs[b as usize] {
            for (i, id) in &phi[*s as usize] {
                union_.push((*id, *pilas[*i as usize].last().unwrap()));
            }
        }
        trabajo.push(A::Sale(apiladas));
        for h in hijos[b as usize].iter().rev() {
            trabajo.push(A::Entra(*h));
        }
    }
    let mut g: Vec<u32> = (0..ids.len() as u32).collect();
    for (a, c) in union_ {
        let (x, y) = (raiz(&mut g, a), raiz(&mut g, c));
        // La raíz es la versión menor, para que el resultado no dependa del orden.
        if x < y { g[y as usize] = x } else { g[x as usize] = y }
    }
    // Cada red usada recibe una variable; la primera conserva la original.
    let mut asignada = vec![u32::MAX; ids.len()];
    let mut tomada = vec![false; nv];
    let mut con_inicio = vec![false; ids.len()];
    for i in 0..lista.len() as u32 {
        con_inicio[raiz(&mut g, i) as usize] = true;
    }
    let mut vars = std::mem::take(&mut f.vars);
    for b in &mut f.bloques {
        let mut ver = |e: &mut Expr| {
            e.recorrer_mut(&mut |x| {
                if let K::Var(v) | K::DirVar(v) = &mut x.k {
                    if *v >= base {
                        let r = raiz(&mut g, *v - base) as usize;
                        if asignada[r] == u32::MAX {
                            let orig = ids[r] as usize;
                            asignada[r] = if std::mem::replace(&mut tomada[orig], true) {
                                let mut c = vars[orig].clone();
                                c.ini = con_inicio[r];
                                vars.push(c);
                                vars.len() as u32 - 1
                            } else {
                                vars[orig].ini = con_inicio[r];
                                orig as u32
                            };
                        }
                        *v = asignada[r];
                    }
                }
            })
        };
        b.sents.iter_mut().for_each(|s| cada_expr_mut(s, &mut ver));
        if let Some(e) = b.term.expr_mut() {
            ver(e);
        }
    }
    f.vars = vars;
}
