//! Lambdas, clausuras y funciones locales a partir de las clases que genera el compilador.

use crate::importar::Ctx;
use crate::ir::*;
use crate::metodo::{Global, cuerpo_arbol};
use crate::modulo::{Modulo, RefMetodo};
use crate::tipos::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Lo que impide convertir: se deja en su forma compilada y se vuelve a intentar.
enum Rechazo {
    Tipo(u32),
    Metodo(u32),
}

type R<T> = Result<T, Rechazo>;

pub fn es_clausura(ti: &Tipo) -> Option<u32> {
    let n = ti.apuntado().unwrap_or(ti).nom()?;
    (n.def != 0 && (n.nombre.starts_with("<>c__DisplayClass") || n.nombre.starts_with("_Closure$__"))).then_some(n.def)
}

fn nombre_local(n: &str) -> Option<&str> {
    let i = n.find(">g__")?;
    n[i + 4..].split('|').next().filter(|s| !s.is_empty())
}
fn es_lambda(n: &str) -> bool {
    n.contains(">b__") || n.starts_with("_Lambda$__")
}

struct Conv<'g, 'x, 'a> {
    g: &'g Global<'x, 'a>,
    vars: Vec<Var>,
    notas: Vec<String>,
    tipos: &'g HashSet<u32>,
    metodos: &'g HashSet<u32>,
    locales: Vec<Local>,
    veces: HashMap<u32, u32>,
    etq: N,
    enlazados: HashMap<(V, u32), Expr>,
    fallo: Option<Rechazo>,
    total: usize,
}

struct Local {
    f: FuncLocal,
    /// Clausuras que recibe: receptor y parámetros finales por referencia.
    recibe: Vec<Expr>,
    gen_args: Vec<Tipo>,
    r: Arc<RefMetodo>,
}

/// ¿Menciona el árbol algo que convertir?
fn hay(m: &Modulo, v: &[Sent]) -> bool {
    let mut r = false;
    recorrer_exprs(v, &mut |e| {
        r |= match &e.k {
            K::DirFunc(x, _) | K::Llamar { m: x, .. } => x.def != 0 && x.nombre.contains("__"),
            _ => false,
        }
    });
    let _ = m;
    r
}

pub fn convertir(g: &Global, f: &mut Func, v: &mut Vec<Sent>) {
    if !hay(g.m, v) {
        return;
    }
    let (mut tipos, mut metodos) = (HashSet::new(), HashSet::new());
    for _ in 0..12 {
        let mut c = Conv {
            g,
            vars: f.vars.clone(),
            notas: vec![],
            tipos: &tipos,
            metodos: &metodos,
            locales: vec![],
            veces: HashMap::new(),
            etq: 0,
            enlazados: HashMap::new(),
            fallo: None,
            total: 0,
        };
        let mut w = v.clone();
        match c.todo(&mut w) {
            Ok(()) => {
                f.vars = c.vars;
                f.notas.extend(c.notas);
                *v = w;
                return;
            }
            Err(Rechazo::Tipo(d)) => {
                tipos.insert(d);
            }
            Err(Rechazo::Metodo(d)) => {
                metodos.insert(d);
            }
        }
    }
}

/// Definiciones de cada variable (asignaciones completas).
fn definiciones(v: &[Sent], n: usize) -> Vec<u32> {
    let mut d = vec![0; n];
    recorrer_exprs(v, &mut |e| match &e.k {
        K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) => {
            if let K::Var(v) = l.k {
                d[v as usize] += 1
            }
        }
        _ => {}
    });
    d
}

/// Campo de una variable de clausura: (variable, fila del campo).
fn campo_de(e: &Expr) -> Option<(V, u32)> {
    match &e.k {
        K::Campo(Some(o), f) | K::DirCampo(Some(o), f) => match o.k {
            K::Var(c) | K::DirVar(c) if f.def != 0 => Some((c, f.def)),
            _ => None,
        },
        _ => None,
    }
}

impl Conv<'_, '_, '_> {
    fn todo(&mut self, v: &mut Vec<Sent>) -> R<()> {
        cada_etiqueta_mut(v, &mut |n| self.etq = self.etq.max(*n + 1));
        for vuelta in 0.. {
            let mut raices = self.raices(v);
            let defs = {
                let mut d = vec![0; self.vars.len()];
                for r in &raices {
                    definiciones(r, self.vars.len()).iter().enumerate().for_each(|(i, x)| d[i] += x);
                }
                d
            };
            let a = self.enlaces(&mut raices, &defs);
            let mut b = false;
            for r in &mut raices {
                b |= self.incorporar(r, &defs);
            }
            self.guardar(v, raices);
            if let Some(e) = self.fallo.take() {
                return Err(e);
            }
            if !a && !b {
                break;
            }
            if vuelta > 200 {
                return Err(Rechazo::Tipo(0));
            }
        }
        self.colocar_locales(v)?;
        self.escalares(v)
    }

    /// El cuerpo principal y los de las funciones locales, sacados de su sitio.
    fn raices(&mut self, v: &mut Vec<Sent>) -> Vec<Vec<Sent>> {
        let mut r = vec![std::mem::take(v)];
        r.extend(self.locales.iter_mut().map(|l| std::mem::take(&mut l.f.lambda.cuerpo)));
        r
    }
    fn guardar(&mut self, v: &mut Vec<Sent>, r: Vec<Vec<Sent>>) {
        let mut it = r.into_iter();
        *v = it.next().unwrap_or_default();
        for (l, c) in self.locales.iter_mut().zip(it) {
            // Las recién creadas ya llevan su cuerpo.
            l.f.lambda.cuerpo = c;
        }
    }

    /// Campos de clausura que solo guardan `this` u otra clausura: se sustituyen por ella.
    fn enlaces(&mut self, raices: &mut [Vec<Sent>], defs: &[u32]) -> bool {
        let mut asig: HashMap<(V, u32), Option<Expr>> = HashMap::new();
        for r in raices.iter() {
            recorrer_exprs(r, &mut |e| match &e.k {
                K::Asig(l, x) => {
                    if let (K::Campo(..), Some(k)) = (&l.k, campo_de(l)) {
                        if es_clausura(&self.vars[k.0 as usize].t).is_none() {
                            return;
                        }
                        let fija = x.es_var().filter(|v| {
                            let y = &self.vars[*v as usize];
                            y.clase == ClaseVar::This || (es_clausura(&y.t).is_some() && !y.t.es_ref() && defs[*v as usize] == 1 && self.g.m.es_valor(&y.t) == Some(false))
                        });
                        let val = fija.map(|_| (**x).clone());
                        asig.entry(k).and_modify(|e| *e = None).or_insert(val);
                    }
                }
                K::AsigOp(_, l, ..) | K::IncDec(l, ..) => {
                    if let Some(k) = campo_de(l) {
                        asig.insert(k, None);
                    }
                }
                K::DirCampo(..) => {
                    if let Some(k) = campo_de(e) {
                        asig.insert(k, None);
                    }
                }
                _ => {}
            });
        }
        // Un cuerpo incorporado después no puede volver a asignar un campo ya sustituido.
        if let Some(k) = asig.keys().find(|k| self.enlazados.contains_key(k)) {
            self.fallo = Some(Rechazo::Tipo(es_clausura(&self.vars[k.0 as usize].t).unwrap_or(0)));
            return false;
        }
        let nuevos = asig.iter().filter_map(|(k, e)| e.as_ref().filter(|e| e.es_var() != Some(k.0)).map(|e| (*k, e.clone()))).collect::<Vec<_>>();
        let mut cambio = !nuevos.is_empty();
        self.enlazados.extend(nuevos);
        if self.enlazados.is_empty() {
            return false;
        }
        let enl = &self.enlazados;
        for r in raices {
            quitar(r, &mut |s| matches!(s, Sent::Expr(Expr { k: K::Asig(l, _), .. }) if campo_de(l).is_some_and(|k| enl.contains_key(&k))));
            recorrer_exprs_mut(r, &mut |e| {
                if let (K::Campo(..), Some(k)) = (&e.k, campo_de(e)) {
                    if let Some(x) = enl.get(&k) {
                        *e = x.clone();
                        cambio = true;
                    }
                }
            });
        }
        cambio
    }

    /// Incorpora los cuerpos de lambdas y funciones locales cuyos receptores ya son variables fijas.
    fn incorporar(&mut self, v: &mut [Sent], defs: &[u32]) -> bool {
        let mut cambio = false;
        recorrer_exprs_mut(v, &mut |e| {
            if self.fallo.is_none() {
                cambio |= self.nodo(e, defs);
            }
        });
        cambio
    }

    fn nodo(&mut self, e: &mut Expr, defs: &[u32]) -> bool {
        match &mut e.k {
            // Delegado en caché, como lo escribe VB: `C == null ? (C = L) : C`.
            K::Cond(c, si, no) => {
                let (nulo, x) = match &c.k {
                    K::Cmp(o @ (Cmp::Igual | Cmp::Dist), x, y, _) if y.k == K::Nulo => (*o == Cmp::Igual, x),
                    _ => return false,
                };
                let (pone, lee) = if nulo { (si, no) } else { (no, si) };
                let (K::Asig(l, v), K::Campo(_, f)) = (&mut pone.k, &lee.k) else { return false };
                if !f.nombre.starts_with("$I") || **l != **lee || **x != **lee || !matches!(v.k, K::Lambda(_) | K::Nuevo(..)) {
                    return false;
                }
                let v = v.tomar();
                *e = v;
                true
            }
            // Delegado en caché.
            K::Coalesce(a, b) => {
                let K::Asig(l, x) = &mut b.k else { return false };
                let K::Campo(_, f) = &a.k else { return false };
                let cache = f.nombre.starts_with("<>9__") || f.decl.nom().is_some_and(|n| &*n.nombre == "<>O" || n.nombre.starts_with("<>O`") || n.nombre.starts_with('<') && n.nombre.contains(">O__")) || f.nombre.starts_with("CS$<>9__") || f.nombre.starts_with("$I");
                if !cache || **a != **l || !matches!(x.k, K::Lambda(_) | K::Nuevo(..)) {
                    return false;
                }
                let x = x.tomar();
                *e = x;
                true
            }
            K::Nuevo(_, args) => {
                let [o, Expr { k: K::DirFunc(m, _), .. }] = args.as_slice() else { return false };
                if m.def == 0 || m.decl == Tipo::Nulo || self.metodos.contains(&m.def) {
                    return false;
                }
                let m = m.clone();
                if nombre_local(&m.nombre).is_some() {
                    let rec = if m.con_this() { vec![o.clone()] } else { vec![] };
                    let Some(r) = self.local(&m, rec, m.params.len(), defs) else { return false };
                    let ti = args[1].t.clone();
                    args[0] = Expr::nulo();
                    args[1] = Expr { k: K::DirFunc(r, None), t: ti };
                    return true;
                }
                if !es_lambda(&m.nombre) {
                    return false;
                }
                let est = matches!(&o.k, K::Campo(None, _) | K::Nulo) && (!m.con_this() || matches!(&o.k, K::Campo(None, f) if &*f.nombre == "<>9" || &*f.nombre == "$I"));
                let rec = if est {
                    None
                } else {
                    let Some(o) = self.receptor(o, defs) else { return false };
                    Some(o)
                };
                let td = e.t.clone();
                match self.cuerpo(&m, rec) {
                    Ok((l, false)) => {
                        *e = Expr { k: K::Lambda(Box::new(l)), t: td };
                        true
                    }
                    Ok(_) => {
                        self.fallo = Some(Rechazo::Metodo(m.def));
                        false
                    }
                    Err(x) => {
                        self.fallo = Some(x);
                        false
                    }
                }
            }
            K::Llamar { m, args, virt, .. } => {
                if m.def == 0 || m.decl == Tipo::Nulo || self.metodos.contains(&m.def) || nombre_local(&m.nombre).is_none() {
                    return false;
                }
                let m = m.clone();
                // Clausuras por referencia al final de la lista.
                let mut n = m.params.len();
                while n > 0 && m.params[n - 1].es_ref() && es_clausura(&m.params[n - 1]).is_some() {
                    n -= 1;
                }
                let d = m.con_this() as usize;
                let mut rec: Vec<Expr> = args[..d].to_vec();
                rec.extend(args[d + n..].iter().cloned());
                let Some(r) = self.local(&m, rec, n, defs) else { return false };
                args.truncate(d + n);
                args.drain(..d);
                *virt = false;
                if let K::Llamar { m, .. } = &mut e.k {
                    *m = r;
                }
                true
            }
            _ => false,
        }
    }

    /// Receptor admisible: `this` o una clausura asignada una sola vez.
    fn receptor(&self, o: &Expr, defs: &[u32]) -> Option<Expr> {
        let v = match o.k {
            K::Var(v) | K::DirVar(v) => v,
            _ => return None,
        };
        let x = self.vars.get(v as usize)?;
        if x.clase == ClaseVar::This {
            return Some(Expr::var(v, x.t.clone()));
        }
        let d = es_clausura(&x.t)?;
        if self.tipos.contains(&d) {
            return None;
        }
        let valor = self.g.m.es_valor(x.t.apuntado().unwrap_or(&x.t)) == Some(true);
        if x.t.es_ref() {
            return None;
        }
        // Las variables nuevas de esta misma vuelta aún no están contadas.
        let n = defs.get(v as usize).copied().unwrap_or(u32::MAX);
        if valor {
            return (n == 0).then(|| Expr { k: K::DirVar(v), t: Tipo::Ref(Arc::new(x.t.clone())) });
        }
        (n == 1 && matches!(o.k, K::Var(_))).then(|| o.clone())
    }

    /// Registra la función local y devuelve la referencia con la que se la llama.
    fn local(&mut self, m: &Arc<RefMetodo>, rec: Vec<Expr>, n: usize, defs: &[u32]) -> Option<Arc<RefMetodo>> {
        let rec: Vec<Expr> = rec.iter().map(|o| self.receptor(o, defs)).collect::<Option<_>>()?;
        if let Some(l) = self.locales.iter().find(|l| l.f.metodo == m.def) {
            if l.recibe != rec || l.gen_args != m.gen_args {
                self.fallo = Some(Rechazo::Metodo(m.def));
                return None;
            }
            return Some(l.r.clone());
        }
        // Genéricos propios de la función local: no se renombran.
        if m.gen_args.iter().enumerate().any(|(i, x)| *x != Tipo::MVar(i as u32)) || self.locales.len() > 500 {
            self.fallo = Some(Rechazo::Metodo(m.def));
            return None;
        }
        let base = crate::nombres::sanear(nombre_local(&m.nombre)?);
        let mut nombre = base.clone();
        let mut k = 1;
        while self.locales.iter().any(|l| l.f.nombre == nombre) {
            k += 1;
            nombre = format!("{base}_{k}");
        }
        let mut r = (**m).clone();
        r.decl = Tipo::Nulo;
        r.nombre = nombre.as_str().into();
        r.gen_args.clear();
        r.params.truncate(n);
        r.firma.params.truncate(n);
        r.firma.conv &= !0x30;
        r.firma.n_gen = 0;
        let r = Arc::new(r);
        // Se registra antes de leer el cuerpo: puede llamarse a sí misma.
        let i = self.locales.len();
        let vacia = Lambda { params: vec![], cuerpo: vec![], asinc: false, estatica: false, modos: vec![], ret: Tipo::Void };
        self.locales.push(Local { f: FuncLocal { metodo: m.def, nombre, lambda: vacia, genericos: vec![], iterador: false, ret: m.ret.clone() }, recibe: rec.clone(), gen_args: m.gen_args.clone(), r: r.clone() });
        let d = m.con_this() as usize;
        let this = if d == 1 { Some(rec[0].clone()) } else { None };
        match self.cuerpo(m, this) {
            Ok((mut l, it)) => {
                // Los parámetros que son clausuras pasan a ser la propia variable.
                let sobra = l.params.split_off(n);
                recorrer_exprs_mut(&mut l.cuerpo, &mut |e| {
                    if let K::Var(v) = e.k {
                        if let Some(i) = sobra.iter().position(|x| *x == v) {
                            *e = rec[d + i].clone();
                        }
                    }
                });
                l.modos.truncate(n);
                self.locales[i].f.lambda = l;
                self.locales[i].f.iterador = it;
                Some(r)
            }
            Err(e) => {
                self.fallo = Some(e);
                None
            }
        }
    }

    /// Lee el cuerpo de `m` y lo adapta a las variables de este método.
    fn cuerpo(&mut self, m: &Arc<RefMetodo>, this: Option<Expr>) -> R<(Lambda, bool)> {
        let mal = || Rechazo::Metodo(m.def);
        let n = self.veces.entry(m.def).or_default();
        *n += 1;
        self.total += 1;
        if *n > 4 || self.total > 3000 {
            return Err(mal());
        }
        let c = Ctx { m: self.g.m, targs: m.decl.args().to_vec(), margs: m.gen_args.clone() };
        let (mut f, mut v, asinc, it) = cuerpo_arbol(self.g, &c, m.def).map_err(|_| mal())?;
        let base = self.vars.len() as V;
        let con_this = m.con_this();
        let usa_this = con_this && contar_en(&v, 0) > 0;
        if usa_this && this.is_none() {
            return Err(mal());
        }
        let nombres = crate::metodo::nombres_params(self.g.m, m.def, m.params.len());
        for x in f.vars.iter_mut().take(f.n_params) {
            if let ClaseVar::Param(i) = x.clase {
                x.nombre = nombres.get(i as usize).cloned();
            }
        }
        cada_var_mut(&mut v, &mut |x| *x += base);
        if let Some(o) = &this {
            let mut ok = true;
            let w = match o.k {
                K::Var(w) | K::DirVar(w) => w,
                _ => return Err(mal()),
            };
            recorrer_exprs_mut(&mut v, &mut |e| match &mut e.k {
                K::Var(x) if *x == base => *e = o.clone(),
                K::DirVar(x) if *x == base => {
                    ok &= matches!(o.k, K::Var(_));
                    *x = w;
                }
                _ => {}
            });
            if !ok {
                return Err(mal());
            }
        }
        let e0 = self.etq;
        cada_etiqueta_mut(&mut v, &mut |n| {
            *n += e0;
            self.etq = self.etq.max(*n + 1);
        });
        let modos = self.g.m.info_metodo(m).map(|i| i.modos).unwrap_or_default();
        let d = con_this as V;
        let params = (0..m.params.len() as V).map(|i| base + d + i).collect();
        let mut ret = f.ret.clone();
        if asinc && !it {
            ret = crate::maquinas::ret_asinc(self.g.m, &ret);
        }
        self.vars.append(&mut f.vars);
        self.notas.append(&mut f.notas);
        Ok((Lambda { params, cuerpo: v, asinc, estatica: false, modos, ret }, it))
    }

    // ---- Colocación de funciones locales ----

    /// Inserta cada función local al final de la lista donde viven las clausuras que usa.
    fn colocar_locales(&mut self, v: &mut Vec<Sent>) -> R<()> {
        let mut locales: Vec<Option<Local>> = std::mem::take(&mut self.locales).into_iter().map(Some).collect();
        // Clausuras (por valor de clase o estructura) que menciona cada cuerpo.
        let usa = |l: &Local| -> Vec<V> {
            let mut r: Vec<V> = Vec::new();
            recorrer_exprs(&l.f.lambda.cuerpo, &mut |e| {
                if let K::Var(x) | K::DirVar(x) = e.k {
                    if es_clausura(&self.vars[x as usize].t).is_some() && !r.contains(&x) {
                        r.push(x)
                    }
                }
            });
            r
        };
        let usos: Vec<Vec<V>> = locales.iter().map(|l| usa(l.as_ref().unwrap())).collect();
        let n = locales.len();
        // Dónde nace cada clausura: raíz principal o función local i.
        let mut casa: Vec<Option<usize>> = vec![None; n];
        for i in 0..n {
            for c in &usos[i] {
                for j in 0..n {
                    if j != i && {
                        let l = locales[j].as_ref().unwrap();
                        // Una clausura estructura nace en el cuerpo que la usa sin haberla recibido.
                        if self.g.m.es_valor(&self.vars[*c as usize].t) == Some(true) { usos[j].contains(c) && !l.recibe.iter().any(|e| e.usa(*c)) } else { nace(&l.f.lambda.cuerpo, *c) }
                    } {
                        if casa[i].is_some_and(|x| x != j) {
                            // Ambas contienen clausuras suyas: manda la más interna; basta con seguir la cadena.
                            let x = casa[i].unwrap();
                            if casa_de(&casa, x, j) {
                                continue;
                            }
                        }
                        casa[i] = Some(j);
                    }
                }
            }
        }
        let prof = |mut i: usize| -> Option<usize> {
            let mut p = 0;
            while let Some(x) = casa[i] {
                i = x;
                p += 1;
                if p > n {
                    return None;
                }
            }
            Some(p)
        };
        let mut orden: Vec<(usize, usize)> = Vec::new();
        for i in 0..n {
            orden.push((prof(i).ok_or(Rechazo::Tipo(0))?, i));
        }
        orden.sort_by_key(|x| (std::cmp::Reverse(x.0), x.1));
        for (_, i) in orden {
            let l = locales[i].take().unwrap();
            let estructura = |c: V| self.g.m.es_valor(&self.vars[c as usize].t) == Some(true);
            let destino = match casa[i] {
                None => &mut *v,
                Some(j) => &mut locales[j].as_mut().unwrap().f.lambda.cuerpo,
            };
            insertar(destino, &usos[i], &estructura, l.f);
        }
        Ok(())
    }

    // ---- Campos de clausura como variables ----

    fn escalares(&mut self, v: &mut Vec<Sent>) -> R<()> {
        let mut cs: Vec<V> = Vec::new();
        let ver = |x: V, cs: &mut Vec<V>| {
            if es_clausura(&self.vars[x as usize].t).is_some() && !cs.contains(&x) {
                cs.push(x)
            }
        };
        recorrer_exprs(v, &mut |e| {
            if let K::Var(x) | K::DirVar(x) = e.k {
                ver(x, &mut cs)
            }
        });
        for c in cs {
            let d = es_clausura(&self.vars[c as usize].t).unwrap_or(0);
            if self.tipos.contains(&d) {
                continue;
            }
            self.escalar(v, c, d)?;
        }
        Ok(())
    }

    fn escalar(&mut self, v: &mut Vec<Sent>, c: V, d: u32) -> R<()> {
        let mal = || Rechazo::Tipo(d);
        let ti = self.vars[c as usize].t.clone();
        if ti.es_ref() {
            return Err(mal());
        }
        let estructura = self.g.m.es_valor(&ti) == Some(true);
        // Campos usados, en orden de fila.
        let mut campos: Vec<(u32, Tipo, Arc<str>)> = Vec::new();
        let mut menciones = 0;
        recorrer_exprs(v, &mut |e| {
            if e.menciona(c) {
                menciones += 1;
            }
            if let (K::Campo(_, f) | K::DirCampo(_, f), Some((x, _))) = (&e.k, campo_de(e)) {
                if x == c && !campos.iter().any(|y| y.0 == f.def) {
                    campos.push((f.def, f.tipo.limpio(), f.nombre.clone()));
                }
            }
        });
        campos.sort_by_key(|x| x.0);
        let creado = creaciones(v, c);
        if !estructura && creado != 1 || estructura && definiciones(v, self.vars.len())[c as usize] != 0 {
            return Err(mal());
        }
        let mut mapa: HashMap<u32, V> = HashMap::new();
        let mut nuevas = Vec::new();
        for (f, t, n) in &campos {
            // Un parámetro que solo se copia al empezar es el propio parámetro.
            let x = match self.alias_param(v, c, *f, t, estructura) {
                Some(p) => {
                    self.vars[p as usize].dir = true;
                    quitar(v, &mut |s| matches!(s, Sent::Expr(Expr { k: K::Asig(l, x), .. }) if campo_de(l) == Some((c, *f)) && x.es_var() == Some(p)));
                    p
                }
                None => {
                    self.vars.push(Var { clase: ClaseVar::Captada, t: t.clone(), nombre: limpiar_nombre(n), fijada: false, dir: true, ini: false });
                    let x = self.vars.len() as V - 1;
                    nuevas.push(x);
                    x
                }
            };
            mapa.insert(*f, x);
        }
        recorrer_exprs_mut(v, &mut |e| {
            if let Some((x, f)) = campo_de(e) {
                if x == c {
                    let y = mapa[&f];
                    e.k = if let K::DirCampo(..) = e.k { K::DirVar(y) } else { K::Var(y) };
                }
            }
        });
        reemplazar(v, &mut |s| {
            if es_creacion(s, c) { Some(nuevas.iter().map(|x| Sent::Decl(*x, None)).collect()) } else { None }
        });
        if contar_en(v, c) != 0 {
            return Err(mal());
        }
        Ok(())
    }

    /// Parámetro cuyo único uso es inicializar el campo `f` de la clausura `c` antes que nada.
    fn alias_param(&self, v: &[Sent], c: V, f: u32, t: &Tipo, estructura: bool) -> Option<V> {
        let mut hallado = None;
        // Solo en la lista principal de un cuerpo: nunca se repite.
        fn cuerpos<'s>(v: &'s [Sent], f: &mut dyn FnMut(&'s [Sent])) {
            f(v);
            recorrer_sents(v, &mut |_| {});
            for s in v {
                en_sent(s, f);
            }
            fn en_sent<'s>(s: &'s Sent, f: &mut dyn FnMut(&'s [Sent])) {
                match s {
                    Sent::FuncLocal(l) => cuerpos(&l.lambda.cuerpo, f),
                    Sent::Expr(e) | Sent::Decl(_, Some(e)) | Sent::Volver(Some(e)) => en_expr(e, f),
                    _ => {}
                }
            }
            fn en_expr<'s>(e: &'s Expr, f: &mut dyn FnMut(&'s [Sent])) {
                match &e.k {
                    K::Lambda(l) => cuerpos(&l.cuerpo, f),
                    K::Asig(_, x) => en_expr(x, f),
                    K::Llamar { args, .. } | K::Nuevo(_, args) => args.iter().for_each(|a| en_expr(a, f)),
                    _ => {}
                }
            }
        }
        cuerpos(v, &mut |l| {
            if hallado.is_some() {
                return;
            }
            let mut creada = estructura;
            for s in l {
                if es_creacion(s, c) {
                    creada = true;
                    continue;
                }
                if matches!(s, Sent::Etiqueta(_)) {
                    return;
                }
                if let Sent::Expr(Expr { k: K::Asig(a, x), .. }) = s {
                    if campo_de(a) == Some((c, f)) {
                        hallado = if creada { x.es_var() } else { None };
                        return;
                    }
                }
                let mut toca = false;
                recorrer_exprs(std::slice::from_ref(s), &mut |e| toca |= campo_de(e) == Some((c, f)) || matches!(e.k, K::Lambda(_)));
                if toca {
                    return;
                }
            }
        });
        let p = hallado?;
        let x = &self.vars[p as usize];
        (matches!(x.clase, ClaseVar::Param(_)) && x.t == *t && contar_en(v, p) == 1).then_some(p)
    }
}

/// ¿Está `x` dentro de la cadena de casas de `j`?
fn casa_de(casa: &[Option<usize>], mut x: usize, j: usize) -> bool {
    for _ in 0..casa.len() {
        match casa[x] {
            Some(y) if y == j => return true,
            Some(y) => x = y,
            None => return false,
        }
    }
    false
}

fn limpiar_nombre(n: &str) -> Option<String> {
    // `<x>5__2` (local alzada), `$VB$Local_x`, o el nombre tal cual.
    if let Some(r) = n.strip_prefix("$VB$Local_") {
        return Some(r.into());
    }
    if let Some(r) = n.strip_prefix('<') {
        let k = r.split('>').next().unwrap_or("");
        return if k.is_empty() { None } else { Some(k.into()) };
    }
    if n.contains(['<', '$']) { None } else { Some(n.into()) }
}
pub fn nombre_alzado(n: &str) -> Option<String> {
    limpiar_nombre(n)
}

fn es_creacion(s: &Sent, c: V) -> bool {
    matches!(s, Sent::Expr(Expr { k: K::Asig(l, x), .. }) if l.es_var() == Some(c) && matches!(&x.k, K::Nuevo(_, a) if a.is_empty()))
}
fn creaciones(v: &[Sent], c: V) -> usize {
    let mut n = 0;
    recorrer_todas(v, &mut |s| n += es_creacion(s, c) as usize);
    n
}
/// ¿Nace la clausura en este cuerpo? (se crea aquí o, si es estructura, se usa sin recibirla)
fn nace(v: &[Sent], c: V) -> bool {
    creaciones(v, c) > 0
}

/// Sentencias de todos los niveles, incluidas las de las lambdas.
fn recorrer_todas(v: &[Sent], f: &mut dyn FnMut(&Sent)) {
    recorrer_sents(v, f);
    recorrer_exprs(v, &mut |e| {
        if let K::Lambda(l) = &e.k {
            recorrer_sents(&l.cuerpo, f);
        }
    });
}

/// Cambia sentencias en cualquier lista, también dentro de lambdas.
fn reemplazar(v: &mut Vec<Sent>, f: &mut dyn FnMut(&Sent) -> Option<Vec<Sent>>) {
    fn lista(v: &mut Vec<Sent>, f: &mut dyn FnMut(&Sent) -> Option<Vec<Sent>>) {
        let mut i = 0;
        while i < v.len() {
            if let Some(n) = f(&v[i]) {
                let k = n.len();
                v.splice(i..i + 1, n);
                i += k;
                continue;
            }
            cada_lista_mut(&mut v[i], &mut |l| lista(l, f));
            i += 1;
        }
    }
    cada_cuerpo_mut(v, &mut |c| lista(c, f));
}
fn quitar(v: &mut Vec<Sent>, f: &mut dyn FnMut(&Sent) -> bool) {
    reemplazar(v, &mut |s| f(s).then(Vec::new));
}

/// Inserta la función local donde estén a la vista todas las clausuras que usa.
fn insertar(v: &mut Vec<Sent>, usa: &[V], estructura: &dyn Fn(V) -> bool, f: FuncLocal) {
    // Se baja mientras alguna clausura nazca (o se use, si es estructura) solo dentro de una lista hija.
    fn baja(v: &mut Vec<Sent>, usa: &[V], estructura: &dyn Fn(V) -> bool, f: &mut Option<FuncLocal>) {
        for s in v.iter_mut() {
            let dentro = |l: &[Sent]| usa.iter().any(|c| if estructura(*c) { false } else { creaciones(l, *c) > 0 && !l.iter().any(|s| es_creacion(s, *c)) || l.iter().any(|s| es_creacion(s, *c)) });
            if !matches!(s, Sent::FuncLocal(_)) {
                cada_lista_mut(s, &mut |l| {
                    if f.is_some() && dentro(l) {
                        baja(l, usa, estructura, f)
                    }
                });
            }
            if f.is_some() {
                cada_expr_mut(s, &mut |e| en_expr(e, usa, estructura, f));
            }
        }
        if let Some(f) = f.take() {
            v.push(Sent::FuncLocal(Box::new(f)));
        }
    }
    fn en_expr(e: &mut Expr, usa: &[V], estructura: &dyn Fn(V) -> bool, f: &mut Option<FuncLocal>) {
        if let K::Lambda(l) = &mut e.k {
            // Una clausura que solo vive en esta lambda obliga a colocar aquí la función.
            if f.is_some() && usa.iter().any(|c| if estructura(*c) { contar_en(&l.cuerpo, *c) > 0 } else { creaciones(&l.cuerpo, *c) > 0 }) {
                baja(&mut l.cuerpo, usa, estructura, f);
            }
            return;
        }
        e.cada_hijo_mut(&mut |h| en_expr(h, usa, estructura, f));
    }
    baja(v, usa, estructura, &mut Some(f));
}
