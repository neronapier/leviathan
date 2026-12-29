//! Asignación definitiva, colocación de declaraciones y nombres de variables.

use crate::api::Modo;
use crate::ir::*;
use crate::modulo::Modulo;
use crate::nombres::{sanear, sin_prefijo_interfaz};
use crate::tipos::*;
use std::collections::{HashMap, HashSet};

// ---- Asignación definitiva (reglas de C#, en versión conservadora) ----

type Bits = Vec<u64>;

struct Ad<'x, 'a> {
    vars: &'x [Var],
    m: &'x Modulo<'a>,
    n: usize,
    malos: Vec<bool>,
    fuera: HashSet<String>,
    cortes: Vec<Bits>,
}

fn y(a: &mut Bits, b: &Bits) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x &= y);
}
fn o(a: &mut Bits, b: &Bits) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x |= y);
}

impl Ad<'_, '_> {
    fn todo(&self) -> Bits {
        vec![u64::MAX; self.n]
    }
    fn uso(&mut self, v: V, s: &Bits) {
        if s[v as usize / 64] >> (v % 64) & 1 == 0 {
            self.malos[v as usize] = true;
        }
    }
    fn pon(v: V, s: &mut Bits) {
        s[v as usize / 64] |= 1 << (v % 64);
    }

    fn cond(&mut self, e: &Expr, mut s: Bits) -> (Bits, Bits) {
        match &e.k {
            K::Int(v) if e.t == Tipo::Bool => if *v != 0 { (s, self.todo()) } else { (self.todo(), s) },
            K::No(x) => {
                let (a, b) = self.cond(x, s);
                (b, a)
            }
            K::YLog(a, b) => {
                let (v, f) = self.cond(a, s);
                let (v2, mut f2) = self.cond(b, v);
                y(&mut f2, &f);
                (v2, f2)
            }
            K::OLog(a, b) => {
                let (v, f) = self.cond(a, s);
                let (mut v2, f2) = self.cond(b, f);
                y(&mut v2, &v);
                (v2, f2)
            }
            K::Es(x, _, Some(v)) => {
                self.ex(x, &mut s);
                let mut t = s.clone();
                Self::pon(*v, &mut t);
                (t, s)
            }
            _ => {
                self.ex(e, &mut s);
                (s.clone(), s)
            }
        }
    }

    fn ex(&mut self, e: &Expr, s: &mut Bits) {
        match &e.k {
            K::Var(v) | K::DirVar(v) => self.uso(*v, s),
            K::Asig(l, r) => {
                let directo = match &l.k {
                    K::Var(v) => Some(*v),
                    K::Deref(x) => x.es_var().filter(|v| matches!(self.vars[*v as usize].clase, ClaseVar::Param(_))),
                    _ => None,
                };
                if let Some(v) = directo {
                    self.ex(r, s);
                    Self::pon(v, s);
                } else {
                    l.cada_hijo(&mut |h| self.ex(h, s));
                    self.ex(r, s);
                }
            }
            K::Llamar { m, args, .. } | K::Nuevo(m, args) => {
                let info = if args.iter().any(|a| matches!(a.k, K::DirVar(_))) { self.m.info_metodo(m) } else { None };
                let d = args.len().saturating_sub(m.params.len());
                if args.iter().any(|a| a.t.es_ref()) && self.m.info_metodo(m).is_none() && !matches!(m.decl, Tipo::Mat(..)) && !m.decl.es("System.Runtime.CompilerServices", "Unsafe") {
                    // Una variable sin asignar no puede pasarse por `ref` en C#: el parámetro es `out`.
                    for (i, a) in args.iter().enumerate().skip(d) {
                        if let K::DirVar(v) | K::Var(v) = a.k {
                            let k = crate::emision::clave_arg(m, i - d);
                            // Manejadores de cadenas interpoladas: su `bool` final es `out`; ellos nunca lo son.
                            let interp = |t: &Tipo| t.limpio().pelado().nom().is_some_and(|n| n.nombre.ends_with("InterpolatedStringHandler"));
                            if matches!(&a.t, Tipo::Ref(x) if interp(x)) {
                                continue;
                            }
                            if &*m.nombre == ".ctor" && interp(&m.decl) && matches!(&a.t, Tipo::Ref(x) if **x == Tipo::Bool) {
                                self.fuera.insert(k.clone());
                            }
                            if a.t.es_ref() && (s[v as usize / 64] >> (v % 64) & 1 == 0 || self.fuera.contains(&k)) {
                                self.fuera.insert(k);
                                if let K::Var(_) = a.k {
                                    Self::pon(v, s);
                                }
                            }
                        }
                    }
                }
                let mut salen = Vec::new();
                for (i, a) in args.iter().enumerate() {
                    if let K::DirVar(v) = a.k {
                        let modo = i.checked_sub(d).and_then(|i| info.as_ref()?.modos.get(i).copied());
                        let ctor = i == 0 && d == 1 && &*m.nombre == ".ctor";
                        if modo == Some(Modo::Out) || ctor || (info.is_none() && i >= d && (m.nombre.starts_with("Try") || self.fuera.contains(&crate::emision::clave_arg(m, i - d)))) {
                            salen.push(v);
                            continue;
                        }
                    }
                    self.ex(a, s);
                }
                salen.into_iter().for_each(|v| Self::pon(v, s));
            }
            K::YLog(..) | K::OLog(..) | K::No(_) | K::Es(_, _, Some(_)) => {
                let (mut a, b) = self.cond(e, s.clone());
                y(&mut a, &b);
                *s = a;
            }
            K::Cond(c, a, b) => {
                let (mut v, mut f) = self.cond(c, s.clone());
                self.ex(a, &mut v);
                self.ex(b, &mut f);
                y(&mut v, &f);
                *s = v;
            }
            K::Coalesce(a, b) | K::CondAcc(a, b) => {
                self.ex(a, s);
                let mut t = s.clone();
                self.ex(b, &mut t);
            }
            K::CambioE(x, v) => {
                self.ex(x, s);
                for (et, r) in v {
                    let mut t = s.clone();
                    for x in et {
                        if let Etq::Tipo(_, Some(v)) = x {
                            Self::pon(*v, &mut t)
                        }
                    }
                    self.ex(r, &mut t);
                }
            }
            K::Lambda(l) => {
                let mut t = s.clone();
                l.params.iter().for_each(|p| Self::pon(*p, &mut t));
                let c = std::mem::take(&mut self.cortes);
                self.lista(&l.cuerpo, &mut t);
                self.cortes = c;
            }
            K::LanzarE(x) => {
                self.ex(x, s);
                *s = self.todo();
            }
            _ => e.cada_hijo(&mut |h| self.ex(h, s)),
        }
    }

    fn bucle(&mut self, v: &[Sent], mut s: Bits, sale: Bits) -> Bits {
        self.cortes.push(sale);
        self.lista(v, &mut s);
        self.cortes.pop().unwrap()
    }

    fn lista(&mut self, v: &[Sent], s: &mut Bits) {
        let entra = s.clone();
        for x in v {
            self.sent(x, s, &entra);
        }
    }

    fn sent(&mut self, x: &Sent, s: &mut Bits, entra: &Bits) {
        match x {
            Sent::Expr(e) => self.ex(e, s),
            Sent::Decl(v, e) => match e {
                Some(e) => {
                    self.ex(e, s);
                    Self::pon(*v, s);
                }
                None => s[*v as usize / 64] &= !(1 << (v % 64)),
            },
            Sent::Desarmar(v, e) => {
                self.ex(e, s);
                v.iter().flatten().for_each(|v| Self::pon(*v, s));
            }
            Sent::Si(c, a, b) => {
                let (mut v, mut f) = self.cond(c, s.clone());
                self.lista(a, &mut v);
                self.lista(b, &mut f);
                y(&mut v, &f);
                *s = v;
            }
            Sent::Mientras(c, v) => {
                let (t, f) = match c {
                    Some(c) => self.cond(c, s.clone()),
                    None => (s.clone(), self.todo()),
                };
                *s = self.bucle(v, t, f);
            }
            Sent::HacerMientras(v, c) => {
                // `continue` puede llegar a la condición sin pasar por el resto del cuerpo.
                let sigue = tiene_continue(v);
                let entrada = s.clone();
                self.cortes.push(self.todo());
                self.lista(v, s);
                if sigue {
                    y(s, &entrada);
                }
                let (_, f) = self.cond(c, s.clone());
                *s = self.cortes.pop().unwrap();
                y(s, &f);
            }
            Sent::Para(i, c, p, v) => {
                self.lista(i, s);
                let (mut t, f) = match c {
                    Some(c) => self.cond(c, s.clone()),
                    None => (s.clone(), self.todo()),
                };
                let sigue = tiene_continue(v);
                let t0 = t.clone();
                self.cortes.push(f);
                self.lista(v, &mut t);
                if sigue {
                    y(&mut t, &t0);
                }
                p.iter().for_each(|e| self.ex(e, &mut t));
                *s = self.cortes.pop().unwrap();
            }
            Sent::ParaCada(v, e, c, _) => {
                self.ex(e, s);
                let mut t = s.clone();
                Self::pon(*v, &mut t);
                self.bucle(c, t, s.clone());
            }
            Sent::Cambio(e, casos) => {
                self.ex(e, s);
                let hay = casos.iter().any(|c| c.0.contains(&Etq::Defecto));
                self.cortes.push(if hay { self.todo() } else { s.clone() });
                for (et, c) in casos {
                    let mut t = s.clone();
                    if let [Etq::Tipo(_, Some(v))] = et.as_slice() {
                        Self::pon(*v, &mut t);
                    }
                    self.lista(c, &mut t);
                    y(self.cortes.last_mut().unwrap(), &t);
                }
                *s = self.cortes.pop().unwrap();
            }
            Sent::Intentar { cuerpo, capturas, final_, .. } => {
                let ini = s.clone();
                self.lista(cuerpo, s);
                for c in capturas {
                    let mut t = ini.clone();
                    if let Some(v) = c.var {
                        Self::pon(v, &mut t);
                    }
                    if let Some(f) = &c.filtro {
                        t = self.cond(f, t).0;
                    }
                    self.lista(&c.cuerpo, &mut t);
                    y(s, &t);
                }
                if let Some(f) = final_ {
                    let mut t = ini;
                    self.lista(f, &mut t);
                    o(s, &t);
                }
            }
            Sent::Usar(v, e, c, _) => {
                self.ex(e, s);
                v.iter().for_each(|v| Self::pon(*v, s));
                self.lista(c, s);
            }
            Sent::Bloquear(e, c) => {
                self.ex(e, s);
                self.lista(c, s);
            }
            Sent::Fijar(v, e, c) => {
                self.ex(e, s);
                Self::pon(*v, s);
                self.lista(c, s);
            }
            Sent::Volver(e) | Sent::Lanzar(e) => {
                if let Some(e) = e {
                    self.ex(e, s);
                }
                *s = self.todo();
            }
            Sent::Ceder(e) => self.ex(e, s),
            Sent::CederFin | Sent::Continuar | Sent::Ir(_) => *s = self.todo(),
            Sent::Romper => {
                if let Some(c) = self.cortes.last_mut() {
                    y(c, s);
                }
                *s = self.todo();
            }
            // A una etiqueta solo se llega desde dentro de su lista: vale lo asignado al entrar en ella.
            Sent::Etiqueta(_) => *s = entra.clone(),
            Sent::Bloque(v) => self.lista(v, s),
            Sent::FuncLocal(l) => {
                let mut t = s.clone();
                l.lambda.params.iter().for_each(|p| Self::pon(*p, &mut t));
                let c = std::mem::take(&mut self.cortes);
                self.lista(&l.lambda.cuerpo, &mut t);
                self.cortes = c;
            }
            Sent::Nota(_) => {}
        }
    }
}

fn tiene_continue(v: &[Sent]) -> bool {
    v.iter().any(|s| match s {
        Sent::Continuar => true,
        Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..) => false,
        _ => {
            let mut r = false;
            cada_lista(s, &mut |l| r = r || tiene_continue(l));
            r
        }
    })
}

/// Variables que se leen en algún punto sin asignación segura previa.
fn sin_asignar(m: &Modulo, v: &[Sent], vars: &[Var], salida: &[bool]) -> (Vec<bool>, HashSet<String>) {
    let n = vars.len().div_ceil(64).max(1);
    let mut a = Ad { vars, m, n, malos: vec![false; vars.len()], fuera: HashSet::new(), cortes: vec![] };
    let mut s = vec![0u64; n];
    for (i, x) in vars.iter().enumerate() {
        let sale = matches!(x.clase, ClaseVar::Param(k) if salida.get(k as usize) == Some(&true));
        if matches!(x.clase, ClaseVar::This | ClaseVar::Param(_)) && !sale {
            Ad::pon(i as V, &mut s);
        }
    }
    a.lista(v, &mut s);
    (a.malos, a.fuera)
}

// ---- Declaraciones ----

/// Coloca la declaración de cada variable lo más cerca posible de su primer uso.
/// `salida`: qué parámetros son `out`. Devuelve los argumentos de métodos desconocidos que solo pueden ser `out`.
pub fn declarar(m: &Modulo, v: &mut Vec<Sent>, vars: &[Var], salida: &[bool], ya: &[V]) -> Result<HashSet<String>, String> {
    unir_decl(v);
    sacar_decl(v)?;
    let (malos, fuera) = sin_asignar(m, v, vars, salida);
    let mut puestas: HashSet<V> = ya.iter().copied().collect();
    for (i, x) in vars.iter().enumerate() {
        if matches!(x.clase, ClaseVar::This | ClaseVar::Param(_)) {
            puestas.insert(i as V);
        }
    }
    previas(v, &mut puestas);
    colocar(v, vars, &malos, &mut puestas);
    // Las declaraciones que vienen dadas (clausuras) y se leen antes de asignar valen el cero del IL.
    poner_ceros(v, vars, &malos);
    Ok(fuera)
}

/// Una declaración dada dentro de un bucle cuya variable se usa después de él pasa a ser asignación, y la
/// variable se declara fuera. Solo si dentro no la captura nadie: cada vuelta tendría la suya.
fn sacar_decl(v: &mut Vec<Sent>) -> Result<(), String> {
    let mut decl: HashSet<V> = HashSet::new();
    recorrer_sents(v, &mut |s| {
        if let Sent::Decl(x, _) = s {
            decl.insert(*x);
        }
    });
    if decl.is_empty() {
        return Ok(());
    }
    let mut total: HashMap<V, usize> = HashMap::new();
    recorrer_exprs(v, &mut |e| {
        if let K::Var(x) | K::DirVar(x) = e.k {
            *total.entry(x).or_default() += 1;
        }
    });
    fn lista(v: &mut [Sent], total: &HashMap<V, usize>) -> Result<(), String> {
        for i in 0..v.len() {
            if let Sent::Decl(x, _) = v[i] {
                if contar_en(&v[i + 1..], x) < total.get(&x).copied().unwrap_or(0) {
                    let mut captura = false;
                    recorrer_sents(v, &mut |s| captura |= matches!(s, Sent::FuncLocal(l) if contar_en(&l.lambda.cuerpo, x) > 0));
                    recorrer_exprs(v, &mut |e| captura |= matches!(&e.k, K::Lambda(l) if contar_en(&l.cuerpo, x) > 0));
                    if captura {
                        return Err("variable capturada en un bucle y usada fuera de él".into());
                    }
                    let Sent::Decl(_, e) = &mut v[i] else { unreachable!() };
                    let e = e.take();
                    let t = e.as_ref().map(|e| e.t.clone()).unwrap_or(Tipo::Desconocido);
                    v[i] = Sent::Expr(Expr::asig(Expr::var(x, t.clone()), e.unwrap_or(Expr { k: K::Defecto, t })));
                }
            }
            let mut r = Ok(());
            cada_lista_mut(&mut v[i], &mut |l| {
                if r.is_ok() {
                    r = lista(l, total)
                }
            });
            r?;
        }
        Ok(())
    }
    lista(v, &total)
}

fn previas(v: &[Sent], p: &mut HashSet<V>) {
    recorrer_sents(v, &mut |s| {
        vars_propias(s, &mut |x| {
            p.insert(x);
        });
        if let Sent::FuncLocal(l) = s {
            p.extend(&l.lambda.params);
        }
        if let Sent::Cambio(_, c) = s {
            for (et, _) in c {
                for x in et {
                    if let Etq::Tipo(_, Some(v)) = x {
                        p.insert(*v);
                    }
                }
            }
        }
    });
    recorrer_exprs(v, &mut |e| match &e.k {
        K::Lambda(l) => {
            p.extend(&l.params);
            previas(&l.cuerpo, p);
        }
        K::Es(_, _, Some(v)) => {
            p.insert(*v);
        }
        K::CambioE(_, c) => {
            for (et, _) in c {
                for x in et {
                    if let Etq::Tipo(_, Some(v)) = x {
                        p.insert(*v);
                    }
                }
            }
        }
        _ => {}
    });
}

/// `T v; v = e;` → `T v = e;`
fn unir_decl(v: &mut Vec<Sent>) {
    let mut i = 0;
    while i + 1 < v.len() {
        if let Sent::Decl(x, None) = v[i] {
            // Se salta sobre todo lo que no la mencione, sin cruzar etiquetas.
            let mut j = i + 1;
            while v.get(j).is_some_and(|s| !matches!(s, Sent::Etiqueta(_)) && contar_en(std::slice::from_ref(s), x) == 0) {
                j += 1;
            }
            if let Some(Sent::Expr(Expr { k: K::Asig(l, e), .. })) = v.get_mut(j) {
                if l.es_var() == Some(x) && !e.usa(x) {
                    let e = e.tomar();
                    v[j] = Sent::Decl(x, Some(e));
                    v.remove(i);
                    continue;
                }
            }
        }
        i += 1;
    }
    for s in v {
        cada_expr_mut(s, &mut |e| {
            e.recorrer_mut(&mut |x| {
                if let K::Lambda(l) = &mut x.k {
                    unir_decl(&mut l.cuerpo)
                }
            })
        });
        if let Sent::FuncLocal(l) = s {
            unir_decl(&mut l.lambda.cuerpo);
        }
        cada_lista_mut(s, &mut |l| unir_decl(l));
    }
}

fn defecto(t: &Tipo) -> Option<Expr> {
    if t.es_ref() { None } else { Some(Expr { k: K::Defecto, t: t.clone() }) }
}

fn poner_ceros(v: &mut [Sent], vars: &[Var], malos: &[bool]) {
    for s in v {
        if let Sent::Decl(x, e @ None) = s {
            if malos[*x as usize] {
                *e = defecto(&vars[*x as usize].t);
            }
        }
        cada_expr_mut(s, &mut |e| {
            e.recorrer_mut(&mut |x| {
                if let K::Lambda(l) = &mut x.k {
                    poner_ceros(&mut l.cuerpo, vars, malos)
                }
            })
        });
        if let Sent::FuncLocal(l) = s {
            poner_ceros(&mut l.lambda.cuerpo, vars, malos);
        }
        cada_lista_mut(s, &mut |l| poner_ceros(l, vars, malos));
    }
}

/// Menciones de variables pendientes: por sentencia, separando expresiones propias y listas hijas.
fn menciones(s: &Sent, puestas: &HashSet<V>, propias: &mut HashSet<V>, listas: &mut Vec<HashSet<V>>) {
    let ver = |e: &Expr, d: &mut HashSet<V>| {
        e.recorrer(&mut |x| {
            if let K::Var(v) | K::DirVar(v) = x.k {
                if !puestas.contains(&v) {
                    d.insert(v);
                }
            }
        })
    };
    cada_expr(s, &mut |e| ver(e, propias));
    if let Sent::FuncLocal(l) = s {
        recorrer_exprs(&l.lambda.cuerpo, &mut |x| {
            if let K::Var(v) | K::DirVar(v) = x.k {
                if !puestas.contains(&v) {
                    propias.insert(v);
                }
            }
        });
    }
    cada_lista(s, &mut |l| {
        let mut h = HashSet::new();
        recorrer_exprs(l, &mut |x| {
            if let K::Var(v) | K::DirVar(v) = x.k {
                if !puestas.contains(&v) {
                    h.insert(v);
                }
            }
        });
        listas.push(h);
    });
}

fn colocar(v: &mut Vec<Sent>, vars: &[Var], malos: &[bool], puestas: &mut HashSet<V>) {
    if v.is_empty() {
        return;
    }
    let con_etiquetas = v.iter().any(|s| matches!(s, Sent::Etiqueta(_)));
    let n = v.len();
    let mut propias: Vec<HashSet<V>> = Vec::with_capacity(n);
    let mut listas: Vec<Vec<HashSet<V>>> = Vec::with_capacity(n);
    // Primera y última sentencia donde aparece cada variable.
    let mut donde: HashMap<V, (usize, usize)> = HashMap::new();
    for (i, s) in v.iter().enumerate() {
        let (mut p, mut l) = (HashSet::new(), Vec::new());
        menciones(s, puestas, &mut p, &mut l);
        for x in p.iter().chain(l.iter().flatten()) {
            donde.entry(*x).or_insert((i, i)).1 = i;
        }
        propias.push(p);
        listas.push(l);
    }
    let mut aqui: Vec<(usize, V)> = Vec::new();
    for (x, (a, z)) in &donde {
        let mut baja = false;
        if a == z && !propias[*a].contains(x) && listas[*a].iter().filter(|l| l.contains(x)).count() == 1 {
            // Solo aparece dentro de una lista hija: puede declararse allí.
            let bucle = con_etiquetas || matches!(v[*a], Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..));
            baja = !(bucle && malos[*x as usize]) && !matches!(v[*a], Sent::Cambio(..));
            if let Sent::Cambio(_, c) = &v[*a] {
                // En un `switch` cada sección se declara aparte, salvo que haya etiquetas entre secciones.
                baja = !(bucle && malos[*x as usize]) && !c.iter().any(|c| c.1.iter().any(|s| matches!(s, Sent::Etiqueta(_))));
            }
        }
        if !baja {
            aqui.push((if malos[*x as usize] && con_etiquetas { 0 } else { *a }, *x));
        }
    }
    aqui.sort();
    for (_, x) in &aqui {
        puestas.insert(*x);
    }
    for (i, x) in aqui.into_iter().rev() {
        let malo = malos[x as usize];
        match &mut v[i] {
            Sent::Expr(Expr { k: K::Asig(l, e), .. }) if l.es_var() == Some(x) && !e.usa(x) && !malo => {
                let e = e.tomar();
                v[i] = Sent::Decl(x, Some(e));
                continue;
            }
            Sent::Para(ini, ..) if !malo && donde[&x].1 == i => {
                let otras = ini.len();
                if let [Sent::Expr(Expr { k: K::Asig(l, e), .. })] = ini.as_mut_slice() {
                    if otras == 1 && l.es_var() == Some(x) && !e.usa(x) {
                        let e = e.tomar();
                        ini[0] = Sent::Decl(x, Some(e));
                        continue;
                    }
                }
            }
            _ => {}
        }
        let t = &vars[x as usize].t;
        v.insert(i, Sent::Decl(x, if malo { defecto(t) } else { None }));
    }
    for s in v.iter_mut() {
        cada_lista_mut(s, &mut |l| colocar(l, vars, malos, puestas));
        // Cuerpos de lambda: sus variables propias se declaran dentro.
        cada_expr_mut(s, &mut |e| en_lambdas(e, vars, malos, puestas));
        if let Sent::FuncLocal(l) = s {
            colocar(&mut l.lambda.cuerpo, vars, malos, puestas);
        }
    }
}

fn en_lambdas(e: &mut Expr, vars: &[Var], malos: &[bool], puestas: &mut HashSet<V>) {
    if let K::Lambda(l) = &mut e.k {
        colocar(&mut l.cuerpo, vars, malos, puestas);
    } else {
        e.cada_hijo_mut(&mut |h| en_lambdas(h, vars, malos, puestas));
    }
}

/// Declara dentro de cada lambda las variables que solo se usan en ella.
pub fn declarar_en_lambdas(m: &Modulo, v: &mut [Sent], vars: &[Var]) {
    let mut total: HashMap<V, usize> = HashMap::new();
    recorrer_exprs(v, &mut |x| {
        if let K::Var(v) | K::DirVar(v) = x.k {
            *total.entry(v).or_default() += 1;
        }
    });
    // Una variable de `catch` o de bucle que usa una lambda ya está declarada fuera de ella.
    recorrer_sents(v, &mut |s| vars_propias(s, &mut |x| *total.entry(x).or_default() += 1));
    fn cuerpo(m: &Modulo, c: &mut Vec<Sent>, vars: &[Var], total: &HashMap<V, usize>) {
        // Primero las más internas.
        internas(m, c, vars, total);
        let mut aqui: HashMap<V, usize> = HashMap::new();
        recorrer_exprs(c, &mut |x| {
            if let K::Var(v) | K::DirVar(v) = x.k {
                *aqui.entry(v).or_default() += 1;
            }
        });
        let mut puestas: HashSet<V> = (0..vars.len() as V).filter(|v| aqui.get(v).is_none_or(|n| *n != total[v]) || matches!(vars[*v as usize].clase, ClaseVar::This | ClaseVar::Param(_))).collect();
        previas(c, &mut puestas);
        unir_decl(c);
        let (malos, _) = sin_asignar(m, c, vars, &[]);
        colocar(c, vars, &malos, &mut puestas);
    }
    fn internas(m: &Modulo, v: &mut [Sent], vars: &[Var], total: &HashMap<V, usize>) {
        for s in v {
            cada_expr_mut(s, &mut |e| en(m, e, vars, total));
            if let Sent::FuncLocal(l) = s {
                cuerpo(m, &mut l.lambda.cuerpo, vars, total);
            }
            cada_lista_mut(s, &mut |l| internas(m, l, vars, total));
        }
    }
    fn en(m: &Modulo, e: &mut Expr, vars: &[Var], total: &HashMap<V, usize>) {
        if let K::Lambda(l) = &mut e.k {
            cuerpo(m, &mut l.cuerpo, vars, total);
        } else {
            e.cada_hijo_mut(&mut |h| en(m, h, vars, total));
        }
    }
    internas(m, v, vars, &total);
}

// ---- Nombres ----

fn camello(s: &str) -> String {
    let s = sanear(s);
    let c: Vec<char> = s.trim_start_matches('_').chars().collect();
    let mut r = String::new();
    for (i, x) in c.iter().enumerate() {
        // Una racha inicial de mayúsculas se baja entera menos la que abre la palabra siguiente.
        let baja = x.is_uppercase() && (i == 0 || (c[..i].iter().all(|y| y.is_uppercase()) && c.get(i + 1).is_none_or(|y| y.is_uppercase() || !y.is_alphabetic())));
        if baja { r.extend(x.to_lowercase()) } else { r.push(*x) }
    }
    if r.is_empty() || r.starts_with(|c: char| c.is_ascii_digit()) { "valor".into() } else { r }
}

fn base_tipo(m: &Modulo, t: &Tipo) -> String {
    match t {
        Tipo::Bool => "flag".into(),
        Tipo::Char => "ch".into(),
        Tipo::I4 | Tipo::I8 | Tipo::I2 | Tipo::I1 | Tipo::U1 | Tipo::U2 | Tipo::U4 | Tipo::U8 | Tipo::R4 | Tipo::R8 | Tipo::IntPtr | Tipo::UIntPtr => "num".into(),
        Tipo::Cadena => "text".into(),
        Tipo::Objeto => "obj".into(),
        Tipo::Mat(..) => "array".into(),
        Tipo::Ptr(_) => "ptr".into(),
        Tipo::Ref(x) => format!("ref_{}", base_tipo(m, x)).replace("ref_ref_", "ref_"),
        Tipo::N(n, a) => {
            if n.es("System", "Nullable`1") && a.len() == 1 {
                return base_tipo(m, &a[0]);
            }
            let s = sin_aridad(&n.nombre);
            if s.starts_with('<') || n.nombre.starts_with("ValueTuple`") {
                return "valor".into();
            }
            // En minúsculas, la variable taparía a su propio tipo.
            if camello(s) == s {
                return "valor".into();
            }
            camello(sin_prefijo_interfaz(s))
        }
        _ => "valor".into(),
    }
}

/// Nombre sugerido por la expresión que da valor a la variable.
fn por_valor(e: &Expr) -> Option<String> {
    match &e.k {
        K::Prop { nombre, m, args, .. } if args.len() == m.con_this() as usize => Some(camello(nombre)).filter(|s| s != "current" && s != "value" && s != "item"),
        K::Campo(_, f) if !f.nombre.contains('<') => Some(camello(f.nombre.trim_start_matches("m_").trim_start_matches("s_"))),
        K::Largo(_) => Some("length".into()),
        K::Llamar { m, .. } => {
            let n = ["Get", "Create", "Find", "Read", "Parse", "Load"].iter().find_map(|p| m.nombre.strip_prefix(p)).filter(|n| n.starts_with(char::is_uppercase) && *n != "Enumerator" && *n != "Value" && n.len() > 1)?;
            Some(camello(n))
        }
        K::CastCs(x, _) | K::Cast(x) => por_valor(x),
        _ => None,
    }
}

/// Da nombre único a cada variable usada.
pub fn nombrar(m: &Modulo, v: &[Sent], vars: &[Var], reservados: &HashSet<String>) -> Vec<String> {
    let mut nombres = vec![String::new(); vars.len()];
    // Cuerpos anidados (lambdas y funciones locales): dos variables solo chocan si uno contiene al otro.
    let mut amb = Ambitos { padre: vec![0], prof: vec![0], casa: vec![None; vars.len()] };
    amb.lista(v, 0);
    let mut usados: HashMap<String, Vec<usize>> = reservados.iter().map(|s| (s.clone(), vec![0])).collect();
    let mut contador: HashMap<(String, usize), u32> = HashMap::new();
    let mut toma = |b: String, x: V, usados: &mut HashMap<String, Vec<usize>>| {
        let casa = amb.casa[x as usize].unwrap_or(0);
        let mut libre = |s: &str| {
            let l = usados.entry(s.to_string()).or_default();
            if l.iter().any(|h| amb.contiene(*h, casa) || amb.contiene(casa, *h)) {
                return false;
            }
            l.push(casa);
            true
        };
        if libre(&b) {
            return b;
        }
        let c = contador.entry((b.clone(), casa)).or_insert(1);
        loop {
            *c += 1;
            let s = if b.ends_with(|c: char| c.is_ascii_digit()) { format!("{b}_{c}") } else { format!("{b}{c}") };
            if libre(&s) {
                return s;
            }
        }
    };
    for (i, x) in vars.iter().enumerate() {
        if let ClaseVar::Param(_) = x.clase {
            if let Some(n) = &x.nombre {
                nombres[i] = toma(sanear(n), i as V, &mut usados);
            }
        }
    }
    // Orden de aparición, con pistas del valor y del uso.
    let mut orden: Vec<V> = Vec::new();
    let mut visto: HashSet<V> = HashSet::new();
    let mut pista: HashMap<V, String> = HashMap::new();
    let mut indices: HashSet<V> = HashSet::new();
    recorrer_todo(v, &mut |s| {
        match s {
            Sent::Decl(x, Some(e)) => {
                if let Some(p) = por_valor(e) {
                    pista.entry(*x).or_insert(p);
                }
            }
            Sent::Para(ini, ..) => {
                for y in ini {
                    if let Sent::Decl(x, _) = y {
                        indices.insert(*x);
                    }
                }
            }
            Sent::Intentar { capturas, .. } => {
                for c in capturas {
                    if let Some(x) = c.var {
                        pista.insert(x, "ex".into());
                    }
                }
            }
            Sent::ParaCada(x, e, ..) => {
                if let Some(p) = por_valor(e) {
                    if p.len() > 3 && p.ends_with('s') && !p.ends_with("ss") {
                        let q = if let Some(b) = p.strip_suffix("ies") { format!("{b}y") } else { p[..p.len() - 1].to_string() };
                        pista.insert(*x, q);
                    }
                }
            }
            _ => {}
        }
        vars_propias(s, &mut |x| {
            if visto.insert(x) {
                orden.push(x)
            }
        });
    });
    recorrer_exprs(v, &mut |e| match &e.k {
        K::Var(x) | K::DirVar(x) | K::Es(_, _, Some(x)) => {
            if visto.insert(*x) {
                orden.push(*x)
            }
        }
        K::Lambda(l) => {
            for x in &l.params {
                if visto.insert(*x) {
                    orden.push(*x)
                }
            }
        }
        K::CambioE(_, c) => c.iter().flat_map(|c| &c.0).for_each(|x| {
            if let Etq::Tipo(_, Some(v)) = x {
                if visto.insert(*v) {
                    orden.push(*v)
                }
            }
        }),
        _ => {}
    });
    let mut letras = ["i", "j", "k", "l", "m", "n"].iter();
    for x in orden {
        let y = &vars[x as usize];
        if !nombres[x as usize].is_empty() || y.clase == ClaseVar::This {
            continue;
        }
        let b = match &y.nombre {
            Some(n) => sanear(n),
            None if indices.contains(&x) => letras.next().map_or("i".to_string(), |s| s.to_string()),
            None => pista.remove(&x).unwrap_or_else(|| base_tipo(m, &y.t)),
        };
        nombres[x as usize] = toma(b, x, &mut usados);
    }
    for i in 0..nombres.len() {
        if nombres[i].is_empty() {
            nombres[i] = format!("_v{i}");
        }
    }
    nombres
}

/// Árbol de cuerpos y cuerpo más externo donde aparece cada variable.
struct Ambitos {
    padre: Vec<usize>,
    prof: Vec<usize>,
    casa: Vec<Option<usize>>,
}

impl Ambitos {
    fn contiene(&self, a: usize, mut b: usize) -> bool {
        while self.prof[b] > self.prof[a] {
            b = self.padre[b];
        }
        a == b
    }
    fn ve(&mut self, v: V, mut b: usize) {
        if let Some(mut a) = self.casa[v as usize] {
            while a != b {
                if self.prof[a] >= self.prof[b] { a = self.padre[a] } else { b = self.padre[b] }
            }
        }
        self.casa[v as usize] = Some(b);
    }
    fn nuevo(&mut self, p: usize) -> usize {
        self.padre.push(p);
        self.prof.push(self.prof[p] + 1);
        self.padre.len() - 1
    }
    fn lista(&mut self, v: &[Sent], b: usize) {
        for s in v {
            vars_propias(s, &mut |x| self.ve(x, b));
            cada_expr(s, &mut |e| self.expr(e, b));
            if let Sent::FuncLocal(l) = s {
                let n = self.nuevo(b);
                l.lambda.params.iter().for_each(|p| self.ve(*p, n));
                self.lista(&l.lambda.cuerpo, n);
            }
            if let Sent::Cambio(_, c) = s {
                c.iter().for_each(|c| self.etqs(&c.0, b));
            }
            cada_lista(s, &mut |l| self.lista(l, b));
        }
    }
    fn etqs(&mut self, e: &[Etq], b: usize) {
        for x in e {
            if let Etq::Tipo(_, Some(v)) = x {
                self.ve(*v, b)
            }
        }
    }
    fn expr(&mut self, e: &Expr, b: usize) {
        match &e.k {
            K::Var(v) | K::DirVar(v) | K::Es(_, _, Some(v)) => self.ve(*v, b),
            K::Lambda(l) => {
                let n = self.nuevo(b);
                l.params.iter().for_each(|p| self.ve(*p, n));
                self.lista(&l.cuerpo, n);
            }
            K::CambioE(_, c) => c.iter().for_each(|c| self.etqs(&c.0, b)),
            _ => {}
        }
        e.cada_hijo(&mut |h| self.expr(h, b));
    }
}

fn recorrer_todo(v: &[Sent], f: &mut dyn FnMut(&Sent)) {
    recorrer_sents(v, f);
    let mut lams: Vec<Vec<Sent>> = Vec::new();
    recorrer_sents(v, &mut |s| {
        cada_expr(s, &mut |e| hallar(e, &mut lams));
    });
    fn hallar(e: &Expr, l: &mut Vec<Vec<Sent>>) {
        if let K::Lambda(x) = &e.k {
            l.push(x.cuerpo.clone());
        } else {
            e.cada_hijo(&mut |h| hallar(h, l));
        }
    }
    for l in lams {
        recorrer_todo(&l, f);
    }
}
