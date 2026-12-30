//! De la función en SSA a C estructurado.
use crate::c::*;
use crate::func::*;
use crate::ir::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// Cómo se llaman las cosas del binario.
pub trait Nombres {
    fn funcion(&self, dir: u64) -> String;
    fn importada(&self, ranura: u64) -> String;
    /// Cómo escribir la dirección de un dato: un literal de cadena o `&nombre`.
    fn dato(&self, _dir: u64) -> Option<String> {
        None
    }
    /// Lo mismo para una constante que se usa como dirección de memoria: ahí no puede ser un número suelto.
    fn dato_en_memoria(&self, dir: u64) -> Option<String> {
        self.dato(dir)
    }
    /// Lo mismo para una constante de 32 bits: una dirección de la que solo se guarda la mitad baja.
    fn dato_corto(&self, _dir: u64) -> Option<String> {
        None
    }
}

struct Gen<'a> {
    f: &'a Func,
    nom: &'a dyn Nombres,
    /// Valores con variable propia.
    var: FxHashMap<Id, (String, Ty)>,
    /// Lo que ya ha dicho `natural` con esas variables: sin esto, bajaría una vez por cada camino hasta un nodo compartido.
    nat: std::rc::Rc<std::cell::RefCell<FxHashMap<Id, Ty>>>,
    /// Temporales que se escriben donde se usan.
    linea: FxHashMap<u32, Ef>,
    /// Valores que se calculan antes de un efecto: (bloque, posición) -> nodos.
    mat: FxHashMap<(usize, usize), Vec<Id>>,
    vars: Vec<(String, Ty)>,
    /// Dónde se define y se lee cada valor con variable.
    vida: Vec<(Id, Sitio, Vec<Sitio>)>,
    conteo: u32,
    rpo_n: Vec<usize>,
    idom: Vec<usize>,
    hijos_dom: Vec<Vec<usize>>,
    bucles: FxHashMap<usize, FxHashSet<usize>>,
    fundidos: Vec<usize>,
    /// Identificadores de cada hoja del grafo.
    ids: std::rc::Rc<FxHashMap<Nodo, Vec<Id>>>,
}
/// Bloque, efecto y orden dentro del efecto.
type Sitio = (usize, usize, u32);
/// Lectura hecha por el propio efecto, y definición de su resultado.
const LEE: u32 = u32::MAX - 1;
const DEF: u32 = u32::MAX;
const INICIO: usize = usize::MAX - 2;
const FIN: usize = usize::MAX - 1;
const PHI: usize = usize::MAX;

pub fn generar(f: &Func, nom: &dyn Nombres) -> Result<FuncionC, String> {
    let n = f.b.len();
    let mut ids: FxHashMap<Nodo, Vec<Id>> = FxHashMap::default();
    for i in (0..f.g.tam() as u32).map(Id) {
        if matches!(f.g.n(i), Nodo::Tmp(_) | Nodo::Phi(_)) {
            ids.entry(f.g.n(i)).or_default().push(i);
        }
    }
    let mut g = Gen {
        f, nom, var: FxHashMap::default(), nat: Default::default(), linea: FxHashMap::default(), mat: FxHashMap::default(), vars: vec![], vida: vec![], conteo: 0,
        rpo_n: vec![0; n], idom: vec![0; n], hijos_dom: vec![vec![]; n], bucles: FxHashMap::default(), fundidos: vec![], ids: std::rc::Rc::new(ids),
    };
    let orden = f.rpo();
    for (k, b) in orden.iter().enumerate() {
        g.rpo_n[*b] = k;
    }
    let reducible = g.dominadores(&orden);
    let params = g.parametros();
    g.valores();
    let mut cuerpo = if reducible {
        g.arbol(0)?
    } else {
        // Flujo irreducible: cada bloque con su etiqueta.
        let mut v = vec![];
        for &b in &orden {
            v.push(S::Etiqueta(b));
            v.extend(g.bloque(b));
            v.extend(g.final_plano(b));
        }
        v
    };
    ordenar(&mut cuerpo);
    etiquetas_dobles(&mut cuerpo);
    let ret = match f.ret {
        Ret::Nada | Ret::Par | Ret::ParFlot | Ret::Real80 | Ret::Varios(..) => None,
        Ret::Flotante(w) => Some(Ty::F(w)),
        Ret::Entero(w) => Some(Ty::I(w)),
        Ret::Desconocido => Some(Ty::I(64)),
    };
    limpia_conversiones(&mut cuerpo, ret);
    let mut usadas = FxHashSet::default();
    nombres(&cuerpo, &mut usadas);
    g.vars.retain(|v| usadas.contains(&v.0));
    auxiliares(&cuerpo, &mut g.vars);
    let mut registros: Vec<_> = usadas.iter().filter_map(|n| Some((n.clone(), Reg(n.strip_prefix("registro_")?.parse().ok()?)))).collect();
    registros.sort_by_key(|r| r.1);
    Ok(FuncionC { varios: if let Ret::Varios(e, f) = f.ret { Some((e, f)) } else { None }, base_hilo: None, ptr32: f.conv.ptr == 32, variadica: f.variadica(), par: f.ret == Ret::Par, par_doble: f.ret == Ret::ParFlot, largo: f.ret == Ret::Real80, registros, nombre: nom.funcion(f.dir), ret, params, vars: g.vars, marco: f.marco, punteros: vec![], cuerpo })
}

impl Gen<'_> {
    /// Calcula dominadores y bucles naturales. Devuelve si el flujo es reducible.
    fn dominadores(&mut self, orden: &[usize]) -> bool {
        let n = self.f.b.len();
        let mut idom = vec![usize::MAX; n];
        idom[0] = 0;
        loop {
            let mut cambia = false;
            for &b in &orden[1..] {
                let mut nuevo = usize::MAX;
                for &p in &self.f.b[b].pred {
                    if idom[p] == usize::MAX {
                        continue;
                    }
                    nuevo = if nuevo == usize::MAX { p } else { comun(&idom, &self.rpo_n, nuevo, p) };
                }
                if idom[b] != nuevo {
                    idom[b] = nuevo;
                    cambia = true;
                }
            }
            if !cambia {
                break;
            }
        }
        for &b in &orden[1..] {
            self.hijos_dom[idom[b]].push(b);
        }
        self.idom = idom;
        for &b in orden {
            for s in sucesores(&self.f.b[b].fin) {
                if self.rpo_n[s] <= self.rpo_n[b] {
                    if !self.domina(s, b) {
                        return false;
                    }
                    let l = self.bucles.entry(s).or_insert_with(|| [s].into_iter().collect());
                    let mut p = vec![b];
                    while let Some(x) = p.pop() {
                        if l.insert(x) {
                            p.extend(&self.f.b[x].pred);
                        }
                    }
                }
            }
        }
        true
    }
    fn domina(&self, a: usize, mut b: usize) -> bool {
        while self.rpo_n[b] > self.rpo_n[a] {
            b = self.idom[b];
        }
        a == b
    }
    fn nueva(&mut self, pre: &str, t: Ty) -> (String, Ty) {
        self.conteo += 1;
        let v = (format!("{pre}{}", self.conteo), t);
        self.vars.push(v.clone());
        v
    }

    fn parametros(&mut self) -> Vec<(String, Ty)> {
        let us = self.usos_de_hojas();
        self.f.parametros().into_iter().enumerate().map(|(k, (l, w))| {
            let nodo = Nodo::Reg(self.f.conv.registro(l));
            let flot = matches!(l, Lugar::Flotante(_));
            // Un `_Bool` recibiría si el argumento es distinto de cero, y un `double` llegaría en otro registro. En la pila, un real
            // también son bits: quien llama no sabe que lo es, y C convertiría el número.
            let bits = !flot;
            // El que no se usa también ocupa su sitio, y con 64 bits ocuparía el de dos.
            let ancho = if us.contains_key(&nodo) { 64 } else { self.f.conv.ptr };
            let t = match self.tipo_hoja(us.get(&nodo), flot, ancho) { Ty::Bool => Ty::N(8), Ty::F(w) if bits => Ty::N(w), t => t };
            // En los de 32 bits el registro se modela con 64, pero lo que llega son 32.
            let t = if self.f.conv.ptr == 32 && w <= 32 && !flot && matches!(t, Ty::N(64) | Ty::I(64)) { Ty::N(32) } else { t };
            let v = (format!("param_{}", k + 1), t);
            for i in 0..self.f.g.tam() as u32 {
                if self.f.g.n(Id(i)) == nodo {
                    self.nombra(Id(i), v.clone());
                }
            }
            v
        }).collect()
    }
    /// Por cada hoja: (ancho mayor que se usa, usos con signo, usos sin signo, usos flotantes).
    fn usos_de_hojas(&self) -> FxHashMap<Nodo, [u32; 4]> {
        let g = &self.f.g;
        let mut m: FxHashMap<Nodo, [u32; 4]> = FxHashMap::default();
        let hoja = |i: Id| matches!(g.n(i), Nodo::Reg(_) | Nodo::Tmp(_) | Nodo::Phi(_));
        let mut vista = |i: Id, w: u8, clase: usize| {
            let h = match g.n(i) { Nodo::Un(U::Trunc, x) if hoja(x) => x, _ => i };
            if hoja(h) {
                let e = m.entry(g.n(h)).or_default();
                e[0] = e[0].max(w as u32);
                if clase > 0 {
                    e[clase] += 1;
                }
            }
        };
        let mut raiz = vec![];
        for b in &self.f.b {
            for (_, e) in &b.ef {
                raiz.extend(e.usa());
                if let Ef::Dividir { signo, lo, d, w, .. } = e {
                    vista(*lo, *w, if *signo { 1 } else { 2 });
                    vista(*d, *w, if *signo { 1 } else { 2 });
                }
            }
            raiz.extend(b.fin.usa());
        }
        raiz.extend(self.f.phis.values().flat_map(|p| p.args.iter().copied()));
        for r in raiz {
            vista(r, g.w(r), 0);
        }
        for i in 0..g.tam() as u32 {
            let i = Id(i);
            match g.n(i) {
                Nodo::Un(U::Trunc, _) => {}
                Nodo::Un(op, a) => vista(a, g.w(a), match op { U::Sext | U::DeInt => 1, U::Zext | U::DeNat => 2, U::FSqrt | U::FConv | U::AInt | U::AIntRedondeo | U::FSuelo | U::FTecho | U::FTrunca | U::FLejos | U::FPar => 3, _ => 0 }),
                #[cfg(feature = "ampliado")]
                Nodo::Fma(a, b, c) => [a, b, c].into_iter().for_each(|x| vista(x, g.w(x), 3)),
                #[cfg(feature = "ampliado")]
                Nodo::Real80(op, _, v) => match op {
                    crate::f80::X::DeEntero => vista(v[0], 64, 1),
                    crate::f80::X::DeF32 | crate::f80::X::DeF64 => vista(v[0], g.w(v[0]), 3),
                    _ => v.into_iter().for_each(|x| vista(x, g.w(x), 2)),
                },
                Nodo::Bin(op, a, b) => {
                    let c = match op {
                        B::Slt | B::MulHS => 1,
                        B::Ult | B::MulHU => 2,
                        B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FEq | B::FLt | B::FDesord => 3,
                        _ => 0,
                    };
                    vista(a, g.w(a), match op { B::Sar => 1, B::Shr => 2, _ => c });
                    vista(b, g.w(b), c);
                }
                Nodo::Si(_, a, b) => { vista(a, g.w(a), 0); vista(b, g.w(b), 0); }
                _ => {}
            }
        }
        m
    }
    fn tipo_hoja(&self, u: Option<&[u32; 4]>, flot: bool, w: u8) -> Ty {
        let u = u.copied().unwrap_or([w as u32, 0, 0, 0]);
        let w = (u[0] as u8).max(1);
        if w == 1 {
            Ty::Bool
        } else if (flot || u[3] > 0 && u[1] + u[2] == 0) && w >= 32 {
            Ty::F(w)
        } else if u[2] > u[1] || (w == 64 && u[1] == 0) || (w < 32 && u[1] == 0) {
            Ty::N(w)
        } else {
            Ty::I(w)
        }
    }

    /// Decide qué valores llevan variable y cuáles se escriben en su sitio.
    fn valores(&mut self) {
        let f = self.f;
        let g = &f.g;
        let us = self.usos_de_hojas();
        let n = g.tam();
        let mut sitios: Vec<Vec<Sitio>> = vec![vec![]; n];
        let args_phi: FxHashSet<Id> = f.phis.values().flat_map(|p| p.args.iter().copied()).collect();
        let mut def: FxHashMap<u32, (usize, usize)> = FxHashMap::default();
        for (b, x) in f.b.iter().enumerate() {
            for (k, (_, e)) in x.ef.iter().enumerate() {
                for r in e.usa() {
                    sitios[r.0 as usize].push((b, k, LEE));
                }
                match e {
                    Ef::Leer { t, .. } => { def.insert(*t, (b, k)); }
                    Ef::Dividir { q, r, .. } => { def.insert(*q, (b, k)); def.insert(*r, (b, k)); }
                    _ => {}
                }
            }
            for r in x.fin.usa() {
                sitios[r.0 as usize].push((b, FIN, LEE));
            }
        }
        for p in f.phis.values() {
            for (a, q) in p.args.iter().zip(&f.b[p.b].pred) {
                sitios[a.0 as usize].push((*q, PHI, LEE));
            }
        }
        // Variables de las phi, y resultados de llamadas.
        let mut ph: Vec<u32> = f.phis.keys().copied().collect();
        ph.sort_unstable();
        let mut coste = vec![0u32; n];
        for i in 0..n {
            let h: u32 = hijos(g.n(Id(i as u32))).iter().map(|h| coste[h.0 as usize]).sum();
            coste[i] = (h + !matches!(g.n(Id(i as u32)), Nodo::Un(U::Trunc | U::Zext, _)) as u32).min(1000);
        }
        for i in (0..n).rev() {
            let id = Id(i as u32);
            let mut s = std::mem::take(&mut sitios[i]);
            if s.is_empty() {
                continue;
            }
            match g.n(id) {
                Nodo::Phi(_) => {
                    let t = self.tipo_hoja(us.get(&g.n(id)), false, g.w(id));
                    let t = if t.bits() < g.w(id) { con_ancho(t, g.w(id)) } else { t };
                    let v = self.nueva("v", t);
                    self.nombra(id, v);
                    let Nodo::Phi(p) = g.n(id) else { unreachable!() };
                    self.vida.push((id, (f.phis[&p].b, INICIO, 0), s));
                }
                Nodo::Indef(_) => {
                    let v = self.nueva("indefinido", if g.w(id) == 1 { Ty::Bool } else { Ty::N(g.w(id)) });
                    self.nombra(id, v);
                }
                Nodo::Tmp(t) => {
                    let u = us.get(&g.n(id));
                    match def.get(&t) {
                        Some(&(b, k)) => {
                            let e = &f.b[b].ef[k].1;
                            let limpio = |fin: usize| f.b[b].ef[k + 1..fin.min(f.b[b].ef.len())].iter().all(|x| !matches!(x.1, Ef::Escribir { .. } | Ef::Llamar { .. }));
                            let puro = matches!(e, Ef::Dividir { .. });
                            // La otra mitad de la división, si se asigna a una variable, usa los operandos en su sitio.
                            let en_sitio = matches!(e, Ef::Dividir { q, r, .. } if self.var.keys().any(|x| matches!(g.n(*x), Nodo::Tmp(o) if o != t && (o == *q || o == *r))));
                            if s.len() == 1 && s[0].0 == b && (puro || limpio(s[0].1)) {
                                self.linea.insert(t, e.clone());
                                // Lo que usa la dirección se evalúa ahora en el punto de uso.
                                for r in e.usa() {
                                    debug_assert!(r < id || true);
                                    if !en_sitio {
                                        sitios[r.0 as usize].retain(|x| *x != (b, k, LEE));
                                    }
                                    sitios[r.0 as usize].push(s[0]);
                                }
                            } else {
                                let ty = self.tipo_hoja(u, false, g.w(id));
                                let ty = if ty.bits() < g.w(id) { con_ancho(ty, g.w(id)) } else { ty };
                                let v = self.nueva("v", ty);
                                self.nombra(id, v);
                                self.vida.push((id, (b, k, DEF), s));
                                if puro {
                                    // Pudo quitarlo la otra mitad, si se escribe donde se usa.
                                    for r in e.usa() {
                                        let d = &mut sitios[r.0 as usize];
                                        if !d.contains(&(b, k, LEE)) {
                                            d.push((b, k, LEE));
                                        }
                                    }
                                }
                            }
                        }
                        None => {
                            let flot = f.b.iter().flat_map(|b| &b.ef).any(|e| matches!(e.1, Ef::Llamar { flot, .. } if flot == t));
                            // En un `_Bool`, C guardaría si el resultado es distinto de cero, no el bit que mira el original.
                            // Y lo que llega en el registro entero se recoge entero, aunque luego se use como `double`.
                            let ty = match self.tipo_hoja(u, flot, 64) { Ty::Bool => Ty::N(8), Ty::F(w) if !flot => Ty::N(w), t => t };
                            // Se recoge con el ancho que devuelve, aunque se use media palabra de un `double` o se mire un bit de un
                            // `float` como si fuera de 64: con el otro tipo, C convertiría su valor.
                            let suyo = f.b.iter().flat_map(|b| &b.ef).find_map(|e| match e.1 {
                                Ef::Llamar { flot, firma: Some(Firma { ret: Ret::Flotante(w), .. }), .. } if flot == t => Some(w),
                                Ef::Llamar { flot, firma: Some(Firma { ret: Ret::ParFlot, .. }), .. } if flot == t => Some(64),
                                _ => None,
                            });
                            let ty = match (suyo, ty) { (Some(w), Ty::F(_)) => Ty::F(w), _ => ty };
                            // Las dos mitades de un resultado doble comparten nombre.
                            let doble = f.b.iter().flat_map(|b| &b.ef).find_map(|e| match e.1 { Ef::Llamar { t: x, seg, .. } if x == t || seg == t => Some((x, seg)), _ => None });
                            let usado = |x: u32| us.contains_key(&Nodo::Tmp(x));
                            // Los de Go comparten una estructura con todos los que devuelve la función.
                            let varios = f.b.iter().flat_map(|b| &b.ef).find_map(|e| match &e.1 { Ef::Llamar { t: x, go: Some(g), .. } => Some((*x, g.ret, g.mas.iter().position(|y| *y == t)?, g.conv.go.as_ref()?.ent.len())), _ => None });
                            let v = match doble {
                                _ if let Some((x, r, k, ne)) = varios => match r {
                                    Ret::Varios(e, f) => {
                                        let v = if k < ne { (format!("r{x}v{e}_{f}.e[{k}]"), Ty::N(64)) } else { (format!("r{x}v{e}_{f}.f[{}]", k - ne), Ty::F(64)) };
                                        self.vars.push(v.clone());
                                        v
                                    }
                                    _ => self.nueva("r", ty),
                                },
                                _ if let Some(st) = f.b.iter().flat_map(|b| &b.ef).find_map(|e| match e.1 { Ef::Llamar { st, .. } if st.contains(&t) => Some(st), _ => None }) => {
                                    let m = t == st[0];
                                    let v = (format!("r{}l.p.{}", st[0], if m { "m" } else { "se" }), Ty::N(if m { 64 } else { 16 }));
                                    self.vars.push(v.clone());
                                    v
                                }
                                _ if let Some((x, y)) = f.b.iter().flat_map(|b| &b.ef).find_map(|e| match e.1 { Ef::Llamar { flot, seg, firma: Some(Firma { ret: Ret::ParFlot, .. }), .. } if flot == t || seg == t => Some((flot, seg)), _ => None }) && usado(y) => {
                                    let v = (format!("r{x}d.{}", if t == x { "a" } else { "b" }), Ty::F(64));
                                    self.vars.push(v.clone());
                                    v
                                }
                                Some((x, y)) if usado(y) => {
                                    let v = (format!("r{x}p.{}", if t == x { "a" } else { "b" }), Ty::N(64));
                                    self.vars.push(v.clone());
                                    v
                                }
                                _ => self.nueva("r", ty),
                            };
                            self.nombra(id, v);
                        }
                    }
                }
                Nodo::Const(_) | Nodo::Reg(_) => {}
                nodo => {
                    let barato = coste[i] <= 2 && !args_phi.contains(&id) || pila(g, id).is_some() || matches!(nodo, Nodo::Un(U::Trunc | U::Zext, _));
                    if s.len() > 1 && !barato {
                        let mut b = s[0].0;
                        for x in &s[1..] {
                            b = comun(&self.idom, &self.rpo_n, b, x.0);
                        }
                        let k = s.iter().filter(|x| x.0 == b).map(|x| x.1).min().unwrap_or(FIN).min(FIN);
                        self.mat.entry((b, k)).or_default().push(id);
                        let t = self.natural(id);
                        let v = self.nueva("v", t);
                        self.nombra(id, v);
                        self.vida.push((id, (b, k, id.0), std::mem::take(&mut s)));
                        s = vec![(b, k, id.0)];
                    }
                    for h in hijos(nodo) {
                        // De estos no importa dónde se usan.
                        if matches!(g.n(h), Nodo::Const(_) | Nodo::Reg(_) | Nodo::Indef(_)) {
                            sitios[h.0 as usize].truncate(1);
                            sitios[h.0 as usize].extend(s.first());
                            continue;
                        }
                        let d = &mut sitios[h.0 as usize];
                        d.extend(&s);
                        // De las repeticiones basta saber que hay más de una, pero no puede faltar ningún
                        // sitio: con ellos se decide dónde se calcula el valor.
                        if d.len() >= 64 {
                            d.sort_unstable();
                            d.dedup();
                            if d.len() == 1 {
                                d.push(d[0]);
                            }
                        }
                    }
                }
            }
        }
        self.mat.values_mut().for_each(|v| v.sort_unstable());
        self.fundir();
    }
    /// Da la misma variable a una phi y a los valores que recibe cuando nunca conviven.
    fn fundir(&mut self) {
        let f = self.f;
        // Bloques a cuya entrada está vivo cada valor. En `INICIO` se lee antes que en cualquier efecto.
        let pos = |k: usize| if k == INICIO { 0 } else { k as u128 + 1 };
        let orden = |s: &Sitio| (pos(s.1), s.2);
        let vivos: Vec<FxHashSet<usize>> = self.vida.iter().map(|(_, d, us)| {
            let mut v = FxHashSet::default();
            let mut pend: Vec<usize> = us.iter().filter(|u| u.0 != d.0 || orden(u) < orden(d)).map(|u| u.0).collect();
            while let Some(b) = pend.pop() {
                if v.insert(b) {
                    pend.extend(f.b[b].pred.iter().filter(|p| **p != d.0));
                    // Si vuelve al bloque que lo define, muere en la definición.
                }
            }
            v
        }).collect();
        // Vivo a la salida de un bloque.
        let sale = |i: usize, b: usize| sucesores(&f.b[b].fin).iter().any(|s| vivos[i].contains(s));
        // ¿`j` sigue vivo justo después de definirse `i`?
        let convive = |i: usize, j: usize| {
            let d = self.vida[i].1;
            let (_, dj, us) = &self.vida[j];
            let existe = vivos[j].contains(&d.0) || dj.0 == d.0 && orden(dj) <= orden(&d);
            existe && (sale(j, d.0) || us.iter().any(|u| u.0 == d.0 && orden(u) > orden(&d)))
        };
        let idx: FxHashMap<Id, usize> = self.vida.iter().enumerate().map(|(i, v)| (v.0, i)).collect();
        let mut clase: Vec<usize> = (0..self.vida.len()).collect();
        let mut miembros: Vec<Vec<usize>> = (0..self.vida.len()).map(|i| vec![i]).collect();
        let mut nuevos = vec![];
        for i in 0..self.vida.len() {
            let Nodo::Phi(p) = f.g.n(self.vida[i].0) else { continue };
            for a in &f.phis[&p].args {
                let Some(&j) = idx.get(a) else { continue };
                let (ci, cj) = (clase[i], clase[j]);
                let (ti, tj) = (self.var[&self.vida[ci].0].1, self.var[&self.vida[cj].0].1);
                if ci == cj || ti.bits() != tj.bits() || matches!(ti, Ty::F(_)) != matches!(tj, Ty::F(_)) || miembros[ci].len() * miembros[cj].len() > 4000 {
                    continue;
                }
                if miembros[ci].iter().any(|x| miembros[cj].iter().any(|y| convive(*x, *y) || convive(*y, *x))) {
                    continue;
                }
                let m = std::mem::take(&mut miembros[cj]);
                m.iter().for_each(|x| clase[*x] = ci);
                miembros[ci].extend(m);
            }
        }
        for i in 0..clase.len() {
            nuevos.push((self.vida[i].0, self.var[&self.vida[clase[i]].0].clone()));
        }
        self.var.extend(nuevos);
        self.olvida();
    }
    fn olvida(&self) {
        let mut n = self.nat.borrow_mut();
        if !n.is_empty() { n.clear() }
    }
    fn nombra(&mut self, id: Id, v: (String, Ty)) {
        self.var.insert(id, v);
        self.olvida();
    }
    fn natural(&self, id: Id) -> Ty {
        let g = &self.f.g;
        let w = g.w(id);
        if w == 1 {
            return Ty::Bool;
        }
        match g.n(id) {
            #[cfg(feature = "ampliado")]
            Nodo::Fma(..) | Nodo::Real80(crate::f80::X::AF32 | crate::f80::X::AF64, ..) => Ty::F(w),
            Nodo::Un(U::FSqrt | U::FConv | U::DeInt | U::DeNat | U::FSuelo | U::FTecho | U::FTrunca | U::FLejos | U::FPar, _) | Nodo::Bin(B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax, ..) => Ty::F(w),
            Nodo::Un(U::Sext | U::AInt | U::AIntRedondeo, _) | Nodo::Bin(B::Sar | B::MulHS, ..) => Ty::I(w),
            Nodo::Un(U::Zext, _) | Nodo::Bin(B::Shr | B::MulHU, ..) => Ty::N(w),
            Nodo::Bin(B::Add | B::Sub | B::Mul | B::And | B::Or | B::Xor, ..) | Nodo::Si(..) | Nodo::Un(U::Trunc, _) => {
                if let Some(t) = self.nat.borrow().get(&id) {
                    return *t;
                }
                let t = self.natural_de(id);
                self.nat.borrow_mut().insert(id, t);
                t
            }
            _ => self.natural_de(id),
        }
    }
    /// El de una operación, que sale del de sus operandos, o el de la variable.
    fn natural_de(&self, id: Id) -> Ty {
        let g = &self.f.g;
        let w = g.w(id);
        match g.n(id) {
            Nodo::Bin(B::Add | B::Sub | B::Mul | B::And | B::Or | B::Xor, a, b) => {
                let (x, y) = (self.natural(a), self.natural(b));
                if g.constante(b).is_some() { if matches!(x, Ty::I(_)) { Ty::I(w) } else { Ty::N(w) } } else if w <= 32 && matches!((x, y), (Ty::I(_), _) | (_, Ty::I(_))) || matches!((x, y), (Ty::I(_), Ty::I(_))) { Ty::I(w) } else { Ty::N(w) }
            }
            Nodo::Si(_, a, _) => con_ancho(self.natural(a), w),
            Nodo::Un(U::Trunc, a) if !matches!(self.natural(a), Ty::F(_)) => con_ancho(self.natural(a), w),
            _ => match self.var.get(&id) {
                Some((_, t)) => con_ancho(*t, w),
                None => Ty::N(w),
            },
        }
    }

    // ---- Expresiones ----
    fn exp(&self, id: Id) -> E {
        if let Some((n, t)) = self.var.get(&id) {
            return self.ancho(E::Var(n.clone(), *t), self.f.g.w(id));
        }
        self.def(id)
    }
    fn ancho(&self, e: E, w: u8) -> E {
        let t = tipo(&e);
        if t.bits() == w { e } else if matches!(t, Ty::F(_)) { E::Cast(Ty::N(w), Box::new(E::Bits(Ty::N(t.bits()), Box::new(e)))) } else { E::Cast(con_ancho(t, w), Box::new(e)) }
    }
    /// La expresión vista con el tipo pedido, del mismo ancho.
    fn a(&self, id: Id, t: Ty) -> E {
        if let Some(c) = self.f.g.constante(id) {
            return if t == Ty::N(64) { self.def(id) } else if t == Ty::I(64) && self.nom.dato(c).is_some() { como(self.def(id), t) } else if matches!(t, Ty::I(32) | Ty::N(32)) && self.nom.dato_corto(c).is_some() { como(self.def(id), t) } else { E::Num(c, t) };
        }
        como(self.exp(id), t)
    }
    /// La dirección de un acceso a memoria.
    fn lugar(&self, id: Id) -> E {
        match self.f.g.constante(id).and_then(|c| Some((c, if c == crate::ir::estado_fp(self.f.conv.ptr) { crate::c::ESTADO_FP.into() } else { self.nom.dato_en_memoria(c)? }))) {
            Some((c, n)) => E::Dato(c, n),
            None => self.a(id, Ty::N(64)),
        }
    }
    fn def(&self, id: Id) -> E {
        let g = &self.f.g;
        let w = g.w(id);
        let bx = Box::new;
        let nat = self.natural(id);
        if let Some(d) = pila(g, id) {
            // La cima del marco se nombra desde el propio marco: así las restas entre punteros a la pila
            // (`&yy[j] - yy`) cuadran también en el C, donde `marco` no está pegado a la pila de entrada.
            let e = if d > 0 || d == 0 && self.f.marco.is_none() { E::Entrada(d) } else { E::Marco(d - self.f.marco.map_or(0, |m| m.0)) };
            return if w == 64 { e } else { E::Cast(Ty::N(w), Box::new(e)) };
        }
        match g.n(id) {
            Nodo::Const(c) if w == 64 && self.nom.dato(c).is_some() => E::Dato(c, self.nom.dato(c).unwrap()),
            Nodo::Const(c) if w == 32 && self.nom.dato_corto(c).is_some() => E::Cast(Ty::N(32), bx(E::Dato(c, self.nom.dato_corto(c).unwrap()))),
            Nodo::Const(c) => E::Num(c, if w == 1 { Ty::Bool } else if w == 64 { Ty::N(64) } else { Ty::I(w) }),
            Nodo::Reg(r) => E::Var(format!("registro_{}", r.0), con_ancho(Ty::N(64), w)),
            Nodo::Phi(_) | Nodo::Indef(_) => unreachable!("hoja sin variable"),
            Nodo::Tmp(t) => match &self.linea[&t] {
                Ef::Leer { w, dir, .. } => E::Mem(Ty::N(*w), bx(self.lugar(*dir))),
                Ef::Dividir { r, w, signo, hi, lo, d, .. } => {
                    let ty = if *signo { Ty::I(*w) } else { Ty::N(*w) };
                    let resto = *r == t;
                    let simple = if *signo {
                        matches!(g.n(*hi), Nodo::Bin(B::Sar, x, k) if x == *lo && g.constante(k) == Some(*w as u64 - 1))
                            || matches!((g.constante(*hi), g.constante(*lo)), (Some(h), Some(l)) if h == if crate::ir::signo(l, *w) < 0 { masc(*w) } else { 0 })
                    } else {
                        g.constante(*hi) == Some(0)
                    };
                    if simple && *w >= 32 {
                        E::Div { resto, t: ty, a: bx(self.a(*lo, ty)), b: bx(self.a(*d, ty)) }
                    } else {
                        E::DivLarga { resto, t: ty, hi: bx(self.a(*hi, ty)), lo: bx(self.a(*lo, ty)), b: bx(self.a(*d, ty)) }
                    }
                }
                _ => unreachable!(),
            },
            Nodo::Un(op, a) => {
                let wa = g.w(a);
                match op {
                    U::Trunc => {
                        let e = self.exp(a);
                        if let Ty::F(x) = tipo(&e) {
                            return E::Cast(Ty::N(w), bx(E::Bits(Ty::N(x), bx(e))));
                        }
                        // La variable puede guardar solo los bits que se usan.
                        if let Some((n, t)) = self.var.get(&a) {
                            if t.bits() == w {
                                return E::Var(n.clone(), *t);
                            }
                        }
                        E::Cast(if w == 1 { Ty::N(8) } else { con_ancho(nat, w) }, bx(e)).uno(w)
                    }
                    U::Zext if wa == 1 => E::Cast(Ty::I(w), bx(self.exp(a))),
                    U::Zext => E::Cast(Ty::N(w), bx(self.a(a, Ty::N(wa)))),
                    U::Sext if wa == 1 => cortar(E::Un(U::Neg, Ty::I(w.max(32)), bx(E::Cast(Ty::I(w.max(32)), bx(self.exp(a))))), w),
                    U::Sext => E::Cast(Ty::I(w), bx(self.a(a, Ty::I(wa)))),
                    U::Not if w == 1 => E::Un(op, Ty::Bool, bx(self.a(a, Ty::Bool))),
                    U::Not | U::Neg => cortar(E::Un(op, nat, bx(self.a(a, nat))), w),
                    U::FSqrt => E::Un(op, Ty::F(w), bx(self.a(a, Ty::F(wa)))),
                    U::FConv => E::Cast(Ty::F(w), bx(self.a(a, Ty::F(wa)))),
                    U::DeNat => E::Cast(Ty::F(w), bx(self.a(a, Ty::N(wa)))),
                    U::DeInt => E::Cast(Ty::F(w), bx(self.a(a, Ty::I(wa)))),
                    U::AInt | U::AIntRedondeo => E::Un(op, Ty::I(w), bx(self.a(a, Ty::F(wa)))),
                    U::FSuelo | U::FTecho | U::FTrunca | U::FLejos | U::FPar => E::Un(op, Ty::F(w), bx(self.a(a, Ty::F(wa)))),
                    _ => E::Un(op, Ty::N(w), bx(self.a(a, Ty::N(wa)))),
                }
            }
            Nodo::Bin(op, a, b) => {
                let wa = g.w(a);
                let t = match op {
                    _ if wa == 1 => Ty::Bool,
                    B::Slt | B::MulHS | B::Sar => Ty::I(wa),
                    B::Ult | B::MulHU | B::Shr => Ty::N(wa),
                    B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FEq | B::FLt | B::FDesord => Ty::F(wa),
                    B::Eq => con_ancho(self.natural(a), wa).entero(),
                    _ => nat.entero(),
                };
                if op == B::Or {
                    if let Some((x, k)) = rotacion(g, a, b) {
                        return E::Rotl(Ty::N(w), bx(self.a(x, Ty::N(w))), bx(self.a(k, Ty::N(w))));
                    }
                }
                if let (B::Add, Some(k)) = (op, g.constante(b)) {
                    let s = signo(k, w);
                    if s < 0 && s != signo(1 << (w - 1), w) {
                        // Restar la dirección de un dato: también se cita por su nombre.
                        let n = s.unsigned_abs();
                        let resta = match self.nom.dato(n).filter(|_| w == 64) { Some(d) => como(E::Dato(n, d), t), None => E::Num(n, t) };
                        return cortar(E::Bin(B::Sub, t, bx(self.a(a, t)), bx(resta)), w);
                    }
                }
                if matches!(op, B::Shl | B::Shr | B::Sar) {
                    let k = self.a(b, Ty::N(wa));
                    // `(c ? 65 : 67) << 56` desplaza un `int`: lo que se elige entre constantes lleva delante su tipo.
                    let x = self.a(a, t);
                    let x = if matches!(x, E::Si(..)) && crate::maquina::tipo_de(&x, &|_| None).bits() < wa { E::Cast(t, bx(x)) } else { x };
                    let e = cortar(E::Bin(op, t, bx(x.clone()), bx(k.clone())), w);
                    if cabe(g, b, wa) {
                        return e;
                    }
                    let fuera = if op == B::Sar {
                        cortar(E::Bin(op, t, bx(x), bx(E::Num(wa as u64 - 1, Ty::N(wa)))), w)
                    } else {
                        E::Num(0, tipo(&e))
                    };
                    return E::Si(bx(E::Bin(B::Ult, Ty::N(wa), bx(k), bx(E::Num(wa as u64, Ty::N(wa))))), bx(e), bx(fuera));
                }
                cortar(E::Bin(op, t, bx(self.a(a, t)), bx(self.a(b, t))), w)
            }
            #[cfg(feature = "ampliado")]
            Nodo::Fma(a, b, c) => E::Fma(Ty::F(w), Box::new([a, b, c].map(|x| self.a(x, Ty::F(w))))),
            #[cfg(feature = "ampliado")]
            Nodo::Real80(op, parte, v) => {
                use crate::f80::X;
                let uno = match op { X::DeEntero => Ty::I(64), X::DeF32 => Ty::F(32), X::DeF64 => Ty::F(64), _ => Ty::N(64) };
                let t = match op { X::AF32 | X::AF64 => Ty::F(w), X::AEntero(_) => Ty::I(w), X::Igual | X::Menor | X::Desord => Ty::Bool, _ => Ty::N(w) };
                let [m, se, n, sf] = v;
                E::X87(op, parte, t, Box::new([self.a(m, uno), self.a(se, Ty::N(g.w(se))), self.a(n, Ty::N(g.w(n))), self.a(sf, Ty::N(g.w(sf)))]))
            }
            Nodo::Si(c, a, b) => {
                let t = if w == 1 { Ty::Bool } else { nat };
                E::Si(bx(self.a(c, Ty::Bool)), bx(self.a(a, t)), bx(self.a(b, t)))
            }
        }
    }

    // ---- Sentencias ----
    fn bloque(&self, b: usize) -> Vec<S> {
        let x = &self.f.b[b];
        let mut v = vec![];
        for (k, (dir_i, e)) in x.ef.iter().enumerate() {
            self.antes(b, k, &mut v);
            let desde = v.len();
            match e {
                Ef::Leer { t, .. } => self.asigna_tmp(*t, &mut v, e),
                Ef::Dividir { q, r, .. } => {
                    self.asigna_tmp(*q, &mut v, e);
                    self.asigna_tmp(*r, &mut v, e);
                }
                Ef::Escribir { dir, val, .. } => {
                    let e = self.exp(*val);
                    let e = if matches!(e, E::Dato(..)) { e } else if let Some(c) = self.f.g.constante(*val) { E::Num(c, Ty::I(self.f.g.w(*val))) } else { e };
                    v.push(S::Guarda(tipo(&e), self.lugar(*dir), e, *dir_i));
                }
                Ef::Llamar { t, flot, seg, st, a, args, firma, go, .. } => {
                    let a = match a {
                        Objetivo::Directo(d) => Dest::Func(*d, self.nom.funcion(*d)),
                        Objetivo::Importada(d) => Dest::Ranura(*d, self.nom.importada(*d)),
                        Objetivo::Indirecto(x) => Dest::Puntero(self.a(*x, Ty::N(64))),
                    };
                    let (mut r, mut r2) = (self.var_tmp(*t).filter(|_| !self.f.es_resto(*t) || self.var_tmp(*flot).is_none()).or(self.var_tmp(*flot)), self.var_tmp(*seg).map(|v| v.0));
                    // Con un resultado real, el segundo registro de los enteros es un resto: C no puede recoger los dos.
                    if matches!(r, Some((_, Ty::F(_)))) && r2.as_ref().is_some_and(|n| !n.ends_with("d.b")) { r2 = None }
                    if st.iter().any(|t| self.var_tmp(*t).is_some()) {
                        (r, r2) = (Some((format!("r{}l.p.m", st[0]), Ty::N(64))), Some(format!("r{}l.p.se", st[0])));
                    }
                    let mut mas = vec![];
                    if let Some(g) = go && let Ret::Varios(..) = g.ret {
                        mas = g.mas.iter().enumerate().filter_map(|(k, t)| self.var_tmp(*t).map(|v| (k, v.0, v.1))).collect();
                        r = None;
                    }
                    let vect = self.f.vectoriales.get(dir_i).cloned().unwrap_or(0..0);
                    let mut args: Vec<E> = args.iter().enumerate().map(|(k, x)| {
                        let p = firma.as_ref().and_then(|f| f.params.get(k));
                        match p {
                            None if vect.contains(&k) && self.f.g.w(*x) == 64 => self.a(*x, Ty::F(64)),
                            // El mismo valor puede estar además en un registro entero: si va delante, no debe ocupar uno vectorial.
                            None if matches!(self.natural(*x), Ty::F(_)) => self.a(*x, Ty::N(self.f.g.w(*x))),
                            Some((Lugar::Flotante(_), w)) => self.a(*x, Ty::F(*w)),
                            // El prototipo convierte entre enteros del mismo ancho.
                            Some((_, w)) => match self.exp(*x) { E::Cast(c @ (Ty::I(_) | Ty::N(_)), a) if c.bits() == *w && tipo(&a).bits() == *w && !matches!(tipo(&a), Ty::F(_)) => *a,
                                // Los bits de un flotante: sin decirlo, C convertiría su valor.
                                e if matches!(tipo(&e), Ty::F(_)) => self.a(*x, Ty::N(self.f.g.w(*x))), e => e },
                            _ => self.exp(*x),
                        }
                    }).collect();
                    let ret = firma.as_ref().map_or(Ret::Desconocido, |f| f.ret);
                    if sin_prototipo(&a, r.as_ref(), r2.as_ref(), ret) || otros_varios(&a, &mas, ret) || firma.as_ref().is_some_and(|f| f.variadica) {
                        // Nada ensancha ahí los argumentos: se escribe. Una constante, para C, es un `int`.
                        for (e, (l, w)) in args.iter_mut().zip(firma.iter().flat_map(|f| &f.params)) {
                            if *w == 64 && !matches!(l, Lugar::Flotante(_)) && (matches!(e, E::Num(..)) || tipo(e).bits() < 64) {
                                *e = E::Cast(Ty::N(64), Box::new(std::mem::replace(e, E::Num(0, Ty::Bool))));
                            }
                        }
                    }
                    v.push(S::Llama { r, r2, mas, a, args, dir: *dir_i, ret });
                }
            }
            for s in &mut v[desde..] {
                if let S::Asigna(.., d) = s { *d = *dir_i }
            }
        }
        self.antes(b, FIN, &mut v);
        v
    }
    fn var_tmp(&self, t: u32) -> Option<(String, Ty)> {
        self.ids.get(&Nodo::Tmp(t))?.iter().find_map(|i| self.var.get(i)).cloned()
    }
    fn asigna_tmp(&self, t: u32, v: &mut Vec<S>, e: &Ef) {
        if let Some((n, ty)) = self.var_tmp(t) {
            // Se escribe como si fuera en línea, y se guarda en su variable.
            let g = Gen { linea: [(t, e.clone())].into_iter().collect(), ..self.vista() };
            let id = *self.ids[&Nodo::Tmp(t)].iter().find(|i| self.var.contains_key(i)).unwrap();
            let mut g = g;
            g.linea.extend(self.linea.iter().map(|(k, v)| (*k, v.clone())));
            v.push(S::Asigna(n, ty, como(g.def(id), ty), 0));
        }
    }
    fn vista(&self) -> Gen<'_> {
        Gen {
            f: self.f, nom: self.nom, var: self.var.clone(), nat: self.nat.clone(), linea: FxHashMap::default(), mat: FxHashMap::default(), vars: vec![], vida: vec![], conteo: 0,
            rpo_n: vec![], idom: vec![], hijos_dom: vec![], bucles: FxHashMap::default(), fundidos: vec![], ids: self.ids.clone(),
        }
    }
    fn antes(&self, b: usize, k: usize, v: &mut Vec<S>) {
        for id in self.mat.get(&(b, k)).into_iter().flatten() {
            let (n, t) = self.var[id].clone();
            v.push(S::Asigna(n, t, como(self.def(*id), t), 0));
        }
    }
    /// Copias de las phi al pasar de `b` a `s`, como asignación simultánea.
    fn copias(&self, b: usize, s: usize) -> Vec<S> {
        let Some(k) = self.f.b[s].pred.iter().position(|p| *p == b) else { return vec![] };
        let mut ps: Vec<_> = self.f.phis.iter().filter(|p| p.1.b == s).collect();
        ps.sort_unstable_by_key(|p| *p.0);
        let mut pend: Vec<(String, Ty, E)> = vec![];
        for (p, f) in ps {
            let Some(id) = self.ids.get(&Nodo::Phi(*p)).map(|v| v[0]) else { continue };
            let Some((n, t)) = self.var.get(&id).cloned() else { continue };
            if matches!(self.f.g.n(f.args[k]), Nodo::Indef(_)) || f.args[k] == id {
                continue;
            }
            let e = self.a(f.args[k], t);
            if !matches!(&e, E::Var(m, _) if *m == n) {
                pend.push((n, t, e));
            }
        }
        let mut v = vec![];
        while !pend.is_empty() {
            // Primero las que nadie más necesita leer.
            let libre = (0..pend.len()).find(|&i| !pend.iter().enumerate().any(|(j, x)| j != i && usa_var(&x.2, &pend[i].0)));
            match libre {
                Some(i) => {
                    let (n, t, e) = pend.remove(i);
                    if !matches!(&e, E::Var(m, _) if *m == n) { v.push(S::Asigna(n, t, e, 0)); }
                }
                None => {
                    let (n, t, _) = pend[0].clone();
                    let aux = format!("{n}_ant");
                    v.push(S::Asigna(aux.clone(), t, E::Var(n.clone(), t), 0));
                    pend.iter_mut().for_each(|x| cambia_var(&mut x.2, &n, &aux));
                }
            }
        }
        v
    }
    fn final_plano(&self, b: usize) -> Vec<S> {
        self.fin(b, &|s| {
            let mut v = self.copias(b, s);
            v.push(S::Ve(s));
            v
        })
    }
    fn fin(&self, b: usize, arista: &dyn Fn(usize) -> Vec<S>) -> Vec<S> {
        match &self.f.b[b].fin {
            FinB::Ir(s) => arista(*s),
            FinB::Rama { c, si, no } => vec![S::Si(self.a(*c, Ty::Bool), arista(*si), arista(*no))],
            FinB::Salto { v, casos, otro } => {
                // Una tabla de saltos relativa guarda distancias a sí misma: se comparan esas, que no
                // dependen de dónde quede la tabla.
                let g = &self.f.g;
                let tabla = match g.n(*v) {
                    Nodo::Bin(B::Add, x, k) if g.w(*v) == 64 => g.constante(k).and_then(|k| Some((x, k, self.nom.dato(k)?))),
                    _ => None,
                };
                let (valor, base) = match tabla {
                    Some((_, k, d)) if self.var.contains_key(v) => (E::Bin(B::Sub, Ty::N(64), Box::new(self.a(*v, Ty::N(64))), Box::new(E::Dato(k, d))), k),
                    Some((x, k, _)) => (self.a(x, Ty::N(64)), k),
                    None => (self.exp(*v), 0),
                };
                let mut cs: Vec<(Vec<u64>, usize)> = vec![];
                for (k, s) in casos {
                    let k = k.wrapping_sub(base);
                    match cs.iter_mut().find(|c| c.1 == *s) {
                        Some(c) => c.0.push(k),
                        None => cs.push((vec![k], *s)),
                    }
                }
                let cs = cs.into_iter().map(|(k, s)| (k, arista(s))).collect();
                vec![S::Conmuta(valor, cs, otro.map_or(vec![S::Trampa], arista))]
            }
            FinB::Retorna { mas, .. } if let Ret::Varios(e, _) = self.f.ret => vec![S::RetornaVarios(mas.iter().enumerate().map(|(k, x)| self.a(*x, if k < e as usize { Ty::N(64) } else { Ty::F(64) })).collect())],
            FinB::Retorna { ent, seg, .. } if self.f.ret == Ret::Par => vec![S::RetornaPar(self.a(*ent, Ty::N(64)), self.a(*seg, Ty::N(64)))],
            FinB::Retorna { ent, seg, .. } if self.f.ret == Ret::ParFlot => vec![S::RetornaPar(self.a(*ent, Ty::F(64)), self.a(*seg, Ty::F(64)))],
            FinB::Retorna { ent, seg, .. } if self.f.ret == Ret::Real80 => vec![S::RetornaPar(self.a(*ent, Ty::N(64)), self.a(*seg, Ty::N(16)))],
            FinB::Retorna { ent, flot, .. } => vec![S::Retorna(match self.f.ret {
                Ret::Nada | Ret::Par | Ret::ParFlot | Ret::Real80 | Ret::Varios(..) => None,
                Ret::Flotante(w) => Some(self.a(*flot, Ty::F(w))),
                Ret::Entero(w) => Some(self.a(*ent, Ty::I(w))),
                Ret::Desconocido => Some(self.a(*ent, Ty::I(64))),
            })],
            FinB::Trampa | FinB::Indirecto { .. } => vec![S::Trampa],
        }
    }

    // ---- Flujo ----
    fn arbol(&mut self, x: usize) -> Result<Vec<S>, String> {
        // Los nodos dominados que quedan fuera de un bucle van detrás de él.
        let lazo = self.bucles.get(&x).cloned();
        let mut dentro = vec![];
        let mut fuera = vec![];
        self.repartir(x, &lazo, &mut dentro, &mut fuera);
        let mut v = self.bloque(x);
        let arista = |g: &Self, s: usize| -> Vec<S> {
            let mut v = g.copias(x, s);
            v.push(S::Ve(s));
            v
        };
        v.extend(self.fin(x, &|s| arista(self, s)));
        dentro.sort_by_key(|b| self.rpo_n[*b]);
        fuera.sort_by_key(|b| self.rpo_n[*b]);
        for y in dentro {
            v.push(S::Etiqueta(y));
            v.extend(self.arbol(y)?);
        }
        if lazo.is_some() {
            // La cabecera se repite: ir a ella es continuar.
            let mut w = vec![S::Bucle(v)];
            sustituye_ve(&mut w, x);
            v = w;
        }
        for y in fuera {
            v.push(S::Etiqueta(y));
            v.extend(self.arbol(y)?);
        }
        Ok(v)
    }
    fn repartir(&mut self, x: usize, lazo: &Option<FxHashSet<usize>>, dentro: &mut Vec<usize>, fuera: &mut Vec<usize>) {
        for y in std::mem::take(&mut self.hijos_dom[x]) {
            if lazo.as_ref().is_some_and(|l| !l.contains(&y)) { fuera.push(y) } else { dentro.push(y) }
        }
        // Los descendientes que salen de este bucle también van detrás.
        if let Some(l) = lazo {
            let mut pend = dentro.clone();
            while let Some(z) = pend.pop() {
                let hs = std::mem::take(&mut self.hijos_dom[z]);
                for h in hs {
                    if l.contains(&h) {
                        self.hijos_dom[z].push(h);
                        pend.push(h);
                    } else {
                        fuera.push(h);
                    }
                }
            }
        }
        let _ = &self.fundidos;
    }
}

fn comun(idom: &[usize], n: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        while n[a] > n[b] {
            a = idom[a];
        }
        while n[b] > n[a] {
            b = idom[b];
        }
    }
    a
}
pub fn con_ancho(t: Ty, w: u8) -> Ty {
    match t {
        _ if w == 1 => Ty::Bool,
        Ty::I(_) => Ty::I(w),
        Ty::F(x) if x == w => t,
        _ => Ty::N(w),
    }
}
impl Ty {
    fn entero(self) -> Ty {
        if let Ty::F(w) = self { Ty::N(w) } else { self }
    }
}
impl E {
    /// Para un solo bit, `x & 1` en vez de una conversión.
    fn uno(self, w: u8) -> E {
        match self {
            E::Cast(_, a) if w == 1 => {
                let t = tipo(&a);
                E::Un(U::Not, Ty::Bool, Box::new(E::Bin(B::Eq, t, Box::new(cortar(E::Bin(B::And, t, a, Box::new(E::Num(1, t))), t.bits())), Box::new(E::Num(0, t)))))
            }
            e => e,
        }
    }
}
/// Vuelve al ancho corto tras la promoción a `int`.
fn cortar(e: E, w: u8) -> E {
    if w < 32 && w > 1 && tipo(&e).bits() == 32 { E::Cast(Ty::N(w), Box::new(e)) } else { e }
}
/// Asignar, guardar y devolver ya convierten entre enteros: ese cambio de tipo sobra.
fn sin_conversion(e: E, t: Ty) -> E {
    match e {
        E::Cast(c, a) if c == t && !matches!(tipo(&a), Ty::F(_)) && !matches!(t, Ty::F(_) | Ty::Bool) => sin_conversion(*a, t),
        // Pasar por un tipo intermedio que no pierde ni inventa bits da lo mismo.
        E::Cast(c, a) if c.bits() == t.bits() && matches!((c, t), (Ty::I(_) | Ty::N(_), Ty::I(_) | Ty::N(_))) && !matches!(tipo(&a), Ty::F(_)) => sin_conversion(*a, t),
        e => e,
    }
}
fn limpia_conversiones(v: &mut [S], ret: Option<Ty>) {
    for s in v {
        match s {
            S::Asigna(_, t, e, _) | S::Guarda(t, _, e, _) => *e = sin_conversion(std::mem::replace(e, E::Num(0, Ty::Bool)), *t),
            S::Retorna(Some(e)) => if let Some(t) = ret { *e = sin_conversion(std::mem::replace(e, E::Num(0, Ty::Bool)), t) },
            _ => {}
        }
        ramas(s).into_iter().for_each(|r| limpia_conversiones(r, ret));
    }
}
fn como(e: E, t: Ty) -> E {
    let d = tipo(&e);
    if d == t {
        return e;
    }
    match (&e, t) {
        // Al ensanchar un entero con signo se conserva su valor, no sus bits.
        (E::Num(v, Ty::I(w)), Ty::I(_) | Ty::N(_)) if *w < t.bits() => E::Num(crate::ir::signo(*v, *w) as u64 & masc(t.bits()), t),
        (E::Num(v, _), _) => E::Num(*v & masc(t.bits()), t),
        (E::Mem(x, a), _) if x.bits() == t.bits() => E::Mem(t, a.clone()),
        (E::Cast(x @ (Ty::I(_) | Ty::N(_)), a), Ty::I(_) | Ty::N(_)) if x.bits() == t.bits() && tipo(a).bits() >= t.bits() && !matches!(tipo(a), Ty::F(_)) => E::Cast(t, a.clone()),
        // La ayuda da un natural: con signo hay que decirlo, o `double_bits(x) < 0` no se cumpliría nunca.
        (_, Ty::I(w)) if matches!(d, Ty::F(_)) => E::Cast(t, Box::new(E::Bits(Ty::N(w), Box::new(e)))),
        (_, Ty::F(_)) | (_, Ty::I(_) | Ty::N(_)) if matches!(d, Ty::F(_)) != matches!(t, Ty::F(_)) => E::Bits(t, Box::new(e)),
        _ => E::Cast(t, Box::new(e)),
    }
}
/// `(x << k) | (x >> (w - k))`
fn rotacion(g: &Grafo, a: Id, b: Id) -> Option<(Id, Id)> {
    let (a, b) = if matches!(g.n(a), Nodo::Bin(B::Shl, ..)) { (a, b) } else { (b, a) };
    let (Nodo::Bin(B::Shl, x, k), Nodo::Bin(B::Shr, y, j)) = (g.n(a), g.n(b)) else { return None };
    let w = g.w(a) as u64;
    let resto = |p: Id, q: Id| match g.n(q) {
        Nodo::Bin(B::Sub, m, r) => g.constante(m) == Some(w) && r == p,
        _ => matches!((g.constante(p), g.constante(q)), (Some(p), Some(q)) if p + q == w),
    };
    if x == y && cabe(g, k, w as u8) && resto(k, j) { Some((x, k)) } else { None }
}
/// ¿La cuenta de un desplazamiento es siempre menor que el ancho?
fn cabe(g: &Grafo, k: Id, w: u8) -> bool {
    match g.n(k) {
        Nodo::Const(c) => c < w as u64,
        Nodo::Bin(B::And, _, m) => g.constante(m).is_some_and(|m| m < w as u64),
        Nodo::Un(U::Zext, x) => cabe(g, x, w),
        _ => false,
    }
}

fn recorre(e: &E, f: &mut dyn FnMut(&str)) {
    match e {
        E::Var(n, _) => f(n),
        E::Num(..) | E::Marco(_) | E::Entrada(_) | E::Dato(..) => {}
        E::Cast(_, a) | E::Bits(_, a) | E::Un(_, _, a) | E::Mem(_, a) | E::Campo { base: a, .. } | E::Apunta(a, _) => recorre(a, f),
        E::Indice { base: a, i: b, .. } => { recorre(a, f); recorre(b, f) }
        E::Bin(_, _, a, b) | E::Div { a, b, .. } | E::Rotl(_, a, b) => { recorre(a, f); recorre(b, f) }
        E::Si(a, b, c) | E::DivLarga { hi: a, lo: b, b: c, .. } => { recorre(a, f); recorre(b, f); recorre(c, f) }
        E::Fma(_, v) => v.iter().for_each(|x| recorre(x, f)),
        E::X87(_, _, _, v) => v.iter().for_each(|x| recorre(x, f)),
    }
}
fn usa_var(e: &E, n: &str) -> bool {
    let mut s = false;
    recorre(e, &mut |x| s |= x == n);
    s
}
fn cambia_var(e: &mut E, de: &str, a: &str) {
    match e {
        E::Var(n, _) => if n == de { *n = a.into() },
        E::Num(..) | E::Marco(_) | E::Entrada(_) | E::Dato(..) => {}
        E::Cast(_, x) | E::Bits(_, x) | E::Un(_, _, x) | E::Mem(_, x) | E::Campo { base: x, .. } | E::Apunta(x, _) => cambia_var(x, de, a),
        E::Indice { base: x, i: y, .. } => { cambia_var(x, de, a); cambia_var(y, de, a) }
        E::Bin(_, _, x, y) | E::Div { a: x, b: y, .. } | E::Rotl(_, x, y) => { cambia_var(x, de, a); cambia_var(y, de, a) }
        E::Si(x, y, z) | E::DivLarga { hi: x, lo: y, b: z, .. } => { cambia_var(x, de, a); cambia_var(y, de, a); cambia_var(z, de, a) }
        E::Fma(_, v) => v.iter_mut().for_each(|x| cambia_var(x, de, a)),
        E::X87(_, _, _, v) => v.iter_mut().for_each(|x| cambia_var(x, de, a)),
    }
}
fn nombres(v: &[S], u: &mut FxHashSet<String>) {
    let mut e = |x: &E| recorre(x, &mut |n| { u.insert(n.into()); });
    for s in v {
        match s {
            S::Asigna(_, _, x, _) | S::Retorna(Some(x)) => e(x),
            S::Guarda(_, a, b, _) | S::RetornaPar(a, b) => { e(a); e(b) }
            S::RetornaVarios(v) => v.iter().for_each(&mut e),
            S::Llama { args, a, .. } => {
                args.iter().for_each(&mut e);
                if let Dest::Puntero(x) = a { e(x) }
            }
            S::Si(c, ..) | S::Mientras(c, _) | S::Hasta(_, c) | S::Conmuta(c, ..) => e(c),
            _ => {}
        }
    }
    for s in v {
        match s {
            S::Si(_, a, b) => { nombres(a, u); nombres(b, u) }
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) => nombres(a, u),
            S::Conmuta(_, c, d) => { c.iter().for_each(|x| nombres(&x.1, u)); nombres(d, u) }
            S::Asigna(n, ..) => { u.insert(n.clone()); }
            S::Llama { r, r2, mas, .. } => { u.extend(r.iter().map(|r| r.0.clone())); u.extend(r2.clone()); u.extend(mas.iter().map(|m| m.1.clone())); }
            _ => {}
        }
    }
}

/// Declara las copias que rompen un intercambio de variables (`v_ant`).
fn auxiliares(v: &[S], vars: &mut Vec<(String, Ty)>) {
    for s in v {
        match s {
            S::Asigna(n, t, ..) if n.ends_with("_ant") && !vars.iter().any(|x| x.0 == *n) => vars.push((n.clone(), *t)),
            S::Si(_, a, b) => { auxiliares(a, vars); auxiliares(b, vars) }
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) => auxiliares(a, vars),
            S::Conmuta(_, c, d) => { c.iter().for_each(|x| auxiliares(&x.1, vars)); auxiliares(d, vars) }
            _ => {}
        }
    }
}
// ---- Limpieza del flujo ----

fn ramas(s: &mut S) -> Vec<&mut Vec<S>> {
    match s {
        S::Si(_, a, b) => vec![a, b],
        S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) => vec![a],
        S::Conmuta(_, c, d) => c.iter_mut().map(|x| &mut x.1).chain([d]).collect(),
        _ => vec![],
    }
}
/// Dentro del bucle recién formado, volver a la cabecera es `continue`; desde uno interior queda el salto.
fn sustituye_ve(v: &mut [S], x: usize) {
    fn va(v: &mut Vec<S>, x: usize, propio: bool) -> bool {
        let mut hay = false;
        for s in v.iter_mut() {
            if *s == S::Ve(x) {
                if propio { *s = S::Continua } else { hay = true }
                continue;
            }
            let otro = matches!(s, S::Bucle(_) | S::Mientras(..) | S::Hasta(..));
            for r in ramas(s) {
                hay |= va(r, x, propio && !otro);
            }
        }
        hay
    }
    if let S::Bucle(b) = &mut v[0] {
        if va(b, x, true) {
            b.insert(0, S::Etiqueta(x));
        }
    }
}
fn cuenta(v: &[S], m: &mut FxHashMap<usize, u32>) {
    for s in v {
        match s {
            S::Ve(l) => *m.entry(*l).or_default() += 1,
            S::Si(_, a, b) => { cuenta(a, m); cuenta(b, m) }
            S::Mientras(_, a) | S::Hasta(a, _) | S::Bucle(a) => cuenta(a, m),
            S::Conmuta(_, c, d) => { c.iter().for_each(|x| cuenta(&x.1, m)); cuenta(d, m) }
            _ => {}
        }
    }
}
fn termina(v: &[S]) -> bool {
    match v.last() {
        Some(S::Ve(_) | S::Rompe | S::Continua | S::Retorna(_) | S::RetornaPar(..) | S::RetornaVarios(_) | S::Trampa) => true,
        Some(S::Si(_, a, b)) => termina(a) && termina(b),
        Some(S::Bucle(b)) => !rompe(b),
        _ => false,
    }
}
fn rompe(v: &[S]) -> bool {
    v.iter().any(|s| match s {
        S::Rompe => true,
        S::Si(_, a, b) => rompe(a) || rompe(b),
        _ => false,
    })
}
/// Hay un `continue` que pertenece a este bucle.
fn continua(v: &[S]) -> bool {
    v.iter().any(|s| match s {
        S::Continua => true,
        S::Si(_, a, b) => continua(a) || continua(b),
        S::Conmuta(_, c, d) => c.iter().any(|x| continua(&x.1)) || continua(d),
        _ => false,
    })
}
fn negar(e: E) -> E {
    match e {
        E::Un(U::Not, Ty::Bool, a) => *a,
        E::Bin(B::And, Ty::Bool, a, b) => E::Bin(B::Or, Ty::Bool, Box::new(negar(*a)), Box::new(negar(*b))),
        E::Bin(B::Or, Ty::Bool, a, b) => E::Bin(B::And, Ty::Bool, Box::new(negar(*a)), Box::new(negar(*b))),
        e => E::Un(U::Not, Ty::Bool, Box::new(e)),
    }
}

/// Qué ocurre si la lista termina sin saltar.
#[derive(Clone, Default)]
struct Sigue {
    /// Etiquetas a las que se llega sin hacer nada.
    et: Vec<usize>,
    /// Se vuelve a la cabecera del bucle.
    bucle: bool,
    /// Etiquetas a las que lleva un `break`.
    rompe: Vec<usize>,
    /// Fin de la función.
    ret: bool,
}

fn ordenar(v: &mut Vec<S>) {
    for _ in 0..50 {
        let antes = v.clone();
        pasada(v, &Sigue { ret: true, ..Default::default() });
        let mut m = FxHashMap::default();
        cuenta(v, &mut m);
        subir(v, &m);
        repetir_retornos(v);
        retorno_directo(v);
        let mut m = FxHashMap::default();
        cuenta(v, &mut m);
        sin_etiquetas(v, &m);
        if *v == antes {
            break;
        }
    }
}
fn sin_etiquetas(v: &mut Vec<S>, m: &FxHashMap<usize, u32>) {
    v.retain(|s| !matches!(s, S::Etiqueta(l) if !m.contains_key(l)));
    for s in v {
        ramas(s).into_iter().for_each(|r| sin_etiquetas(r, m));
    }
}
/// Un bucle con su etiqueta delante no la necesita también dentro: saltar a una u otra es lo mismo.
fn etiquetas_dobles(v: &mut [S]) {
    let mut antes = vec![];
    for s in v {
        if let S::Etiqueta(l) = s {
            antes.push(*l);
            continue;
        }
        if let S::Bucle(b) | S::Hasta(b, _) = s {
            while matches!(b.first(), Some(S::Etiqueta(l)) if antes.contains(l)) {
                b.remove(0);
            }
        }
        antes.clear();
        ramas(s).into_iter().for_each(|r| etiquetas_dobles(r));
    }
}
/// Un final corto (`return x`) se lee mejor en cada sitio que con un salto hasta él.
fn repetir_retornos(v: &mut Vec<S>) {
    fn busca(v: &mut [S], m: &mut FxHashMap<usize, S>) {
        for i in 0..v.len() {
            if let (S::Etiqueta(l), Some(r @ (S::Retorna(_) | S::RetornaPar(..) | S::RetornaVarios(_) | S::Trampa))) = (&v[i], v.get(i + 1)) {
                m.insert(*l, r.clone());
            }
            ramas(&mut v[i]).into_iter().for_each(|r| busca(r, m));
        }
    }
    fn cambia(v: &mut [S], m: &FxHashMap<usize, S>) {
        for s in v {
            if let S::Ve(l) = s {
                if let Some(r) = m.get(l) {
                    *s = r.clone();
                }
            }
            ramas(s).into_iter().for_each(|r| cambia(r, m));
        }
    }
    let mut m = FxHashMap::default();
    busca(v, &mut m);
    // Etiquetas al final de la función: caer en ellas es volver.
    for s in v.iter().rev() {
        let S::Etiqueta(l) = s else { break };
        m.insert(*l, S::Retorna(None));
    }
    cambia(v, &m);
}
/// `v = e; return v;` pasa a `return e;`
fn retorno_directo(v: &mut Vec<S>) {
    let mut i = 0;
    while i + 1 < v.len() {
        if let (S::Asigna(n, t, e, _), S::Retorna(Some(r))) = (&v[i], &v[i + 1]) {
            let nuevo = match r {
                E::Var(m, _) if m == n => Some(como(e.clone(), *t)),
                E::Cast(c, x) if matches!(&**x, E::Var(m, _) if m == n) => Some(como(como(e.clone(), *t), *c)),
                x if !usa_var(x, n) => Some(x.clone()),
                _ => None,
            };
            if let Some(e) = nuevo {
                v.splice(i..i + 2, [S::Retorna(Some(e))]);
                i = i.saturating_sub(1);
                continue;
            }
        }
        i += 1;
    }
    for s in v {
        ramas(s).into_iter().for_each(retorno_directo);
    }
}
/// Una etiqueta con un solo salto se lleva al sitio del salto, si nada más cae en ella.
fn subir(v: &mut Vec<S>, m: &FxHashMap<usize, u32>) {
    let mut i = 0;
    while i < v.len() {
        if let S::Etiqueta(l) = v[i] {
            if m.get(&l) == Some(&1) && i > 0 && termina(&v[..i]) {
                let fin = v[i + 1..].iter().position(|s| matches!(s, S::Etiqueta(_))).map_or(v.len(), |k| i + 1 + k);
                if termina(&v[i + 1..fin]) || fin == v.len() {
                    let cierra = termina(&v[i + 1..fin]);
                    let trozo: Vec<S> = v[i + 1..fin].to_vec();
                    // Un break o continue suelto cambiaría de bucle al moverlo.
                    if cierra && mover(&mut v[..i], l, &trozo) {
                        v.drain(i..fin);
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    for s in v {
        ramas(s).into_iter().for_each(|r| subir(r, m));
    }
}
fn mover(v: &mut [S], l: usize, t: &[S]) -> bool {
    let suelto = rompe(t) || continua(t);
    fn va(v: &mut Vec<S>, l: usize, t: &[S], suelto: bool) -> bool {
        if let Some(i) = v.iter().position(|s| *s == S::Ve(l)) {
            v.splice(i..i + 1, t.iter().cloned());
            return true;
        }
        v.iter_mut().any(|s| {
            let lazo = matches!(s, S::Bucle(_) | S::Mientras(..) | S::Hasta(..) | S::Conmuta(..));
            !(lazo && suelto) && ramas(s).into_iter().any(|r| va(r, l, t, suelto))
        })
    }
    v.iter_mut().any(|s| {
        let lazo = matches!(s, S::Bucle(_) | S::Mientras(..) | S::Hasta(..) | S::Conmuta(..));
        // Sacar código de un bucle a otro sitio está bien; meterlo dentro de uno empeora la lectura.
        !(lazo && (suelto || !matches!(s, S::Conmuta(..)))) && ramas(s).into_iter().any(|r| va(r, l, t, suelto))
    })
}

fn pasada(v: &mut Vec<S>, sig: &Sigue) {
    // Código tras un salto incondicional, hasta la siguiente etiqueta.
    let mut i = 0;
    while i < v.len() {
        if matches!(v[i], S::Ve(_) | S::Rompe | S::Continua | S::Retorna(_) | S::RetornaPar(..) | S::RetornaVarios(_) | S::Trampa) {
            let fin = v[i + 1..].iter().position(|s| matches!(s, S::Etiqueta(_))).map_or(v.len(), |k| i + 1 + k);
            v.drain(i + 1..fin);
        }
        i += 1;
    }
    for i in 0..v.len() {
        // Lo que viene después de la sentencia i.
        let mut s = Sigue { rompe: sig.rompe.clone(), ..Default::default() };
        let mut k = i + 1;
        while let Some(S::Etiqueta(l)) = v.get(k) {
            s.et.push(*l);
            k += 1;
        }
        if k == v.len() {
            s.et.extend(&sig.et);
            (s.bucle, s.ret) = (sig.bucle, sig.ret);
        }
        if let Some(S::Ve(l)) = v.get(k) {
            s.et.push(*l);
        }
        match &mut v[i] {
            S::Si(_, a, b) => { pasada(a, &s); pasada(b, &s) }
            S::Bucle(b) | S::Mientras(_, b) => pasada(b, &Sigue { et: vec![], bucle: true, rompe: s.et.clone(), ret: false }),
            S::Hasta(b, _) => pasada(b, &Sigue { et: vec![], bucle: false, rompe: s.et.clone(), ret: false }),
            S::Conmuta(_, cs, d) => {
                let dentro = Sigue { et: vec![], bucle: false, rompe: s.et.clone(), ret: false };
                cs.iter_mut().for_each(|c| pasada(&mut c.1, &dentro));
                pasada(d, &Sigue { et: s.et.clone(), bucle: s.bucle, rompe: s.et.clone(), ret: s.ret });
            }
            _ => {}
        }
    }
    // Saltos que sobran o que son un break.
    if let Some(S::Ve(l)) = v.last() {
        if sig.et.contains(l) {
            v.pop();
        } else if sig.rompe.contains(l) {
            *v.last_mut().unwrap() = S::Rompe;
        }
    }
    match v.last() {
        Some(S::Continua) if sig.bucle => { v.pop(); }
        Some(S::Retorna(None)) if sig.ret => { v.pop(); }
        _ => {}
    }
    for i in 0..v.len().saturating_sub(1) {
        if let (S::Ve(l), S::Etiqueta(m)) = (&v[i], &v[i + 1]) {
            if l == m {
                v.remove(i);
                break;
            }
        }
    }
    // Forma de los condicionales.
    let mut i = 0;
    while i < v.len() {
        if let S::Si(c, a, b) = &mut v[i] {
            if a.is_empty() && b.is_empty() {
                v.remove(i);
                continue;
            }
            if a.is_empty() {
                std::mem::swap(a, b);
                *c = negar(c.clone());
            }
            // La rama que termina va primero y la otra sigue sin sangría.
            if !b.is_empty() && !termina(a) && termina(b) {
                std::mem::swap(a, b);
                *c = negar(c.clone());
            }
            if !b.is_empty() && termina(a) {
                let r = std::mem::take(b);
                v.splice(i + 1..i + 1, r);
            }
        }
        // if (a) { if (b) X } -> if (a && b) X
        if let S::Si(c, a, b) = &mut v[i] {
            if b.is_empty() {
                if let [S::Si(c2, a2, b2)] = &mut a[..] {
                    if b2.is_empty() {
                        *c = E::Bin(B::And, Ty::Bool, Box::new(c.clone()), Box::new(c2.clone()));
                        *a = std::mem::take(a2);
                    }
                }
            }
        }
        // if (a) S; if (b) S;  con el mismo final -> if (a || b) S
        if i + 1 < v.len() {
            if let (S::Si(c, a, x), S::Si(d, b, y)) = (&v[i], &v[i + 1]) {
                if x.is_empty() && y.is_empty() && a == b && termina(a) {
                    v[i] = S::Si(E::Bin(B::Or, Ty::Bool, Box::new(c.clone()), Box::new(d.clone())), a.clone(), vec![]);
                    v.remove(i + 1);
                    continue;
                }
            }
        }
        // Bucles con condición.
        if let S::Bucle(b) = &mut v[i] {
            if let Some(S::Si(c, a, x)) = b.first() {
                if x.is_empty() && a[..] == [S::Rompe] {
                    let c = negar(c.clone());
                    b.remove(0);
                    v[i] = S::Mientras(c, std::mem::take(b));
                    i += 1;
                    continue;
                }
            }
            let n = b.len();
            // El final `if (c) continue; break;` o `if (c) break;` es un do-while.
            let cond = match &b[..] {
                [r @ .., S::Si(c, a, x)] if x.is_empty() && a[..] == [S::Rompe] && !continua(r) => Some((negar(c.clone()), n - 1)),
                [r @ .., S::Si(c, a, x), S::Rompe] if x.is_empty() && a[..] == [S::Continua] && !continua(r) => Some((c.clone(), n - 2)),
                _ => None,
            };
            if let Some((c, k)) = cond {
                b.truncate(k);
                v[i] = S::Hasta(std::mem::take(b), c);
            }
        }
        i += 1;
    }
}
impl Firma {
    /// Prototipo de C de una función importada; sin lista de parámetros si es variádica.
    pub fn declaracion(&self) -> String {
        let t = |l: Lugar, w: u8| if matches!(l, Lugar::Flotante(_)) { Ty::F(w) } else { Ty::N(w.max(8)) };
        let ps: Vec<_> = self.params.iter().map(|(l, w)| t(*l, *w).nombre()).collect();
        if let Ret::Varios(..) = self.ret { return format!("{} {}({})", crate::c::tipo_varios(self.ret.cuenta()), self.nombre, if ps.is_empty() { "void".into() } else { ps.join(", ") }) }
        let r = match self.ret { Ret::Varios(..) => unreachable!(), Ret::Nada => "void", Ret::Par => "par64", Ret::ParFlot => "par_doble", Ret::Real80 => "long double", Ret::Flotante(w) => Ty::F(w).nombre(), Ret::Entero(w) => Ty::I(w).nombre(), Ret::Desconocido => "uint64_t" };
        format!("{r} {}({})", self.nombre, if self.variadica { String::new() } else if ps.is_empty() { "void".into() } else { ps.join(", ") })
    }
}
