//! Estructuración del flujo a partir del árbol de dominadores. Todo grafo reducible sale con bucles, `if` y
//! `switch`; los saltos que no encajan en `break`/`continue` se escriben con `goto` a una etiqueta visible.
//! Las regiones irreducibles se emiten planas, con una etiqueta por bloque.

use crate::importar::negar;
use crate::ir::*;
use crate::ssa::dominadores;
use crate::tipos::Tipo;
use std::collections::HashMap;

/// Destino: región en la que es nodo directo y bloque de entrada.
type Clave = (u32, N);
const FIN: N = u32::MAX;

#[derive(Clone, Copy)]
enum Marco {
    Bucle { cab: Clave, sigue: Option<Clave> },
    Cambio { sigue: Option<Clave> },
}

#[derive(Clone, Copy, PartialEq)]
enum Clase {
    Bloque(N),
    Intento(u32),
}

struct Grafo {
    region: u32,
    nodos: Vec<(Clase, N)>,
    sucs: Vec<Vec<N>>,
    idom: Vec<N>,
    orden: Vec<u32>,
    hijos: Vec<Vec<N>>,
    /// Predecesores «hacia delante».
    n_pred: Vec<u32>,
    bucle: Vec<Option<Vec<bool>>>,
    local: HashMap<N, N>,
    levantado: Vec<bool>,
}

pub struct Est<'f> {
    f: &'f mut Func,
    marcos: Vec<Marco>,
    etiquetas: HashMap<Clave, N>,
    usadas: Vec<bool>,
    salidas: Vec<Vec<N>>,
    prof: u32,
    pub n_goto: usize,
}

type R<T> = Result<T, String>;

pub fn estructurar(f: &mut Func) -> R<Vec<Sent>> {
    let mut salidas: Vec<Vec<N>> = vec![vec![]; f.intentos.len()];
    for (i, b) in f.bloques.iter().enumerate().filter(|b| b.1.vivo) {
        for s in b.term.sucesores() {
            let rs = f.bloques[s as usize].region;
            // Regiones que se abandonan.
            let mut r = b.region;
            while r != 0 && !f.dentro(rs, r) {
                match f.regiones[r as usize].clase {
                    ClaseRegion::Try(t) | ClaseRegion::Man(t, _) | ClaseRegion::Filtro(t, _) => {
                        if !salidas[t as usize].contains(&s) {
                            salidas[t as usize].push(s);
                        }
                    }
                    ClaseRegion::Raiz => {}
                }
                r = f.regiones[r as usize].padre;
            }
            // Regiones en las que se entra: solo por su principio, y nunca a un manejador.
            let mut r = rs;
            while r != 0 && !f.dentro(b.region, r) {
                let g = &f.regiones[r as usize];
                if !matches!(g.clase, ClaseRegion::Try(_)) || g.entrada != s {
                    return Err(format!("el flujo entra a mitad de una región protegida desde IL_{:04x}", f.bloques[i].pos));
                }
                r = g.padre;
            }
        }
    }
    let mut e = Est { f, marcos: vec![], etiquetas: HashMap::new(), usadas: vec![], salidas, prof: 0, n_goto: 0 };
    let mut v = e.region(0, None)?;
    e.limpiar(&mut v);
    salidas_cortas(&mut v);
    Ok(v)
}

/// `On Error` de VB: el manejador vuelve a mitad del bloque que protege, cosa que C# no puede escribir. Se entra
/// otra vez por el principio con una variable que dice dónde seguir.
pub fn reentradas(f: &mut Func) {
    for i in 0..f.intentos.len() {
        let (r, mans) = (f.intentos[i].region, f.intentos[i].mans.iter().map(|m| m.region).collect::<Vec<_>>());
        if !f.intentos[i].vivo {
            continue;
        }
        let mut ent = f.regiones[r as usize].entrada;
        let mut dest: Vec<N> = Vec::new();
        let mut saltos: Vec<(usize, N)> = Vec::new();
        for (b, x) in f.bloques.iter().enumerate().filter(|b| b.1.vivo) {
            if !mans.iter().any(|m| f.dentro(x.region, *m)) {
                continue;
            }
            for s in x.term.sucesores() {
                // Solo hacia bloques directos del `try`: más adentro no lo genera ningún compilador.
                if s != ent && f.bloques[s as usize].region == r {
                    if !dest.contains(&s) {
                        dest.push(s);
                    }
                    if !saltos.contains(&(b, s)) {
                        saltos.push((b, s));
                    }
                }
            }
        }
        if dest.is_empty() || f.bloques[ent as usize].region != r {
            continue;
        }
        if ent == 0 {
            ent = f.mudar_entrada();
            saltos.iter_mut().filter(|s| s.0 == 0).for_each(|s| s.0 = ent as usize);
        }
        let k = f.nueva_var(ClaseVar::Pila, Tipo::I4);
        f.vars[k as usize].nombre = Some("reanudar".into());
        let pon = |n: i64| vec![Sent::Expr(Expr::asig(Expr::var(k, Tipo::I4), Expr::int(n)))];
        let pos = f.bloques[ent as usize].pos;
        // Entrada nueva del `try`, y la que usa quien llega de fuera.
        let nueva = f.bloques.len() as N;
        let previa = nueva + 1;
        let mut casos = vec![ent];
        casos.extend(&dest);
        let padre = f.regiones[r as usize].padre;
        f.bloques.push(Bloque { pos, region: r, sents: vec![], term: Term::Cambio(Expr::var(k, Tipo::I4), casos, ent), vivo: true });
        f.bloques.push(Bloque { pos, region: padre, sents: pon(0), term: Term::Ir(nueva), vivo: true });
        for b in 0..nueva as usize {
            if f.bloques[b].vivo && !f.dentro(f.bloques[b].region, r) {
                f.bloques[b].term.cada_destino(&mut |d| {
                    if *d == ent {
                        *d = previa
                    }
                });
            }
        }
        for g in 0..f.regiones.len() {
            if f.regiones[g].entrada == ent {
                f.regiones[g].entrada = if g as u32 == r { nueva } else if f.dentro(r, g as u32) { previa } else { ent };
            }
        }
        for (b, s) in saltos {
            let n = f.bloques.len() as N;
            let caso = dest.iter().position(|d| *d == s).map_or(0, |x| x as i64 + 1);
            let region = f.bloques[b].region;
            f.bloques.push(Bloque { pos: f.bloques[b].pos, region, sents: pon(caso), term: Term::Ir(nueva), vivo: true });
            f.bloques[b].term.cada_destino(&mut |d| {
                if *d == s {
                    *d = n
                }
            });
        }
        f.notas.push("«On Error» de VB expresado con `try` y una variable que indica dónde reanudar".into());
    }
}

/// `goto L` hacia un `return x;` simple: se escribe el propio `return`.
fn salidas_cortas(v: &mut Vec<Sent>) {
    let mut fin: HashMap<N, Sent> = HashMap::new();
    fn buscar(v: &[Sent], fin: &mut HashMap<N, Sent>) {
        for (i, s) in v.iter().enumerate() {
            if let Sent::Etiqueta(n) = s {
                let z = v[i..].iter().find(|s| !matches!(s, Sent::Etiqueta(_)));
                let corta = |e: &Option<Expr>| e.as_ref().is_none_or(|e| e.es_const() || e.es_var().is_some());
                if let Some(z @ (Sent::Volver(e) | Sent::Lanzar(e))) = z {
                    if corta(e) {
                        fin.insert(*n, z.clone());
                    }
                } else if let Some(z @ Sent::CederFin) = z {
                    fin.insert(*n, z.clone());
                }
            }
            cada_lista(s, &mut |l| buscar(l, fin));
        }
    }
    buscar(v, &mut fin);
    if fin.is_empty() {
        return;
    }
    fn cambiar(v: &mut Vec<Sent>, fin: &HashMap<N, Sent>) {
        v.retain(|s| !matches!(s, Sent::Etiqueta(n) if fin.contains_key(n)));
        for s in v {
            if let Sent::Ir(n) = s {
                if let Some(z) = fin.get(n) {
                    *s = z.clone();
                }
            }
            cada_lista_mut(s, &mut |l| cambiar(l, fin));
        }
    }
    cambiar(v, &fin);
    // Lo que seguía a la etiqueta puede haberse quedado sin entrada.
    fn podar(v: &mut Vec<Sent>) {
        let mut i = 0;
        while i + 1 < v.len() {
            if !completa_sent(&v[i]) && !matches!(v[i + 1], Sent::Etiqueta(_)) {
                let hasta = (i + 1..v.len()).find(|k| matches!(v[*k], Sent::Etiqueta(_))).unwrap_or(v.len());
                // Nadie más puede entrar salvo por una etiqueta interior.
                let mut dentro = false;
                recorrer_sents(&v[i + 1..hasta], &mut |s| dentro |= matches!(s, Sent::Etiqueta(_)));
                if !dentro {
                    v.drain(i + 1..hasta);
                }
            }
            i += 1;
        }
        v.iter_mut().for_each(|s| cada_lista_mut(s, &mut |l| podar(l)));
    }
    podar(v);
}

pub const SALTO_OCULTO: &str = "salto a una etiqueta que C# no ve desde ahí";

/// C# solo admite `goto` hacia una etiqueta de la misma lista o de una que la contenga.
pub fn saltos_validos(v: &[Sent]) -> R<()> {
    fn ir(v: &[Sent], visibles: &mut Vec<N>) -> bool {
        let n = visibles.len();
        visibles.extend(v.iter().filter_map(|s| if let Sent::Etiqueta(n) = s { Some(*n) } else { None }));
        let mut ok = true;
        for s in v {
            if let Sent::Ir(n) = s {
                ok &= visibles.contains(n);
            }
            let k = visibles.len();
            if let Sent::Cambio(_, c) = s {
                // Las secciones de un `switch` forman un único bloque.
                visibles.extend(c.iter().flat_map(|x| &x.1).filter_map(|s| if let Sent::Etiqueta(n) = s { Some(*n) } else { None }));
            }
            cada_lista(s, &mut |l| ok = ok && ir(l, visibles));
            visibles.truncate(k);
        }
        visibles.truncate(n);
        ok
    }
    if ir(v, &mut vec![]) { Ok(()) } else { Err(SALTO_OCULTO.into()) }
}

/// ¿Puede el flujo llegar al final de la lista?
pub fn completa(v: &[Sent]) -> bool {
    match v.last() {
        None => true,
        Some(s) => completa_sent(s),
    }
}
fn completa_sent(s: &Sent) -> bool {
    match s {
        Sent::Volver(_) | Sent::Lanzar(_) | Sent::Romper | Sent::Continuar | Sent::Ir(_) | Sent::CederFin => false,
        Sent::Si(_, a, b) => completa(a) || completa(b),
        Sent::Bloque(b) | Sent::Usar(_, _, b, _) | Sent::Bloquear(_, b) | Sent::Fijar(_, _, b) => completa(b),
        Sent::Mientras(None, b) => rompe(b),
        Sent::HacerMientras(..) => true,
        Sent::Cambio(_, v) => !v.iter().any(|x| x.0.contains(&Etq::Defecto)) || v.iter().any(|x| completa(&x.1) || rompe(&x.1)),
        Sent::Intentar { cuerpo, capturas, final_, .. } => {
            final_.as_ref().is_none_or(|x| completa(x)) && (completa(cuerpo) || capturas.iter().any(|c| completa(&c.cuerpo)))
        }
        _ => true,
    }
}
/// ¿Hay un `break` que salga de la construcción que contiene esta lista?
pub fn rompe(v: &[Sent]) -> bool {
    v.iter().any(|s| match s {
        Sent::Romper => true,
        Sent::Mientras(..) | Sent::HacerMientras(..) | Sent::Para(..) | Sent::ParaCada(..) | Sent::Cambio(..) => false,
        _ => {
            let mut r = false;
            cada_lista(s, &mut |l| r = r || rompe(l));
            r
        }
    })
}

impl Est<'_> {
    fn clave(&self, desde: u32, destino: N) -> Clave {
        let rd = self.f.bloques[destino as usize].region;
        let mut r = desde;
        while !self.f.dentro(rd, r) {
            r = self.f.regiones[r as usize].padre;
        }
        (r, destino)
    }

    fn etiqueta(&mut self, k: Clave) -> N {
        if let Some(n) = self.etiquetas.get(&k) {
            return *n;
        }
        let n = self.usadas.len() as N;
        self.usadas.push(false);
        self.etiquetas.insert(k, n);
        n
    }

    fn limpiar(&self, v: &mut Vec<Sent>) {
        v.retain(|s| !matches!(s, Sent::Etiqueta(n) if !self.usadas[*n as usize]));
        for s in v {
            cada_lista_mut(s, &mut |l| self.limpiar(l));
        }
    }

    fn grafo(&self, region: u32) -> R<Option<Grafo>> {
        let f = &*self.f;
        let mut nodos = Vec::new();
        let mut local = HashMap::new();
        for (i, b) in f.bloques.iter().enumerate() {
            if b.vivo && b.region == region {
                local.insert(i as N, nodos.len() as N);
                nodos.push((Clase::Bloque(i as N), i as N));
            }
        }
        for (i, t) in f.intentos.iter().enumerate() {
            let g = &f.regiones[t.region as usize];
            if t.vivo && g.padre == region {
                if t.mans.iter().any(|m| f.regiones[m.region as usize].padre != region) {
                    return Err("manejador de excepción fuera de la región de su cuerpo".into());
                }
                local.insert(g.entrada, nodos.len() as N);
                nodos.push((Clase::Intento(i as u32), g.entrada));
            }
        }
        // Un intento anidado al principio de otro comparte bloque de entrada; aquí solo cuenta el externo.
        let entrada = f.regiones[region as usize].entrada;
        let Some(&raiz) = local.get(&entrada) else { return Err("región sin entrada".into()) };
        let n = nodos.len();
        let mut sucs = vec![vec![]; n];
        for (i, (c, _)) in nodos.iter().enumerate() {
            let ds = match c {
                Clase::Bloque(b) => f.bloques[*b as usize].term.sucesores(),
                Clase::Intento(t) => self.salidas[*t as usize].clone(),
            };
            for d in ds {
                if f.dentro(f.bloques[d as usize].region, region) {
                    let l = *local.get(&d).ok_or("salto al interior de una región protegida")?;
                    if !sucs[i].contains(&l) {
                        sucs[i].push(l);
                    }
                }
            }
        }
        let (idom, rpo) = dominadores(n, raiz, &sucs);
        let mut orden = vec![u32::MAX; n];
        rpo.iter().enumerate().for_each(|(i, x)| orden[*x as usize] = i as u32);
        let domina = |a: N, mut b: N| {
            while orden[b as usize] > orden[a as usize] {
                b = idom[b as usize];
            }
            a == b
        };
        let mut hijos = vec![vec![]; n];
        for x in &rpo[1..] {
            hijos[idom[*x as usize] as usize].push(*x);
        }
        let mut n_pred = vec![0; n];
        let mut bucle: Vec<Option<Vec<bool>>> = vec![None; n];
        let mut preds = vec![vec![]; n];
        for &x in &rpo {
            for s in &sucs[x as usize] {
                preds[*s as usize].push(x);
            }
        }
        let mut coste = 0usize;
        for &x in &rpo {
            for &s in &sucs[x as usize] {
                if orden[s as usize] > orden[x as usize] {
                    n_pred[s as usize] += 1;
                    continue;
                }
                if !domina(s, x) {
                    return Ok(None);
                }
                coste += n;
                if coste > 200_000_000 {
                    return Ok(None);
                }
                let l = bucle[s as usize].get_or_insert_with(|| {
                    let mut v = vec![false; n];
                    v[s as usize] = true;
                    v
                });
                let mut pila = vec![x];
                while let Some(y) = pila.pop() {
                    if !std::mem::replace(&mut l[y as usize], true) {
                        pila.extend(&preds[y as usize]);
                    }
                }
            }
        }
        Ok(Some(Grafo { region, nodos, sucs, idom, orden, hijos, n_pred, bucle, local, levantado: vec![false; n] }))
    }

    fn region(&mut self, r: u32, sig: Option<Clave>) -> R<Vec<Sent>> {
        let mut out = Vec::new();
        self.prof += 1;
        if self.prof > 1200 {
            return Err("anidamiento excesivo".into());
        }
        if self.f.plano {
            self.plano(r, sig, &mut out)?;
            self.prof -= 1;
            return Ok(out);
        }
        match self.grafo(r)? {
            Some(mut g) => {
                let raiz = g.local[&self.f.regiones[r as usize].entrada];
                self.arbol(&mut g, raiz, sig, &mut out)?;
            }
            None => self.plano(r, sig, &mut out)?,
        }
        self.prof -= 1;
        Ok(out)
    }

    /// Emisión sin estructurar: cada bloque con su etiqueta y sus saltos.
    fn plano(&mut self, r: u32, sig: Option<Clave>, out: &mut Vec<Sent>) -> R<()> {
        self.f.notas.push("flujo irreducible: se conserva con «goto»".into());
        let mut nodos: Vec<(Clase, N)> = Vec::new();
        for (i, b) in self.f.bloques.iter().enumerate() {
            if b.vivo && b.region == r {
                nodos.push((Clase::Bloque(i as N), i as N));
            }
        }
        for (i, t) in self.f.intentos.iter().enumerate() {
            let g = &self.f.regiones[t.region as usize];
            if t.vivo && g.padre == r {
                nodos.push((Clase::Intento(i as u32), g.entrada));
            }
        }
        let entrada = self.f.regiones[r as usize].entrada;
        nodos.sort_by_key(|n| (n.1 != entrada, self.f.bloques[n.1 as usize].pos));
        for i in 0..nodos.len() {
            let (c, e) = nodos[i];
            let sig_n = nodos.get(i + 1).map(|n| (r, n.1)).or(sig);
            let l = self.etiqueta((r, e));
            out.push(Sent::Etiqueta(l));
            match c {
                Clase::Intento(t) => {
                    let s = self.intento(t, sig_n)?;
                    out.push(s);
                }
                Clase::Bloque(b) => {
                    out.append(&mut self.f.bloques[b as usize].sents);
                    let term = std::mem::replace(&mut self.f.bloques[b as usize].term, Term::Nada);
                    match term {
                        Term::Si(c, x, y) => {
                            let a = self.salto(r, x, None);
                            let b = self.salto(r, y, sig_n);
                            out.push(Sent::Si(c, a, b));
                        }
                        Term::Cambio(e, v, d) => {
                            self.marcos.push(Marco::Cambio { sigue: sig_n });
                            let mut casos = Vec::new();
                            for (t, et) in agrupar(&e, v, d) {
                                casos.push((et, self.salto(r, t, None)));
                            }
                            self.marcos.pop();
                            out.push(Sent::Cambio(e, casos));
                        }
                        t => self.simple(r, t, sig_n, out),
                    }
                }
            }
        }
        Ok(())
    }

    fn simple(&mut self, r: u32, t: Term, sig: Option<Clave>, out: &mut Vec<Sent>) {
        match t {
            Term::Ir(d) => out.extend(self.salto(r, d, sig)),
            Term::Ret(e) => out.push(Sent::Volver(e)),
            Term::Lanzar(e) => out.push(Sent::Lanzar(Some(e))),
            Term::Relanzar => out.push(Sent::Lanzar(None)),
            Term::CederFin => out.push(Sent::CederFin),
            Term::FinFinally => {
                // La región del `finally` termina en una etiqueta virtual.
                let mut q = r;
                while !matches!(self.f.regiones[q as usize].clase, ClaseRegion::Man(..) | ClaseRegion::Raiz) {
                    q = self.f.regiones[q as usize].padre;
                }
                out.extend(self.saltar((q, FIN), sig));
            }
            Term::FinFiltro(mut e) => {
                e.t = Tipo::Bool;
                out.push(Sent::Volver(Some(e)));
            }
            Term::Nada | Term::Si(..) | Term::Cambio(..) => {}
        }
    }

    fn salto(&mut self, r: u32, d: N, sig: Option<Clave>) -> Vec<Sent> {
        let k = self.clave(r, d);
        if Some(k) != sig {
            // Un retorno pequeño se repite antes que saltar a él.
            let b = &self.f.bloques[d as usize];
            if b.sents.is_empty() {
                match &b.term {
                    Term::Ret(None) => return self.o_salto(k, sig, Sent::Volver(None)),
                    Term::Ret(Some(e)) if e.es_const() || (k.0 == r && matches!(e.k, K::Var(_))) => {
                        let s = Sent::Volver(Some(e.clone()));
                        return self.o_salto(k, sig, s);
                    }
                    Term::CederFin => return self.o_salto(k, sig, Sent::CederFin),
                    _ => {}
                }
            }
        }
        self.saltar(k, sig)
    }

    fn o_salto(&mut self, k: Clave, sig: Option<Clave>, s: Sent) -> Vec<Sent> {
        match self.directo(k, sig) {
            Some(v) => v,
            None => vec![s],
        }
    }

    /// Salto expresable sin `goto`.
    fn directo(&self, k: Clave, sig: Option<Clave>) -> Option<Vec<Sent>> {
        if Some(k) == sig {
            return Some(vec![]);
        }
        for (i, m) in self.marcos.iter().rev().enumerate() {
            match m {
                Marco::Bucle { cab, sigue } => {
                    if *sigue == Some(k) && i == 0 {
                        return Some(vec![Sent::Romper]);
                    }
                    if *cab == k {
                        return Some(vec![Sent::Continuar]);
                    }
                    return None;
                }
                Marco::Cambio { sigue } => {
                    if *sigue == Some(k) && i == 0 {
                        return Some(vec![Sent::Romper]);
                    }
                }
            }
        }
        None
    }

    fn saltar(&mut self, k: Clave, sig: Option<Clave>) -> Vec<Sent> {
        if let Some(v) = self.directo(k, sig) {
            return v;
        }
        let l = self.etiqueta(k);
        self.usadas[l as usize] = true;
        self.n_goto += 1;
        vec![Sent::Ir(l)]
    }

    /// Nodo de `g` al que se llega solo desde `x` y que puede escribirse en el sitio.
    fn incrustable(&self, g: &Grafo, x: N, d: N) -> Option<N> {
        let l = *g.local.get(&d)?;
        (g.idom[l as usize] == x && l != x && g.n_pred[l as usize] == 1 && !g.levantado[l as usize]).then_some(l)
    }

    fn rama(&mut self, g: &mut Grafo, x: N, d: N, sig: Option<Clave>) -> R<Vec<Sent>> {
        if self.f.dentro(self.f.bloques[d as usize].region, g.region) {
            if let Some(l) = self.incrustable(g, x, d) {
                let mut v = Vec::new();
                self.arbol(g, l, sig, &mut v)?;
                return Ok(v);
            }
        }
        Ok(self.salto(g.region, d, sig))
    }

    fn clave_nodo(g: &Grafo, x: N) -> Clave {
        (g.region, g.nodos[x as usize].1)
    }

    fn arbol(&mut self, g: &mut Grafo, x: N, sig: Option<Clave>, out: &mut Vec<Sent>) -> R<()> {
        self.prof += 1;
        if self.prof > 1200 {
            return Err("anidamiento excesivo".into());
        }
        let mut x = x;
        let mut abierto = false;
        loop {
            let k = Self::clave_nodo(g, x);
            if !abierto {
                let l = self.etiqueta(k);
                out.push(Sent::Etiqueta(l));
                if g.bucle[x as usize].is_some() {
                    let follow = self.elegir_salida(g, x);
                    // Lo que se alcanza tanto desde el bucle como desde lo que le sigue va detrás de ambos.
                    let mut tras: Vec<N> = Vec::new();
                    if let (Some(s), Some(l)) = (follow, &g.bucle[x as usize]) {
                        let fuera = |y: usize| (0..g.nodos.len()).any(|p| !l[p] && g.orden[p] != u32::MAX && g.sucs[p].contains(&(y as N)));
                        tras.extend((0..g.nodos.len()).filter(|y| *y as N != s && !l[*y] && g.orden[*y] != u32::MAX && l[g.idom[*y] as usize] && !g.levantado[*y] && g.n_pred[*y] > 1 && fuera(*y)).map(|y| y as N));
                        tras.sort_by_key(|y| g.orden[*y as usize]);
                        g.levantado[s as usize] = true;
                        tras.iter().for_each(|y| g.levantado[*y as usize] = true);
                    }
                    let sigue = follow.map(|s| Self::clave_nodo(g, s)).or(sig);
                    self.marcos.push(Marco::Bucle { cab: k, sigue });
                    let mut cuerpo = Vec::new();
                    let guardado = g.bucle[x as usize].take();
                    self.arbol_abierto(g, x, Some(k), &mut cuerpo)?;
                    g.bucle[x as usize] = guardado;
                    self.marcos.pop();
                    out.push(Sent::Mientras(None, cuerpo));
                    match follow {
                        Some(s) if !tras.is_empty() => {
                            tras.insert(0, s);
                            match self.resto(g, tras, sig, out)? {
                                Some(y) => {
                                    x = y;
                                    continue;
                                }
                                None => break,
                            }
                        }
                        Some(s) => {
                            x = s;
                            continue;
                        }
                        None => break,
                    }
                }
            }
            abierto = false;
            match self.nodo(g, x, sig, out)? {
                Some(y) => x = y,
                None => break,
            }
        }
        self.prof -= 1;
        Ok(())
    }

    fn arbol_abierto(&mut self, g: &mut Grafo, x: N, sig: Option<Clave>, out: &mut Vec<Sent>) -> R<()> {
        if let Some(y) = self.nodo(g, x, sig, out)? {
            self.arbol(g, y, sig, out)?;
        }
        Ok(())
    }

    /// Nodo que va justo después del bucle con cabecera `x`.
    fn elegir_salida(&self, g: &Grafo, x: N) -> Option<N> {
        let l = g.bucle[x as usize].as_ref()?;
        let n = g.nodos.len();
        let cand: Vec<N> = (0..n as N).filter(|y| !l[*y as usize] && g.orden[*y as usize] != u32::MAX && l[g.idom[*y as usize] as usize] && !g.levantado[*y as usize]).collect();
        if cand.is_empty() {
            return None;
        }
        // Salida condicional de la cabecera (`while`) o del último bloque del bucle (`do while`).
        let sale = |b: N| {
            if let (Clase::Bloque(_), 2) = (g.nodos[b as usize].0, g.sucs[b as usize].len()) {
                g.sucs[b as usize].iter().copied().find(|s| cand.contains(s))
            } else {
                None
            }
        };
        let pos = |y: N| self.f.bloques[g.nodos[y as usize].1 as usize].pos;
        let fin = (0..n as N).filter(|y| l[*y as usize]).max_by_key(|y| pos(*y)).unwrap_or(x);
        if let Clase::Bloque(b) = g.nodos[x as usize].0 {
            if self.f.bloques[b as usize].sents.len() <= 1 {
                if let Some(s) = sale(x) {
                    return Some(s);
                }
            }
        }
        for b in (0..n as N).filter(|y| l[*y as usize] && g.sucs[*y as usize].contains(&x)) {
            if let Some(s) = sale(b) {
                return Some(s);
            }
        }
        if let Some(s) = cand.iter().copied().filter(|y| pos(*y) > pos(fin)).min_by_key(|y| pos(*y)) {
            return Some(s);
        }
        // Si no, la que más predecesores tenga; las de uno solo se quedan dentro.
        cand.iter().copied().filter(|y| g.n_pred[*y as usize] > 1).max_by_key(|y| (g.n_pred[*y as usize], std::cmp::Reverse(pos(*y))))
    }

    /// Emite el nodo `x` y lo que domina. Si lo último queda en la misma lista, devuelve ese nodo para seguir en bucle.
    fn nodo(&mut self, g: &mut Grafo, x: N, sig: Option<Clave>, out: &mut Vec<Sent>) -> R<Option<N>> {
        let (clase, _) = g.nodos[x as usize];
        let todos = matches!(clase, Clase::Intento(_));
        let mut ms: Vec<N> = g.hijos[x as usize].iter().copied().filter(|h| !g.levantado[*h as usize] && (todos || g.n_pred[*h as usize] > 1)).collect();
        ms.sort_by_key(|m| g.orden[*m as usize]);
        // Un hijo con un solo predecesor que no es `x` mismo solo puede venir de una rama ya emitida.
        for h in g.hijos[x as usize].clone() {
            if !todos && !g.levantado[h as usize] && g.n_pred[h as usize] == 1 && !g.sucs[x as usize].contains(&h) {
                ms.push(h);
            }
        }
        let r = g.region;
        let b = match clase {
            Clase::Intento(t) => {
                let s0 = ms.first().map(|m| Self::clave_nodo(g, *m)).or(sig);
                let s = self.intento(t, s0)?;
                out.push(s);
                return self.resto(g, ms, sig, out);
            }
            Clase::Bloque(b) => b,
        };
        out.append(&mut self.f.bloques[b as usize].sents);
        let term = std::mem::replace(&mut self.f.bloques[b as usize].term, Term::Nada);
        match term {
            Term::Si(c, p, q) => {
                let s0 = ms.first().map(|m| Self::clave_nodo(g, *m)).or(sig);
                let pos = |z: N| self.f.bloques[z as usize].pos;
                let (c, p, q) = if pos(p) > pos(q) { (negar(c), q, p) } else { (c, p, q) };
                let a = self.rama(g, x, p, s0)?;
                if !a.is_empty() && !completa(&a) {
                    // El otro lado sigue en la misma lista.
                    out.push(Sent::Si(c, a, vec![]));
                    if ms.is_empty() {
                        if let Some(l) = g.local.get(&q).copied().filter(|_| self.f.dentro(self.f.bloques[q as usize].region, r)) {
                            if self.incrustable(g, x, q) == Some(l) {
                                return Ok(Some(l));
                            }
                        }
                    }
                    let mut z = self.rama(g, x, q, s0)?;
                    out.append(&mut z);
                } else {
                    let z = self.rama(g, x, q, s0)?;
                    if a.is_empty() && z.is_empty() {
                        out.push(Sent::Expr(c));
                    } else if a.is_empty() {
                        out.push(Sent::Si(negar(c), z, vec![]));
                    } else if !z.is_empty() && !completa(&z) {
                        out.push(Sent::Si(negar(c), z, vec![]));
                        out.extend(a);
                    } else {
                        out.push(Sent::Si(c, a, z));
                    }
                }
            }
            Term::Cambio(e, v, d) => {
                let casos = agrupar(&e, v, d);
                // La última unión es la continuación; las demás que sean destino directo van en su sección.
                let mut secciones: Vec<N> = Vec::new();
                if ms.len() > 1 || (ms.len() == 1 && sig.is_some() && casos.iter().all(|c| c.0 != g.nodos[ms[0] as usize].1)) {
                    let ult = ms.len() - 1;
                    let mut quedan = Vec::new();
                    for (i, m) in ms.iter().enumerate() {
                        if i < ult && casos.iter().any(|c| g.local.get(&c.0) == Some(m)) {
                            secciones.push(*m);
                        } else {
                            quedan.push(*m);
                        }
                    }
                    ms = quedan;
                }
                let s0 = ms.first().map(|m| Self::clave_nodo(g, *m)).or(sig);
                self.marcos.push(Marco::Cambio { sigue: s0 });
                let mut sal = Vec::new();
                let mut hechas: Vec<N> = Vec::new();
                for (t, et) in casos {
                    let l = g.local.get(&t).copied();
                    let cuerpo = match l {
                        Some(l) if secciones.contains(&l) && !hechas.contains(&l) => {
                            hechas.push(l);
                            let mut v = Vec::new();
                            self.arbol(g, l, None, &mut v)?;
                            v
                        }
                        _ => self.rama(g, x, t, None)?,
                    };
                    sal.push((et, cuerpo));
                }
                self.marcos.pop();
                out.push(Sent::Cambio(e, sal));
            }
            Term::Ir(d) => {
                let s0 = ms.first().map(|m| Self::clave_nodo(g, *m)).or(sig);
                if ms.is_empty() && self.f.dentro(self.f.bloques[d as usize].region, r) {
                    if let Some(l) = self.incrustable(g, x, d) {
                        return Ok(Some(l));
                    }
                }
                let v = self.rama(g, x, d, s0)?;
                out.extend(v);
            }
            t => self.simple(r, t, sig, out),
        }
        self.resto(g, ms, sig, out)
    }

    fn resto(&mut self, g: &mut Grafo, ms: Vec<N>, sig: Option<Clave>, out: &mut Vec<Sent>) -> R<Option<N>> {
        for (i, m) in ms.iter().enumerate() {
            if i + 1 == ms.len() {
                return Ok(Some(*m));
            }
            let s = Some(Self::clave_nodo(g, ms[i + 1])).or(sig);
            self.arbol(g, *m, s, out)?;
        }
        Ok(None)
    }

    fn intento(&mut self, i: u32, sig: Option<Clave>) -> R<Sent> {
        let it = self.f.intentos[i as usize].clone();
        let cuerpo = self.region(it.region, sig)?;
        let mut capturas = Vec::new();
        let mut final_ = None;
        let mut fallo = false;
        for m in &it.mans {
            match m.clase {
                ClaseMan::Captura => {
                    let mut c = Captura { tipo: m.tipo.clone(), var: m.var, filtro: None, cuerpo: vec![] };
                    if let Some(r) = m.filtro {
                        let vars = self.f.vars.clone();
                        if let Err(e) = self.filtro(r, &mut c) {
                            self.f.vars = vars;
                            c = Captura { tipo: m.tipo.clone(), var: m.var, filtro: None, cuerpo: vec![] };
                            self.filtro_lambda(r, &mut c).map_err(|_| e)?;
                        }
                    }
                    let mut cuerpo = self.region(m.region, sig)?;
                    c.cuerpo.append(&mut cuerpo);
                    capturas.push(c);
                }
                k => {
                    let mut v = self.region(m.region, Some((m.region, FIN)))?;
                    let l = self.etiqueta((m.region, FIN));
                    v.push(Sent::Etiqueta(l));
                    final_ = Some(v);
                    fallo = k == ClaseMan::Fallo;
                }
            }
        }
        if fallo {
            self.f.notas.push("manejador «fault» expresado como «catch { ... throw; }»".into());
            let mut c = final_.take().unwrap_or_default();
            c.push(Sent::Lanzar(None));
            capturas.push(Captura { tipo: None, var: None, filtro: None, cuerpo: c });
        }
        Ok(Sent::Intentar { cuerpo, capturas, final_, fallo })
    }

    /// Filtro con sentencias propias: `when (new Func<bool>(() => { … })())`. Se ejecuta en el mismo momento y, como en
    /// el IL, una excepción dentro del filtro equivale a rechazar la captura.
    fn filtro_lambda(&mut self, r: u32, c: &mut Captura) -> R<()> {
        let exc = c.var.ok_or("filtro sin excepción")?;
        // Una lambda no puede capturar referencias ni `this` de una estructura.
        let mut mal = false;
        for b in self.f.bloques.iter().filter(|b| b.vivo && self.f.dentro(b.region, r)) {
            let mut ver = |e: &Expr| {
                e.recorrer(&mut |x| {
                    if let K::Var(v) | K::DirVar(v) = x.k {
                        mal |= self.f.vars[v as usize].t.es_ref();
                    }
                })
            };
            for s in &b.sents {
                match s {
                    Sent::Expr(e) => ver(e),
                    _ => return Err("sentencia inesperada en un filtro".into()),
                }
            }
            if let Some(e) = b.term.expr() {
                ver(e);
            }
        }
        if mal {
            return Err("el filtro usa referencias".into());
        }
        let mut cuerpo = self.region(r, None)?;
        self.limpiar(&mut cuerpo);
        // El entorno de ejecución envuelve lo que no deriva de `Exception`.
        let t = crate::modulo::tipo_ext("System", "Exception");
        self.f.vars[exc as usize].t = t.clone();
        c.tipo = Some(t);
        c.filtro = Some(crate::expresiones::invocar_lambda(cuerpo, Tipo::Bool));
        Ok(())
    }

    /// Reduce la región de un filtro a `catch (T e) when (condición)` evaluándola de forma simbólica.
    fn filtro(&mut self, r: u32, c: &mut Captura) -> R<()> {
        let mal = || "filtro de excepción demasiado complejo para «when»".to_string();
        let mut x = Filtro { f: self.f, r, exc: c.var.ok_or_else(mal)?, tipo: None, alias: vec![], paso: 0 };
        let e = x.eval(x.f.regiones[r as usize].entrada, vec![], true).ok_or_else(mal)?;
        let (exc, tipo, alias) = (x.exc, x.tipo.clone(), x.alias.clone());
        // La variable del `catch` es la copia que se usa fuera del filtro.
        let mut fuera = vec![false; alias.len()];
        for b in self.f.bloques.iter().filter(|b| b.vivo && b.region != r) {
            for (i, v) in alias.iter().enumerate() {
                fuera[i] |= b.sents.iter().any(|s| matches!(s, Sent::Expr(e) if e.usa(*v))) || b.term.expr().is_some_and(|e| e.usa(*v));
            }
        }
        // Lo demás que el filtro escribe tiene que morir en él.
        for b in self.f.bloques.iter().filter(|b| b.vivo && b.region == r) {
            for s in &b.sents {
                let Sent::Expr(Expr { k: K::Asig(l, _), .. }) = s else { continue };
                let Some(v) = l.es_var().filter(|v| !alias.contains(v)) else { continue };
                let usa = |e: &Expr| e.usa(v);
                if self.f.bloques.iter().filter(|b| b.vivo && b.region != r).any(|b| b.sents.iter().any(|s| matches!(s, Sent::Expr(e) | Sent::Ceder(e) if usa(e))) || b.term.expr().is_some_and(usa)) {
                    return Err(mal());
                }
            }
        }
        let var = fuera.iter().position(|x| *x).map(|i| alias[i]).or(alias.last().copied());
        let mut e = e;
        e.recorrer_mut(&mut |y| {
            if let (K::Var(v), Some(n)) = (&y.k, var) {
                if alias.contains(v) {
                    y.k = K::Var(n);
                }
            }
        });
        if e.usa(exc) {
            return Err(mal());
        }
        e.t = Tipo::Bool;
        // Las demás copias que se leen fuera del filtro se hacen al entrar en el `catch`.
        for (i, v) in alias.iter().enumerate() {
            if let (true, Some(n)) = (fuera[i] && Some(*v) != var, var) {
                let (tv, tn) = (self.f.vars[*v as usize].t.clone(), self.f.vars[n as usize].t.clone());
                c.cuerpo.push(Sent::Expr(Expr::asig(Expr::var(*v, tv), Expr::var(n, tn))));
            }
        }
        c.tipo = tipo;
        c.var = var;
        c.filtro = Some(e);
        Ok(())
    }
}

/// Agrupa los casos de un `switch` por destino, en orden de aparición del código.
fn agrupar(e: &Expr, v: Vec<N>, d: N) -> Vec<(N, Vec<Etq>)> {
    let mut r: Vec<(N, Vec<Etq>)> = Vec::new();
    let mut donde: HashMap<N, u32> = HashMap::new();
    for (i, t) in v.into_iter().enumerate() {
        if t == d {
            continue;
        }
        let x = Etq::Valor(Expr { k: K::Int(i as i64), t: e.t.clone() });
        match donde.get(&t) {
            Some(k) => r[*k as usize].1.push(x),
            None => {
                donde.insert(t, r.len() as u32);
                r.push((t, vec![x]));
            }
        }
    }
    r.push((d, vec![Etq::Defecto]));
    r
}

/// Evaluación simbólica de la región de un filtro.
struct Filtro<'f> {
    f: &'f Func,
    r: u32,
    exc: V,
    tipo: Option<Tipo>,
    /// Variables que contienen la excepción ya convertida al tipo capturado.
    alias: Vec<V>,
    paso: usize,
}

impl Filtro<'_> {
    /// Sustituye los valores pendientes; todos los que tengan efecto deben consumirse aquí.
    fn valor(&self, e: &Expr, env: &mut Vec<(V, Expr)>) -> Option<Expr> {
        let mut e = e.clone();
        let consume = !e.es_const() && e.es_var().is_none_or(|v| env.iter().any(|x| x.0 == v));
        let mut usos = vec![0; env.len()];
        e.recorrer_mut(&mut |x| {
            if let K::Var(v) = x.k {
                if let Some(i) = env.iter().position(|y| y.0 == v) {
                    usos[i] += 1;
                    let t = x.t.clone();
                    *x = env[i].1.clone();
                    if x.es_int().is_some() {
                        x.t = t;
                    }
                }
            }
        });
        for (i, (_, x)) in env.iter().enumerate() {
            let fijo = x.es_const() || x.es_var().is_some();
            if !fijo && (usos[i] > 1 || (usos[i] == 0 && consume)) {
                return None;
            }
        }
        let mut i = 0;
        env.retain(|x| {
            i += 1;
            usos[i - 1] == 0 || x.1.es_const() || x.1.es_var().is_some()
        });
        Some(e)
    }

    fn eval(&mut self, b: N, env: Vec<(V, Expr)>, raiz: bool) -> Option<Expr> {
        self.eval_desde(b, 0, env, raiz)
    }
    fn eval_desde(&mut self, b: N, desde: usize, mut env: Vec<(V, Expr)>, raiz: bool) -> Option<Expr> {
        self.paso += 1;
        let bl = &self.f.bloques[b as usize];
        if self.paso > 200 || bl.region != self.r {
            return None;
        }
        for (i, s) in bl.sents.iter().enumerate().skip(desde) {
            let Sent::Expr(Expr { k: K::Asig(l, e), .. }) = s else { return None };
            let Some(v) = l.es_var() else {
                // Una asignación a un campo cabe como `(o.c = v) is var _ && resto`, tras la comprobación de tipo.
                if self.tipo.is_none() || l.t.es_ref() || env.iter().any(|x| !x.1.es_const() && x.1.es_var().is_none()) {
                    return None;
                }
                let Sent::Expr(s) = s else { return None };
                let s = self.valor(s, &mut env)?;
                let resto = self.eval_desde(b, i + 1, env, false)?;
                let hecho = Expr { k: K::Es(Box::new(s), Tipo::Desconocido, None), t: Tipo::Bool };
                return Some(Expr { k: K::YLog(Box::new(hecho), Box::new(resto)), t: Tipo::Bool });
            };
            if let K::EsInst(x, t) = &e.k {
                if x.es_var() == Some(self.exc) && raiz && self.tipo.is_none() {
                    self.tipo = Some(t.clone());
                    self.alias.push(v);
                    continue;
                }
            }
            // Copia de la excepción, quizá pasando por `object`.
            let copia = match &e.k {
                K::Cast(x) if Some(&e.t) == self.tipo.as_ref() => x.es_var(),
                K::Var(x) => Some(*x),
                _ => None,
            };
            if copia.is_some_and(|x| self.alias.contains(&x)) {
                self.alias.push(v);
                continue;
            }
            let e = self.valor(e, &mut env)?;
            env.retain(|x| x.0 != v);
            env.push((v, e));
        }
        match &bl.term {
            Term::Ir(d) => self.eval(*d, env, raiz),
            Term::FinFiltro(e) => {
                if let (K::YLog(a, z), true) = (&e.k, raiz) {
                    if self.es_prueba(a) {
                        if let K::Cmp(Cmp::Dist, x, ..) = &a.k {
                            if let K::EsInst(_, t) = &x.k {
                                self.tipo = Some(t.clone());
                            }
                            return self.valor(z, &mut env);
                        }
                        return None;
                    }
                }
                self.valor(e, &mut env)
            }
            Term::Si(c, p, q) => {
                // ¿Es la comprobación de tipo?
                let mut c = c;
                let mut aparte = None;
                if let K::YLog(a, z) = &c.k {
                    if self.es_prueba(a) {
                        aparte = Some(&**z);
                        c = a;
                    }
                }
                if raiz && self.es_prueba(c) {
                    if let K::Cmp(op, x, ..) = &c.k {
                        if let K::EsInst(_, t) = &x.k {
                            self.tipo = Some(t.clone());
                        }
                        let (si, no) = if *op == Cmp::Dist { (*p, *q) } else { (*q, *p) };
                        if self.eval(no, env.clone(), false)?.es_int() != Some(0) {
                            return None;
                        }
                        let Some(z) = aparte else { return self.eval(si, env, false) };
                        let z = self.valor(z, &mut env)?;
                        let e = self.eval(si, env, false)?;
                        return Some(crate::importar::negar(crate::importar::negar(if e.es_int().is_some_and(|x| x != 0) { z } else { Expr { k: K::YLog(Box::new(z), Box::new(e)), t: Tipo::Bool } })));
                    }
                }
                let c = self.valor(c, &mut env)?;
                let (a, z) = (self.eval(*p, env.clone(), false)?, self.eval(*q, env, false)?);
                let bo = |mut e: Expr| {
                    e.t = Tipo::Bool;
                    e
                };
                let (a, z) = (bo(a), bo(z));
                let k = match (a.es_int(), z.es_int()) {
                    (Some(1), Some(0)) => return Some(c),
                    (Some(0), Some(1)) => return Some(crate::importar::negar(c)),
                    (_, Some(0)) => K::YLog(Box::new(c), Box::new(a)),
                    (Some(1), _) => K::OLog(Box::new(c), Box::new(z)),
                    _ => K::Cond(Box::new(c), Box::new(a), Box::new(z)),
                };
                Some(Expr { k, t: Tipo::Bool })
            }
            _ => None,
        }
    }

    /// `excepción as T` comparada con nulo.
    fn es_prueba(&self, c: &Expr) -> bool {
        let K::Cmp(Cmp::Dist | Cmp::Igual, x, z, _) = &c.k else { return false };
        matches!(z.k, K::Nulo)
            && match &x.k {
                K::EsInst(y, _) => y.es_var() == Some(self.exc) && self.tipo.is_none(),
                K::Var(v) => self.alias.contains(v),
                _ => false,
            }
    }
}
