//! De la bajada de una función a sus sentencias: `finally`, clases, miembros privados y pulido.
use super::bajar::{Bajada, CAMPOS, FN, Nombres, SUPER, bajar};
use super::funciones::{Archivo, Codigo, Funcion};
use crate::nucleo::ast::*;
use crate::nucleo::ir::{self, *};
use crate::nucleo::{estructura, pulir};
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Recuperada {
    pub cuerpo: Vec<St>,
    pub ambitos: Vec<Ex>,
    pub alias: FxHashMap<(u32, u32), u32>,
    pub nombres: Nombres,
    /// Se llama a sí misma por su nombre.
    pub propia: bool,
}

pub fn recuperar(ar: &Archivo, f: &Funcion, c: &Codigo, principal: bool) -> Result<Recuperada, String> {
    // Se cuenta el primer motivo: los demás intentos son más literales y fallan por menos.
    let mut motivo: Option<String> = None;
    for (abrevia, finales) in [(true, true), (true, false), (false, true), (false, false)] {
        let r = bajar(ar, f, c, principal, abrevia).and_then(|b| match b { Some(b) => una(ar, f, b, principal, finales), None => Err("recorrido en una forma desconocida".into()) });
        match r {
            Ok(r) => return Ok(r),
            Err(e) => {
                #[cfg(feature = "traza")]
                eprintln!("{} abrevia {abrevia}, finales {finales}: {e}", String::from_utf16_lossy(&f.nombre));
                motivo.get_or_insert(e);
            }
        }
    }
    Err(motivo.unwrap_or_default())
}

/// Valores que se conocen sin ejecutar nada.
fn pliega(e: &mut Ex) {
    let fijo = |e: &Ex| matches!(e, Ex::Num(_) | Ex::Bool(_) | Ex::Indef | Ex::Nulo | Ex::Str(_));
    match e {
        Ex::Bin(o @ (Bin::IgE | Bin::NoIgE), a, b) if fijo(a) && fijo(b) => {
            let ig = match (&**a, &**b) { (Ex::Num(a), Ex::Num(b)) => a.0 == b.0, (a, b) => a == b };
            *e = Ex::Bool(ig == (*o == Bin::IgE));
        }
        Ex::Bin(Bin::IgE, a, b) if **a == Ex::Este && **b == Ex::Indef => {}
        Ex::Un(Uni::No, a) => if let Ex::Bool(b) = **a { *e = Ex::Bool(!b) },
        _ => {}
    }
}

/// Propaga, pliega y poda hasta que nada cambia.
fn asienta(c: &mut Cuerpo) {
    for _ in 0..12 {
        ir::separar(c);
        ir::propagar(c);
        ir::constantes(c);
        ir::separar(c);
        ir::propagar(c);
        let mut cambio = false;
        for b in &mut c.bloques {
            b.cambia(&mut pliega);
            let nuevo = match &b.fin {
                Fin::Si(Ex::Bool(v), x, y) => Some(if *v { *x } else { *y }),
                Fin::Elige(Ex::Num(n), v, d) => Some(v.iter().find(|x| matches!(x.0, Ex::Num(m) if m.0 == n.0)).map_or(*d, |x| x.1)),
                _ => None,
            };
            if let Some(n) = nuevo { b.fin = Fin::Salta(n); cambio = true }
        }
        ir::poda(&mut c.bloques);
        juntar(&mut c.bloques);
        if !cambio { break }
    }
    ir::separar(c);
    ir::propagar(c);
}

/// Une cada bloque con su único sucesor cuando este no tiene otra entrada.
fn juntar(b: &mut Vec<Bloque>) {
    let pr = preds(b);
    let mano: FxHashSet<u32> = b.iter().flat_map(|x| x.man.iter().copied()).chain(b.iter().filter_map(|x| match x.fin { Fin::Sale(h, _) | Fin::FinFinal(h) => Some(h), _ => None })).collect();
    let mut quitado = vec![false; b.len()];
    for i in 0..b.len() {
        if quitado[i] { continue }
        while let Fin::Salta(s) = b[i].fin {
            let j = s as usize;
            if j == i || j == 0 || quitado[j] || pr[j].len() != 1 || mano.contains(&s) || b[j].man != b[i].man { break }
            let q = std::mem::replace(&mut b[j], Bloque { ops: vec![], fin: Fin::Nada, man: vec![], pos: 0 });
            quitado[j] = true;
            b[i].ops.extend(q.ops);
            b[i].fin = q.fin;
        }
    }
    ir::poda(b);
}

/// El `finally` de V8: cada salida de la zona guarda un número y salta al mismo código, que al acabar lo consulta
/// para saber por dónde seguir; la excepción es el 0.
fn fichas(c: &mut Cuerpo) -> Result<bool, String> {
    let mut hs: Vec<u32> = c.bloques.iter().flat_map(|x| x.man.iter().copied()).collect();
    // Primero los de fuera: así un `return` atraviesa todos de una vez.
    hs.sort_by_key(|h| (c.bloques[*h as usize].man.len(), *h));
    hs.dedup();
    relanza(&mut c.bloques);
    // De uno en uno: cada cambio simplifica los siguientes.
    Ok(hs.into_iter().any(|h| ficha(&mut c.bloques, h)))
}

/// Relanzar dentro de otra zona se escribe guardando su ficha 0: vuelve a ser un `throw`.
fn relanza(b: &mut [Bloque]) {
    for i in 0..b.len() {
        let Some(&h) = b[i].man.first() else { continue };
        let q = &b[h as usize];
        if h as usize == i || !con_ficha(q) || b[i].fin != q.fin { continue }
        let Some(Op::Pon(exc, _)) = q.ops.first() else { continue };
        let res = q.ops[1..].iter().find_map(|o| match o { Op::Pon(v, Ex::Var(x)) if x == exc => Some(*v), _ => None });
        let n = b[i].ops.len();
        if n < 2 { continue }
        let (x, y) = (&b[i].ops[n - 2], &b[i].ops[n - 1]);
        let cero = |o: &Op| matches!(o, Op::Pon(t, Ex::Num(Real(k))) if *k == 0.0 && q.ops[1..].iter().any(|p| matches!(p, Op::Pon(u, Ex::Num(Real(k))) if u == t && *k == 0.0)));
        let valor = |o: &Op| match o { Op::Pon(v, e @ (Ex::Var(_) | Ex::Num(_) | Ex::Str(_) | Ex::Indef | Ex::Nulo | Ex::Bool(_))) if Some(*v) == res => Some(e.clone()), _ => None };
        let e = if cero(x) { valor(y) } else if cero(y) { valor(x) } else { None };
        if let Some(e) = e { b[i].ops.truncate(n - 2); b[i].fin = Fin::Lanza(e) }
    }
}

fn ficha(b: &mut Vec<Bloque>, h: u32) -> bool {
    let q = &b[h as usize];
    let Some(Op::Pon(exc, Ex::Capturada)) = q.ops.first() else { return false };
    let Fin::Salta(f) = q.fin else { return false };
    let exc = *exc;
    // La ficha es la variable que aquí vale 0 y que después se consulta para relanzar.
    let mut res = None;
    let mut fichas = vec![];
    for o in &q.ops[1..] {
        match o {
            Op::Pon(v, Ex::Var(x)) if *x == exc => res = Some(*v),
            Op::Pon(v, Ex::Num(Real(n))) if *n == 0.0 => fichas.push(*v),
            Op::Pon(_, Ex::Vacio | Ex::Num(_) | Ex::Indef) => {}
            _ => return false,
        }
    }
    let res = res.unwrap_or(exc);
    for t in fichas {
        // Quién la consulta: un solo sitio.
        let mut usos = 0;
        let mut d = None;
        for (i, x) in b.iter().enumerate() {
            x.cada(&mut |e| if *e == Ex::Var(t) { usos += 1 });
            match &x.fin {
                Fin::Elige(Ex::Var(v), ..) if *v == t => d = Some(i as u32),
                Fin::Si(Ex::Bin(Bin::IgE, a, y), ..) if **a == Ex::Var(t) && matches!(**y, Ex::Num(_)) || **y == Ex::Var(t) && matches!(**a, Ex::Num(_)) => d = Some(i as u32),
                _ => {}
            }
        }
        let Some(d) = d.filter(|_| usos == 1) else { continue };
        let destino = |k: f64| -> u32 {
            let mut r = match &b[d as usize].fin {
                Fin::Elige(_, v, o) => v.iter().find(|x| x.0 == Ex::num(k)).map_or(*o, |x| x.1),
                Fin::Si(Ex::Bin(_, a, y), si, no) => if **a == Ex::num(k) || **y == Ex::num(k) { *si } else { *no },
                _ => 0,
            };
            for _ in 0..64 { match b[r as usize] { Bloque { ref ops, fin: Fin::Salta(s), ref man, .. } if ops.is_empty() && *man == b[s as usize].man => r = s, _ => break } }
            r
        };
        let r = &b[destino(0.0) as usize];
        if !r.ops.is_empty() || !matches!(&r.fin, Fin::Lanza(Ex::Var(v)) if *v == res) { continue }
        // Entradas normales, cada una con su ficha.
        let pr = preds(b);
        let mut sal: Vec<(u32, u32)> = vec![];
        let mut bien = true;
        for &p in &pr[f as usize] {
            if p == h { continue }
            let k = b[p as usize].ops.iter().rev().find_map(|o| match o { Op::Pon(v, e) if *v == t => Some(if let Ex::Num(Real(n)) = e { Some(*n) } else { None }), _ => None }).flatten();
            match k { Some(k) if b[p as usize].fin == Fin::Salta(f) && k != 0.0 => sal.push((p, destino(k))), _ => bien = false }
        }
        if !bien { continue }
        // Nadie más puede entrar en el cuerpo del `finally`, ni este volver a su zona.
        let mut cuerpo: FxHashSet<u32> = FxHashSet::default();
        let mut pila = vec![f];
        while let Some(x) = pila.pop() {
            if !cuerpo.insert(x) { continue }
            if x != d { b[x as usize].fin.sig(&mut |s| pila.push(s)) }
            pila.extend(b[x as usize].man.first().filter(|m| !b[h as usize].man.contains(m)));
        }
        if cuerpo.contains(&h) || cuerpo.iter().any(|x| b[*x as usize].man.contains(&h)) || !cuerpo.contains(&d) { continue }
        if cuerpo.iter().any(|x| *x != f && pr[*x as usize].iter().any(|p| !cuerpo.contains(p))) { continue }
        let fuera = b[h as usize].man.clone();
        let mut dentro = vec![h];
        dentro.extend(&fuera);
        for (p, k) in sal {
            // Salir de un `catch` para acabar la función es acabarla desde dentro.
            let mut r = k;
            for _ in 0..64 { match b[r as usize] { Bloque { ref ops, fin: Fin::Salta(s), .. } if ops.is_empty() => r = s, _ => break } }
            let y = &b[r as usize];
            // `return` desde la zona: el propio `return` pasa por el `finally`.
            if y.ops.is_empty() && matches!(&y.fin, Fin::Ret(e) if e.constante() || *e == Ex::Var(res)) && !cuerpo.iter().any(|x| b[*x as usize].ops.iter().any(|o| matches!(o, Op::Pon(v, _) if *v == res))) {
                let mut fi = y.fin.clone();
                // El valor se acaba de guardar aquí mismo.
                if fi == Fin::Ret(Ex::Var(res)) && let Some(Op::Pon(_, e @ (Ex::Var(_) | Ex::Num(_) | Ex::Str(_) | Ex::Bool(_) | Ex::Nulo | Ex::Indef))) = b[p as usize].ops.iter().rev().find(|o| matches!(o, Op::Pon(v, _) if *v == res)) { fi = Fin::Ret(e.clone()) }
                let n = b.len() as u32;
                b.push(Bloque { ops: vec![], fin: fi, man: dentro.clone(), pos: 0 });
                b[p as usize].fin = Fin::Salta(n);
            } else {
                let n = b.len() as u32;
                b.push(Bloque { ops: vec![], fin: Fin::Sale(h, k), man: fuera.clone(), pos: 0 });
                b[p as usize].fin = Fin::Salta(n);
            }
            // La zona acaba justo antes de guardar la ficha: eso no puede fallar.
            if !b[p as usize].man.contains(&h) && b[p as usize].ops.iter().all(|o| matches!(o, Op::Pon(_, e) if puro(e))) && pr[p as usize].iter().all(|q| b[*q as usize].man.contains(&h)) { b[p as usize].man = dentro.clone() }
        }
        b[d as usize].fin = Fin::FinFinal(h);
        b[h as usize].ops.clear();
        return true;
    }
    false
}

/// Definición única de cada variable.
fn unicas(c: &Cuerpo) -> FxHashMap<Var, Ex> {
    let mut m: FxHashMap<Var, Option<Ex>> = FxHashMap::default();
    for x in &c.bloques { for o in &x.ops { if let Op::Pon(v, e) = o { m.entry(*v).and_modify(|d| *d = None).or_insert_with(|| matches!(e, Ex::Casilla(..) | Ex::Func(..) | Ex::Ayuda(Ay::PrivGet | Ay::PrivSet | Ay::PrivPar, _)).then(|| e.clone())); } } }
    m.into_iter().filter_map(|(v, e)| Some((v, e?))).collect()
}

/// `o.#x`, a partir de los símbolos y funciones que V8 guarda en casillas.
fn privados(c: &mut Cuerpo, nom: &Nombres) {
    let nombre = |e: &Ex| if let Ex::Casilla(a, s) = e { nom.nombre(*a, *s) } else { None };
    let marca = |e: &Ex| nombre(e).is_some_and(|n| n == ".brand");
    let priv_ = |e: &Ex| nombre(e).is_some_and(|n| n.starts_with('#'));
    let mut hay = false;
    for x in &c.bloques { x.cada(&mut |e| hay |= marca(e) || priv_(e)) }
    if !hay { return }
    // Las casillas de nombres privados no cambian nunca: la lectura va donde se usa.
    let un: FxHashMap<Var, Ex> = unicas(c).into_iter().filter(|(_, e)| marca(e)).collect();
    let pon = |c: &mut Cuerpo, un: &FxHashMap<Var, Ex>| for x in &mut c.bloques { x.cambia(&mut |e| if let Ex::Var(v) = e && let Some(d) = un.get(v) { *e = d.clone() }) };
    pon(c, &un);
    for x in &mut c.bloques {
        for i in 0..x.ops.len() {
            let o = match &x.ops[i] { Op::Haz(Ex::Prop(o, k)) | Op::Pon(_, Ex::Prop(o, k)) if marca(k) => (**o).clone(), _ => continue };
            if let Some(Op::Pon(_, e)) = x.ops.get_mut(i + 1) && priv_(e) { let m = e.toma(); *e = o.prop(m) }
            x.ops[i] = Op::Haz(Ex::Indef);
        }
    }
    let un: FxHashMap<Var, Ex> = unicas(c).into_iter().filter(|(_, e)| priv_(e)).collect();
    pon(c, &un);
    let un: FxHashMap<Var, Ex> = unicas(c).into_iter().filter(|(_, e)| matches!(e, Ex::Ayuda(Ay::PrivGet | Ay::PrivSet, _))).collect();
    pon(c, &un);
    for x in &mut c.bloques { x.ops.retain(|o| !matches!(o, Op::Pon(v, _) if un.contains_key(v))) }
    for x in &mut c.bloques { x.cambia(&mut |e| {
        if let Ex::LlamaCon(f, o, a) = e {
            if priv_(f) { *e = Ex::Llama(o.toma().prop(f.toma()).b(), std::mem::take(a)); return }
            if let Ex::Ayuda(k, g) = &mut **f && let [g] = &mut g[..] && priv_(g) {
                if *k == Ay::PrivGet && a.is_empty() { *e = o.toma().prop(g.toma()) }
                else if *k == Ay::PrivSet && a.len() == 1 { let v = a.remove(0); *e = Ex::Asigna(o.toma().prop(g.toma()).b(), v.b()) }
            }
        }
        // `#metodo in o` se comprueba con la marca: vale el nombre de cualquier método de la clase.
        if let Ex::Bin(Bin::En, k, _) = e && marca(k) && let Ex::Casilla(a, _) = **k && let Some(i) = nom.info(a) && let Some(x) = i.nombres.iter().find(|x| x.1.first() == Some(&0x23)) { **k = Ex::Casilla(a, x.0) }
    }) }
}

/// Junta en una expresión lo que V8 reparte al crear una clase.
fn clases(ar: &Archivo, c: &mut Cuerpo, nom: &Nombres) -> Result<(), String> {
    let kind = |e: &Ex| if let Ex::Func(g, _) = e { ar.funciones.get(*g as usize).map_or("", |f| f.clase) } else { "" };
    let miembro = |k: &str| k.contains("Method") || k.contains("Getter") || k.contains("Setter");
    loop {
        let un = unicas(c);
        let val = |e: &Ex| if let Ex::Var(v) = e { un.get(v).cloned().unwrap_or_else(|| e.clone()) } else { e.clone() };
        let Some((bi, d)) = c.bloques.iter().enumerate().find_map(|(i, x)| x.ops.iter().position(|o| matches!(o, Op::Pon(_, Ex::Ayuda(Ay::DefClase, _)) | Op::Haz(Ex::Ayuda(Ay::DefClase, _)))).map(|d| (i, d))) else { return Ok(()) };
        let x = &mut c.bloques[bi];
        let (proto, args) = match &x.ops[d] { Op::Pon(v, Ex::Ayuda(_, a)) => (Some(*v), a.clone()), Op::Haz(Ex::Ayuda(_, a)) => (None, a.clone()), _ => return Err("clase perdida".into()) };
        let Ex::Entorno(ctx) = args[0] else { return Err("clase sin ámbito".into()) };
        let Ex::Var(cv) = args[1] else { return Err("constructor en una forma desconocida".into()) };
        let cons = val(&args[1]);
        if !kind(&cons).contains("Constructor") { return Err("clase sin constructor".into()) }
        let mut cl = Clase { nombre: match &cons { Ex::Func(g, _) => ar.funciones[*g as usize].nombre.clone(), _ => cad("") }, base: (args[2] != Ex::Vacio).then(|| args[2].clone()), constructor: Some(cons), miembros: vec![], campos: None, estaticos: None };
        let es = |s: &Ex, p: &str| if let Ex::Casilla(a, k) = s { *a == ctx && nom.nombre(*a, *k).is_some_and(|n| n.starts_with(p)) } else { false };
        let mut quita: Vec<usize> = vec![];
        // Miembros públicos, con las claves calculadas delante del suyo.
        let mut clave: Option<Ex> = None;
        let mut args = args.into_iter().skip(3).peekable();
        while let Some(a) = args.next() {
            let v = val(&a);
            let k = kind(&v);
            if miembro(k) {
                let nombre = if let Ex::Func(g, _) = &v { ar.funciones[*g as usize].nombre.clone() } else { cad("") };
                let (get, set) = (k.contains("Getter"), k.contains("Setter"));
                let n = String::from_utf16_lossy(&nombre);
                let nom_ = clave.take().unwrap_or_else(|| Ex::Str(if get || set { n.split_once(' ').map_or_else(|| cad(""), |x| cad(x.1)) } else { nombre.clone() }));
                cl.miembros.push((k.contains("Static"), if get { Miembro::Get(nom_, v) } else if set { Miembro::Set(nom_, v) } else { Miembro::Valor(nom_, v) }));
                continue;
            }
            // Clave: de un campo si se guarda para el inicializador, o del método que viene detrás.
            let j = x.ops.iter().enumerate().take(d).position(|(i, o)| !quita.contains(&i) && matches!(o, Op::Haz(Ex::Asigna(s, w)) if es(s, ".class-field") && (**w == a || **w == v)));
            match j {
                Some(j) => { if let Op::Haz(Ex::Asigna(s, _)) = &x.ops[j] { cl.miembros.push((false, Miembro::Campo(if let Ex::Casilla(_, k) = **s { k } else { 0 }, a))) } quita.push(j) }
                None if clave.is_none() && args.peek().is_some() => clave = Some(a),
                None => return Err("miembro de clase en una forma desconocida".into()),
            }
        }
        // Miembros privados.
        let mut pares: Vec<Var> = vec![];
        for (i, o) in x.ops.iter().enumerate() {
            let Op::Haz(Ex::Asigna(s, w)) = o else { continue };
            if !es(s, "#") { continue }
            let s = (**s).clone();
            quita.push(i);
            match val(w) {
                Ex::Interna("%privado") => {}
                f @ Ex::Func(..) if miembro(kind(&f)) => cl.miembros.push((kind(&f).contains("Static"), Miembro::Valor(s, f))),
                Ex::Ayuda(Ay::PrivPar, p) => { if let Ex::Var(v) = **w { pares.push(v) } for (i, e) in p.iter().enumerate() { let f = val(e); if matches!(f, Ex::Func(..)) { cl.miembros.push((kind(&f).contains("Static"), if i == 0 { Miembro::Get(s.clone(), f) } else { Miembro::Set(s.clone(), f) })) } } }
                _ => return Err("miembro privado en una forma desconocida".into()),
            }
        }
        // Inicializadores de los campos.
        for (i, o) in x.ops.iter().enumerate().skip(d + 1) {
            match o {
                Op::Haz(Ex::Asigna(s, w)) if matches!(&**s, Ex::Prop(o, k) if **o == Ex::Var(cv) && **k == CAMPOS) => { cl.campos = Some(val(w)); quita.push(i) }
                Op::Haz(Ex::LlamaCon(f, t, a)) | Op::Pon(_, Ex::LlamaCon(f, t, a)) if **t == Ex::Var(cv) && a.is_empty() && kind(&val(f)).starts_with("kClassStaticInitializer") => { cl.estaticos = Some(val(f)); quita.push(i) }
                _ => {}
            }
        }
        for o in x.ops[..d].iter_mut() { if let Op::Pon(v, e @ Ex::Func(..)) = o && *v == cv { *e = Ex::Indef; *v = u32::MAX } }
        quita.sort_unstable();
        x.ops[d] = Op::Pon(cv, Ex::Clase(Box::new(cl)));
        let mut d = d;
        if let Some(p) = proto { x.ops.insert(d + 1, Op::Pon(p, Ex::Var(cv).prop(Ex::Str(cad("prototype"))))); quita.iter_mut().for_each(|q| if *q > d { *q += 1 }) }
        for q in quita.into_iter().rev() { x.ops.remove(q); if q < d { d -= 1 } }
        x.ops.retain(|o| !matches!(o, Op::Pon(u32::MAX, _)) && !matches!(o, Op::Pon(v, Ex::Ayuda(Ay::PrivPar, _)) if pares.contains(v)));
        let Some(p) = x.ops.iter().position(|o| matches!(o, Op::Pon(v, Ex::Clase(_)) if *v == cv)) else { return Err("clase perdida".into()) };
        d = p;
        // Las claves y la base se calculan dentro de la propia clase, en el mismo orden.
        let mut usos: FxHashMap<Var, u32> = FxHashMap::default();
        for y in &c.bloques { y.cada(&mut |e| if let Ex::Var(v) = e { *usos.entry(*v).or_default() += 1 }) }
        let x = &mut c.bloques[bi];
        let mut k = d;
        while k > 0 {
            k -= 1;
            let Op::Pon(_, cl) = &x.ops[d] else { break };
            match &x.ops[k] {
                Op::Pon(v, _) if usos.get(v) == Some(&1) && cl.usa(*v) && un_def(&x.ops, *v) => {
                    let Op::Pon(v, e) = x.ops.remove(k) else { break };
                    d -= 1;
                    let mut e = Some(e);
                    if let Op::Pon(_, c) = &mut x.ops[d] { c.cambia(&mut |h| if *h == Ex::Var(v) && let Some(n) = e.take() { *h = n }) }
                    k = d;
                }
                Op::Ambito(..) => {}
                Op::Pon(_, e) if puro(e) => {}
                _ => break,
            }
        }
    }
}

fn un_def(o: &[Op], v: Var) -> bool { o.iter().filter(|o| matches!(o, Op::Pon(w, _) if *w == v)).count() == 1 }

fn una(ar: &Archivo, f: &Funcion, b: Bajada, principal: bool, finales: bool) -> Result<Recuperada, String> {
    let Bajada { mut cuerpo, nombres, alias, .. } = b;
    ir::poda(&mut cuerpo.bloques);
    asienta(&mut cuerpo);
    #[cfg(feature = "traza")]
    crate::nucleo::finales::vuelca(&cuerpo.bloques);
    let cons = f.clase.contains("Constructor");
    for x in &mut cuerpo.bloques {
        // `super(…)`, y el valor que devuelve un constructor si no dice otra cosa.
        x.cambia(&mut |e| if let Ex::Nuevo(g, a) = e && **g == SUPER { *e = Ex::Super(std::mem::take(a)) });
        if cons && let Fin::Ret(e @ Ex::Este) = &mut x.fin { *e = Ex::Indef }
        // En una generadora asíncrona, `return x` ya espera a `x`.
        x.ops.retain(|o| !matches!(o, Op::Haz(e) if puro(e)));
    }
    privados(&mut cuerpo, &nombres);
    clases(ar, &mut cuerpo, &nombres)?;
    ir::propagar(&mut cuerpo);
    if finales {
        fines(&mut cuerpo);
        for _ in 0..512 { if !fichas(&mut cuerpo)? { break } ir::poda(&mut cuerpo.bloques); asienta_suave(&mut cuerpo) }
    }
    // Un salto que atraviesa varios `finally` es uno solo: `continue` y `break` ya pasan por todos.
    for i in 0..cuerpo.bloques.len() {
        let b = &cuerpo.bloques;
        let Fin::Sale(h, mut k) = b[i].fin else { continue };
        let mut n = k;
        for _ in 0..64 { match b[n as usize] { Bloque { ref ops, fin: Fin::Salta(s), .. } if ops.is_empty() => n = s, Bloque { ref ops, fin: Fin::Sale(_, s), .. } if ops.is_empty() => { n = s; k = s } _ => break } }
        cuerpo.bloques[i].fin = Fin::Sale(h, k);
    }
    // Abandonar una generadora con `return()` pasa por sus `finally`: sin recomponerlos no lo haría.
    if f.clase.contains("Generator") {
        let cede = |x: &Bloque| { let mut r = false; x.cada(&mut |e| r |= matches!(e, Ex::Yield(_) | Ex::YieldDe(_))); r };
        if cuerpo.bloques.iter().any(|x| x.man.iter().any(|h| con_ficha(&cuerpo.bloques[*h as usize])) && cede(x)) { return Err("`finally` de una generadora en una forma desconocida".into()) }
    }
    estructura::copiar_retornos(&mut cuerpo.bloques);
    ir::poda(&mut cuerpo.bloques);
    ir::propagar(&mut cuerpo);
    #[cfg(feature = "traza")]
    crate::nucleo::finales::vuelca(&cuerpo.bloques);
    ir::manejadores_propios(&mut cuerpo.bloques);
    ir::fundir(&mut cuerpo);
    let mut l = estructura::estructurar(&mut cuerpo)?;
    let mut declara = vec![];
    if principal {
        programa(&mut l, &mut declara);
    }
    // `x !== undefined ? x : d` es como V8 escribe un valor por defecto.
    for s in &mut l { s.cambia(&mut |e| if let Ex::Cond(c, a, b) = e && let Ex::Bin(o @ Bin::NoIgE, x, u) = &mut **c && **u == Ex::Indef && x == a && matches!(**x, Ex::Param(_)) { *o = Bin::IgE; std::mem::swap(a, b) }) }
    pulir::pulir(&mut l, cuerpo.nvars);
    cierres(&mut l, &mut cuerpo.nvars)?;
    pulir::pulir(&mut l, cuerpo.nvars);
    if principal {
        // Un número o una variable sueltos no dicen nada; una función, una clase o un objeto son lo que el guion entrega.
        fn valor(l: &mut [St]) {
            for s in l {
                if let St::Ex(x @ Ex::Ayuda(Ay::Valor, _)) = s && let Ex::Ayuda(_, v) = x && !matches!(v[..], [Ex::Func(..) | Ex::Clase(_) | Ex::Objeto(_)]) { *x = v.pop().unwrap_or(Ex::Indef) }
                s.listas_mut(&mut |l| valor(l));
            }
        }
        valor(&mut l);
        pulir::pulir(&mut l, cuerpo.nvars);
    }
    l.splice(0..0, declara);
    if f.clase.contains("AsyncGenerator") || f.clase.contains("AsyncConciseGenerator") {
        fn quita(l: &mut [St]) { for s in l { if let St::Ret(Some(e)) = s && let Ex::Await(x) = e { *e = x.toma() } s.listas_mut(&mut |l| quita(l)) } }
        quita(&mut l);
    }
    // Nada propio del motor puede llegar al texto.
    let mut malo: Option<String> = None;
    for s in &mut l { s.cambia(&mut |e| if let Ex::Llama(f, v) = e && **f == Ex::Interna("import") && v.len() == 3 {
        // `kEvaluation` es la de siempre; las demás, `import.source(…)` e `import.defer(…)`.
        if ar.m.t.valor("ModuleImportPhase", "kEvaluation").is_some_and(|n| v[1] == Ex::num(n as f64)) { v.remove(1); if v[1] == Ex::Indef { v.pop(); } } else { malo = Some("`import` de una fase que no se admite".into()) }
    }) }
    let mut propia = false;
    for s in &l { s.todas(&mut |e| match e {
        e if *e == FN => propia = true,
        Ex::Interna(n) if n.starts_with('%') => malo = Some(format!("valor interno {n} sin traducir")),
        Ex::Ayuda(k @ (Ay::DefClase | Ay::PrivGet | Ay::PrivSet | Ay::PrivPar | Ay::SiguienteA | Ay::CierraA), _) => malo = Some(format!("operación {k:?} sin traducir")),
        Ex::Asigna(a, _) => if let Ex::Casilla(a, s) = **a && nombres.nombre(a, s).is_some_and(|n| n.starts_with(['#', '.'])) { malo = Some("miembro de clase sin colocar".into()) },
        _ => {}
    }) }
    if !principal { propia |= cuerpo.ambitos.iter().enumerate().any(|(i, _)| nombres.locales.get(i).is_some_and(|x| x.funcion.as_ref().is_some_and(|f| f.1 == "CONTEXT"))) }
    if let Some(e) = malo { return Err(e) }
    Ok(Recuperada { cuerpo: l, ambitos: cuerpo.ambitos, alias, nombres, propia })
}

/// Tras recomponer un `finally` sus saltos ya no se ven en el grafo: separar variables las rompería.
fn asienta_suave(c: &mut Cuerpo) { ir::propagar(c); fines(c) }

/// Lo que decide cómo acaba un bloque, escrito en el propio final.
fn fines(c: &mut Cuerpo) {
    let mut usos: FxHashMap<Var, u32> = FxHashMap::default();
    for x in &c.bloques { x.cada(&mut |e| if let Ex::Var(v) = e { *usos.entry(*v).or_default() += 1 }) }
    for x in &mut c.bloques {
        while let Some(Op::Pon(v, e)) = x.ops.last() && usos.get(v) == Some(&1) && matches!(e, Ex::Var(_) | Ex::Bin(Bin::IgE, ..)) && puro(e) {
            let mut n = 0;
            if let Some(f) = x.fin.ex() { f.cada(&mut |e| if *e == Ex::Var(*v) { n += 1 }) }
            if n != 1 { break }
            let (v, e) = (*v, e.clone());
            if let Some(f) = x.fin.ex_mut() { f.cambia(&mut |h| if *h == Ex::Var(v) { *h = e.clone() }) }
            x.ops.pop();
        }
    }
}

/// `finally` que ha quedado con su ficha.
fn con_ficha(x: &Bloque) -> bool {
    matches!(x.ops.first(), Some(Op::Pon(_, Ex::Capturada))) && matches!(x.fin, Fin::Salta(_)) && x.ops[1..].iter().all(|o| matches!(o, Op::Pon(_, Ex::Var(_) | Ex::Num(_) | Ex::Vacio))) && x.ops[1..].iter().any(|o| matches!(o, Op::Pon(_, Ex::Num(Real(n))) if *n == 0.0))
}

/// El programa no puede llevar `return`: su último valor es el de su última expresión.
fn programa(l: &mut Vec<St>, declara: &mut Vec<St>) {
    const TODO: Eti = u32::MAX;
    // Variables que solo sirven para devolver ese valor.
    let mut ret: Vec<Var> = vec![];
    fn rets(l: &[St], r: &mut Vec<Var>) { for s in l { if let St::Ret(Some(Ex::Var(v))) = s && !r.contains(v) { r.push(*v) } s.listas(&mut |l| rets(l, r)) } }
    rets(l, &mut ret);
    fn usos(l: &[St], v: Var, n: &mut u32, d: &mut u32) {
        for s in l {
            match s { St::Ret(_) => {} s => s.exprs(&mut |e| e.cada(&mut |e| match e { Ex::Asigna(a, _) if **a == Ex::Var(v) => *d += 1, Ex::Var(x) if *x == v => *n += 1, _ => {} })) }
            s.listas(&mut |l| usos(l, v, n, d));
        }
    }
    let solo: Vec<Var> = ret.into_iter().filter(|v| { let (mut n, mut d) = (0, 0); usos(l, *v, &mut n, &mut d); n == d && d > 1 }).collect();
    fn cambia(l: &mut Vec<St>, solo: &[Var], fin: bool) {
        let n = l.len();
        let mut i = 0;
        while i < l.len() {
            let ultimo = fin && i + 1 == n;
            match &mut l[i] {
                St::Ex(Ex::Asigna(a, e)) if matches!(**a, Ex::Var(v) if solo.contains(&v)) => { let e = e.toma(); l[i] = St::Ex(e) }
                St::Ret(e) => {
                    let e = e.take().filter(|e| ultimo && *e != Ex::Indef && !matches!(e, Ex::Var(v) if solo.contains(v)));
                    l[i] = St::Rompe(Some(TODO));
                    if let Some(e) = e { l.insert(i, St::Ex(Ex::Ayuda(Ay::Valor, vec![e]))); i += 1 }
                }
                s => s.listas_mut(&mut |l| cambia(l, solo, fin)),
            }
            i += 1;
        }
    }
    cambia(l, &solo, true);
    // Las declaraciones `var` suben al principio, que es donde actúan.
    fn sube(l: &mut Vec<St>, dec: &mut Vec<St>) {
        for s in l.iter_mut() { if matches!(s, St::Ex(Ex::Ayuda(Ay::SinIniciar, _))) { dec.push(std::mem::replace(s, St::Bloque(0, vec![]))) } else { s.listas_mut(&mut |l| sube(l, dec)) } }
    }
    sube(l, declara);
    *l = vec![St::Bloque(TODO, std::mem::take(l))];
}

/// Cierre de los iteradores que no han quedado en un `for…of`.
fn cierres(l: &mut Vec<St>, nvars: &mut u32) -> Result<(), String> {
    fn sale(l: &[St], ab: &mut Vec<Eti>) -> bool {
        l.iter().any(|s| match s {
            St::Ret(_) => true,
            St::Rompe(Some(e)) | St::Sigue(Some(e)) => !ab.contains(e),
            St::Bucle(Some(e), _, c) | St::Bloque(e, c) | St::Cada(Some(e), .., c) => { ab.push(*e); let r = sale(c, ab); ab.pop(); r }
            s => { let mut r = false; s.listas(&mut |l| r |= sale(l, ab)); r }
        })
    }
    fn va(l: &mut Vec<St>, n: &mut u32) {
        let mut i = 0;
        while i < l.len() {
            l[i].listas_mut(&mut |l| va(l, n));
            let t = if let St::Intenta(_, None, Some(f)) = &l[i] && let [St::Ex(Ex::Ayuda(Ay::Cierra, t))] = &f[..] && t.len() == 1 { t[0].clone() } else { i += 1; continue };
            let St::Intenta(mut a, ..) = std::mem::replace(&mut l[i], St::Depura) else { continue };
            // Devolver un valor fijo da igual antes que después de cerrar.
            let fuera = if matches!(a.last(), Some(St::Ret(e)) if e.as_ref().is_none_or(|e| e.constante())) { a.pop() } else { None };
            let mut cede = false;
            for s in &a { s.todas(&mut |e| cede |= matches!(e, Ex::Yield(_) | Ex::YieldDe(_))) }
            // Con una excepción, lo que falle al cerrar se calla.
            l[i] = St::Intenta(a, Some((Some(*n), vec![St::Ex(Ex::Ayuda(Ay::Cierra, vec![t.clone(), Ex::num(1.0)])), St::Lanza(Ex::Var(*n))])), None);
            *n += 1;
            // Si de aquí se puede salir de otra forma, el cierre va en un `finally`; tras el `catch` ya no hace nada.
            if cede || sale(if let St::Intenta(a, ..) = &l[i] { a } else { &[] }, &mut vec![]) {
                if let St::Intenta(_, _, f) = &mut l[i] { *f = Some(vec![St::Ex(Ex::Ayuda(Ay::Cierra, vec![t, Ex::num(0.0)]))]) }
                i += 1;
                if let Some(r) = fuera { l.insert(i, r); i += 1 }
                continue;
            }
            l.insert(i + 1, St::Ex(Ex::Ayuda(Ay::Cierra, vec![t, Ex::num(0.0)])));
            i += 2;
            if let Some(r) = fuera { l.insert(i, r); i += 1 }
        }
    }
    va(l, nvars);
    let mut queda = false;
    for s in l.iter() { s.todas(&mut |e| queda |= matches!(e, Ex::Ayuda(Ay::Cierra, a) if a.len() == 1)) }
    #[cfg(feature = "traza")]
    if queda {
        fn busca(l: &[St]) { for (i, s) in l.iter().enumerate() { if let St::Intenta(_, _, Some(f)) = s { let mut q = false; for s in f { s.todas(&mut |e| q |= matches!(e, Ex::Ayuda(Ay::Cierra, a) if a.len() == 1)) } if q { eprintln!("SINCERRAR {:?}", &l[i.saturating_sub(1)..=i]) } } s.listas(&mut |l| busca(l)) } }
        busca(l);
    }
    if queda { return Err("recorrido que no se ha podido cerrar".into()) }
    Ok(())
}
