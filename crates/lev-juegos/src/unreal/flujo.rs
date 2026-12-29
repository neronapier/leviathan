//! De una lista de sentencias con saltos a `if`, `else` y `while`. Lo que no encaja queda con `goto`:
//! el resultado siempre hace lo mismo que el original.
use super::kismet::{Que, Sentencia};
use std::collections::{BTreeSet, HashMap};

enum Sale {
    Fin,
    Va(usize),
    /// Condición, si se cumple y si no.
    Si(String, usize, usize),
}
struct Nodo {
    pos: u32,
    texto: Vec<String>,
    luego: Vec<u32>,
    sale: Sale,
}
pub struct Grafo<'a> {
    v: &'a [Sentencia],
    en: HashMap<u32, usize>,
    /// El grafo de eventos apunta dónde terminar antes de saltar a la entrada elegida.
    base: Option<u32>,
    /// Sentencias por las que se ha pasado desde alguna entrada.
    pub vistas: Vec<bool>,
}
/// Líneas ya sangradas, y dónde siguen las acciones que tardan.
pub struct Texto {
    pub lineas: Vec<String>,
    pub luego: BTreeSet<u32>,
}
const NODOS: usize = 60_000;
const LINEAS: usize = 200_000;
const HONDO: usize = 300;

struct Escribe<'a> {
    n: &'a [Nodo],
    /// Donde se vuelven a juntar todos los caminos de cada nodo.
    junta: Vec<Option<usize>>,
    vuelta: Vec<bool>,
    hecho: Vec<bool>,
    o: Vec<(Option<usize>, usize, String)>,
    marcas: BTreeSet<usize>,
    /// Finales de las regiones abiertas, de fuera adentro.
    paran: Vec<Option<usize>>,
    /// Cabecera y salida de los bucles abiertos, con cuántas regiones había.
    bucles: Vec<(usize, Option<usize>)>,
}
impl<'a> Grafo<'a> {
    pub fn nuevo(v: &'a [Sentencia]) -> Self {
        let mut vistas = vec![false; v.len()];
        let base = match v { [Sentencia { que: Que::Apila(d), .. }, Sentencia { que: Que::Calcula(_), .. }, ..] => { vistas[0] = true; Some(*d) } _ => None };
        Grafo { v, en: v.iter().enumerate().map(|(i, s)| (s.pos, i)).collect(), base, vistas }
    }
    /// Código desde `entrada`, sin repetir lo que ya está en `fuera`.
    pub fn desde(&mut self, entrada: u32, sangria: usize) -> Result<Texto, String> {
        let n = self.nodos(entrada)?;
        let vuelta = vueltas(&n);
        let mut e = Escribe { junta: juntas(&n), vuelta, hecho: vec![false; n.len()], o: vec![], marcas: BTreeSet::new(), paran: vec![], bucles: vec![], n: &n };
        e.region(0, None, sangria)?;
        // El último `return` sobra.
        if e.o.last().is_some_and(|x| x.0.is_none() && x.1 == sangria && x.2 == "return;") {
            e.o.pop();
        }
        let mut lineas = vec![];
        for (k, s, t) in &e.o {
            if let Some(k) = k.filter(|k| e.marcas.contains(k)) {
                lineas.push(format!("{}L_{}:", "    ".repeat(s.saturating_sub(1)), n[k].pos));
            }
            if !t.is_empty() {
                lineas.push("    ".repeat(*s) + t);
            }
        }
        Ok(Texto { lineas, luego: n.iter().flat_map(|n| n.luego.iter().copied()).collect() })
    }
    /// Los nodos distinguen por qué camino se llegó: `Saca` vuelve a donde diga la pila.
    fn nodos(&mut self, entrada: u32) -> Result<Vec<Nodo>, String> {
        let mut pila: Vec<(u32, usize)> = vec![(0, 0)];
        let mut pilas: HashMap<(u32, usize), usize> = HashMap::new();
        let mut num: HashMap<(usize, usize), usize> = HashMap::new();
        let mut n: Vec<Nodo> = vec![];
        let mut cola: Vec<(usize, usize)> = vec![];
        let en = |p: u32| self.en.get(&p).copied().ok_or(format!("salto a {p}, que no es una sentencia"));
        let mut da = |s: usize, p: usize, cola: &mut Vec<(usize, usize)>| { let k = num.len(); *num.entry((s, p)).or_insert_with(|| { cola.push((s, p)); k }) };
        let mut p0 = 0;
        if let Some(d) = self.base.filter(|_| entrada != 0) {
            pila.push((d, 0));
            p0 = 1;
        }
        da(en(entrada)?, p0, &mut cola);
        let mut i = 0;
        while i < cola.len() {
            if i > NODOS {
                return Err("demasiados caminos".into());
            }
            let (s, p) = cola[i];
            i += 1;
            let x = &self.v[s];
            self.vistas[s] = true;
            let mut luego = x.luego.clone();
            luego.retain(|p| self.en.contains_key(p));
            let mut nodo = Nodo { pos: x.pos, texto: vec![], luego, sale: Sale::Fin };
            // Con la pila vacía, sacar termina la función.
            let saca = |cola: &mut Vec<_>, da: &mut dyn FnMut(usize, usize, &mut Vec<(usize, usize)>) -> usize| -> Result<Option<usize>, String> {
                if p == 0 { Ok(None) } else { Ok(Some(da(en(pila[p].0)?, pila[p].1, cola))) }
            };
            let sigue = |cola: &mut Vec<_>, da: &mut dyn FnMut(usize, usize, &mut Vec<(usize, usize)>) -> usize| if s + 1 < self.v.len() { Sale::Va(da(s + 1, p, cola)) } else { Sale::Fin };
            nodo.sale = match &x.que {
                Que::Hace(t) => { nodo.texto.push(format!("{t};")); sigue(&mut cola, &mut da) }
                Que::Grafo(_, t) => { nodo.texto.push(format!("{t};")); sigue(&mut cola, &mut da) }
                Que::Nada => sigue(&mut cola, &mut da),
                Que::Salta(d) => Sale::Va(da(en(*d)?, p, &mut cola)),
                Que::SaltaNo(d, c) => { let no = en(*d)?; let si = match sigue(&mut cola, &mut da) { Sale::Va(x) => x, _ => return Err("condición al final".into()) }; Sale::Si(c.clone(), si, da(no, p, &mut cola)) }
                Que::Apila(d) => {
                    en(*d)?;
                    let k = *pilas.entry((*d, p)).or_insert_with(|| { pila.push((*d, p)); pila.len() - 1 });
                    if s + 1 < self.v.len() { Sale::Va(da(s + 1, k, &mut cola)) } else { Sale::Fin }
                }
                Que::Saca => match saca(&mut cola, &mut da)? { Some(k) => Sale::Va(k), None => Sale::Fin },
                Que::SacaNo(c) => {
                    let si = match sigue(&mut cola, &mut da) { Sale::Va(x) => x, _ => return Err("condición al final".into()) };
                    match saca(&mut cola, &mut da)? {
                        Some(k) => Sale::Si(c.clone(), si, k),
                        None => { nodo.texto.push(format!("if (!({c})) return;")); Sale::Va(si) }
                    }
                }
                Que::Calcula(c) => { nodo.texto.push(format!("goto *({c}); /* entrada elegida por quien llama */")); Sale::Fin }
                Que::Devuelve(t) => { if !t.is_empty() { nodo.texto.push(format!("return {t};")); } Sale::Fin }
                Que::Fin => Sale::Fin,
            };
            n.push(nodo);
        }
        // Los saltos que solo llevan a otro sitio no son nada.
        let vacio = |i: usize| match &n[i] { Nodo { texto, luego, sale: Sale::Va(k), .. } if texto.is_empty() && luego.is_empty() => Some(*k), _ => None };
        let mut fin: Vec<Option<usize>> = vec![None; n.len()];
        for i in 0..n.len() {
            let (mut camino, mut k) = (vec![], i);
            while let (None, Some(s)) = (fin[k], vacio(k)) {
                if camino.len() > n.len() { break; }
                camino.push(k);
                k = s;
            }
            let k = fin[k].unwrap_or(k);
            camino.iter().for_each(|c| fin[*c] = Some(k));
        }
        for x in &mut n {
            match &mut x.sale {
                Sale::Va(a) => *a = fin[*a].unwrap_or(*a),
                Sale::Si(_, a, b) => { *a = fin[*a].unwrap_or(*a); *b = fin[*b].unwrap_or(*b); }
                Sale::Fin => {}
            }
        }
        // Un nodo al que solo llega otro sigue en el mismo bloque.
        let mut llegan = vec![0usize; n.len()];
        llegan[0] = 1;
        n.iter().for_each(|x| salidas(x).for_each(|s| llegan[s] += 1));
        for i in 0..n.len() {
            while let Sale::Va(k) = n[i].sale && k != i && k != 0 && llegan[k] == 1 {
                let x = std::mem::replace(&mut n[k], Nodo { pos: 0, texto: vec![], luego: vec![], sale: Sale::Fin });
                llegan[k] = 0;
                n[i].texto.extend(x.texto);
                n[i].luego.extend(x.luego);
                n[i].sale = x.sale;
            }
        }
        Ok(n)
    }
}
fn salidas(n: &Nodo) -> impl Iterator<Item = usize> {
    match n.sale { Sale::Fin => [None, None], Sale::Va(a) => [Some(a), None], Sale::Si(_, a, b) => [Some(a), Some(b)] }.into_iter().flatten()
}
/// Nodos a los que se vuelve desde dentro: cabeceras de bucle.
fn vueltas(n: &[Nodo]) -> Vec<bool> {
    let (mut v, mut estado) = (vec![false; n.len()], vec![0u8; n.len()]);
    let mut pila = vec![(0usize, false)];
    while let Some((i, sale)) = pila.pop() {
        if sale {
            estado[i] = 2;
        } else if estado[i] == 0 {
            estado[i] = 1;
            pila.push((i, true));
            for s in salidas(&n[i]) {
                match estado[s] { 0 => pila.push((s, false)), 1 => v[s] = true, _ => {} }
            }
        }
    }
    v
}
/// Posdominador inmediato de cada nodo (Cooper, Harvey y Kennedy). `None`: solo se juntan al salir.
fn juntas(n: &[Nodo]) -> Vec<Option<usize>> {
    let fin = n.len();
    let mut antes = vec![vec![]; fin + 1];
    for (i, x) in n.iter().enumerate() {
        let mut alguno = false;
        for s in salidas(x) { antes[s].push(i); alguno = true; }
        if !alguno { antes[fin].push(i); }
    }
    // Orden posterior desde la salida, por los arcos al revés.
    let mut orden = vec![usize::MAX; fin + 1];
    let (mut lista, mut visto, mut pila) = (vec![], vec![false; fin + 1], vec![(fin, 0usize)]);
    visto[fin] = true;
    while let Some((i, k)) = pila.last_mut() {
        if let Some(a) = antes[*i].get(*k) {
            *k += 1;
            if !std::mem::replace(&mut visto[*a], true) { pila.push((*a, 0)); }
        } else {
            orden[*i] = lista.len();
            lista.push(*i);
            pila.pop();
        }
    }
    let mut dom = vec![usize::MAX; fin + 1];
    dom[fin] = fin;
    let mut cambia = true;
    while cambia {
        cambia = false;
        for i in lista.iter().rev().copied().filter(|i| *i != fin) {
            let mut nuevo = usize::MAX;
            let ss: Vec<usize> = salidas(&n[i]).collect();
            for s in if ss.is_empty() { vec![fin] } else { ss } {
                if dom[s] == usize::MAX { continue; }
                if nuevo == usize::MAX { nuevo = s; continue; }
                let (mut a, mut b) = (s, nuevo);
                while a != b {
                    while orden[a] < orden[b] { a = dom[a]; }
                    while orden[b] < orden[a] { b = dom[b]; }
                }
                nuevo = a;
            }
            if nuevo != usize::MAX && dom[i] != nuevo { dom[i] = nuevo; cambia = true; }
        }
    }
    dom.into_iter().take(fin).map(|d| Some(d).filter(|d| *d < fin)).collect()
}
impl Escribe<'_> {
    fn pon(&mut self, k: Option<usize>, s: usize, t: String) {
        self.o.push((k, s, t));
    }
    /// Escribe desde `i` hasta llegar a `para`; si termina de otra forma, lo dice con `return` o `goto`.
    fn region(&mut self, mut i: usize, para: Option<usize>, s: usize) -> Result<(), String> {
        if self.paran.len() > HONDO || self.o.len() > LINEAS {
            return Err("código demasiado enredado".into());
        }
        self.paran.push(para);
        loop {
            if Some(i) == para {
                break;
            }
            // Un sitio que otra región va a escribir, o que ya está escrito.
            if self.paran.contains(&Some(i)) || self.hecho[i] {
                let t = match self.bucles.last() {
                    Some((h, _)) if *h == i => "continue;".to_string(),
                    Some((_, Some(f))) if *f == i => "break;".to_string(),
                    _ => { self.marcas.insert(i); format!("goto L_{};", self.n[i].pos) }
                };
                self.pon(None, s, t);
                break;
            }
            self.hecho[i] = true;
            let n = &self.n[i];
            let junta = self.junta[i];
            self.pon(Some(i), s, String::new());
            let bucle = self.vuelta[i] && matches!(&n.sale, Sale::Si(_, si, no) if junta.is_some() && (junta == Some(*no) || junta == Some(*si)));
            for t in n.texto.iter().filter(|_| !bucle) {
                self.pon(None, s, t.clone());
            }
            match &n.sale {
                Sale::Fin => {
                    if !n.texto.last().is_some_and(|t| t.starts_with("return ") || t.starts_with("goto ")) {
                        self.pon(None, s, "return;".into());
                    }
                    break;
                }
                Sale::Va(k) => i = *k,
                Sale::Si(c, si, no) if bucle => {
                    // Un bucle con la condición delante; si antes calcula algo, se sale por el medio.
                    let (dentro, c) = if junta == Some(*no) { (*si, c.clone()) } else { (*no, niega(c)) };
                    self.pon(None, s, if n.texto.is_empty() { format!("while ({c}) {{") } else { "while (true) {".into() });
                    if !n.texto.is_empty() {
                        for t in &n.texto {
                            self.pon(None, s + 1, t.clone());
                        }
                        self.pon(None, s + 1, format!("if ({}) break;", niega(&c)));
                    }
                    self.bucles.push((i, junta));
                    // La salida la escribe esta misma región, detrás del bucle.
                    self.paran.push(junta);
                    self.region(dentro, Some(i), s + 1)?;
                    self.paran.pop();
                    self.bucles.pop();
                    self.pon(None, s, "}".into());
                    i = junta.unwrap_or(i);
                }
                Sale::Si(c, si, no) => {
                    let (c, si, no) = if Some(*si) == junta { (niega(c), *no, *si) } else { (c.clone(), *si, *no) };
                    self.pon(None, s, format!("if ({c}) {{"));
                    // Sin punto común, cada rama acaba por su cuenta o en el final de esta región.
                    let hasta = junta.or(para);
                    self.region(si, hasta, s + 1)?;
                    if hasta.is_none() {
                        self.pon(None, s, "}".into());
                        i = no;
                        continue;
                    }
                    if Some(no) != hasta {
                        self.pon(None, s, "} else {".into());
                        self.region(no, hasta, s + 1)?;
                    }
                    self.pon(None, s, "}".into());
                    match hasta { Some(k) => i = k, None => break }
                }
            }
        }
        self.paran.pop();
        Ok(())
    }
}
fn niega(c: &str) -> String {
    if let Some(x) = c.strip_prefix('!').filter(|x| !x.contains([' ', '('])) {
        return x.into();
    }
    // Una sola palabra o llamada se niega sin paréntesis.
    if c.contains(' ') { format!("!({c})") } else { format!("!{c}") }
}
/// Todas las sentencias en su orden, con sus saltos: cuando no se puede ordenar en bloques.
pub fn seguidas(v: &[Sentencia], solo: impl Fn(usize) -> bool, sangria: usize) -> Vec<String> {
    let s = "    ".repeat(sangria);
    v.iter().enumerate().filter(|(i, _)| solo(*i)).filter_map(|(_, x)| {
        let t = match &x.que {
            Que::Hace(t) | Que::Grafo(_, t) => format!("{t};"),
            Que::Salta(d) => format!("goto L_{d};"),
            Que::SaltaNo(d, c) => format!("if (!({c})) goto L_{d};"),
            Que::Apila(d) => format!("apila L_{d};"),
            Que::Saca => "goto pila;".into(),
            Que::SacaNo(c) => format!("if (!({c})) goto pila;"),
            Que::Calcula(c) => format!("goto *({c});"),
            Que::Devuelve(t) => format!("return {t};").replace(" ;", ";"),
            Que::Nada | Que::Fin => return None,
        };
        Some(format!("{s}L_{}: {t}", x.pos))
    }).collect()
}
