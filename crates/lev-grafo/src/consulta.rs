//! Preguntas al grafo: quién llama, quién usa, cómo se llega y qué hay alrededor.
use crate::*;
use rustc_hash::FxHashSet;
use std::collections::VecDeque;

/// Un uso de algo: quién, cómo y con qué certeza.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Uso {
    /// Quien usa, o lo usado si se pregunta al revés.
    pub quien: u32,
    pub que: Relacion,
    pub certeza: Certeza,
    pub fuente: Fuente,
    pub veces: u32,
    /// El nodo por el que se llega, si no es el preguntado: el método que este redefine, un campo del tipo…
    pub por: Option<u32>,
}
/// Un paso de un camino: la relación que lleva hasta `a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Paso {
    pub de: u32,
    pub a: u32,
    pub que: Relacion,
    pub certeza: Certeza,
}
/// Lo que rodea a un nodo.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Vecindad {
    /// El centro va el primero. Con cada nodo, su distancia: negativa si se llega contra las flechas.
    pub nodos: Vec<(u32, i32)>,
    pub aristas: Vec<Arista>,
    /// Vecinos que no caben, por nodo.
    pub ocultos: Vec<u32>,
}

impl Grafo {
    fn uso(a: &Arista, quien: u32, por: Option<u32>) -> Uso {
        // Lo que llega por otro nodo no es seguro: depende de cuál sea el objeto al ejecutarse.
        Uso { quien, que: a.que, certeza: a.certeza, fuente: a.fuente, veces: a.veces, por }
    }
    fn es_funcion(&self, n: u32) -> bool {
        matches!(self.nodos.get(n as usize), Some(x) if matches!(x.clase, Clase::Funcion | Clase::Importacion))
    }
    /// Otros nodos que son esta misma función, vistos desde otro programa.
    fn iguales(&self, n: u32) -> Vec<u32> {
        let (mut v, mut k) = (vec![n], 0);
        while k < v.len() && v.len() < 64 {
            let x = v[k];
            k += 1;
            for y in self.salen(x).iter().filter(|a| a.que == Relacion::Enlaza).map(|a| a.a).chain(self.llegan(x).filter(|a| a.que == Relacion::Enlaza).map(|a| a.de)) {
                if !v.contains(&y) { v.push(y) }
            }
        }
        v
    }
    /// Los métodos que un método redefine: quien llama a uno de ellos puede acabar en él.
    fn redefine(&self, n: u32) -> Vec<u32> {
        let (mut v, mut k) = (vec![n], 0);
        while k < v.len() && v.len() < 256 {
            let x = v[k];
            k += 1;
            for a in self.salen(x).iter().filter(|a| a.que == Relacion::Hereda && self.es_funcion(a.a)) {
                if !v.contains(&a.a) { v.push(a.a) }
            }
        }
        v
    }
    /// Quién llama a una función: directamente, desde otro programa o a través de un método al que redefine.
    pub fn quien_llama(&self, n: u32) -> Vec<Uso> {
        let mut r: Vec<Uso> = vec![];
        for x in self.iguales(n) {
            for y in self.redefine(x) {
                let por = (y != n).then_some(y);
                r.extend(self.llegan(y).filter(|a| a.que == Relacion::Llama).map(|a| Uso { certeza: if y == x { a.certeza } else { Certeza::Deducida }, ..Self::uso(a, a.de, por) }));
            }
        }
        r
    }
    pub fn a_quien_llama(&self, n: u32) -> Vec<Uso> {
        self.salen(n).iter().filter(|a| a.que == Relacion::Llama).map(|a| Self::uso(a, a.a, None)).collect()
    }
    /// Todo lo que hace referencia a algo, salvo quien lo contiene. De una clase o una estructura, también los usos de sus campos.
    pub fn quien_usa(&self, n: u32) -> Vec<Uso> {
        let quita = |a: &&Arista| !matches!(a.que, Relacion::Contiene | Relacion::Enlaza) && self.nodos[a.de as usize].clase != Clase::Programa;
        if self.es_funcion(n) {
            let mut r = self.quien_llama(n);
            r.extend(self.iguales(n).into_iter().flat_map(|x| self.llegan(x).filter(quita).filter(|a| a.que != Relacion::Llama).map(move |a| Self::uso(a, a.de, (x != n).then_some(x)))));
            return r;
        }
        let mut r: Vec<Uso> = self.llegan(n).filter(quita).map(|a| Self::uso(a, a.de, None)).collect();
        for c in self.salen(n).iter().filter(|a| a.que == Relacion::Contiene && self.nodos[a.a as usize].clase == Clase::Campo) {
            r.extend(self.llegan(c.a).filter(quita).map(|a| Self::uso(a, a.de, Some(c.a))));
        }
        r
    }
    /// Lo que usa algo: datos, tipos, cadenas, campos, lo que hereda e importa.
    pub fn que_usa(&self, n: u32) -> Vec<Uso> {
        self.salen(n).iter().filter(|a| !matches!(a.que, Relacion::Contiene | Relacion::Llama)).map(|a| Self::uso(a, a.a, None)).collect()
    }
    /// El camino de llamadas más corto entre dos funciones. Si alguno es seguro de principio a fin, ese.
    pub fn camino(&self, de: u32, a: u32) -> Option<Vec<Paso>> {
        self.busca(de, a, true).or_else(|| self.busca(de, a, false))
    }
    pub fn camino_seguro(&self, de: u32, a: u32) -> Option<Vec<Paso>> {
        self.busca(de, a, true)
    }
    fn busca(&self, de: u32, a: u32, seguro: bool) -> Option<Vec<Paso>> {
        let mut llega: Vec<Option<Paso>> = vec![None; self.nodos.len()];
        let mut cola = VecDeque::from([de]);
        while let Some(x) = cola.pop_front() {
            if x == a && x != de { break }
            let sigue = self.salen(x).iter().filter(|e| matches!(e.que, Relacion::Llama | Relacion::Enlaza)).map(|e| Paso { de: x, a: e.a, que: e.que, certeza: e.certeza });
            // De un método se puede pasar a los que lo redefinen; de una función de fuera, a quien la declara.
            let otros = self.llegan(x).filter(|e| e.que == Relacion::Hereda && self.es_funcion(x)).map(|e| Paso { de: x, a: e.de, que: Relacion::Hereda, certeza: Certeza::Deducida });
            for p in sigue.chain(otros).filter(|p| !seguro || p.certeza == Certeza::Segura) {
                let s = &mut llega[p.a as usize];
                if s.is_none() { *s = Some(p); cola.push_back(p.a) }
            }
        }
        let (mut r, mut x) = (vec![], a);
        // Si es la misma función, el camino da la vuelta: es recursiva.
        loop {
            let p = llega[x as usize]?;
            r.push(p);
            x = p.de;
            if x == de { break }
        }
        r.reverse();
        Some(r)
    }
    /// Lo que rodea a un nodo hasta `saltos` relaciones, sin pasar de `tope` nodos. Primero lo más cercano y lo más usado.
    pub fn vecindad(&self, centro: u32, saltos: u32, tope: usize, vale: impl Fn(&Arista) -> bool) -> Vecindad {
        self.vecindad_por_lados(centro, saltos, tope, usize::MAX, vale)
    }
    /// Lo mismo, sin más de `lado` nodos a cada distancia: lo que cabe en una columna de un dibujo.
    pub fn vecindad_por_lados(&self, centro: u32, saltos: u32, tope: usize, lado: usize, vale: impl Fn(&Arista) -> bool) -> Vecindad {
        if centro as usize >= self.nodos.len() { return Vecindad::default() }
        let mut dist: FxHashMap<u32, i32> = FxHashMap::from_iter([(centro, 0)]);
        let mut v = Vecindad { nodos: vec![(centro, 0)], ..Default::default() };
        let mut capa = vec![(centro, 0i32)];
        for _ in 0..saltos {
            // Se reparte el sitio entre los dos lados: que una función muy llamada no tape a lo que ella llama.
            let mut lados: [Vec<(u32, u32, i32)>; 2] = Default::default();
            let mut vistos: FxHashSet<u32> = FxHashSet::default();
            for (x, d) in &capa {
                if *d >= 0 { for a in self.salen(*x).iter().filter(|a| vale(a)) { if !dist.contains_key(&a.a) && vistos.insert(a.a) { lados[0].push((a.veces, a.a, d + 1)) } } }
                if *d <= 0 { for a in self.llegan(*x).filter(|a| vale(a)) { if !dist.contains_key(&a.de) && vistos.insert(a.de) { lados[1].push((a.veces, a.de, d - 1)) } } }
            }
            let hueco = tope.saturating_sub(v.nodos.len());
            lados.iter_mut().for_each(|l| l.sort_by_key(|x| (Reverse(x.0), x.1)));
            let (a, b) = (lados[0].len().min(lado), lados[1].len().min(lado));
            let na = a.min((hueco / 2).max(hueco.saturating_sub(b)));
            let nb = b.min(hueco - na);
            capa.clear();
            for (l, n) in lados.iter().zip([na, nb]) { capa.extend(l[..n].iter().map(|x| (x.1, x.2))) }
            capa.iter().for_each(|(n, d)| { dist.insert(*n, *d); });
            v.nodos.extend(&capa);
            if capa.is_empty() { break }
        }
        for (n, _) in &v.nodos {
            v.aristas.extend(self.salen(*n).iter().filter(|a| vale(a) && dist.contains_key(&a.a)));
            let mut fuera: Vec<u32> = self.salen(*n).iter().filter(|a| vale(a)).map(|a| a.a).chain(self.llegan(*n).filter(|a| vale(a)).map(|a| a.de)).filter(|x| !dist.contains_key(x)).collect();
            fuera.sort_unstable();
            fuera.dedup();
            v.ocultos.push(fuera.len() as u32);
        }
        v
    }
    /// Busca por id, por dirección (`0x401000`) o por nombre: entero si lo hay, y si no, por el final (`Clase.metodo`) o un trozo.
    pub fn buscar(&self, t: &str) -> Vec<u32> {
        // Una cadena puede empezar o acabar en blanco.
        let (entero, t) = (t, t.trim());
        if t.is_empty() { return vec![] }
        if t.contains('@') && let Some(n) = self.por_id(t) { return vec![n] }
        if let Some(h) = t.strip_prefix("0x") {
            let v: Vec<u32> = self.programas().flat_map(|p| ["f@", "d@", "s@"].iter().filter_map(move |c| self.en(p, &format!("{c}{}", h.to_lowercase())))).collect();
            if !v.is_empty() { return v }
        }
        let todos = |f: &dyn Fn(&str) -> bool| self.nodos.iter().enumerate().filter(|(_, n)| f(&n.nombre)).map(|x| x.0 as u32).collect::<Vec<_>>();
        let v = todos(&|n| n == t || n == entero);
        if !v.is_empty() { return v }
        let v = todos(&|n| n.strip_suffix(t).is_some_and(|r| r.ends_with(['.', ':', '/'])));
        if !v.is_empty() { return v }
        let baja = t.to_lowercase();
        todos(&|n| n.to_lowercase().contains(&baja))
    }
    /// Lo mismo sin las relaciones deducidas.
    pub fn seguras(&self) -> Grafo {
        let mut g = Grafo { nodos: self.nodos.clone(), aristas: self.aristas.iter().filter(|a| a.certeza == Certeza::Segura).copied().collect(), notas: self.notas.clone(), ..Default::default() };
        let bien = g.indexar();
        debug_assert!(bien);
        g
    }
    /// Una parte del grafo, para exportarla: los nodos dados, los programas a que pertenecen y lo que los relaciona.
    pub fn parte(&self, ns: impl IntoIterator<Item = u32>) -> Grafo {
        let mut v: Vec<u32> = ns.into_iter().filter(|n| (*n as usize) < self.nodos.len()).collect();
        v.extend(v.clone().iter().flat_map(|n| { let x = &self.nodos[*n as usize]; [x.programa, x.archivo] }).filter(|n| *n != NADA));
        v.sort_unstable();
        v.dedup();
        let pos: FxHashMap<u32, u32> = v.iter().enumerate().map(|(k, n)| (*n, k as u32)).collect();
        let mut g = Grafo {
            nodos: v.iter().map(|n| { let x = &self.nodos[*n as usize]; Nodo { programa: pos[&x.programa], archivo: pos.get(&x.archivo).copied().unwrap_or(NADA), ..x.clone() } }).collect(),
            aristas: v.iter().flat_map(|n| self.salen(*n)).filter_map(|a| Some(Arista { de: pos[&a.de], a: *pos.get(&a.a)?, ..*a })).collect(),
            ..Default::default()
        };
        let bien = g.indexar();
        debug_assert!(bien);
        g
    }
}
