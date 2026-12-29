//! Lo que un archivo pide a otro del mismo programa es lo que ese otro define.
use crate::*;

const CONSTRUCTORES: [&str; 4] = ["__init__", "constructor", "initialize", "_init"];

/// Todo lo que el programa define, por nombre completo. Un módulo se pide con puntos o con barras.
struct Nombres<'a> {
    nodos: &'a [Nodo],
    /// `None` si hay varios que se llaman igual. Los métodos de Java llevan detrás su descriptor: valen si solo hay uno.
    de: FxHashMap<String, Option<u32>>,
    /// Lo que cada archivo ofrece con otro nombre.
    da: FxHashMap<String, u32>,
}
impl Nombres<'_> {
    fn busca(&self, r: &str) -> Option<u32> {
        let r = r.replace('/', ".");
        if let Some(x) = self.da.get(&r) { return Some(*x) }
        if let Some(Some(x)) = self.de.get(&r) { return Some(*x) }
        // `modulo.cosa.miembro`, donde `cosa` se llama de otra manera por dentro.
        let (a, b) = r.rsplit_once('.')?;
        let (_, dentro) = self.nodos[*self.da.get(a)? as usize].id.split_once('@')?;
        self.de.get(&format!("{}.{b}", dentro.replace('/', "."))).copied().flatten()
    }
}
/// Qué tiene cada clase y de cuáles hereda.
#[derive(Default)]
struct Clases<'a> {
    dentro: FxHashMap<u32, Vec<(&'a str, u32)>>,
    padres: FxHashMap<u32, Vec<u32>>,
}
impl Clases<'_> {
    fn miembro(&self, c: u32, n: &[&str]) -> Option<u32> {
        let (mut v, mut k) = (vec![c], 0);
        while k < v.len() && k < 100 {
            if let Some(d) = self.dentro.get(&v[k]) && let Some(x) = n.iter().find_map(|n| d.iter().find(|x| x.0 == *n)) { return Some(x.1) }
            for p in self.padres.get(&v[k]).into_iter().flatten() { if !v.contains(p) { v.push(*p) } }
            k += 1;
        }
        None
    }
}
fn corto(n: &Nodo) -> &str {
    n.nombre.rsplit('.').next().unwrap_or_default()
}

impl Obra {
    pub fn unir_archivos(&mut self) {
        let (por_nombre, quiza) = (std::mem::take(&mut self.por_nombre), std::mem::take(&mut self.quiza));
        if !por_nombre.is_empty() {
            let mut metodos: FxHashMap<&str, Option<u32>> = FxHashMap::default();
            for a in self.aristas.iter().filter(|a| a.que == Relacion::Contiene && self.nodos[a.de as usize].clase == Clase::Clase && self.nodos[a.a as usize].clase == Clase::Funcion) {
                metodos.entry(corto(&self.nodos[a.a as usize])).and_modify(|x| if *x != Some(a.a) { *x = None }).or_insert(Some(a.a));
            }
            let halladas: Vec<Arista> = por_nombre.iter().filter_map(|(de, n)| Some(Arista { de: *de, a: metodos.get(&n[..]).copied().flatten()?, que: Relacion::Llama, certeza: Certeza::Deducida, fuente: Fuente::Nombre, veces: 1 })).collect();
            self.aristas.extend(halladas);
        }
        // Si no se hereda, es un nombre de fuera como cualquier otro.
        let quiza: Vec<(u32, Relacion, String, u32)> = quiza.into_iter().map(|(de, que, largo, n)| (de, que, largo, self.de_fuera(&n))).collect();
        let mut n = Nombres { nodos: &self.nodos, de: FxHashMap::default(), da: FxHashMap::default() };
        let mut hay = false;
        for (k, x) in self.nodos.iter().enumerate() {
            match x.id.split_once('@') {
                Some(("i", _)) => hay = true,
                Some(("m" | "t" | "f" | "k" | "d", r)) if x.dir().is_none() => { n.de.entry(r.split(['(', '~']).next().unwrap_or(r).replace('/', ".")).and_modify(|x| *x = None).or_insert(Some(k as u32)); }
                _ => {}
            }
        }
        if !hay { return }
        // Si dos archivos dan cosas distintas con el mismo nombre, no se sabe cuál es.
        for (t, x) in self.publica.iter().filter(|x| x.1 != NADA) { n.da.entry(t.replace('/', ".")).and_modify(|y| if y != x { *y = NADA }).or_insert(*x); }
        n.da.retain(|_, x| *x != NADA);
        let mut es: Vec<u32> = (0..self.nodos.len() as u32).collect();
        for (k, x) in self.nodos.iter().enumerate() { if let Some(x) = x.id.strip_prefix("i@").and_then(|r| n.busca(r)) { es[k] = x } }
        // Lo que un archivo da puede venir a su vez de otro.
        for k in 0..es.len() { for _ in 0..8 { let x = es[es[k] as usize]; if x == es[k] { break } es[k] = x } }
        for k in 0..es.len() { if es[es[k] as usize] != es[k] { es[k] = k as u32 } }
        if quiza.is_empty() && es.iter().enumerate().all(|(k, x)| k as u32 == *x) { return }

        // Lo que se pide a una clase puede tenerlo una de las que hereda.
        let mut c = Clases::default();
        for a in &self.aristas {
            let (de, a_) = (es[a.de as usize], es[a.a as usize]);
            if self.nodos[de as usize].clase != Clase::Clase { continue }
            match a.que {
                Relacion::Contiene => c.dentro.entry(de).or_default().push((corto(&self.nodos[a_ as usize]), a_)),
                Relacion::Hereda if self.nodos[a_ as usize].clase == Clase::Clase => c.padres.entry(de).or_default().push(a_),
                _ => {}
            }
        }
        c.dentro.values_mut().for_each(|v| v.sort_unstable());
        c.padres.values_mut().for_each(|v| { v.sort_unstable(); v.dedup() });
        let heredado = |r: &str| -> Option<u32> { let (a, b) = r.rsplit_once('.')?; let t = n.busca(a)?; let t = es[t as usize]; c.miembro(t, &[b]) };
        let mas: Vec<(usize, u32)> = self.nodos.iter().enumerate().filter(|(k, _)| es[*k] == *k as u32).filter_map(|(k, x)| Some((k, heredado(x.id.strip_prefix("i@")?)?))).collect();
        let mut nuevas: Vec<Arista> = quiza.iter().map(|(de, que, largo, si_no)| {
            let a = heredado(largo).unwrap_or(es[*si_no as usize]);
            let que = match (que, self.nodos[a as usize].clase) {
                (Relacion::Llama, Clase::Campo | Clase::Dato) => Relacion::Lee,
                (Relacion::Lee, Clase::Funcion | Clase::Importacion) => Relacion::Cita,
                (q, _) => *q,
            };
            Arista { de: *de, a, que, certeza: Certeza::Deducida, fuente: Fuente::Sintaxis, veces: 1 }
        }).collect();
        // Un método redefine al del mismo nombre de una clase de otro archivo.
        for a in self.aristas.iter().filter(|a| a.que == Relacion::Hereda && es[a.a as usize] != a.a) {
            for (m, x) in c.dentro.get(&a.de).into_iter().flatten().filter(|x| self.nodos[x.1 as usize].clase == Clase::Funcion && !CONSTRUCTORES.contains(&x.0)) {
                if let Some(y) = c.miembro(es[a.a as usize], &[m]).filter(|y| y != x && self.nodos[*y as usize].clase == Clase::Funcion) { nuevas.push(Arista { de: *x, a: y, ..a.clone() }) }
            }
        }
        for (k, x) in mas { es[k] = x }
        // Un módulo se importa entero aunque lo que dé sea una sola cosa.
        let modulos: FxHashMap<u32, u32> = self.aristas.iter().filter(|a| a.que == Relacion::Importa && es[a.a as usize] != a.a).filter_map(|a| {
            Some((a.a, n.de.get(&self.nodos[a.a as usize].id.strip_prefix("i@")?.replace('/', ".")).copied().flatten()?))
        }).collect();
        self.aristas.append(&mut nuevas);
        for a in &mut self.aristas {
            let modulo = modulos.get(&a.a).filter(|_| a.que == Relacion::Importa);
            (a.de, a.a) = (es[a.de as usize], modulo.copied().unwrap_or(es[a.a as usize]));
            // Quien llama a una clase de otro archivo la usa, y llama a su constructor.
            if a.que == Relacion::Llama && matches!(self.nodos[a.a as usize].clase, Clase::Clase | Clase::Tipo) {
                a.que = Relacion::Usa;
                if let Some(f) = c.miembro(a.a, &CONSTRUCTORES) { nuevas.push(Arista { a: f, que: Relacion::Llama, ..a.clone() }) }
            }
        }
        self.aristas.extend(nuevas);

        let quedan: Vec<u32> = { let mut k = 0; es.iter().enumerate().map(|(i, x)| if *x == i as u32 { k += 1; k - 1 } else { NADA }).collect() };
        let va = |x: u32| es.get(x as usize).map_or(NADA, |x| quedan[*x as usize]);
        self.fronteras.retain_mut(|f| { f.nodo = quedan[f.nodo as usize]; f.nodo != NADA });
        for x in &mut self.exporta { x.1 = va(x.1) }
        for x in &mut self.registra { x.2 = va(x.2) }
        for x in &mut self.publica { x.1 = va(x.1) }
        for a in &mut self.aristas { (a.de, a.a) = (va(a.de), va(a.a)) }
        let mut k = 0;
        self.nodos.retain(|_| { k += 1; quedan[k - 1] != NADA });
        for x in &mut self.nodos { if x.archivo != NADA { x.archivo = va(x.archivo) } }
        self.por_id = self.nodos.iter().enumerate().map(|(k, x)| (x.id.clone(), k as u32)).collect();
    }
}
