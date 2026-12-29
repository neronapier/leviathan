//! Nombres que pone quien lee el programa.
//!
//! Lo que tiene nodo en el grafo se cita por su id, que no cambia al cambiar el nombre; una variable de dentro de una
//! función, que no lo tiene, como `v@<id de la función>|<nombre con el que sale>`.
use crate::*;
use std::collections::BTreeMap;

/// Id → nombre nuevo.
pub type Pedidos = BTreeMap<String, String>;
/// Id de lo que no se ha podido cambiar, y por qué.
pub type Rechazos = Vec<(String, String)>;

/// Id de una variable de una función.
pub fn local(funcion: &str, nombre: &str) -> String {
    format!("v@{funcion}|{nombre}")
}
/// La función y el nombre de una variable.
pub fn de_local(id: &str) -> Option<(&str, &str)> {
    id.strip_prefix("v@")?.rsplit_once('|')
}

impl Obra {
    /// Clase o función que contiene a cada nodo.
    pub fn padres(&self) -> Vec<u32> {
        let mut v = vec![NADA; self.nodos.len()];
        for a in self.aristas.iter().filter(|a| a.que == Relacion::Contiene) { if let Some(x) = v.get_mut(a.a as usize) { *x = a.de } }
        v
    }
    /// Cambia la última parte del nombre de estos nodos, y con ella el de todo lo que contienen.
    pub fn poner_nombres(&mut self, v: &[(u32, String)]) {
        let padres = self.padres();
        let suyo: FxHashMap<u32, &str> = v.iter().map(|x| (x.0, x.1.as_str())).collect();
        let hondo = |mut k: u32| { let mut n = 0; while n < 1000 && let Some(p) = padres.get(k as usize) && *p != NADA { k = *p; n += 1 } n };
        let mut orden: Vec<(i32, u32)> = (0..self.nodos.len() as u32).map(|k| (hondo(k), k)).collect();
        orden.sort_unstable();
        let mut cambiados: FxHashMap<u32, (String, String)> = FxHashMap::default();
        for (_, k) in orden {
            let viejo = self.nodos[k as usize].nombre.clone();
            let mut n = viejo.clone();
            if let Some((a, b)) = cambiados.get(&padres[k as usize]) && let Some(r) = n.strip_prefix(a.as_str()) && r.starts_with(['.', '/', ':']) { n = format!("{b}{r}") }
            if let Some(x) = suyo.get(&k) { let c = n.rfind('.').map_or(0, |i| i + 1); n.truncate(c); n.push_str(x) }
            if n != viejo { cambiados.insert(k, (viejo, n.clone())); self.nodos[k as usize].nombre = n }
        }
    }
}

/// Un cambio en un texto: de dónde a dónde, y qué va en su lugar.
pub type Cambio = (usize, usize, String);
/// Los cambios no se pisan; si dos empiezan en el mismo sitio, vale el primero.
pub fn aplicar(t: &str, mut v: Vec<Cambio>) -> String {
    v.sort_by_key(|c| c.0);
    let (mut r, mut i) = (String::with_capacity(t.len()), 0);
    for (a, b, n) in v {
        if a < i || b < a || !t.is_char_boundary(a) || !t.is_char_boundary(b) || b > t.len() { continue }
        r.push_str(&t[i..a]);
        r.push_str(&n);
        i = b;
    }
    r + &t[i..]
}
