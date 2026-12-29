//! Objetos de una caché de código: lo que el deserializador de V8 crearía en su memoria, sin crearlo.
use rustc_hash::FxHashMap;
use super::tabla::{Lectura, Tabla};
use std::collections::BTreeSet;
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Val {
    Nada,
    /// Palabra sin interpretar.
    Crudo(u64),
    /// Lo mismo con punteros comprimidos.
    Crudo4(u32),
    Obj(u32),
    Raiz(u32),
    /// Montón de solo lectura del motor: página y desplazamiento.
    Lectura(u32, u32),
    /// Objeto que no está en el archivo: código del serializador e índice.
    Fuera(u32, u32),
}

struct Objeto { ini: usize, tam: u32 }

pub struct Memoria {
    pub t: &'static Tabla,
    ranuras: Vec<Val>,
    objetos: Vec<Objeto>,
    pub raiz: Val,
    lectura: Option<&'static Lectura>,
    /// Cadenas de solo lectura de una compilación desconocida que ha hecho falta nombrar.
    ignotas: Mutex<BTreeSet<(u32, u32)>>,
    /// Casillas (ámbito y número) que solo usa el motor en las clases y cuyo nombre no se sabe: lo que han de llevar delante.
    pub de_clases: FxHashMap<(u32, u32), &'static str>,
}

/// Objeto a medio leer.
struct Marco { obj: u32, i: usize, fin: usize, base: usize, repite: usize, anotado: bool }

pub fn uint30(b: &[u8], p: &mut usize) -> Option<u32> {
    let mut x = [0u8; 4];
    let n = (b.get(*p)? & 3) as usize + 1;
    x[..n].copy_from_slice(b.get(*p..*p + n)?);
    *p += n;
    Some(u32::from_le_bytes(x) >> 2)
}

impl Memoria {
    pub fn leer(t: &'static Tabla, b: &[u8], version: [u32; 4], suma: Option<u32>) -> Result<Memoria, String> {
        let k = |n: &str| t.serie.get(n).copied().unwrap_or(u32::MAX);
        #[derive(Clone, Copy, PartialEq)]
        enum C { Nuevo, Atras, Lectura, Fuera, Raiz, Nada, Fin, Repite, Crudos, Externa, Debil, Prefijo, Anota, Resuelve, Mala }
        let mut cod = [C::Mala; 256];
        for (n, c) in [
            ("kBackref", C::Atras), ("kReadOnlyHeapRef", C::Lectura), ("kStartupObjectCache", C::Fuera), ("kReadOnlyObjectCache", C::Fuera), ("kSharedHeapObjectCache", C::Fuera), ("kAttachedReference", C::Fuera),
            ("kRootArray", C::Raiz), ("kNop", C::Nada), ("kSynchronize", C::Fin), ("kVariableRepeat", C::Repite), ("kVariableRepeatRoot", C::Repite), ("kVariableRawData", C::Crudos), ("kExternalReference", C::Externa),
            ("kClearedWeakReference", C::Debil), ("kWeakPrefix", C::Prefijo), ("kIndirectPointerPrefix", C::Prefijo), ("kProtectedPointerPrefix", C::Prefijo), ("kRegisterPendingForwardRef", C::Anota), ("kResolvePendingForwardRef", C::Resuelve), ("kInitializeSelfIndirectPointer", C::Debil),
        ] { if let Some(x) = cod.get_mut(k(n) as usize) { *x = c } }
        for (n, v) in &t.serie { if n.starts_with("espacio.") && let Some(x) = cod.get_mut(k("kNewObject").wrapping_add(*v) as usize) { *x = C::Nuevo } }
        let (raices0, crudos0, repite0, calientes0) = (k("kRootArrayConstants"), k("kFixedRawData"), if k("kFixedRepeat") == u32::MAX { k("kFixedRepeatRoot") } else { k("kFixedRepeat") }, k("kHotObject"));
        // Desde la 13 lo que se repite es siempre una raíz, escrita en un byte.
        let raiz_corta = k("kFixedRepeatRoot") != u32::MAX;

        let max = b.len().saturating_mul(16).clamp(1 << 16, 1 << 27);
        let mut m = Memoria { t, ranuras: vec![Val::Nada], objetos: vec![], raiz: Val::Nada, lectura: t.lectura(version, suma), ignotas: Mutex::default(), de_clases: FxHashMap::default() };
        let mut atras: Vec<u32> = vec![];
        let mut calientes = [Val::Nada; 8];
        let mut ncal = 0usize;
        let mut pendientes: Vec<Option<usize>> = vec![];
        let mut nada_pend = 0usize;
        // El marco del fondo recibe la raíz; después, los objetos aplazados.
        let mut pila = vec![Marco { obj: u32::MAX, i: 0, fin: 1, base: 0, repite: 1, anotado: true }];
        let mut aplazados = false;
        let mut p = 0usize;
        let corta = || "caché cortada".to_string();
        loop {
            let Some(ma) = pila.last_mut() else { break };
            // Las referencias hacia atrás se numeran una vez leído el mapa.
            if ma.i >= 1 && !ma.anotado { atras.push(ma.obj); ma.anotado = true }
            if ma.i >= ma.fin {
                if ma.i > ma.fin { return Err("un objeto se sale de su tamaño".into()) }
                if pila.len() == 1 { aplazados = true; pila[0].i = 0; pila[0].repite = 1; continue }
                pila.pop();
                continue;
            }
            let en_base = pila.len() == 1;
            let Some(ma) = pila.last_mut() else { break };
            let Some(&c) = b.get(p) else {
                return Err(corta());
            };
            p += 1;
            let n = c as u32;
            let en = |a: u32, l: u32| a != u32::MAX && n >= a && n - a < l;
            let sitio = ma.base + ma.i;
            let mut calienta = false;
            let u = |p: &mut usize| uint30(b, p).ok_or_else(corta);
            let val = if en(raices0, 32) { Val::Raiz(n - raices0) }
            else if en(calientes0, 8) { calientes[(n - calientes0) as usize] }
            else if en(crudos0, 32) || cod[c as usize] == C::Crudos {
                let l = if en(crudos0, 32) { n - crudos0 + 1 } else { u(&mut p)? } as usize;
                if l > ma.fin - ma.i || en_base || ma.i == 0 { return Err("datos sueltos fuera de su objeto".into()) }
                for j in 0..l {
                    m.ranuras[sitio + j] = if t.w == 8 { Val::Crudo(b.get(p..p + 8).and_then(|w| w.try_into().ok()).map(u64::from_le_bytes).ok_or_else(corta)?) } else { Val::Crudo4(b.get(p..p + 4).and_then(|w| w.try_into().ok()).map(u32::from_le_bytes).ok_or_else(corta)?) };
                    p += t.w;
                }
                ma.i += l;
                continue;
            }
            else if en(repite0, 16) || cod[c as usize] == C::Repite {
                let l = if en(repite0, 16) { n - repite0 + 2 } else { u(&mut p)? + 18 } as usize;
                if ma.repite != 1 || l > ma.fin - ma.i || en_base || ma.i == 0 { return Err("repetición fuera de su objeto".into()) }
                if !raiz_corta { ma.repite = l; continue }
                let r = *b.get(p).ok_or_else(corta)? as u32;
                p += 1;
                m.ranuras[sitio..sitio + l].fill(Val::Raiz(r));
                ma.i += l;
                continue;
            }
            else { match cod[c as usize] {
                C::Nuevo => {
                    let tam = u(&mut p)? as usize;
                    if tam == 0 || m.ranuras.len() + tam > max { return Err(format!("objeto de {tam} palabras, imposible")) }
                    let id = m.objetos.len() as u32;
                    let base = m.ranuras.len();
                    m.objetos.push(Objeto { ini: base, tam: tam as u32 });
                    m.ranuras.resize(base + tam, Val::Nada);
                    let l = ma.repite;
                    if en_base { if !aplazados { m.raiz = Val::Obj(id) } } else { m.ranuras[sitio..sitio + l].fill(Val::Obj(id)) }
                    ma.i += if aplazados && en_base { 0 } else { l };
                    ma.repite = 1;
                    pila.push(Marco { obj: id, i: 0, fin: tam, base, repite: 1, anotado: false });
                    continue;
                }
                C::Nada => continue,
                C::Fin if en_base && aplazados => break,
                _ if en_base => return Err(format!("código {c:#04x} inesperado en la posición {}", p - 1)),
                C::Atras => { calienta = true; Val::Obj(*atras.get(u(&mut p)? as usize).ok_or("referencia a un objeto que no existe")?) }
                C::Lectura => { let a = u(&mut p)?; Val::Lectura(a, u(&mut p)?) }
                C::Raiz => { calienta = true; Val::Raiz(u(&mut p)?) }
                C::Fuera => Val::Fuera(n, u(&mut p)?),
                C::Externa => { u(&mut p)?; Val::Nada }
                C::Debil => Val::Nada,
                C::Prefijo => continue,
                C::Anota => { pendientes.push(Some(sitio)); nada_pend += 1; Val::Nada }
                C::Resuelve => {
                    let q = u(&mut p)? as usize;
                    let s = pendientes.get_mut(q).and_then(Option::take).ok_or("referencia pendiente que no existe")?;
                    m.ranuras[s] = Val::Obj(ma.obj);
                    nada_pend -= 1;
                    if nada_pend == 0 { pendientes.clear() }
                    continue;
                }
                _ => return Err(format!("código {c:#04x} sin traducir en la posición {}", p - 1)),
            } };
            if let Val::Raiz(r) = val && r as usize >= t.raices.len() { return Err(format!("raíz {r} inexistente")) }
            if calienta { calientes[ncal] = val; ncal = (ncal + 1) % 8 }
            let l = ma.repite;
            m.ranuras[sitio..sitio + l].fill(val);
            ma.i += l;
            ma.repite = 1;
        }
        if nada_pend > 0 { return Err("quedan referencias sin resolver".into()) }
        if b[p..].iter().any(|x| *x != 0 && *x as u32 != k("kNop")) { return Err("sobran datos tras el último objeto".into()) }
        Ok(m)
    }

    /// Palabra de un objeto por su posición en bytes.
    pub fn en(&self, o: u32, pos: usize) -> Val { self.pal(o, pos / self.t.w) }
    /// Palabra de un objeto por su número: la 0 es el mapa.
    pub fn pal(&self, o: u32, i: usize) -> Val { self.objetos.get(o as usize).filter(|x| i < x.tam as usize).map_or(Val::Nada, |x| self.ranuras[x.ini + i]) }
    pub fn numero(&self, o: u32, pos: usize, bytes: usize) -> Option<u64> {
        Some(self.bytes(o, pos, bytes)?.iter().rev().fold(0, |s, x| s << 8 | *x as u64))
    }
    pub fn palabras(&self, o: u32) -> usize { self.objetos.get(o as usize).map_or(0, |x| x.tam as usize) }
    /// Entero pequeño: en 64 bits, la mitad alta de la palabra; comprimido, 31 bits y un cero.
    pub fn smi(v: Val) -> Option<i32> { match v { Val::Crudo(w) if w as u32 == 0 => Some((w >> 32) as i32), Val::Crudo4(w) if w & 1 == 0 => Some(w as i32 >> 1), _ => None } }
    pub fn campo(&self, o: u32, clase: &'static str, campo: &'static str) -> Result<Val, String> { Ok(self.en(o, self.t.campo(clase, campo)?.0)) }
    pub fn campo_n(&self, o: u32, clase: &'static str, campo: &'static str) -> Result<u32, String> {
        let (p, n, marcado) = self.t.campo(clase, campo)?;
        if marcado { return Self::smi(self.en(o, p)).map(|x| x as u32).ok_or_else(|| format!("{campo} no es un número")) }
        self.numero(o, p, n).map(|x| x as u32).ok_or_else(|| format!("{campo} no es un número"))
    }
    pub fn raiz_de(&self, v: Val) -> &'static str { if let Val::Raiz(r) = v { self.t.raices.get(r as usize).map_or("", |r| r.0) } else { "" } }
    /// Nombre del mapa de un objeto, sin `_map`: dice de qué clase es.
    pub fn clase(&self, v: Val) -> &'static str { if let Val::Obj(o) = v { let n = self.raiz_de(self.en(o, 0)); n.strip_suffix("_map").unwrap_or(n) } else { "" } }

    pub fn de_clase(&self, c: &str) -> Vec<u32> { (0..self.objetos.len() as u32).filter(|o| self.clase(Val::Obj(*o)) == c).collect() }

    pub fn bytes(&self, o: u32, pos: usize, n: usize) -> Option<Vec<u8>> {
        let x = self.objetos.get(o as usize)?;
        let w = self.t.w;
        if pos.checked_add(n)? > x.tam as usize * w { return None }
        let mut r = Vec::with_capacity(n + 16);
        for i in pos / w..(pos + n).div_ceil(w) { match self.pal(o, i) { Val::Crudo(x) => r.extend(x.to_le_bytes()), Val::Crudo4(x) => r.extend(x.to_le_bytes()), _ => return None } }
        r.drain(..(pos % w).min(r.len()));
        r.truncate(n);
        Some(r)
    }
    /// Longitud de una matriz, que va detrás del mapa.
    pub fn largo(&self, o: u32) -> Option<usize> { if self.t.largo_crudo { self.numero(o, self.t.w, 4).map(|n| n as usize) } else { usize::try_from(Self::smi(self.pal(o, 1))?).ok() } }
    /// Tabla de bytes: longitud y contenido.
    pub fn tabla_bytes(&self, v: Val) -> Option<Vec<u8>> {
        if self.raiz_de(v).starts_with("empty_") { return Some(vec![]) }
        let Val::Obj(o) = v else { return None };
        self.bytes(o, 2 * self.t.w, self.largo(o)?)
    }
    pub fn ignotas(&self) -> usize { self.ignotas.lock().map_or(0, |l| l.len()) }
    pub fn cadena(&self, v: Val) -> Option<Arc<[u16]>> {
        match v {
            Val::Raiz(r) => self.t.raices.get(r as usize)?.1.clone(),
            Val::Obj(o) => {
                let c = self.clase(v);
                if !c.ends_with("string") || ["cons", "sliced", "thin", "external"].iter().any(|x| c.contains(x)) { return None }
                // Mapa, hash, longitud y texto.
                let ini = self.t.w + 8;
                let n = self.numero(o, ini - 4, 4)? as usize;
                if c.contains("one_byte") { return Some(self.bytes(o, ini, n)?.into_iter().map(u16::from).collect()) }
                Some(self.bytes(o, ini, n.checked_mul(2)?)?.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect())
            }
            Val::Lectura(p, d) => match self.lectura {
                Some(l) => l.get(&(p, d)).cloned(),
                // El texto está en el motor y no en el archivo: se pone su sitio, que no puede confundirse con un nombre de verdad.
                None => {
                    if let Ok(mut l) = self.ignotas.lock() { l.insert((p, d)); }
                    Some(format!("$lectura_{p}_{d:x}").encode_utf16().collect())
                }
            },
            _ => None,
        }
    }
    /// Elementos de una matriz fija.
    pub fn matriz(&self, v: Val) -> Option<Vec<Val>> {
        if self.raiz_de(v).starts_with("empty_") { return Some(vec![]) }
        let Val::Obj(o) = v else { return None };
        if !self.clase(v).contains("array") && self.clase(v) != "object_boilerplate_description" { return None }
        let n = self.largo(o)?;
        if n >= self.palabras(o) || n + 2 > self.palabras(o) { return None }
        Some((0..n).map(|i| self.pal(o, 2 + i)).collect())
    }

    #[cfg(feature = "traza")]
    pub fn mayor_matriz(&self) -> Vec<Val> { (0..self.objetos.len() as u32).filter_map(|i| self.matriz(Val::Obj(i))).max_by_key(Vec::len).unwrap_or_default() }

    /// Volcado de los objetos, para contrastar.
    #[cfg(feature = "traza")]
    pub fn vuelca(&self) {
        for (i, x) in self.objetos.iter().enumerate() {
            let v = Val::Obj(i as u32);
            eprintln!("{i}: {} [{}] {:?}", self.clase(v), x.tam, self.cadena(v).map(|s| String::from_utf16_lossy(&s)));
            if self.cadena(v).is_none() { for j in 1..x.tam as usize { let r = self.pal(i as u32, j); eprintln!("   +{}: {r:x?} {}", j * self.t.w, self.raiz_de(r)) } }
        }
    }
}
