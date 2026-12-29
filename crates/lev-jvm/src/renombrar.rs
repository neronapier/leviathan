//! Nombres que pone el usuario a clases, métodos y campos.
//!
//! Se cambian en las clases ya leídas y en lo que nombran sus instrucciones, antes de decompilar: así cada uso se resuelve por
//! clase, nombre y descriptor, como en la máquina virtual, y no por cómo se escribe. Un método cambia con todos los que lo
//! redefinen o a los que redefine.
use crate::decl::ident;
use crate::modelo::*;
use crate::tipos::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

/// Identidad en el grafo → nombre nuevo.
pub type Pedidos = BTreeMap<String, String>;
/// Lo que no se puede cambiar, y por qué.
pub type Rechazos = Vec<(String, String)>;

#[derive(Debug, Default)]
pub struct Mapa {
    clases: HashMap<Nom, Nom>,
    /// Clase, nombre y descriptor con que se cita → nombre nuevo. También por las clases que lo heredan.
    metodos: HashMap<(Nom, Nom, Nom), Nom>,
    campos: HashMap<(Nom, Nom), Nom>,
}

impl Mapa {
    pub fn vacio(&self) -> bool {
        self.clases.is_empty() && self.metodos.is_empty() && self.campos.is_empty()
    }
    pub fn clase(&self, n: &Nom) -> Nom {
        if n.starts_with('[') { return self.texto(n) }
        self.clases.get(n).unwrap_or(n).clone()
    }
    pub fn metodo(&self, c: &str, n: &Nom, d: &str) -> Nom {
        if self.metodos.is_empty() { return n.clone() }
        self.metodos.get(&(c.into(), n.clone(), d.into())).unwrap_or(n).clone()
    }
    pub fn campo(&self, c: &str, n: &Nom) -> Nom {
        if self.campos.is_empty() { return n.clone() }
        self.campos.get(&(c.into(), n.clone())).unwrap_or(n).clone()
    }
    pub fn tipo(&self, t: &Tipo) -> Tipo {
        match t {
            Tipo::Clase(c) => Tipo::Clase(Arc::new(TipoClase { nombre: self.clase(&c.nombre), args: c.args.iter().map(|a| self.tipo(a)).collect(), externo: c.externo.as_ref().map(|e| self.tipo(e)) })),
            Tipo::Arreglo(e) => Tipo::Arreglo(Arc::new(self.tipo(e))),
            Tipo::Extiende(e) => Tipo::Extiende(Arc::new(self.tipo(e))),
            Tipo::Super(e) => Tipo::Super(Arc::new(self.tipo(e))),
            t => t.clone(),
        }
    }
    pub fn desc(&self, d: &DescM) -> DescM {
        DescM { args: d.args.iter().map(|t| self.tipo(t)).collect(), ret: self.tipo(&d.ret) }
    }
    /// Un descriptor o una firma genérica, con las clases cambiadas. Lo que no se entiende queda igual.
    pub fn texto(&self, s: &Nom) -> Nom {
        if self.clases.is_empty() { return s.clone() }
        let b = s.as_bytes();
        let (mut o, mut i) = (String::with_capacity(s.len()), 0);
        // Los parámetros de tipo que se declaran delante: `<T:Ljava/lang/Object;U::La/B;>`.
        let mut nombre = b.first() == Some(&b'<');
        if nombre { o.push('<'); i = 1 }
        let mut hondo = usize::from(nombre);
        let mut dentro = nombre;
        while i < b.len() {
            if nombre && b[i] != b'>' {
                let f = b[i..].iter().position(|c| *c == b':').map_or(b.len(), |k| i + k);
                o.push_str(&s[i..f]);
                (i, nombre) = (f, false);
                continue;
            }
            match b[i] {
                b'T' => {
                    let f = b[i..].iter().position(|c| *c == b';').map_or(b.len(), |k| i + k + 1);
                    o.push_str(&s[i..f]);
                    i = f;
                    nombre = dentro && hondo == 1 && !matches!(b.get(i), Some(b':'));
                }
                b'L' => {
                    let f = b[i..].iter().position(|c| matches!(c, b';' | b'<')).map_or(b.len(), |k| i + k);
                    o.push('L');
                    let vieja: Nom = s[i + 1..f].into();
                    o.push_str(&self.clase(&vieja));
                    i = self.resto(s, f, vieja, &mut o, 0);
                    nombre = dentro && hondo == 1 && !matches!(b.get(i), Some(b':'));
                }
                c => {
                    if c == b'>' { hondo = hondo.saturating_sub(1); if hondo == 0 { dentro = false } }
                    nombre = false;
                    // El límite de una variable puede ser un tipo básico solo en un arreglo.
                    o.push_str(s.get(i..i + 1).unwrap_or(""));
                    i += 1;
                    if !c.is_ascii() { return s.clone() }
                }
            }
        }
        o.into()
    }
    /// Los argumentos de una clase y las que cuelgan de ella: `<TT;>.Nodo;`.
    fn resto(&self, s: &str, mut i: usize, mut vieja: Nom, o: &mut String, prof: u32) -> usize {
        let b = s.as_bytes();
        while i < b.len() && prof < 60 {
            match b[i] {
                b';' => { o.push(';'); return i + 1 }
                b'<' => {
                    o.push('<');
                    i += 1;
                    while i < b.len() && b[i] != b'>' {
                        if b[i] == b'L' {
                            let f = b[i..].iter().position(|c| matches!(c, b';' | b'<')).map_or(b.len(), |k| i + k);
                            let n: Nom = s[i + 1..f].into();
                            o.push('L');
                            o.push_str(&self.clase(&n));
                            i = self.resto(s, f, n, o, prof + 1);
                        } else if b[i] == b'T' {
                            let f = b[i..].iter().position(|c| *c == b';').map_or(b.len(), |k| i + k + 1);
                            o.push_str(&s[i..f]);
                            i = f;
                        } else {
                            o.push(b[i] as char);
                            i += 1;
                        }
                    }
                }
                b'>' => { o.push('>'); i += 1 }
                b'.' => {
                    let f = b[i + 1..].iter().position(|c| matches!(c, b';' | b'<' | b'.')).map_or(b.len(), |k| i + 1 + k);
                    let n: Nom = format!("{vieja}${}", &s[i + 1..f]).into();
                    let (a, z) = (self.clase(&vieja), self.clase(&n));
                    o.push('.');
                    o.push_str(z.strip_prefix(&*a).and_then(|r| r.strip_prefix('$')).unwrap_or(&s[i + 1..f]));
                    (vieja, i) = (n, f);
                }
                _ => { o.push_str(&s[i..]); return b.len() }
            }
        }
        b.len().max(i)
    }

    pub fn ref_m(&self, m: RefM) -> RefM {
        let nombre = match m.clase.nombre_clase() { Some(c) => self.metodo(c, &m.nombre, &m.desc), None => m.nombre };
        RefM { clase: self.tipo(&m.clase), nombre, desc: self.texto(&m.desc), tipo: self.desc(&m.tipo), interfaz: m.interfaz }
    }
    pub fn ref_c(&self, c: RefC) -> RefC {
        RefC { nombre: self.campo(&c.clase, &c.nombre), clase: self.clase(&c.clase), tipo: self.tipo(&c.tipo) }
    }
    fn asa(&self, a: Asa) -> Asa {
        match a {
            Asa::Metodo(k, m) => Asa::Metodo(k, Arc::new(self.ref_m(Arc::unwrap_or_clone(m)))),
            Asa::Campo(k, c) => Asa::Campo(k, Arc::new(self.ref_c(Arc::unwrap_or_clone(c)))),
        }
    }
    pub fn constante(&self, c: Constante) -> Constante {
        match c {
            Constante::Lit(Lit::Clase(t)) => Constante::Lit(Lit::Clase(self.tipo(&t))),
            Constante::Lit(l) => Constante::Lit(l),
            Constante::Asa(a) => Constante::Asa(self.asa(a)),
            Constante::TipoMetodo(d) => Constante::TipoMetodo(self.texto(&d)),
            Constante::Dinamica(d) => Constante::Dinamica(Arc::new(self.dinamica(Arc::unwrap_or_clone(d)))),
        }
    }
    pub fn dinamica(&self, d: Dinamica) -> Dinamica {
        // Una lambda lleva el nombre del método de la interfaz que cumple.
        let nombre = match (metodo_desc(&d.desc).as_ref().and_then(|t| t.ret.nombre_clase()), d.args.first()) {
            (Some(i), Some(Constante::TipoMetodo(t))) => self.metodo(i, &d.nombre, t),
            _ => d.nombre,
        };
        Dinamica { nombre, desc: self.texto(&d.desc), arranque: self.asa(d.arranque), args: d.args.into_iter().map(|a| self.constante(a)).collect() }
    }
    fn valor(&self, v: &mut ValorAnot) {
        match v {
            ValorAnot::Lit(l, t) => { if let Lit::Clase(c) = l { *c = self.tipo(c) } *t = self.tipo(t) }
            ValorAnot::Enum(t, n) => { if let Some(c) = t.nombre_clase() { *n = self.campo(c, n) } *t = self.tipo(t) }
            ValorAnot::Anot(a) => self.anot(a),
            ValorAnot::Lista(v) => v.iter_mut().for_each(|v| self.valor(v)),
        }
    }
    fn anot(&self, a: &mut Anot) {
        let de = a.tipo.nombre_clase().cloned();
        for (n, v) in &mut a.valores {
            // Los elementos de una anotación son métodos sin parámetros; el descriptor solo dice qué devuelven.
            if let Some(x) = de.as_ref().and_then(|c| self.metodos.iter().find(|(k, _)| k.0 == *c && k.1 == *n && k.2.starts_with("()"))) { *n = x.1.clone() }
            self.valor(v);
        }
        a.tipo = self.tipo(&a.tipo);
    }
    fn anots(&self, v: &mut [Anot]) {
        v.iter_mut().for_each(|a| self.anot(a))
    }
    /// Cambia una clase entera.
    pub fn aplicar(self: &Arc<Self>, c: &mut Clase) {
        let de = c.nombre.0.clone();
        let nuevo = |n: &mut Nom| *n = self.clase(n);
        for f in &mut c.campos {
            f.nombre = self.campo(&de, &f.nombre);
            f.desc = self.tipo(&f.desc);
            f.firma = f.firma.as_ref().map(|t| self.texto(t));
            if let Some(Lit::Clase(t)) = &mut f.valor { *t = self.tipo(t) }
            self.anots(&mut f.anots);
        }
        for m in &mut c.metodos {
            m.nombre = self.metodo(&de, &m.nombre, &m.desc);
            m.desc = self.texto(&m.desc);
            m.tipo = self.desc(&m.tipo);
            m.firma = m.firma.as_ref().map(|t| self.texto(t));
            m.lanza.iter_mut().for_each(nuevo);
            self.anots(&mut m.anots);
            m.anots_param.iter_mut().for_each(|v| self.anots(v));
            if let Some(v) = &mut m.defecto { self.valor(v) }
            match &mut m.cuerpo {
                Cuerpo::Jvm(k) => if let Some(k) = Arc::get_mut(k) { k.renombrar(self) },
                Cuerpo::Dex(k) => k.renombrar(self),
                Cuerpo::Nada | Cuerpo::Malo(_) => {}
            }
        }
        // El constructor de un registro llama a sus parámetros como a sus componentes.
        if let Some(v) = &c.componentes {
            for m in c.metodos.iter_mut().filter(|m| &*m.nombre == "<init>" && m.tipo.args.len() == v.len()) {
                m.nombres_param.iter_mut().filter_map(|p| p.0.as_mut()).for_each(|n| *n = self.campo(&de, n));
                if let Cuerpo::Jvm(k) = &mut m.cuerpo && let Some(k) = Arc::get_mut(k) { k.vars.iter_mut().for_each(|x| x.nombre = self.campo(&de, &x.nombre)) }
            }
        }
        for k in c.componentes.iter_mut().flatten() {
            k.nombre = self.campo(&de, &k.nombre);
            k.desc = self.tipo(&k.desc);
            k.firma = k.firma.as_ref().map(|t| self.texto(t));
            self.anots(&mut k.anots);
        }
        for i in &mut c.internas {
            let n = self.clase(&i.nombre);
            if n != i.nombre && i.simple.is_some() { i.simple = Some(ultimo(&n).into()) }
            i.nombre = n;
            i.externa.iter_mut().for_each(nuevo);
        }
        if let Some((k, m)) = &mut c.encierra {
            if let Some((n, d)) = m { (*n, *d) = (self.metodo(k, n, d), self.texto(d)) }
            nuevo(k);
        }
        c.nombre.0 = self.clase(&de);
        c.superc.iter_mut().for_each(nuevo);
        c.interfaces.iter_mut().for_each(nuevo);
        c.permitidas.iter_mut().for_each(nuevo);
        c.firma = c.firma.as_ref().map(|t| self.texto(t));
        self.anots(&mut c.anots);
        if let Some(m) = &mut c.modulo { m.lineas.iter_mut().for_each(|l| *l = self.escrito(l, None)) }
    }
    /// Nombres completos en un texto que acompaña al programa: manifiestos, servicios, módulos. En el de Android, con su
    /// paquete, valen también los abreviados: `.Principal`.
    pub fn escrito(&self, t: &str, paquete: Option<&str>) -> String {
        if self.clases.is_empty() { return t.into() }
        let de: HashMap<String, String> = self.clases.iter().flat_map(|(a, b)| {
            let (a, b) = (a.replace('/', "."), b.replace('/', "."));
            [(a.clone(), b.clone()), (a.replace('$', "."), b.replace('$', "."))]
        }).collect();
        let es = |c: char| c.is_alphanumeric() || matches!(c, '_' | '$' | '.');
        let mut o = String::with_capacity(t.len());
        let mut r = t;
        while let Some(i) = r.find(es) {
            let f = r[i..].find(|c| !es(c)).map_or(r.len(), |k| i + k);
            o.push_str(&r[..i]);
            let p = &r[i..f];
            let corto = p.strip_prefix('.').and_then(|c| { let x = paquete?; Some((x, de.get(&format!("{x}.{c}"))?)) });
            match (de.get(p), corto) {
                (Some(n), _) => o.push_str(n),
                (_, Some((x, n))) => o.push_str(n.strip_prefix(x).unwrap_or(n)),
                _ => o.push_str(p),
            }
            r = &r[f..];
        }
        o + r
    }
}

pub fn ultimo(n: &str) -> &str {
    n.rsplit(['/', '$']).next().unwrap_or(n)
}

struct Grupos(Vec<usize>);
impl Grupos {
    fn raiz(&mut self, mut x: usize) -> usize {
        while self.0[x] != x { self.0[x] = self.0[self.0[x]]; x = self.0[x] }
        x
    }
    fn unir(&mut self, a: usize, b: usize) {
        let (a, b) = (self.raiz(a), self.raiz(b));
        self.0[a.max(b)] = a.min(b);
    }
}

/// Decide qué cambia con lo que se pide. `cs`: las clases tal como llegaron.
pub fn planear(cs: &[Clase], pedidos: &Pedidos) -> (Mapa, Rechazos) {
    let (mut m, mut no) = (Mapa::default(), vec![]);
    if pedidos.is_empty() { return (m, no) }
    let mut idx: HashMap<&str, usize> = HashMap::new();
    for (k, c) in cs.iter().enumerate() { idx.entry(&c.nombre.0).or_insert(k); }
    let punto = |n: &str| n.replace('/', ".");
    let (mut de_clase, mut de_metodo, mut de_campo) = (HashMap::new(), HashMap::new(), HashMap::new());
    for (k, c) in cs.iter().enumerate().filter(|(k, c)| idx.get(&**c.nombre) == Some(k)) {
        let p = punto(&c.nombre);
        c.campos.iter().for_each(|f| { de_campo.entry(format!("k@{p}.{}", f.nombre)).or_insert((k, f)); });
        c.metodos.iter().enumerate().for_each(|(j, x)| { de_metodo.entry(format!("f@{p}.{}{}", x.nombre, x.desc)).or_insert((k, j)); });
        de_clase.insert(format!("t@{p}"), k);
    }
    let linaje = |k: usize| -> (Vec<usize>, bool) {
        let (mut v, mut fuera, mut i) = (vec![k], false, 0);
        while i < v.len() && v.len() < 1000 {
            let c = &cs[v[i]];
            for n in c.superc.iter().chain(&c.interfaces) {
                match idx.get(&**n) { Some(p) if !v.contains(p) => v.push(*p), None if &**n != "java/lang/Object" => fuera = true, _ => {} }
            }
            i += 1;
        }
        (v, fuera)
    };
    let linajes: Vec<Vec<usize>> = if pedidos.keys().any(|k| !k.starts_with("t@")) { (0..cs.len()).map(|k| linaje(k).0).collect() } else { vec![] };
    let mundo = std::cell::OnceCell::new();
    let mundo = || mundo.get_or_init(|| crate::mundo::Mundo::nuevo(cs.iter()));

    // ---- Clases ----
    let mut nuevas: HashMap<usize, &str> = HashMap::new();
    for (id, n) in pedidos.iter().filter(|p| p.0.starts_with("t@")) {
        let Some(&k) = de_clase.get(id) else { no.push((id.clone(), "ya no está en el programa".into())); continue };
        let c = &cs[k];
        let motivo = if ident(n) != *n {
            Some(format!("«{n}» no sirve como nombre en Java"))
        } else if c.encierra.is_some() && c.info_interna().is_none_or(|i| i.simple.is_none()) {
            Some("es una clase anónima: en Java no se le puede poner nombre".into())
        } else if c.es(acc::SYNTHETIC) {
            Some("la añadió el compilador y no aparece en el código".into())
        } else if matches!(ultimo(&c.nombre), "package-info" | "module-info") {
            Some("no es una clase, sino los datos de un paquete o de un módulo".into())
        } else { None };
        match motivo { Some(e) => no.push((id.clone(), e)), None => { nuevas.insert(k, n); } }
    }
    if !nuevas.is_empty() {
        // Las que rodean a cada una cambian también su nombre completo: `A$B` pasa a `X$B`.
        let nombre = |k: usize| -> Nom {
            let mut n: String = cs[k].nombre.to_string();
            if let Some(x) = nuevas.get(&k) { n.truncate(n.len() - ultimo(&n).len()); n.push_str(x); }
            // Los `$` se miran de dentro afuera: los trozos ya cambiados no mueven a los que quedan delante.
            let vieja = &*cs[k].nombre;
            for (i, _) in vieja.char_indices().filter(|x| x.1 == '$').collect::<Vec<_>>().into_iter().rev() {
                if let Some(x) = idx.get(&vieja[..i]).and_then(|p| nuevas.get(p)) {
                    let ini = i - ultimo(&vieja[..i]).len();
                    n.replace_range(ini..i, x);
                }
            }
            n.into()
        };
        let todos: Vec<Nom> = (0..cs.len()).map(nombre).collect();
        let mut veces: HashMap<String, u32> = HashMap::new();
        // Dos archivos que solo se distinguen en las mayúsculas se pisarían en Windows y en macOS.
        todos.iter().for_each(|n| *veces.entry(n.to_lowercase()).or_default() += 1);
        let choca = |k: usize| {
            let c = &cs[k];
            let otra = veces.get(&todos[k].to_lowercase()).is_some_and(|v| *v > 1);
            let encima = todos[k].rsplit_once('$').is_some_and(|(r, u)| r.split(['/', '$']).any(|p| p == u));
            let debajo = todos.iter().any(|t| t.strip_prefix(&*todos[k]).is_some_and(|r| r.starts_with('$') && r[1..].split('$').any(|p| p == ultimo(&todos[k]))));
            c.nombre.0 != todos[k] && (otra || encima || debajo)
        };
        let malas: Vec<usize> = nuevas.keys().copied().filter(|k| choca(*k)).collect();
        if malas.is_empty() {
            m.clases = cs.iter().zip(todos).filter(|(c, n)| c.nombre.0 != *n).map(|(c, n)| (c.nombre.0.clone(), n)).collect();
        } else {
            // Se quitan las que chocan y se vuelve a decidir con el resto.
            let mut resto = pedidos.clone();
            for k in malas {
                let id = format!("t@{}", punto(&cs[k].nombre));
                let n = resto.remove(&id).unwrap_or_default();
                no.push((id, format!("ya hay una clase que se llama {n} en el mismo sitio")));
            }
            let (m, mas) = planear(cs, &resto);
            no.extend(mas);
            no.sort();
            no.dedup();
            return (m, no);
        }
    }

    // ---- Campos ----
    let mut registros: Vec<(usize, &Nom, &str)> = vec![];
    // El campo de un registro y el método que lo lee son lo mismo: pedir uno es pedir el otro.
    let lee = |id: &str| { let (k, j) = *de_metodo.get(id)?; let x = &cs[k].metodos[j]; (cs[k].es_registro() && x.tipo.args.is_empty() && cs[k].campos.iter().any(|f| f.nombre == x.nombre && !f.es(acc::STATIC))).then(|| format!("k@{}.{}", punto(&cs[k].nombre), x.nombre)) };
    let de_lectura: Vec<(String, &String)> = pedidos.iter().filter_map(|(id, n)| Some((lee(id).filter(|k| !pedidos.contains_key(k))?, n))).collect();
    for (id, n) in pedidos.iter().filter(|p| p.0.starts_with("k@")).chain(de_lectura.iter().map(|x| (&x.0, x.1))) {
        let Some(&(k, f)) = de_campo.get(id) else { no.push((id.clone(), "ya no está en el programa".into())); continue };
        let c = &cs[k];
        let otro = (0..cs.len()).find(|j| (linajes[k].contains(j) || linajes[*j].contains(&k)) && cs[*j].campos.iter().any(|x| *x.nombre == **n));
        let pedido_igual = pedidos.iter().any(|(i, x)| i != id && x == n && de_campo.get(i).is_some_and(|y| linajes[k].contains(&y.0) || linajes[y.0].contains(&k)));
        if ident(n) != *n { no.push((id.clone(), format!("«{n}» no sirve como nombre en Java"))); continue }
        if otro.is_some() || pedido_igual { no.push((id.clone(), format!("ya hay un campo que se llama {n} en {}", punto(&cs[otro.unwrap_or(k)].nombre)))); continue }
        if f.es(acc::SYNTHETIC) { no.push((id.clone(), "lo añadió el compilador y no aparece en el código".into())); continue }
        if f.es(acc::STATIC) && matches!(&*f.nombre, "serialVersionUID" | "serialPersistentFields") { no.push((id.clone(), "Java lo busca por su nombre al guardar y leer objetos".into())); continue }
        if c.es_registro() && !f.es(acc::STATIC) { registros.push((k, &f.nombre, n)) }
        for j in 0..cs.len() {
            // Quien lo hereda puede citarlo como suyo, salvo que declare otro igual.
            let cual = linajes[j].iter().find(|p| cs[**p].campos.iter().any(|x| x.nombre == f.nombre));
            if cual == Some(&k) { m.campos.insert((cs[j].nombre.0.clone(), f.nombre.clone()), n.as_str().into()); }
        }
    }

    // ---- Métodos ----
    let mut pedidos_m: Vec<(String, usize, usize, &str)> = vec![];
    for (id, n) in pedidos.iter().filter(|p| p.0.starts_with("f@")) {
        match de_metodo.get(id) { Some(&(k, j)) => pedidos_m.push((id.clone(), k, j, n)), None => no.push((id.clone(), "ya no está en el programa".into())) }
    }
    // Manda el nombre del campo: los dos han de llamarse igual.
    for (k, f, n) in registros {
        if let Some(j) = cs[k].metodos.iter().position(|x| x.nombre == *f && x.tipo.args.is_empty()) { pedidos_m.insert(0, (format!("k@{}.{f}", punto(&cs[k].nombre)), k, j, n)) }
    }
    if !pedidos_m.is_empty() {
        // Todos los que se llaman como alguno de los pedidos, y cuáles son el mismo.
        let nombres: HashSet<&str> = pedidos_m.iter().map(|p| &*cs[p.1].metodos[p.2].nombre).collect();
        let mut v: Vec<(usize, usize)> = vec![];
        let mut num: HashMap<(usize, &str, &str), usize> = HashMap::new();
        for (k, c) in cs.iter().enumerate() {
            for (j, x) in c.metodos.iter().enumerate().filter(|x| nombres.contains(&*x.1.nombre)) {
                num.entry((k, &x.nombre, &x.desc)).or_insert(v.len());
                v.push((k, j));
            }
        }
        let hereda = |x: &Metodo| !x.es(acc::STATIC | acc::PRIVATE) && !x.nombre.starts_with('<');
        let mut g = Grupos((0..v.len()).collect());
        let mut clases_con: BTreeMap<(&str, &str), Vec<usize>> = BTreeMap::new();
        for (a, (k, j)) in v.iter().enumerate() {
            let x = &cs[*k].metodos[*j];
            if !hereda(x) { continue }
            clases_con.entry((&x.nombre, &x.desc)).or_default().push(a);
            // Un puente es el mismo método con los tipos de quien lo declaró primero.
            if x.es(acc::BRIDGE) && let Some(b) = v.iter().position(|(l, i)| l == k && { let y = &cs[*k].metodos[*i]; !y.es(acc::BRIDGE) && hereda(y) && y.nombre == x.nombre && y.tipo.args.len() == x.tipo.args.len() }) { g.unir(a, b) }
        }
        for d in clases_con.keys() {
            for l in &linajes {
                let suyos: Vec<usize> = l.iter().filter_map(|p| num.get(&(*p, d.0, d.1)).copied()).filter(|a| hereda(&cs[v[*a].0].metodos[v[*a].1])).collect();
                suyos.windows(2).for_each(|w| g.unir(w[0], w[1]));
            }
        }
        let propias: HashSet<Nom> = cs.iter().map(|c| c.nombre.0.clone()).collect();
        let mut puestos: HashMap<usize, String> = HashMap::new();
        for (id, k, j, n) in pedidos_m {
            let x = &cs[k].metodos[j];
            let a = num[&(k, &*x.nombre, &*x.desc)];
            let r = g.raiz(a);
            let grupo: Vec<usize> = (0..v.len()).filter(|b| g.raiz(*b) == r).collect();
            let suyas: HashSet<usize> = grupo.iter().map(|b| v[*b].0).collect();
            let argumentos: HashSet<usize> = grupo.iter().map(|b| cs[v[*b].0].metodos[v[*b].1].tipo.args.len()).collect();
            // Las que lo tienen, las que lo heredan y las que hay por encima.
            let cerca: Vec<usize> = (0..cs.len()).filter(|j| suyas.contains(j) || linajes[*j].iter().any(|p| suyas.contains(p)) || suyas.iter().any(|s| linajes[*s].contains(j))).collect();
            let motivo = if &*x.nombre == "<init>" {
                Some("un constructor se llama como su clase: cambia el nombre de la clase".to_string())
            } else if &*x.nombre == "<clinit>" {
                Some("el código que prepara la clase no tiene nombre en Java".into())
            } else if ident(n) != *n {
                Some(format!("«{n}» no sirve como nombre en Java"))
            } else if puestos.get(&r).is_some_and(|p| p != n) {
                Some(format!("es el mismo método que otro al que has llamado {}", puestos[&r]))
            } else if x.es(acc::SYNTHETIC) {
                Some("lo añadió el compilador y no aparece en el código".into())
            } else if grupo.iter().any(|b| cs[v[*b].0].metodos[v[*b].1].es(acc::NATIVE)) {
                Some("su código está en una biblioteca nativa, que lo busca por su nombre".into())
            } else if &*x.nombre == "main" && x.es(acc::STATIC) && &*x.desc == "([Ljava/lang/String;)V" {
                Some("es por donde empieza el programa, y Java lo busca por su nombre".into())
            } else if cs[k].es_enum() && x.es(acc::STATIC) && matches!(&*x.nombre, "values" | "valueOf") {
                Some("lo añade el compilador a todas las enumeraciones".into())
            } else if let Some(o) = cerca.iter().find(|j| cs[**j].metodos.iter().any(|y| *y.nombre == *n && argumentos.contains(&y.tipo.args.len()))) {
                Some(format!("ya hay un método que se llama {n}, con los mismos parámetros, en {}", punto(&cs[*o].nombre)))
            } else if hereda(x) {
                // Una biblioteca que espera ese nombre no se entera del cambio.
                let m = mundo();
                let mut fuera: Vec<Nom> = vec!["java/lang/Object".into()];
                let mut vistas: HashSet<Nom> = fuera.iter().cloned().collect();
                let mut i = 0;
                let sube: Vec<Nom> = cerca.iter().filter(|j| linajes[**j].iter().any(|p| suyas.contains(p))).flat_map(|j| linajes[*j].iter().flat_map(|p| cs[*p].superc.iter().chain(&cs[*p].interfaces))).cloned().collect();
                fuera.extend(sube.into_iter().filter(|n| !propias.contains(n) && vistas.insert(n.clone())));
                while i < fuera.len() && i < 5000 {
                    if let Some(c) = m.clase(&fuera[i].clone()) { fuera.extend(c.superc.iter().chain(&c.interfaces).filter_map(|t| t.nombre_clase()).filter(|n| vistas.insert((*n).clone())).cloned()) }
                    i += 1;
                }
                let descs: HashSet<&Nom> = grupo.iter().map(|b| &cs[v[*b].0].metodos[v[*b].1].desc).collect();
                fuera.iter().find(|c| descs.iter().any(|d| m.declara(std::slice::from_ref(*c), &x.nombre, d))).map(|c| format!("redefine {}.{}, que es de una biblioteca", punto(c), x.nombre))
            } else { None };
            if let Some(e) = motivo { no.push((id, e)); continue }
            puestos.insert(r, n.into());
            for b in grupo {
                let (k, j) = v[b];
                let y = &cs[k].metodos[j];
                for (z, l) in linajes.iter().enumerate() {
                    let cual = l.iter().find(|p| cs[**p].metodos.iter().any(|w| w.nombre == y.nombre && w.desc == y.desc));
                    if cual == Some(&k) { m.metodos.insert((cs[z].nombre.0.clone(), y.nombre.clone(), y.desc.clone()), n.into()); }
                }
            }
        }
    }
    no.sort();
    no.dedup();
    (m, no)
}
