//! Lo que se sabe de cada clase: las de la entrada, las de la API pública del JDK y las de la biblioteca
//! estándar de Kotlin (índices propios generados por `examples/indice_jdk.rs`).
use crate::modelo::*;
use crate::tipos::*;
use std::collections::{HashMap, HashSet};
use std::io::Read;
use std::sync::{Arc, LazyLock, RwLock};

#[derive(Debug)]
pub struct InfoClase {
    pub nombre: Nom,
    pub acceso: u32,
    pub params: Vec<ParamTipo>,
    pub superc: Option<Tipo>,
    pub interfaces: Vec<Tipo>,
    pub metodos: HashMap<Nom, Vec<Arc<InfoMetodo>>>,
    pub campos: HashMap<Nom, InfoCampo>,
    /// Clase contenedora si es miembro, y nombre simple.
    pub externa: Option<(Nom, Nom)>,
    pub miembros: Vec<(Nom, Nom)>,
    pub estatica: bool,
    pub permitidas: Vec<Nom>,
    pub jdk: bool,
}

#[derive(Debug)]
pub struct InfoMetodo {
    pub nombre: Nom,
    pub clase: Nom,
    pub desc: DescM,
    pub firma: Option<FirmaMetodo>,
    pub acceso: u32,
    pub lanza: Vec<Nom>,
    pub jdk: bool,
}

#[derive(Debug, Clone)]
pub struct InfoCampo {
    pub desc: Tipo,
    pub tipo: Tipo,
    pub acceso: u32,
}

impl InfoMetodo {
    pub fn es(&self, b: u32) -> bool {
        self.acceso & b != 0
    }
    pub fn args(&self) -> &[Tipo] {
        self.firma.as_ref().map(|f| &f.args[..]).unwrap_or(&self.desc.args)
    }
    pub fn ret(&self) -> &Tipo {
        self.firma.as_ref().map(|f| &f.ret).unwrap_or(&self.desc.ret)
    }
}

impl InfoClase {
    pub fn es_interfaz(&self) -> bool {
        self.acceso & acc::INTERFACE != 0
    }
    /// Tipo propio con sus parámetros: `Mapa<K,V>`.
    pub fn tipo_propio(&self) -> Tipo {
        Tipo::clase_args(&self.nombre, self.params.iter().map(|p| Tipo::Var(p.nombre.clone())).collect())
    }
    pub fn de(c: &Clase) -> InfoClase {
        let f = c.firma.as_ref().and_then(|s| firma_clase(s)).unwrap_or_default();
        let n_if = f.interfaces.len();
        let mut metodos: HashMap<Nom, Vec<Arc<InfoMetodo>>> = HashMap::new();
        for m in &c.metodos {
            if m.es(acc::SYNTHETIC) && m.es(acc::BRIDGE) {
                continue;
            }
            // En constructores de clases internas la firma omite los parámetros sintéticos.
            let firma = m.firma.as_ref().and_then(|s| firma_metodo(s)).and_then(|f| completar(f, &m.tipo));
            metodos.entry(m.nombre.clone()).or_default().push(Arc::new(InfoMetodo {
                nombre: m.nombre.clone(),
                clase: c.nombre.0.clone(),
                desc: m.tipo.clone(),
                firma,
                acceso: m.acceso,
                lanza: m.lanza.clone(),
                jdk: false,
            }));
        }
        let yo = c.info_interna();
        InfoClase {
            nombre: c.nombre.0.clone(),
            acceso: c.acceso,
            params: f.params,
            superc: if f.superc.is_some() && c.superc.is_some() { f.superc } else { c.superc.as_ref().map(|s| Tipo::clase(s)) },
            interfaces: if n_if == c.interfaces.len() { f.interfaces } else { c.interfaces.iter().map(|s| Tipo::clase(s)).collect() },
            metodos,
            campos: c
                .campos
                .iter()
                .map(|f| {
                    let tipo = f.firma.as_ref().and_then(|s| tipo_desc(s)).unwrap_or_else(|| f.desc.clone());
                    (f.nombre.clone(), InfoCampo { desc: f.desc.clone(), tipo, acceso: f.acceso })
                })
                .collect(),
            externa: yo.and_then(|i| Some((i.externa.clone()?, i.simple.clone()?))),
            miembros: c
                .internas
                .iter()
                .filter(|i| i.externa.as_ref() == Some(&c.nombre.0))
                .filter_map(|i| Some((i.simple.clone()?, i.nombre.clone())))
                .collect(),
            estatica: yo.is_none_or(|i| i.acceso & (acc::STATIC | acc::INTERFACE) != 0),
            permitidas: c.permitidas.clone(),
            jdk: false,
        }
    }
}

/// Añade a la firma los parámetros sintéticos que solo están en el descriptor.
pub fn completar(mut f: FirmaMetodo, d: &DescM) -> Option<FirmaMetodo> {
    let (n, m) = (f.args.len(), d.args.len());
    if n > m {
        return None;
    }
    let ig = |a: &Tipo, b: &Tipo| matches!(a, Tipo::Var(_)) && b.es_ref() || matches!(a, Tipo::Arreglo(_)) && matches!(b, Tipo::Arreglo(_)) || a.borrado() == *b
        // Kotlin deja el descriptor heredado y precisa el tipo en la firma.
        || *b == Tipo::objeto() && matches!(a, Tipo::Clase(_));
    let k = (0..=m - n).find(|k| f.args.iter().zip(&d.args[*k..]).all(|(a, b)| ig(a, b)))?;
    let mut v = d.args[..k].to_vec();
    v.append(&mut f.args);
    v.extend(d.args[k + n..].iter().cloned());
    f.args = v;
    Some(f)
}

struct Jdk {
    texto: String,
    idx: HashMap<Nom, usize>,
    cache: RwLock<HashMap<Nom, Arc<InfoClase>>>,
}

#[cfg(not(feature = "libre"))]
static JDK: LazyLock<Jdk> = LazyLock::new(|| Jdk::nuevo(include_bytes!("jdk25.idx")));
#[cfg(feature = "libre")]
static JDK: LazyLock<Jdk> = LazyLock::new(|| Jdk::de_texto(crate::jdk::texto()));
static KOTLIN: LazyLock<Jdk> = LazyLock::new(|| Jdk::nuevo(include_bytes!("kotlin.idx")));

fn indice(n: &str) -> &'static Jdk {
    if n.starts_with("kotlin/") { &KOTLIN } else { &JDK }
}

impl Jdk {
    fn nuevo(datos: &[u8]) -> Jdk {
    let mut texto = String::new();
    if flate2::read::DeflateDecoder::new(datos).read_to_string(&mut texto).is_err() {
        texto.clear();
    }
    Jdk::de_texto(texto)
    }

    fn de_texto(texto: String) -> Jdk {
    let mut idx = HashMap::new();
    let mut p = 0;
    for l in texto.split_inclusive('\n') {
        if let Some(r) = l.strip_prefix("C ") {
            idx.insert(Nom::from(r.split(' ').next().unwrap_or("")), p);
        }
        p += l.len();
    }
    Jdk { texto, idx, cache: RwLock::default() }
    }

    fn clase(&self, n: &str) -> Option<Arc<InfoClase>> {
        let p = *self.idx.get(n)?;
        if let Some(c) = self.cache.read().ok()?.get(n) {
            return Some(c.clone());
        }
        let mut ls = self.texto.get(p..)?.lines();
        // C nombre acceso firma externa simple estática permitidas
        let c: Vec<&str> = ls.next()?.split(' ').collect();
        let nombre: Nom = c.get(1).copied()?.into();
        let f = firma_clase(c.get(3).copied()?).unwrap_or_default();
        let mut i = InfoClase {
            nombre: nombre.clone(),
            acceso: u32::from_str_radix(c.get(2).copied()?, 16).ok()?,
            params: f.params,
            superc: if n == "java/lang/Object" { None } else { f.superc },
            interfaces: f.interfaces,
            metodos: HashMap::new(),
            campos: HashMap::new(),
            externa: match (c.get(4), c.get(5)) {
                (Some(&e), Some(&s)) if e != "-" => Some((e.into(), s.into())),
                _ => None,
            },
            miembros: vec![],
            estatica: c.get(6) != Some(&"0"),
            permitidas: c.get(7).filter(|s| !s.is_empty()).map(|s| s.split(',').map(|x| x.into()).collect()).unwrap_or_default(),
            jdk: true,
        };
        for l in ls {
            let v: Vec<&str> = l.split(' ').collect();
            match v[0] {
                "F" if v.len() >= 5 => {
                    let Some(desc) = tipo_desc(v[2]) else { continue };
                    let tipo = tipo_desc(v[3]).unwrap_or_else(|| desc.clone());
                    i.campos.insert(v[1].into(), InfoCampo { desc, tipo, acceso: u32::from_str_radix(v[4], 16).unwrap_or(1) });
                }
                "M" if v.len() >= 6 => {
                    let Some(desc) = metodo_desc(v[2]) else { continue };
                    let nom: Nom = v[1].into();
                    i.metodos.entry(nom.clone()).or_default().push(Arc::new(InfoMetodo {
                        nombre: nom,
                        clase: nombre.clone(),
                        desc,
                        firma: firma_metodo(v[3]),
                        acceso: u32::from_str_radix(v[4], 16).unwrap_or(1),
                        lanza: v[5].split(',').filter(|s| !s.is_empty()).map(|s| s.into()).collect(),
                        jdk: true,
                    }));
                }
                "I" if v.len() >= 3 => i.miembros.push((v[1].into(), v[2].into())),
                _ => break,
            }
        }
        let i = Arc::new(i);
        self.cache.write().ok()?.insert(nombre, i.clone());
        Some(i)
    }
}

pub struct Mundo {
    entrada: HashMap<Nom, Arc<InfoClase>>,
}

impl Mundo {
    pub fn nuevo<'a>(clases: impl Iterator<Item = &'a Clase>) -> Mundo {
        let mut entrada = HashMap::new();
        for c in clases {
            entrada.entry(c.nombre.0.clone()).or_insert_with(|| Arc::new(InfoClase::de(c)));
        }
        Mundo { entrada }
    }
    pub fn clase(&self, n: &str) -> Option<Arc<InfoClase>> {
        self.entrada.get(n).cloned().or_else(|| indice(n).clase(n))
    }
    /// Supertipos que no están en la entrada, directos o no.
    pub fn supertipos_externos(&self, propias: &HashSet<Nom>) -> Vec<Nom> {
        let mut v: Vec<Nom> = vec!["java/lang/Object".into()];
        let mut vistos: HashSet<Nom> = v.iter().cloned().collect();
        for c in self.entrada.values() {
            v.extend(c.superc.iter().chain(&c.interfaces).filter_map(|t| t.nombre_clase()).filter(|n| !propias.contains(*n) && vistos.insert((*n).clone())).cloned());
        }
        let mut i = 0;
        while i < v.len() {
            if let Some(c) = self.clase(&v[i].clone()) {
                v.extend(c.superc.iter().chain(&c.interfaces).filter_map(|t| t.nombre_clase()).filter(|n| vistos.insert((*n).clone())).cloned());
            }
            i += 1;
        }
        v
    }
    /// ¿Declara alguna de esas clases un método con ese nombre y descriptor?
    pub fn declara(&self, clases: &[Nom], n: &str, d: &str) -> bool {
        let Some(d) = metodo_desc(d) else { return true };
        clases.iter().any(|c| self.clase(c).is_some_and(|c| c.metodos.get(n).is_some_and(|v| v.iter().any(|m| m.desc == d))))
    }
    pub fn existe(&self, n: &str) -> bool {
        self.entrada.contains_key(n) || indice(n).idx.contains_key(n)
    }
    pub fn es_interfaz(&self, n: &str) -> Option<bool> {
        self.clase(n).map(|c| c.es_interfaz())
    }

    /// Supertipos directos parametrizados según `t`. `None` si la clase es desconocida.
    pub fn supertipos(&self, t: &Tipo) -> Option<Vec<Tipo>> {
        let Tipo::Clase(tc) = t else { return Some(vec![]) };
        let c = self.clase(&tc.nombre)?;
        let crudo = tc.args.len() != c.params.len();
        let mut v: Vec<Tipo> = c.superc.iter().chain(c.interfaces.iter()).cloned().collect();
        if v.is_empty() && &*tc.nombre != "java/lang/Object" {
            v.push(Tipo::objeto());
        }
        Some(
            v.into_iter()
                .map(|s| {
                    if !s.generico() {
                        s
                    } else if crudo && !c.params.is_empty() {
                        s.borrado()
                    } else {
                        s.sustituir(&|n| self.arg_de(&c, tc, n, 0))
                    }
                })
                .collect(),
        )
    }

    /// Valor de la variable de tipo `n` en el tipo `tc` de la clase `c`, también a través del contenedor.
    fn arg_de(&self, c: &InfoClase, tc: &TipoClase, n: &str, prof: u32) -> Option<Tipo> {
        if let Some(i) = c.params.iter().position(|p| &*p.nombre == n) {
            return tc.args.get(i).cloned();
        }
        if prof < 20 && !c.estatica {
            if let (Some(Tipo::Clase(e)), Some((en, _))) = (&tc.externo, &c.externa) {
                let ec = self.clase(en)?;
                return self.arg_de(&ec, e, n, prof + 1);
            }
        }
        None
    }

    /// Vista de `t` como la clase `b`: `ArrayList<String>` como `Collection` → `Collection<String>`.
    pub fn como_super(&self, t: &Tipo, b: &str) -> Option<Tipo> {
        // Los supertipos de un tipo crudo también son crudos, a cualquier distancia.
        let mut cola = vec![(t.clone(), false)];
        let mut vistos: HashSet<Nom> = HashSet::new();
        let mut i = 0;
        while i < cola.len() && i < 2000 {
            let (x, crudo) = cola[i].clone();
            i += 1;
            match &x {
                Tipo::Clase(c) => {
                    if &*c.nombre == b {
                        return Some(x);
                    }
                    if !vistos.insert(c.nombre.clone()) {
                        continue;
                    }
                    let crudo = crudo || c.args.is_empty() && self.clase(&c.nombre).is_some_and(|i| !i.params.is_empty());
                    cola.extend(self.supertipos(&x).unwrap_or_default().into_iter().map(|t| (if crudo { t.borrado() } else { t }, crudo)));
                }
                Tipo::Arreglo(_) if matches!(b, "java/lang/Object" | "java/lang/Cloneable" | "java/io/Serializable") => return Some(Tipo::clase(b)),
                Tipo::Extiende(e) => cola.push(((**e).clone(), crudo)),
                _ => {}
            }
        }
        None
    }

    /// ¿`a` es subclase de `b`? `None` si falta información.
    pub fn subclase(&self, a: &str, b: &str) -> Option<bool> {
        if a == b || b == "java/lang/Object" {
            return Some(true);
        }
        let mut cola: Vec<Nom> = vec![a.into()];
        let mut vistos: HashSet<Nom> = HashSet::new();
        let mut falta = false;
        while let Some(x) = cola.pop() {
            if !vistos.insert(x.clone()) || vistos.len() > 2000 {
                continue;
            }
            if &*x == b {
                return Some(true);
            }
            match self.clase(&x) {
                Some(c) => cola.extend(c.superc.iter().chain(&c.interfaces).filter_map(|t| t.nombre_clase().cloned())),
                None => falta = true,
            }
        }
        if falta { None } else { Some(false) }
    }

    /// Asignación entre tipos borrados.
    pub fn asignable(&self, de: &Tipo, a: &Tipo) -> Option<bool> {
        if de == a {
            return Some(true);
        }
        match (de, a) {
            (Tipo::Nulo, x) => Some(x.es_ref()),
            (x, y) if x.es_prim() || y.es_prim() => Some(false),
            (_, Tipo::Clase(c)) if &*c.nombre == "java/lang/Object" => Some(true),
            (Tipo::Clase(x), Tipo::Clase(y)) => self.subclase(&x.nombre, &y.nombre),
            (Tipo::Arreglo(x), Tipo::Arreglo(y)) => self.asignable(x, y),
            (Tipo::Arreglo(_), Tipo::Clase(y)) => Some(matches!(&*y.nombre, "java/lang/Cloneable" | "java/io/Serializable")),
            (Tipo::Clase(_), Tipo::Arreglo(_)) => Some(false),
            _ => None,
        }
    }

    fn linea_super(&self, n: &str) -> Vec<Nom> {
        let mut v: Vec<Nom> = vec![n.into()];
        while v.len() < 200 {
            let Some(s) = self.clase(&v[v.len() - 1]).and_then(|c| c.superc.as_ref().and_then(|s| s.nombre_clase().cloned())) else { break };
            if v.contains(&s) {
                break;
            }
            v.push(s);
        }
        v
    }

    /// Supertipo común más específico de dos tipos borrados.
    pub fn union(&self, a: &Tipo, b: &Tipo) -> Tipo {
        if a == b {
            return a.clone();
        }
        if self.asignable(a, b) == Some(true) {
            return b.clone();
        }
        if self.asignable(b, a) == Some(true) {
            return a.clone();
        }
        match (a, b) {
            (Tipo::Clase(x), Tipo::Clase(y)) => {
                let lx = self.linea_super(&x.nombre);
                let ly = self.linea_super(&y.nombre);
                if let Some(c) = lx.iter().find(|c| ly.contains(c) && &***c != "java/lang/Object") {
                    return Tipo::clase(c);
                }
                // Única interfaz común (sin contar marcadoras).
                let todas = |t: &Tipo| -> Vec<Nom> {
                    let mut cola = vec![t.nombre_clase().cloned()];
                    let mut v: Vec<Nom> = vec![];
                    while let Some(x) = cola.pop() {
                        let Some(x) = x else { continue };
                        if v.contains(&x) || v.len() > 500 {
                            continue;
                        }
                        if let Some(c) = self.clase(&x) {
                            cola.extend(c.superc.iter().chain(&c.interfaces).map(|t| t.nombre_clase().cloned()));
                        }
                        v.push(x);
                    }
                    v
                };
                let (tx, ty) = (todas(a), todas(b));
                let comunes: Vec<&Nom> = tx
                    .iter()
                    .filter(|c| ty.contains(c))
                    .filter(|c| !matches!(&***c, "java/lang/Object" | "java/io/Serializable" | "java/lang/Cloneable" | "java/lang/Comparable" | "java/lang/constant/Constable" | "java/lang/constant/ConstantDesc"))
                    .collect();
                let minimas: Vec<&&Nom> = comunes.iter().filter(|c| !comunes.iter().any(|d| d != *c && self.subclase(d, c) == Some(true))).collect();
                if minimas.len() == 1 { Tipo::clase(minimas[0]) } else { Tipo::objeto() }
            }
            (Tipo::Arreglo(x), Tipo::Arreglo(y)) if x.es_ref() && y.es_ref() => self.union(x, y).arreglo(),
            _ => Tipo::objeto(),
        }
    }

    /// Métodos visibles con ese nombre desde `clase` hacia arriba. El booleano dice si se conoce toda la jerarquía.
    pub fn metodos(&self, clase: &str, nombre: &str) -> (Vec<Arc<InfoMetodo>>, bool) {
        let mut v: Vec<Arc<InfoMetodo>> = vec![];
        let mut completa = true;
        let mut cola: std::collections::VecDeque<Nom> = [Nom::from(clase)].into();
        let mut vistos: HashSet<Nom> = HashSet::new();
        while let Some(x) = cola.pop_front() {
            if !vistos.insert(x.clone()) || vistos.len() > 2000 {
                continue;
            }
            let Some(c) = self.clase(&x) else {
                completa = false;
                continue;
            };
            for m in c.metodos.get(nombre).into_iter().flatten() {
                if !v.iter().any(|w| w.desc.args == m.desc.args) {
                    v.push(m.clone());
                }
            }
            if nombre == "<init>" {
                break;
            }
            let interfaz = c.es_interfaz();
            for s in c.superc.iter().chain(&c.interfaces) {
                if let Some(n) = s.nombre_clase() {
                    if !(interfaz && &**n == "java/lang/Object") {
                        cola.push_back(n.clone());
                    }
                }
            }
            if interfaz && cola.is_empty() {
                cola.push_back("java/lang/Object".into());
            }
        }
        (v, completa)
    }

    pub fn campo(&self, clase: &str, nombre: &str) -> Option<(Arc<InfoClase>, InfoCampo)> {
        let mut cola: Vec<Nom> = vec![clase.into()];
        let mut vistos: HashSet<Nom> = HashSet::new();
        while let Some(x) = cola.pop() {
            if !vistos.insert(x.clone()) || vistos.len() > 2000 {
                continue;
            }
            let Some(c) = self.clase(&x) else { continue };
            if let Some(f) = c.campos.get(nombre) {
                let f = f.clone();
                return Some((c, f));
            }
            cola.extend(c.interfaces.iter().chain(c.superc.iter()).filter_map(|t| t.nombre_clase().cloned()));
        }
        None
    }

    /// Único método abstracto de una interfaz funcional.
    pub fn metodo_funcional(&self, clase: &str) -> Option<Arc<InfoMetodo>> {
        let mut cola: std::collections::VecDeque<Nom> = [Nom::from(clase)].into();
        let mut vistos: HashSet<Nom> = HashSet::new();
        let mut abstracto: Option<Arc<InfoMetodo>> = None;
        let mut concretos: Vec<(Nom, usize)> = vec![];
        while let Some(x) = cola.pop_front() {
            if !vistos.insert(x.clone()) || vistos.len() > 200 {
                continue;
            }
            let c = self.clase(&x)?;
            if !c.es_interfaz() {
                return None;
            }
            for m in c.metodos.values().flatten() {
                if m.es(acc::STATIC) || matches!((&*m.nombre, m.desc.args.len()), ("equals", 1) | ("hashCode", 0) | ("toString", 0)) {
                    continue;
                }
                let k = (m.nombre.clone(), m.desc.args.len());
                if !m.es(acc::ABSTRACT) {
                    concretos.push(k);
                } else if !concretos.contains(&k) {
                    match &abstracto {
                        None => abstracto = Some(m.clone()),
                        Some(a) if a.nombre == m.nombre && a.desc.args.len() == m.desc.args.len() => {}
                        _ => return None,
                    }
                }
            }
            cola.extend(c.interfaces.iter().filter_map(|t| t.nombre_clase().cloned()));
        }
        abstracto
    }

    /// Nombres simples de clases miembro heredadas por `clase`, con su nombre binario.
    pub fn miembros_heredados(&self, clase: &str) -> Vec<(Nom, Nom)> {
        let mut v: Vec<(Nom, Nom)> = vec![];
        let mut cola: Vec<Nom> = vec![clase.into()];
        let mut vistos: HashSet<Nom> = HashSet::new();
        while let Some(x) = cola.pop() {
            if !vistos.insert(x.clone()) || vistos.len() > 500 {
                continue;
            }
            let Some(c) = self.clase(&x) else { continue };
            v.extend(c.miembros.iter().cloned());
            cola.extend(c.superc.iter().chain(&c.interfaces).filter_map(|t| t.nombre_clase().cloned()));
        }
        v
    }
}
