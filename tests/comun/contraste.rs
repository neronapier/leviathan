//! Correcciones al azar, con semilla fija: repetir solo lo afectado debe dar, byte a byte, lo mismo que repetirlo todo.
//!
//! Los dos análisis se hacen en la misma ruta, uno detrás de otro, para que hasta `analisis.lev` (los documentos enteros,
//! con sus rutas) tenga que ser idéntico. `memoria.lev` no se compara: guarda además lo de correcciones anteriores.
use leviathan::analisis::{Contenido, Control};
use leviathan::correcciones::{Prototipo, Tipo};
use leviathan::modelo::Programa;
use leviathan::persistencia::{self, Abierto};
use leviathan::verificar::{Informe, Opciones};
use lev_nucleo::c::Ty;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

pub struct Azar(pub u64);
impl Azar {
    /// SplitMix64.
    pub fn n(&mut self, max: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ z >> 31) % max.max(1) as u64) as usize
    }
    fn uno<'a, T>(&mut self, v: &'a [T]) -> Option<&'a T> {
        if v.is_empty() { None } else { Some(&v[self.n(v.len())]) }
    }
}

#[allow(dead_code)] // La prueba no usa las medidas; el contraste, sí.
pub struct Paso {
    pub que: String,
    pub calculadas: usize,
    pub miradas: usize,
    pub segundos: f32,
}
pub struct Contraste {
    pub ruta: PathBuf,
    pub dir: PathBuf,
    pub op: Opciones,
    pub azar: Azar,
    n: usize,
}
pub fn programas(a: &Abierto) -> Vec<(&Programa, &[Informe])> {
    a.docs.iter().filter_map(|d| match &d.contenido { Contenido::Nativo { programa, informes: Some(i), .. } => Some((&**programa, &i[..])), _ => None }).collect()
}
/// Todo lo que hay en la carpeta, menos la memoria.
pub fn carpeta(d: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let (mut v, mut quedan) = (BTreeMap::new(), vec![d.to_path_buf()]);
    while let Some(x) = quedan.pop() {
        for e in std::fs::read_dir(&x).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() { quedan.push(p) } else if p.file_name().unwrap() != "memoria.lev" { v.insert(p.strip_prefix(d).unwrap().into(), std::fs::read(&p).unwrap()); }
        }
    }
    v
}
/// Los archivos que no son iguales y dónde empieza la primera diferencia.
pub fn diferencias(a: &BTreeMap<PathBuf, Vec<u8>>, b: &BTreeMap<PathBuf, Vec<u8>>) -> Vec<String> {
    let todos: BTreeSet<_> = a.keys().chain(b.keys()).collect();
    todos.into_iter().filter_map(|k| match (a.get(k), b.get(k)) {
        (Some(x), Some(y)) if x == y => None,
        (Some(x), Some(y)) => {
            let n = x.iter().zip(y).take_while(|(a, b)| a == b).count();
            let trozo = |v: &[u8]| String::from_utf8_lossy(&v[n.saturating_sub(80).min(v.len())..(n + 120).min(v.len())]).into_owned();
            Some(if k.extension().is_some_and(|e| e == "lev") { format!("{} en {n} ({} y {} bytes)", k.display(), x.len(), y.len()) } else { format!("{} en {n}:\n  incremental: {}\n  completo:    {}", k.display(), trozo(x), trozo(y)) })
        }
        (x, _) => Some(format!("{} solo está en el {}", k.display(), if x.is_some() { "incremental" } else { "completo" })),
    }).collect()
}
impl Contraste {
    pub fn nuevo(ruta: &Path, dir: &Path, op: Opciones, semilla: u64) -> Self {
        Contraste { ruta: ruta.into(), dir: dir.into(), op, azar: Azar(semilla), n: 0 }
    }
    pub fn abrir(&self, repetir: bool) -> Abierto {
        persistencia::abrir(&self.ruta, &self.dir, &self.op, repetir, &Control::default()).unwrap()
    }
    fn tipo(&mut self, p: &Programa, vuelve: bool) -> Tipo {
        const T: [Ty; 8] = [Ty::I(32), Ty::N(32), Ty::I(64), Ty::N(64), Ty::N(8), Ty::I(16), Ty::F(64), Ty::F(32)];
        match self.azar.n(12) {
            0 if vuelve => Tipo::Vacio,
            0 | 1 => Tipo::Puntero,
            2 | 3 => Tipo::Elementos(T[self.azar.n(T.len())]),
            4 | 5 => self.azar.uno(&p.tipos).map_or(Tipo::Puntero, |t| Tipo::Estructura(t.nombre.clone())),
            _ => Tipo::Valor(T[self.azar.n(T.len())]),
        }
    }
    /// Casi siempre, otro tipo del mismo ancho: los demás los suele contradecir el código.
    fn parecido(&mut self, p: &Programa, t: &Tipo) -> Tipo {
        if self.azar.n(5) == 0 { return self.tipo(p, true) }
        match t {
            Tipo::Valor(Ty::I(w)) if *w < 64 => Tipo::Valor(Ty::N(*w)),
            Tipo::Valor(Ty::N(w)) if *w < 64 => Tipo::Valor(Ty::I(*w)),
            Tipo::Valor(Ty::F(w)) => Tipo::Valor(Ty::F(96 - w)),
            _ => match self.azar.n(5) {
                0 => Tipo::Valor(if self.azar.n(2) == 0 { Ty::I(64) } else { Ty::N(64) }),
                1 => Tipo::Puntero,
                2 => Tipo::Elementos([Ty::N(8), Ty::I(32), Ty::N(64), Ty::F(64)][self.azar.n(4)]),
                _ => self.azar.uno(&p.tipos).map_or(Tipo::Puntero, |t| Tipo::Estructura(t.nombre.clone())),
            },
        }
    }
    /// Un prototipo cualquiera o, casi siempre, el que tiene la función con algo cambiado.
    fn prototipo(&mut self, p: &Programa, f: &leviathan::modelo::Funcion) -> String {
        let actual = leviathan::correcciones::prototipo(f).and_then(|l| Prototipo::leer(l, p.largo).ok());
        let mut x = match actual {
            Some(x) if self.azar.n(5) > 0 => x,
            _ => Prototipo { nombre: String::new(), ret: self.tipo(p, true), params: (0..self.azar.n(7)).map(|_| (self.tipo(p, false), None)).collect() },
        };
        for _ in 0..1 + self.azar.n(2) {
            let k = self.azar.n(x.params.len());
            match self.azar.n(6) {
                0 => { let t = x.ret.clone(); x.ret = self.parecido(p, &t) }
                1 if !x.params.is_empty() => { x.params.pop(); }
                2 => { let t = self.tipo(p, false); x.params.push((t, None)) }
                3 if !x.params.is_empty() => { self.n += 1; x.params[k].1 = Some(format!("dato{}", self.n)) }
                _ if !x.params.is_empty() => { let t = x.params[k].0.clone(); x.params[k].0 = self.parecido(p, &t) }
                _ => x.ret = self.tipo(p, true),
            }
        }
        x.escribir(&f.id)
    }
    /// Una estructura nueva, o una de las que hay con algo cambiado.
    fn definicion(&mut self, p: &Programa, n: usize) -> String {
        let t = if self.azar.n(2) == 0 { self.azar.uno(&p.tipos) } else { None };
        let mut v: Vec<String> = match t {
            Some(t) => leviathan::correcciones::definicion(t, &p.tipos).lines().map(String::from).collect(),
            None => vec![format!("struct ficha_{n} {{"), format!("struct ficha_{n} *otra_{n};"), "}".into()],
        };
        for k in 0..1 + self.azar.n(4) {
            let sitio = 1 + self.azar.n(v.len() - 1);
            let que = ["int", "unsigned char", "double", "int64_t", "void *", "unsigned short"][self.azar.n(6)];
            let lista = if self.azar.n(4) == 0 { format!("[{}]", 1 + self.azar.n(20)) } else { String::new() };
            v.insert(sitio, format!("{que} nuevo_{n}_{k}{lista};"));
            if v.len() > 4 && self.azar.n(3) == 0 { let k = 1 + self.azar.n(v.len() - 2); v.remove(k); }
        }
        v.join("\n")
    }
    /// Hace una corrección al azar y repite solo lo afectado.
    pub fn corregir(&mut self, a: &Abierto) -> (Abierto, Paso) {
        let ps = programas(a);
        let mut que = String::new();
        for _ in 0..200 {
            let Some(&(p, _)) = self.azar.uno(&ps) else { break };
            self.n += 1;
            let n = self.n;
            let r = match self.azar.n(24) {
                0..=3 => {
                    let f = &p.funciones[self.azar.n(p.funciones.len())];
                    que = format!("{} pasa a llamarse calcula_{n}", f.id);
                    persistencia::corregir(&self.dir, |c| c.nombrar(p, f.dir, &format!("calcula_{n}")))
                }
                4 => {
                    let Some(g) = self.azar.uno(&p.globales) else { continue };
                    que = format!("el dato {} pasa a llamarse saldo_{n}", g.nombre);
                    persistencia::corregir(&self.dir, |c| c.nombrar_dato(p, g.dir, &format!("saldo_{n}")))
                }
                5 | 6 => {
                    let Some(t) = self.azar.uno(&p.tipos) else { continue };
                    let campo = if self.azar.n(2) == 0 { None } else { self.azar.uno(&t.campos).map(|c| c.desp) };
                    que = format!("el tipo {}, campo {campo:x?}, pasa a llamarse cuenta_{n}", t.nombre);
                    persistencia::corregir(&self.dir, |c| c.nombrar_tipo(p, &t.nombre, campo, &format!("cuenta_{n}")))
                }
                7 | 8 => {
                    // Quitar algo de lo ya corregido.
                    let k = self.azar.n(1 << 30);
                    let mut hecho = String::new();
                    let r = persistencia::corregir(&self.dir, |c| {
                        let Some(m) = c.programas.get_mut(&p.huella) else { return Err(String::new()) };
                        let n = m.funciones.len() + m.datos.len() + m.tipos.len() + m.estructuras.len() + m.tipos_de_datos.len();
                        if n == 0 { return Err(String::new()) }
                        let k = k % n;
                        let clave = m.funciones.keys().chain(m.datos.keys()).chain(m.tipos.keys()).chain(m.estructuras.keys()).chain(m.tipos_de_datos.keys()).nth(k).cloned().unwrap();
                        m.funciones.remove(&clave);
                        m.datos.remove(&clave);
                        m.tipos.remove(&clave);
                        m.estructuras.remove(&clave);
                        m.tipos_de_datos.remove(&clave);
                        hecho = format!("se quita lo corregido en {clave}");
                        Ok(())
                    });
                    que = hecho;
                    r
                }
                9 | 10 => {
                    let t = self.definicion(p, n);
                    que = format!("se define {t}");
                    persistencia::corregir(&self.dir, |c| c.definir(p, &t).map(|_| ()))
                }
                11 => {
                    let (Some(g), Some(t)) = (self.azar.uno(&p.globales), self.azar.uno(&p.tipos)) else { continue };
                    let t = format!("struct {}{}", t.nombre, if self.azar.n(2) == 0 { "" } else { " *" });
                    que = format!("el dato {} es {t}", g.nombre);
                    persistencia::corregir(&self.dir, |c| c.tipar_dato(p, g.dir, &t))
                }
                _ => {
                    let f = p.funciones[self.azar.n(p.funciones.len())].clone();
                    let t = self.prototipo(p, &f);
                    que = format!("f@{:x}: {t}", f.dir);
                    persistencia::corregir(&self.dir, |c| c.firmar(p, f.dir, &t))
                }
            };
            if r.is_ok() { break }
            que.clear();
        }
        assert!(!que.is_empty(), "no se ha encontrado nada que corregir");
        let ini = Instant::now();
        let b = self.abrir(false);
        let paso = Paso { que, calculadas: b.calculadas, miradas: b.miradas, segundos: ini.elapsed().as_secs_f32() };
        (b, paso)
    }
    /// Lo que hay ahora en la carpeta frente a hacerlo todo de nuevo con las mismas correcciones.
    pub fn comparar(&self) -> Vec<String> {
        let aparte = self.dir.with_extension("incremental");
        let _ = std::fs::remove_dir_all(&aparte);
        std::fs::rename(&self.dir, &aparte).unwrap();
        std::fs::create_dir_all(&self.dir).unwrap();
        let c = aparte.join(leviathan::correcciones::ARCHIVO);
        if c.exists() { std::fs::copy(&c, self.dir.join(leviathan::correcciones::ARCHIVO)).unwrap(); }
        self.abrir(true);
        let d = diferencias(&carpeta(&aparte), &carpeta(&self.dir));
        std::fs::remove_dir_all(&self.dir).unwrap();
        std::fs::rename(&aparte, &self.dir).unwrap();
        d
    }
}
