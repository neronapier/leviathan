//! Juegos hechos con Unity.
pub mod arbol;
pub mod binario;
pub mod clases;
pub mod formas;
pub mod il2cpp;
pub mod malla;
pub mod material;
pub mod paquete;
pub mod serie;
pub mod sprites;
mod vorbis;

use crate::util::*;
use crate::{Arbol, Extraido, Informe};
use clases::{Campos, Datos, Version};
use rayon::prelude::*;
use serie::{Objeto, Ref, Serie};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{Arc, Mutex};

/// Archivos que se citan entre sí: los de la carpeta de datos o los de un paquete.
pub struct Grupo<'a> {
    pub series: Vec<String>,
    /// Otros que solo se consultan: dan nombres y texturas a los primeros.
    pub vecinos: Vec<String>,
    pub leer: &'a (dyn Fn(&str) -> Option<Arc<Vec<u8>>> + Sync),
    /// Parte de un archivo de datos (.resS, .resource), por su nombre sin carpeta.
    pub trozo: &'a (dyn Fn(&str, u64, u64) -> Option<Vec<u8>> + Sync),
    /// Carpeta de salida.
    pub base: String,
}
const SIN_CAMPOS: &str = "sin descripción de campos: solo en el catálogo";
fn hoja(r: &str) -> &str {
    r.rsplit(['/', '\\']).next().unwrap_or(r)
}
type Clave = (String, i64);
/// A qué objeto apunta una referencia hecha desde el archivo `de`.
fn destino(s: &Serie, de: &str, r: Ref) -> Option<Clave> {
    let a = match r.archivo {
        0 => hoja(de),
        n => hoja(s.externos.get(usize::try_from(n).ok()? - 1)?),
    };
    Some((a.to_lowercase(), r.id))
}
#[derive(Default)]
struct Nombres {
    rutas: HashMap<Clave, String>,
    guiones: HashMap<Clave, String>,
    /// Ruta de cada archivo por su nombre, que es como se citan entre sí.
    archivos: HashMap<String, String>,
    /// Qué trozo guarda cada atlas para cada sprite; las referencias del trozo son del archivo del atlas.
    atlas: HashMap<(Clave, String), (Clave, Clave, sprites::Trozo)>,
    /// Para los sprites que no dicen su atlas.
    sueltos: HashMap<String, Clave>,
    /// Con las referencias a texturas ya resueltas.
    materiales: HashMap<Clave, material::Material>,
    texturas: HashMap<Clave, Clave>,
    /// Qué materiales lleva cada malla.
    aspectos: HashMap<Clave, material::Aspecto>,
}
/// Lo que se sabe de un objeto que relaciona mallas y materiales.
enum Enlace {
    Material(material::Material),
    /// Objeto de la escena que lo dibuja y malla.
    Filtro(Clave, Clave),
    Dibuja(Clave, material::Uso),
    /// Con huesos, la malla la cita el propio objeto que dibuja.
    Entero(Clave, material::Uso),
}
fn enlace(l: &Lista, a: &str, o: &Objeto) -> Option<Enlace> {
    let clave = |v: &serde_json::Value| destino(l.s, a, clases::referencia_de(v)).filter(|c| c.1 != 0);
    if o.clase == 33 {
        // Dos referencias, en todas las versiones.
        let mut x = l.lector(o);
        let mut r = || Some(Ref { archivo: x.i32().ok()?, id: x.i64().ok()? });
        let (objeto, malla) = (r()?, r()?);
        return Some(Enlace::Filtro(destino(l.s, a, objeto)?, destino(l.s, a, malla).filter(|c| c.1 != 0)?));
    }
    let (v, crudos) = l.con_arbol(o)?.ok()?;
    Some(match o.clase {
        21 => Enlace::Material(material::leer(&Campos { v: &v, crudos: &crudos })),
        23 => Enlace::Dibuja(clave(&v["m_GameObject"])?, material::uso(&v, &clave)),
        _ => Enlace::Entero(clave(&v["m_Mesh"])?, material::uso(&v, &clave)),
    })
}
/// Un archivo de objetos abierto.
struct Abierta {
    b: Arc<Vec<u8>>,
    s: Serie,
    /// Los campos de las clases que el archivo no describe.
    formas: HashMap<i32, Vec<arbol::Nodo>>,
}
impl Abierta {
    fn nueva(b: Arc<Vec<u8>>) -> Res<Self> {
        let s = serie::abrir(&b)?;
        let v = formas::revision(&s.version);
        #[cfg(not(feature = "libre"))]
        let formas = formas::de(v);
        #[cfg(feature = "libre")]
        let formas = formas::propias(v, &|k, a| s.objetos.iter().filter(|o| o.clase == k).take(256).all(|o| {
            arbol::Lectura::nueva(a, o.datos.len()).objeto(&mut Lector::nuevo(&b[o.datos.clone()], s.grande)).is_ok()
        }));
        Ok(Abierta { b, s, formas })
    }
    fn lista(&self) -> Lista<'_, '_> {
        Lista { s: &self.s, b: &self.b, v: clases::version(&self.s.version), formas: &self.formas }
    }
}
/// Las últimas abiertas: un sprite y su textura pueden estar en archivos distintos.
#[derive(Default)]
struct Cerca(Mutex<Vec<(String, Arc<Abierta>)>>);
impl Cerca {
    fn abrir(&self, g: &Grupo, ruta: &str) -> Option<Arc<Abierta>> {
        let mut v = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(k) = v.iter().position(|x| x.0 == ruta) {
            let x = v.remove(k);
            v.push(x);
        } else {
            let a = Arc::new(Abierta::nueva((g.leer)(ruta)?).ok()?);
            if v.len() >= 3 { v.remove(0); }
            v.push((ruta.into(), a));
        }
        v.last().map(|x| x.1.clone())
    }
}

struct Lista<'a, 'b> {
    s: &'b Serie,
    b: &'a [u8],
    v: Version,
    formas: &'b HashMap<i32, Vec<arbol::Nodo>>,
}
/// Lo leído con la descripción de campos: el valor y los bloques de bytes que cita.
type Leido<'a> = (serde_json::Value, Vec<&'a [u8]>);
impl<'a> Lista<'a, '_> {
    fn lector(&self, o: &Objeto) -> Lector<'a> {
        Lector::nuevo(&self.b[o.datos.clone()], self.s.grande)
    }
    /// El tipo del objeto, si el archivo trae sus campos.
    fn descrito(&self, o: &Objeto) -> Option<&serie::Tipo> {
        self.s.tipos.get(o.tipo).filter(|t| !t.arbol.is_empty())
    }
    fn con_arbol(&self, o: &Objeto) -> Option<Res<Leido<'a>>> {
        let leer = |a| {
            let mut x = arbol::Lectura::nueva(a, o.datos.len());
            x.objeto(&mut self.lector(o)).map(|v| (v, x.crudos))
        };
        match self.descrito(o) {
            Some(t) => Some(leer(&t.arbol)),
            // Si la descripción propia no cuadra, es como no tenerla.
            None => self.formas.get(&o.clase).and_then(|a| leer(a).ok()).map(Ok),
        }
    }
    fn guion(&self, o: &Objeto) -> Option<String> {
        let g = match self.con_arbol(o) {
            Some(x) => { let (v, crudos) = x.ok()?; Campos { v: &v, crudos: &crudos }.guion() }
            None => clases::guion(self.lector(o)).ok()?,
        };
        Some(if g.espacio.is_empty() { g.clase } else { format!("{}.{}", g.espacio, g.clase) })
    }
    fn indice(&self, o: &Objeto) -> Vec<(String, Ref)> {
        match self.con_arbol(o) {
            Some(x) => x.map(|(v, crudos)| Campos { v: &v, crudos: &crudos }.indice()).unwrap_or_default(),
            None if o.clase == 147 => clases::gestor_inicio(self.lector(o)),
            None => clases::indice(self.lector(o)).unwrap_or_default(),
        }
    }
}

/// Extrae todos los objetos de un grupo.
pub fn grupo(g: &Grupo, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut n = Nombres::default();
    let (mut filtros, mut dibujan, mut usos) = (vec![], HashMap::new(), HashMap::<Clave, HashMap<material::Uso, usize>>::new());
    for a in g.series.iter().chain(&g.vecinos) {
        n.archivos.entry(hoja(a).to_lowercase()).or_insert_with(|| a.clone());
        let Some(x) = (g.leer)(a).and_then(|b| Abierta::nueva(b).ok()) else { continue };
        let (l, s) = (x.lista(), &x.s);
        for o in &s.objetos {
            match o.clase {
                115 => _ = l.guion(o).map(|t| n.guiones.insert((hoja(a).to_lowercase(), o.id), t)),
                142 | 147 => l.indice(o).into_iter().for_each(|(t, r)| if let Some(c) = destino(s, a, r) { n.rutas.entry(c).or_insert(t); }),
                687078895 => if let Some(Ok((v, crudos))) = l.con_arbol(o) {
                    let este = (hoja(a).to_lowercase(), o.id);
                    for (k, t) in sprites::atlas(&Campos { v: &v, crudos: &crudos }) {
                        let Some((c, f)) = destino(s, a, t.textura).zip(destino(s, a, t.alfa)) else { continue };
                        n.sueltos.entry(k.clone()).or_insert_with(|| este.clone());
                        n.atlas.insert((este.clone(), k), (c, f, t));
                    }
                },
                _ => {}
            }
        }
        let v: Vec<(i64, Enlace)> = s.objetos.par_iter().filter(|o| matches!(o.clase, 21 | 23 | 33 | 137)).filter_map(|o| {
            Some((o.id, protegido(|| Ok(enlace(&l, a, o))).ok()??))
        }).collect();
        for (id, e) in v {
            match e {
                Enlace::Material(m) => {
                    let este = (hoja(a).to_lowercase(), id);
                    if let Some(t) = destino(s, a, m.textura).filter(|t| t.1 != 0) { n.texturas.insert(este.clone(), t); }
                    n.materiales.insert(este, m);
                }
                Enlace::Filtro(o, m) => filtros.push((o, m)),
                Enlace::Dibuja(o, u) => _ = dibujan.insert(o, u),
                Enlace::Entero(m, u) => *usos.entry(m).or_default().entry(u).or_default() += 1,
            }
        }
    }
    for (o, m) in filtros {
        if let Some(u) = dibujan.remove(&o) { *usos.entry(m).or_default().entry(u).or_default() += 1; }
    }
    n.aspectos = usos.into_iter().map(|(m, u)| (m, material::aspecto(&u, &n.materiales))).filter(|x| x.1.partes.iter().any(Option::is_some)).collect();
    let mut hojas = Hojas::default();
    let cerca = Cerca::default();
    for a in &g.series {
        let Some(b) = (g.leer)(a) else {
            inf.nota(format!("{}{a}: no se pudo leer", g.base));
            continue;
        };
        if let Err(e) = una(g, a, b, &n, &cerca, &mut hojas, inf, salida) {
            inf.nota(format!("{}{a}: {e}", g.base));
        }
    }
    // Al final, porque la textura de un material puede estar en un archivo posterior.
    for (ruta, malla) in &hojas.mtl {
        let imagen = |c: &Clave, _| {
            let t = n.texturas.get(c).ok_or("no se sabe en qué archivo está")?;
            hojas.png.get(t).cloned().ok_or_else(|| format!("está en {}", t.0))
        };
        salida(Extraido { ruta: ruta.clone(), datos: material::mtl(ruta, &n.aspectos[malla], &n.materiales, &imagen).into_bytes() });
    }
}
/// Lo escrito que hace falta para los `.mtl`: el PNG de cada textura, y la ruta y la malla de cada uno.
#[derive(Default)]
struct Hojas {
    png: HashMap<Clave, String>,
    mtl: Vec<(String, Clave)>,
}
struct Hecho {
    linea: String,
    /// Extensión y datos.
    archivos: Vec<(String, Vec<u8>)>,
    nombre: String,
    carpeta: String,
    nota: Option<(String, String)>,
    sprite: Option<sprites::Sprite>,
}
/// Lo que hace falta para recortar un sprite: su textura, la de su transparencia, dónde está y en qué archivo se escribe.
struct Pieza {
    fila: usize,
    textura: Clave,
    alfa: Option<Clave>,
    trozo: sprites::Trozo,
    sprite: sprites::Sprite,
    tronco: String,
}
fn una(g: &Grupo, a: &str, b: Arc<Vec<u8>>, n: &Nombres, cerca: &Cerca, hojas: &mut Hojas, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
    let abierta = Arc::new(Abierta::nueva(b)?);
    cerca.0.lock().unwrap_or_else(|e| e.into_inner()).push((a.into(), abierta.clone()));
    let (l, s) = (abierta.lista(), &abierta.s);
    let base = format!("{}{}/", g.base, ruta_segura(a));
    // Cada fila del catálogo, y aparte el archivo, que en los sprites se sabe al final.
    let mut filas: Vec<(String, String)> = vec![];
    let mut piezas = vec![];
    let mut varios = 0;
    let mut usados = HashSet::new();
    let mut fallos: BTreeMap<(String, String), usize> = BTreeMap::new();
    for tanda in s.objetos.chunks(256) {
        let v: Vec<Hecho> = tanda.par_iter().map(|o| objeto(g, a, &l, o, n)).collect();
        for (o, h) in tanda.iter().zip(v) {
            let mut destino = String::new();
            let mut libre = |ext: &str| {
                let r = format!("{base}{}/{}", h.carpeta, h.nombre);
                if usados.insert(format!("{r}{ext}").to_lowercase()) { return r }
                let r = format!("{r}_{}", o.id);
                usados.insert(format!("{r}{ext}").to_lowercase());
                r
            };
            if let Some(x) = h.sprite {
                match pieza(s, a, n, x, filas.len(), libre(".png")) {
                    Ok(p) => piezas.push(p),
                    Err(e) => *fallos.entry(("Sprite".into(), e)).or_default() += 1,
                }
            }
            let este = (hoja(a).to_lowercase(), o.id);
            for (ext, mut datos) in h.archivos {
                let r = libre(&ext) + &ext;
                if o.clase == 28 && ext == ".png" { hojas.png.insert(este.clone(), r.clone()); }
                if o.clase == 43 && ext == ".obj" && let Some(x) = n.aspectos.get(&este) {
                    // Muchos programas no admiten espacios en el nombre del .mtl; con el número no coincide con el de otra malla.
                    let t = hoja(&r).trim_end_matches(".obj");
                    let m = if t.contains(char::is_whitespace) { format!("{}_{}.mtl", t.replace(char::is_whitespace, "_"), o.id) } else { format!("{t}.mtl") };
                    let c = r.strip_suffix(hoja(&r)).unwrap_or_default();
                    datos.splice(0..0, format!("mtllib {m}\n").into_bytes());
                    hojas.mtl.push((format!("{c}{m}"), este.clone()));
                    varios += !x.otros.is_empty() as usize;
                }
                if destino.is_empty() {
                    destino.clone_from(&r);
                }
                salida(Extraido { ruta: r, datos });
            }
            filas.push((format!("{},{}{},", o.id, h.linea, o.datos.len()), destino));
            if let Some(f) = h.nota {
                *fallos.entry(f).or_default() += 1;
            }
        }
    }
    for (e, k) in recortes(g, n, cerca, piezas, &mut filas, salida) {
        *fallos.entry(("Sprite".into(), e)).or_default() += k;
    }
    let mut catalogo = String::from("id,clase,guion,nombre,ruta,bytes,archivo\n");
    filas.iter().for_each(|(l, d)| catalogo += &format!("{l}{}\n", csv(d.strip_prefix(&base).unwrap_or_default())));
    let (sin, resto): (Vec<_>, Vec<_>) = fallos.into_iter().partition(|f| f.0.1 == SIN_CAMPOS);
    if !sin.is_empty() {
        let v: Vec<String> = sin.iter().filter(|x| formas::DE_LA_NORMAL.contains(&&*x.0.0)).map(|x| format!("{} {}", x.1, x.0.0)).collect();
        let falta = if cfg!(feature = "libre") && !v.is_empty() { format!(". De ellos, la edición libre de Leviathan no puede leer {} de esta versión de Unity; la normal sí", v.join(", ")) } else { String::new() };
        inf.nota(format!("{base}: {} objetos de {} clases sin descripción de campos: solo en el catálogo{falta}", sin.iter().map(|x| x.1).sum::<usize>(), sin.len()));
    }
    if varios > 0 {
        inf.nota(format!("{base}: {varios} × Mesh: se dibujan con varios materiales; el .mtl lleva el más frecuente y nombra los otros"));
    }
    for ((c, e), k) in resto {
        inf.nota(format!("{base}: {k} × {c}: {e}"));
    }
    salida(Extraido { ruta: format!("{base}objetos.csv"), datos: catalogo.into_bytes() });
    Ok(())
}
fn pieza(s: &Serie, a: &str, n: &Nombres, mut x: sprites::Sprite, fila: usize, tronco: String) -> Res<Pieza> {
    let propio = destino(s, a, x.trozo.textura).filter(|_| x.trozo.textura.id != 0);
    let en = destino(s, a, x.atlas).filter(|_| x.atlas.id != 0).or_else(|| if propio.is_none() { n.sueltos.get(&x.clave).cloned() } else { None });
    if let Some((c, f, t)) = en.and_then(|c| n.atlas.get(&(c, x.clave.clone()))) {
        // Lo que dice el sprite de su textura es de antes de meterlo en el atlas.
        x.sin_sitio();
        return Ok(Pieza { fila, textura: c.clone(), alfa: (t.alfa.id != 0).then(|| f.clone()), trozo: t.clone(), sprite: x, tronco });
    }
    let textura = propio.ok_or("no está el atlas con su textura")?;
    let alfa = destino(s, a, x.trozo.alfa).filter(|_| x.trozo.alfa.id != 0);
    Ok(Pieza { fila, textura, alfa, trozo: x.trozo.clone(), sprite: x, tronco })
}
/// La primera imagen de una textura de cualquier archivo del grupo.
fn imagen(g: &Grupo, n: &Nombres, cerca: &Cerca, c: &Clave) -> Res<sprites::Imagen> {
    let x = n.archivos.get(&c.0).and_then(|r| cerca.abrir(g, r)).ok_or_else(|| format!("no está {}, que tiene su textura", c.0))?;
    let o = x.s.objetos.iter().find(|o| o.id == c.1 && o.clase == 28).ok_or("no está su textura")?;
    let l = x.lista();
    protegido(|| {
        let leido = l.con_arbol(o).transpose()?;
        let t = match &leido { Some((v, crudos)) => Campos { v, crudos }.textura()?, None => clases::textura(l.lector(o), l.v, l.s.version.contains('c'))? };
        if l.s.plataforma == 11 { return Err("textura de Xbox 360: orden de bytes propio, sin conversión".into()) }
        Ok(sprites::Imagen { ancho: t.ancho, alto: t.alto, rgba: clases::decodificar(&t, &traer(g, &t.datos)?)?, dudosa: false })
    })
}
/// Recorta los sprites hoja a hoja: cada textura se descomprime una vez.
fn recortes(g: &Grupo, n: &Nombres, cerca: &Cerca, piezas: Vec<Pieza>, filas: &mut [(String, String)], salida: &mut dyn FnMut(Extraido)) -> BTreeMap<String, usize> {
    let mut hojas: BTreeMap<(Clave, Option<Clave>), Vec<Pieza>> = BTreeMap::new();
    for p in piezas { hojas.entry((p.textura.clone(), p.alfa.clone())).or_default().push(p); }
    let mut fallos = BTreeMap::new();
    let hojas: Vec<_> = hojas.into_iter().collect();
    // Pocas hojas a la vez: una de 8192×8192 ocupa 256 MB.
    for tanda in hojas.chunks(4) {
        let v: Vec<Vec<Res<(Vec<u8>, bool)>>> = tanda.par_iter().map(|((c, f), ps)| {
            let h = imagen(g, n, cerca, c).and_then(|h| Ok(match f { Some(f) => h.con_alfa(&imagen(g, n, cerca, f)?), None => h }));
            ps.par_iter().map(|p| {
                let h = h.as_ref().map_err(Clone::clone)?;
                protegido(|| sprites::recortar(&p.sprite, &p.trozo, h).and_then(|i| Ok((png(i.ancho, i.alto, &i.rgba)?, i.dudosa))))
            }).collect()
        }).collect();
        for (p, r) in tanda.iter().flat_map(|x| &x.1).zip(v.into_iter().flatten()) {
            match r {
                Ok((datos, dudosa)) => {
                    if dudosa { *fallos.entry("en su atlas está girado un cuarto de vuelta, y nada confirma en qué sentido: puede salir cabeza abajo".into()).or_default() += 1 }
                    let ruta = format!("{}.png", p.tronco);
                    filas[p.fila].1.clone_from(&ruta);
                    salida(Extraido { ruta, datos });
                }
                Err(e) => *fallos.entry(e).or_default() += 1,
            }
        }
    }
    fallos
}
fn traer(g: &Grupo, d: &Datos) -> Res<Vec<u8>> {
    match d {
        Datos::Aqui(b) => Ok(b.to_vec()),
        Datos::Fuera { ruta, pos, largo } => (g.trozo)(hoja(ruta), *pos, *largo).ok_or_else(|| format!("no está {} o le faltan datos", hoja(ruta))),
    }
}
fn objeto(g: &Grupo, a: &str, l: &Lista, o: &Objeto, n: &Nombres) -> Hecho {
    let clase = clases::nombre_clase(o.clase);
    let ruta = n.rutas.get(&(hoja(a).to_lowercase(), o.id)).cloned().unwrap_or_default();
    let mut h = Hecho { linea: String::new(), archivos: vec![], nombre: String::new(), carpeta: nombre_seguro(&clase), nota: None, sprite: None };
    // Los que solo relacionan mallas y materiales ya se han usado: son miles y no dicen nada más.
    let leido = if matches!(o.clase, 23 | 137) && l.descrito(o).is_none() { None } else { l.con_arbol(o) };
    let mut nombre = String::new();
    let aspecto = n.aspectos.get(&(hoja(a).to_lowercase(), o.id));
    let r = protegido(|| contenido(g, l, o, &leido, &ruta, aspecto, &mut nombre, &mut h.archivos));
    if let Err(e) = r {
        h.nota = Some((clase.clone(), e));
    }
    if o.clase == 213 && let Some(Ok((v, crudos))) = &leido {
        match protegido(|| sprites::leer(&Campos { v, crudos }, formas::revision(&l.s.version), l.s.grande)) {
            Ok(x) => h.sprite = Some(x),
            Err(e) => h.nota = Some((clase.clone(), e)),
        }
    }
    if nombre.is_empty() && let Some(Ok((v, _))) = &leido {
        nombre = v["m_Name"].as_str().unwrap_or_default().into();
    }
    match leido {
        Some(Ok((v, crudos))) => {
            let aparte = h.archivos.is_empty() && h.sprite.is_none();
            volcar(v, &crudos, aparte, &mut h.archivos);
        }
        Some(Err(e)) => h.nota = Some((clase.clone(), e)),
        None => {}
    }
    // Un MonoBehaviour se conoce por su guion.
    let mut guion = String::new();
    if o.clase == 114 {
        let k = l.s.tipos.get(o.tipo).map_or(-1, |t| t.guion);
        let r = usize::try_from(k).ok().and_then(|k| l.s.guiones.get(k)).copied();
        guion = r.and_then(|r| destino(l.s, a, r)).and_then(|c| n.guiones.get(&c)).cloned().unwrap_or_default();
        if !guion.is_empty() {
            h.carpeta = format!("MonoBehaviour/{}", nombre_seguro(&guion));
        }
    }
    if o.clase == 115 {
        guion = n.guiones.get(&(hoja(a).to_lowercase(), o.id)).cloned().unwrap_or_default();
    }
    h.nombre = if nombre.is_empty() { o.id.to_string() } else { nombre_seguro(&nombre) };
    h.linea = format!("{},{},{},{},", csv(&clase), csv(&guion), csv(&nombre), csv(&ruta));
    h
}
/// Los bloques de bytes largos van aparte; los cortos, en hexadecimal dentro del JSON.
fn volcar(mut v: serde_json::Value, crudos: &[&[u8]], aparte: bool, archivos: &mut Vec<(String, Vec<u8>)>) {
    fn cambiar(v: &mut serde_json::Value, crudos: &[&[u8]], aparte: bool, sueltos: &mut Vec<(String, Vec<u8>)>) {
        match v {
            serde_json::Value::Object(m) => {
                if let Some(k) = m.get(arbol::CRUDO).and_then(|x| x.as_u64()) {
                    let b = crudos.get(k as usize).copied().unwrap_or_default();
                    if b.len() <= 256 {
                        *v = serde_json::json!({ "hex": hex(b) });
                    } else {
                        // Si su contenido ya salió en formato propio, basta con decir cuánto ocupaba.
                        let ext = format!(".{}.bin", sueltos.len());
                        *v = if aparte { serde_json::json!({ "archivo": ext, "bytes": b.len() }) } else { serde_json::json!({ "bytes": b.len() }) };
                        if aparte { sueltos.push((ext, b.to_vec())) }
                    }
                } else {
                    m.values_mut().for_each(|x| cambiar(x, crudos, aparte, sueltos));
                }
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(|x| cambiar(x, crudos, aparte, sueltos)),
            _ => {}
        }
    }
    let mut sueltos = vec![];
    cambiar(&mut v, crudos, aparte, &mut sueltos);
    archivos.push((".json".into(), serde_json::to_vec_pretty(&v).unwrap_or_default()));
    archivos.extend(sueltos);
}
fn contenido(g: &Grupo, l: &Lista, o: &Objeto, leido: &Option<Res<Leido>>, ruta: &str, aspecto: Option<&material::Aspecto>, nombre: &mut String, archivos: &mut Vec<(String, Vec<u8>)>) -> Res<()> {
    let campos = match leido {
        Some(Ok((v, crudos))) => Some(Campos { v, crudos }),
        Some(Err(_)) => return Ok(()),
        None => None,
    };
    let traer = |d: &Datos| traer(g, d);
    let ext_original = hoja(ruta).rsplit_once('.').map(|x| format!(".{}", x.1)).filter(|e| e.len() <= 12);
    let lector = l.lector(o);
    match o.clase {
        49 => {
            let (n, d) = match &campos {
                Some(c) => (c.txt("m_Name"), match c.v["m_Script"].as_str() { Some(_) => crudo_de_texto(lector)?, None => return Err("texto sin contenido".into()) }),
                None => clases::texto(lector)?,
            };
            *nombre = n;
            // Un nombre que ya trae su extensión la conserva.
            let ext = if nombre.contains('.') { String::new() } else { ext_original.unwrap_or_else(|| if std::str::from_utf8(d).is_ok() { ".txt" } else { ".bytes" }.into()) };
            archivos.push((ext, d.to_vec()));
        }
        28 => {
            let t = match &campos { Some(c) => c.textura()?, None => clases::textura(lector, l.v, l.s.version.contains('c'))? };
            nombre.clone_from(&t.nombre);
            if t.ancho == 0 || t.alto == 0 {
                return Ok(());
            }
            let d = traer(&t.datos)?;
            if l.s.plataforma == 11 {
                return Err("textura de Xbox 360: orden de bytes propio, sin conversión".into());
            }
            archivos.push((".png".into(), png(t.ancho, t.alto, &clases::decodificar(&t, &d)?)?));
        }
        89 | 117 | 187 => {
            let c = campos.as_ref().ok_or(SIN_CAMPOS)?;
            let t = c.textura()?;
            nombre.clone_from(&t.nombre);
            if t.ancho == 0 || t.alto == 0 { return Ok(()) }
            let n = if o.clase == 89 { 6 } else { us(c.num("m_Depth")?)? };
            // Desde 2019 el formato se dice con otra numeración, la de los formatos gráficos.
            let t = if o.clase != 89 && l.v >= (2019, 1) { clases::Textura { formato: clases::de_grafico(t.formato)?, ..t } } else { t };
            let d = traer(&t.datos)?;
            for (k, i) in clases::capas(&t, &d, n, o.clase == 117)?.iter().enumerate() {
                let cual = if o.clase == 89 { ["derecha", "izquierda", "arriba", "abajo", "delante", "detras"][k].to_string() } else { format!("{k:03}") };
                archivos.push((format!(".{cual}.png"), png(t.ancho, t.alto, i)?));
            }
        }
        83 => {
            let s = match &campos { Some(c) => c.sonido()?, None => clases::sonido(lector, l.v)? };
            nombre.clone_from(&s.nombre);
            let d = traer(&s.datos)?;
            match clases::fsb(&d) {
                Ok((e, d)) => archivos.push((format!(".{e}"), d)),
                Err(e) => {
                    archivos.push((if d.starts_with(b"FSB5") { ".fsb" } else { ".bin" }.into(), d));
                    return Err(e);
                }
            }
        }
        43 => {
            let c = campos.as_ref().ok_or(SIN_CAMPOS)?;
            *nombre = c.txt("m_Name");
            let fuera = c.aparte().map(|d| traer(&d)).transpose()?;
            let m: Vec<Option<&str>> = aspecto.map_or(vec![], |x| x.partes.iter().map(|p| p.as_ref().map(|p| &p.1[..])).collect());
            if let Some(t) = malla::obj(c, fuera.as_deref(), formas::revision(&l.s.version), l.s.grande, &m)? {
                archivos.push((".obj".into(), t.into_bytes()));
            }
        }
        128 => {
            let c = campos.as_ref().ok_or(SIN_CAMPOS)?;
            *nombre = c.txt("m_Name");
            if let Some(d) = c.fuente().filter(|d| !d.is_empty()) {
                archivos.push((if d.starts_with(b"OTTO") { ".otf" } else { ".ttf" }.into(), d));
            }
        }
        329 => {
            let s = campos.as_ref().ok_or(SIN_CAMPOS)?.video()?;
            nombre.clone_from(&s.nombre);
            archivos.push((ext_original.unwrap_or(".mp4".into()), traer(&s.datos)?));
        }
        115 | 142 | 147 => {}
        // Con el nombre basta para el catálogo.
        1 => *nombre = if campos.is_none() { clases::nombre_objeto(lector).unwrap_or_default() } else { String::new() },
        _ if campos.is_none() => {
            if clases::empieza_por_nombre(o.clase) {
                *nombre = clases::primer_nombre(lector).unwrap_or_default();
            }
            return Err(SIN_CAMPOS.into());
        }
        _ => {}
    }
    Ok(())
}
/// El contenido de un TextAsset puede no ser UTF-8: se toma en bruto.
fn crudo_de_texto<'a>(l: Lector<'a>) -> Res<&'a [u8]> {
    clases::texto(l).map(|x| x.1)
}

/// Extrae un AssetBundle.
pub fn paquete(ruta: &str, b: &[u8], fuera: &(dyn Fn(&str, u64, u64) -> Option<Vec<u8>> + Sync), inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
    let p = paquete::abrir(b)?;
    let dato = |n: &str| p.nodos.iter().find(|x| x.0 == n || hoja(&x.0) == n).map(|x| &p.datos[x.1.clone()]);
    let mut series = vec![];
    let base = format!("{}/", ruta_segura(ruta));
    for (n, r) in &p.nodos {
        let d = &p.datos[r.clone()];
        if serie::es(d) {
            series.push(n.clone());
        } else if !n.ends_with(".resS") && !n.ends_with(".resource") {
            salida(Extraido { ruta: format!("{base}{}", ruta_segura(n)), datos: d.to_vec() });
        }
    }
    let g = Grupo {
        series,
        vecinos: vec![],
        leer: &|n| dato(n).map(|d| Arc::new(d.to_vec())),
        // En Android, el sonido y el vídeo van al lado del paquete, sin comprimir.
        trozo: &|n, i, k| match dato(n) {
            Some(d) => tramo(d, usize::try_from(i).ok()?, usize::try_from(k).ok()?).ok().map(<[u8]>::to_vec),
            None => fuera(n, i, k),
        },
        base,
    };
    grupo(&g, inf, salida);
    Ok(())
}

fn al_lado(a: &dyn Arbol, carpeta: &str, n: &str, i: u64, k: u64) -> Option<Vec<u8>> {
    let r = format!("{carpeta}{n}");
    if i.checked_add(k)? > a.largo(&r) || k > TOPE as u64 {
        return None;
    }
    Some(a.trozo(&r, i, k as usize)).filter(|v| v.len() as u64 == k)
}
/// Los vecinos que hacen falta para entender un archivo suelto: el índice de nombres y los que cita él o los que cita.
fn citados(a: &dyn Arbol, series: &[String], inf: &mut Informe) -> Vec<String> {
    /// Cada uno se lee entero.
    const MAX_CITADOS: usize = 32;
    if a.vecinos().is_empty() && a.rutas().len() != 1 { return vec![] }
    let hay: HashMap<String, &String> = a.vecinos().iter().rev().map(|r| (hoja(r).to_lowercase(), r)).collect();
    let externos = |r: &str| a.leer(r).and_then(|b| serie::abrir(&b).ok()).map_or(vec![], |s| s.externos);
    let mut cola: Vec<String> = ["globalgamemanagers", "maindata"].iter().filter_map(|n| hay.get(*n)).map(|r| r.to_string()).collect();
    let mut faltan = vec![];
    // Qué material lleva cada malla lo dicen las escenas, que citan a los recursos y no al revés.
    let escenas: Vec<String> = a.vecinos().iter().filter(|r| r.strip_prefix("level").is_some_and(|n| n.bytes().all(|c| c.is_ascii_digit()))).take(MAX_CITADOS / 2).cloned().collect();
    for r in series {
        for e in externos(r) {
            let h = hoja(&e).to_lowercase();
            match hay.get(&h) {
                Some(r) => cola.push(r.to_string()),
                // Los recursos del propio motor no son del juego.
                None if ["unity default resources", "unity_builtin_extra", "unity editor resources"].contains(&&*h) || series.iter().any(|s| hoja(s).eq_ignore_ascii_case(&h)) => {}
                None => faltan.push(hoja(&e).to_string()),
            }
        }
    }
    if !faltan.is_empty() {
        inf.nota(format!("faltan archivos que cita y que deberían estar en su misma carpeta: {}", faltan.join(", ")));
    }
    cola.extend(escenas);
    let mut o: Vec<String> = vec![];
    while !cola.is_empty() && o.len() < MAX_CITADOS {
        let r = cola.remove(0);
        if o.contains(&r) || series.contains(&r) { continue }
        cola.extend(externos(&r).iter().filter_map(|e| hay.get(&hoja(e).to_lowercase())).map(|r| r.to_string()));
        o.push(r);
    }
    o
}
/// ¿Es un archivo de objetos o un paquete de Unity? Basta con su comienzo.
pub fn es(b: &[u8]) -> bool {
    paquete::es(b) || parece_serie(&b[..b.len().min(64)], b.len() as u64)
}

/// Todos los contenedores de Unity de la carpeta.
pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    codigo(a, inf, salida);
    // Cada carpeta de datos es un grupo.
    let mut carpetas: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut paquetes = vec![];
    for r in a.rutas() {
        let c = a.trozo(r, 0, 64);
        if paquete::es(&c) {
            paquetes.push(r.clone());
        } else if parece_serie(&c, a.largo(r)) {
            let d = r.rsplit_once('/').map_or("", |x| x.0);
            let d = d.strip_suffix("/Resources").or(d.strip_suffix("Resources")).unwrap_or(d);
            carpetas.entry(d.into()).or_default().push(r.clone());
        }
    }
    for (d, series) in carpetas {
        let p = if d.is_empty() { String::new() } else { d + "/" };
        let trozo = |n: &str, i: u64, k: u64| al_lado(a, &p, n, i, k);
        let vecinos = citados(a, &series, inf);
        grupo(&Grupo { series, vecinos, leer: &|n| a.leer(n), trozo: &trozo, base: String::new() }, inf, salida);
    }
    for r in paquetes {
        let e = a.leer(&r).ok_or("no se pudo leer".to_string()).and_then(|b| {
            let p = r.rsplit_once('/').map_or(String::new(), |x| format!("{}/", x.0));
            paquete(&r, &b, &|n, i, k| al_lado(a, &p, n, i, k), inf, salida)
        });
        if let Err(e) = e {
            inf.nota(format!("{r}: {e}"));
        }
    }
}
/// Código del juego: con IL2CPP, sus declaraciones y direcciones; con Mono, dónde están los ensamblados.
fn codigo(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut metadatos = vec![];
    let mut binarios = vec![];
    let mut ensamblados = 0;
    for r in a.rutas() {
        match hoja(r).to_lowercase().as_str() {
            "global-metadata.dat" => metadatos.push(r),
            "gameassembly.dll" | "gameassembly.so" | "gameassembly.dylib" | "libil2cpp.so" => binarios.push(r),
            n if n.ends_with(".dll") && r.contains("Managed/") => ensamblados += 1,
            _ => {}
        }
    }
    if ensamblados > 0 && metadatos.is_empty() {
        inf.nota(format!("Unity con Mono: {ensamblados} ensamblados de .NET en Managed, que decompila lev-dotnet"));
    }
    for m in &metadatos {
        if binarios.is_empty() {
            inf.nota(format!("{m}: no está el ejecutable de IL2CPP que le corresponde"));
        }
        // Un juego puede traer el mismo código para varios procesadores.
        for b in &binarios {
            let r = protegido(|| {
                let (dm, db) = (a.leer(m).ok_or("no se pudo leer")?, a.leer(b).ok_or("no se pudo leer")?);
                let md = il2cpp::Metadatos::abrir(dm.to_vec())?;
                il2cpp::Programa::nuevo(md, binario::Binario::abrir(&db)?)
            });
            let p = match r {
                Ok(p) => p,
                Err(e) => {
                    inf.nota(format!("{b} con {m}: {e}"));
                    continue;
                }
            };
            let base = format!("{}/il2cpp/", ruta_segura(b));
            for (k, i) in p.imagenes.iter().enumerate() {
                salida(Extraido { ruta: format!("{base}{}.cs", nombre_seguro(&i.nombre)), datos: p.declaraciones(k).into_bytes() });
            }
            let mut t = String::from("direccion,imagen,tipo,firma\n");
            for x in p.metodos() {
                t += &format!("{:#x},{},{},{}\n", x.direccion, csv(&x.imagen), csv(&x.tipo), csv(&x.firma));
            }
            salida(Extraido { ruta: format!("{base}metodos.csv"), datos: t.into_bytes() });
            let mut t = String::from("indice,texto\n");
            for (k, x) in p.md.literales().iter().enumerate() {
                t += &format!("{k},{}\n", csv(x));
            }
            salida(Extraido { ruta: format!("{base}literales.csv"), datos: t.into_bytes() });
        }
    }
}
/// Solo con el principio del archivo y su tamaño.
pub fn parece_serie(c: &[u8], largo: u64) -> bool {
    let be = |i: usize| c.get(i..i + 4).map_or(0, |x| u32::from_be_bytes([x[0], x[1], x[2], x[3]])) as u64;
    match be(8) {
        9..=21 => be(4) == largo && c.get(16).is_some_and(|x| *x < 2) && c.get(20).is_some_and(u8::is_ascii_digit),
        22..=30 => be(24) << 32 | be(28) == largo && c.get(48).is_some_and(u8::is_ascii_digit),
        _ => false,
    }
}
