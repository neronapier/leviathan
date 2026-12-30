//! Unreal Engine 4 y 5: archivos .pak, contenedores IoStore y paquetes, con el código de sus Blueprints.
#[cfg(not(feature = "libre"))]
mod bink;
/// La edición libre reconoce el sonido Bink Audio, pero no lo convierte.
#[cfg(feature = "libre")]
mod bink {
    pub fn wav(propio: &[u8], _: impl FnOnce() -> Option<Vec<u8>>) -> Option<crate::util::Res<Vec<u8>>> {
        memchr::memmem::find(propio, b"ABEU").map(|_| Err("Bink Audio, que la edición libre de Leviathan no convierte (la normal sí): queda el original".into()))
    }
}
pub mod blueprint;
mod flujo;
pub mod iostore;
mod kismet;
pub mod malla;
mod material;
pub mod pak;
pub mod paquete;
mod propiedades;
mod recursos;
pub mod suelto;
pub mod superficie;
pub use pak::pie;

use crate::util::*;
use crate::{Arbol, Extraido, Informe, gltf};
use iostore::{Almacen, Clase};
use paquete::{Global, Paquete};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{Arc, Mutex};

static HILOS: lev_comun::Hilos = lev_comun::Hilos::con_pila(32 << 20);

/// Lo que se va sabiendo de todos los paquetes, para contarlo una sola vez.
#[derive(Default)]
struct Cuenta {
    paquetes: usize,
    funciones: usize,
    fallos: Vec<String>,
    sin_esquema: usize,
    /// Motivo y cuántas veces.
    avisos: BTreeMap<String, usize>,
    /// Paquete, clase principal, exportaciones y bytes.
    lista: Vec<(String, String, usize, usize)>,
}
impl Cuenta {
    fn junta(&mut self, x: Cuenta) {
        self.paquetes += x.paquetes;
        self.funciones += x.funciones;
        self.fallos.extend(x.fallos);
        self.sin_esquema += x.sin_esquema;
        x.avisos.into_iter().for_each(|(k, n)| *self.avisos.entry(k).or_default() += n);
        self.lista.extend(x.lista);
    }
    fn cierra(mut self, base: &str, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
        if !self.lista.is_empty() {
            self.lista.sort();
            let mut t = String::from("ruta,clase,exportaciones,bytes\n");
            self.lista.iter().for_each(|x| t += &format!("{},{},{},{}\n", csv(&x.0), csv(&x.1), x.2, x.3));
            salida(Extraido { ruta: format!("{base}paquetes.csv"), datos: t.into_bytes() });
        }
        let quien = if base.is_empty() { String::new() } else { format!("{base}: ") };
        if !self.fallos.is_empty() {
            self.fallos.sort();
            inf.nota(format!("{quien}{} de {} funciones de Blueprint no se pudieron leer: {}", self.fallos.len(), self.funciones, self.fallos.iter().take(5).cloned().collect::<Vec<_>>().join("; ")));
        }
        if self.sin_esquema > 0 {
            inf.nota(format!("{quien}{} paquetes guardan los valores de sus propiedades sin nombre ni tipo; solo el ejecutable del juego sabe cuáles son, así que no se escriben", self.sin_esquema));
        }
        for (k, n) in self.avisos {
            inf.nota(format!("{quien}{k} ({n})"));
        }
    }
}
/// Los demás paquetes, por su nombre (`/Game/Mapas/Uno`): dónde queda cada uno al extraerlo y qué material guarda.
struct Otros<'a> {
    donde: &'a (dyn Fn(&str) -> Option<String> + Sync),
    material: &'a (dyn Fn(&str) -> Option<material::Material> + Sync),
    /// ¿Es transparente del todo esa textura?
    vacia: &'a (dyn Fn(&str) -> Option<bool> + Sync),
    vistos: Mutex<HashMap<String, Option<Arc<material::Material>>>>,
    vacias: Mutex<HashMap<String, bool>>,
}
impl<'a> Otros<'a> {
    fn nuevo(donde: &'a (dyn Fn(&str) -> Option<String> + Sync), material: &'a (dyn Fn(&str) -> Option<material::Material> + Sync), vacia: &'a (dyn Fn(&str) -> Option<bool> + Sync)) -> Self {
        Otros { donde, material, vacia, vistos: Mutex::default(), vacias: Mutex::default() }
    }
    fn vacia(&self, n: &str) -> bool {
        if let Some(v) = self.vacias.lock().ok().and_then(|v| v.get(n).copied()) { return v }
        let v = protegido(|| Ok((self.vacia)(n))).ok().flatten().unwrap_or(false);
        if let Ok(mut x) = self.vacias.lock() { x.insert(n.into(), v); }
        v
    }
    fn material(&self, n: &str) -> Option<Arc<material::Material>> {
        if let Some(m) = self.vistos.lock().ok()?.get(n) { return m.clone() }
        let m = protegido(|| Ok((self.material)(n))).ok().flatten().map(Arc::new);
        self.vistos.lock().ok()?.insert(n.into(), m.clone());
        m
    }
    /// Textura principal y color de un material; lo que no dice lo toma de aquellos de los que hereda.
    fn aspecto(&self, m: &material::Material) -> (Option<String>, Option<[f32; 4]>) {
        let (mut t, mut c) = (material::principal(m).map(String::from), material::color(m));
        let mut padre = m.padre.clone();
        for _ in 0..16 {
            if t.is_some() { break }
            let Some(m) = padre.take().and_then(|n| self.material(&n)) else { break };
            t = material::principal(&m).map(String::from);
            c = c.or(material::color(&m));
            padre = m.padre.clone();
        }
        (t, c)
    }
    /// Transparencia y caras de un material, con lo que hereda. `None` si algún eslabón no se sabe.
    fn superficie(&self, m: &material::Material) -> Option<superficie::Superficie> {
        let (mut s, mut padre) = (m.superficie?, m.padre.clone());
        for _ in 0..16 {
            if s.mezcla.is_some() && s.corte.is_some() && s.dos_caras.is_some() { return Some(s) }
            let m = self.material(&padre?)?;
            s = s.o(m.superficie?);
            padre = m.padre.clone();
        }
        None
    }
}
/// Una malla con sus materiales y su esqueleto, en glTF binario.
fn malla_glb(p: &Paquete, e: &paquete::Exporta, ruta: &str, vecino: recursos::Vecino, otros: &Otros, c: &mut Cuenta) -> Res<Vec<u8>> {
    let b = p.datos(e);
    let viva = p.nombre_de(e.clase) == "SkeletalMesh";
    let fuera = vecino("ubulk");
    let fuera = fuera.as_deref();
    let m = if viva { malla::con_esqueleto(b, fuera)? } else { malla::estatica(b, fuera)? };
    let huesos = if viva { malla::esqueleto(p, b).ok_or("no se reconoce su esqueleto")? } else { vec![] };
    let mut vacias = 0;
    let materiales: Vec<gltf::Material> = malla::materiales(p, e).into_iter().map(|(nombre, paquete)| {
        let m = otros.material(&paquete);
        let (t, color) = m.as_ref().map(|m| otros.aspecto(m)).unwrap_or_default();
        let mut superficie = m.and_then(|m| otros.superficie(&m));
        // Con el alfa vacío no se vería nada: esa textura no es la que da la transparencia, o no se sabe.
        if let Some(s) = &mut superficie && s.mezcla != Some(0) && t.as_ref().is_some_and(|t| otros.vacia(t)) {
            s.mezcla = None;
            vacias += 1;
        }
        let imagen = t.and_then(|t| (otros.donde)(&t)).map(|t| gltf::direccion(&relativa(ruta, &format!("{t}.png"))));
        // El color multiplicaría a la textura, y no siempre es eso lo que hace el juego.
        gltf::Material { nombre, color: color.filter(|_| imagen.is_none()), imagen, superficie }
    }).collect();
    if vacias > 0 { *c.avisos.entry("materiales con transparencia que salen opacos: el alfa de su textura está vacío".into()).or_default() += vacias }
    if materiales.iter().any(|m| m.superficie.is_none()) { *c.avisos.entry("materiales cuya transparencia y caras no se saben: el modelo sale opaco y se ve por los dos lados".into()).or_default() += 1 }
    if m.partes.iter().any(|p| p.material >= materiales.len()) { *c.avisos.entry("mallas con alguna parte sin saber su material".into()).or_default() += 1 }
    let nanite = !viva && malla::nanite(b, m.puntos.len());
    if nanite { *c.avisos.entry("mallas con Nanite, de las que sale la malla de reserva, con menos detalle".into()).or_default() += 1 }
    gltf::glb(&e.nombre, &m, &huesos, &materiales, if nanite { "Malla de reserva: la original usa Nanite y tiene más detalle" } else { "" }).ok_or_else(|| "sus huesos no cuadran".into())
}
/// Todo lo que se puede escribir de un paquete. `ruta` es la suya, ya segura.
fn convierte(p: &Paquete, ruta: &str, vecino: recursos::Vecino, otros: &Otros, c: &mut Cuenta) -> Vec<Extraido> {
    let mut v = vec![];
    c.paquetes += 1;
    let principal = p.exporta.iter().filter(|e| e.fuera == 0).max_by_key(|e| {
        // La clase de un Blueprint dice más que su objeto por omisión.
        (p.nombre_de(e.clase).ends_with("GeneratedClass"), e.largo)
    });
    c.lista.push((ruta.into(), principal.map_or("", |e| p.nombre_de(e.clase)).into(), p.exporta.len(), p.b.len()));
    let mut r = blueprint::Recuento::default();
    if let Some(t) = blueprint::texto(p, &mut r) {
        v.push(Extraido { ruta: format!("{ruta}.blueprint.txt"), datos: t.into_bytes() });
    }
    c.funciones += r.total;
    c.fallos.extend(r.fallos);
    let varias = p.exporta.iter().filter(|e| p.nombre_de(e.clase).ends_with("Texture2D")).count() > 1;
    let mut props = serde_json::Map::new();
    let mut sin = p.sin_esquema;
    for (i, e) in p.exporta.iter().enumerate() {
        let k = p.nombre_de(e.clase);
        if k.ends_with("Texture2D") {
            match protegido(|| recursos::textura(p, e, vecino)) {
                Ok(datos) => v.push(Extraido { ruta: if varias { format!("{ruta}.{}.png", nombre_seguro(&e.nombre)) } else { format!("{ruta}.png") }, datos }),
                Err(x) if p.cocinado => *c.avisos.entry(format!("texturas sin convertir: {x}")).or_default() += 1,
                Err(_) => *c.avisos.entry("texturas del editor, que guardan la imagen original de otra forma, sin convertir".into()).or_default() += 1,
            }
        } else if k == "SoundWave" {
            match recursos::ogg(p.datos(e)).or_else(|| recursos::ogg(&vecino("ubulk")?)) {
                Some(datos) => v.push(Extraido { ruta: format!("{ruta}.ogg"), datos }),
                None => match bink::wav(p.datos(e), || vecino("ubulk")) {
                    Some(Ok(datos)) => v.push(Extraido { ruta: format!("{ruta}.wav"), datos }),
                    Some(Err(x)) => *c.avisos.entry(format!("sonidos sin convertir: {x}")).or_default() += 1,
                    None => *c.avisos.entry("sonidos sin convertir: su códec (ADPCM, Opus u otro) no está admitido o van por partes".into()).or_default() += 1,
                },
            }
        } else if matches!(k, "StaticMesh" | "SkeletalMesh") {
            match protegido(|| malla_glb(p, e, ruta, vecino, otros, c)) {
                Ok(datos) => v.push(Extraido { ruta: format!("{ruta}.glb"), datos }),
                Err(x) if p.cocinado => *c.avisos.entry(format!("mallas sin convertir: {x}")).or_default() += 1,
                Err(_) => *c.avisos.entry("mallas del editor, que guardan la original de otra forma, sin convertir".into()).or_default() += 1,
            }
        } else if material::es(k) && e.fuera == 0 && let Some(m) = material::leer(p, false) {
            let (t, color) = otros.aspecto(&m);
            let texturas: Vec<_> = m.texturas.iter().map(|x| serde_json::json!({ "parametro": x.0, "textura": x.1 })).collect();
            let j = serde_json::json!({ "hereda_de": m.padre, "principal": t, "color": color, "texturas": texturas });
            v.push(Extraido { ruta: format!("{ruta}.material.json"), datos: serde_json::to_vec_pretty(&j).unwrap_or_default() });
        } else if k == "StringTable" && let Some(t) = recursos::tabla_textos(p, e) {
            v.push(Extraido { ruta: format!("{ruta}.textos.csv"), datos: t.into_bytes() });
        }
        // Las funciones y las clases van en el pseudocódigo.
        if !p.sin_esquema && !matches!(k, "Function" | "Package") && !k.ends_with("Property") && p.exporta.len() < 20_000 {
            match protegido(|| propiedades::exportacion(p, e)) {
                Ok(serde_json::Value::Object(m)) if m.is_empty() => {}
                Ok(m) => { props.insert(format!("{} {}", i + 1, e.nombre), serde_json::json!({ "clase": k, "en": p.nombre_de(e.fuera), "propiedades": m })); }
                // Los juegos preparados para jugar no siempre avisan de que van sin nombres.
                Err(_) if p.cocinado => sin = true,
                Err(x) => *c.avisos.entry(format!("propiedades sin leer: {x}")).or_default() += 1,
            }
        }
    }
    c.sin_esquema += (sin && !p.exporta.is_empty()) as usize;
    if !props.is_empty() && let Ok(t) = serde_json::to_vec_pretty(&props) {
        v.push(Extraido { ruta: format!("{ruta}.propiedades.json"), datos: t });
    }
    v
}
fn es_paquete(r: &str) -> bool {
    r.ends_with(".uasset") || r.ends_with(".umap")
}
/// Nombre con el que el juego cita un paquete, según su ruta.
fn citado(ruta: &str) -> Option<String> {
    let (antes, r) = ruta.rsplit_once('.')?.0.rsplit_once("/Content/").or_else(|| Some(("", ruta.rsplit_once('.')?.0.strip_prefix("Content/")?)))?;
    let raiz = antes.rsplit('/').next()?;
    let raiz = if raiz == "Engine" || format!("/{antes}").contains("/Plugins/") { raiz } else { "Game" };
    Some(format!("/{raiz}/{r}").to_lowercase())
}
/// Convierte una lista de paquetes clásicos en paralelo; `lee` da cualquier archivo del mismo sitio.
fn clasicos(rutas: &[String], lee: &(dyn Fn(&str) -> Option<Res<Vec<u8>>> + Sync), base: &str, conocida: bool, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut c = Cuenta::default();
    let en: HashMap<String, &String> = rutas.iter().filter_map(|r| Some((citado(r)?, r))).collect();
    let entero = |r: &str| -> Res<Vec<u8>> {
        let mut b = lee(r).ok_or("no está")??;
        // Los juegos parten cada paquete en cabecera y contenido.
        if let Some(x) = lee(&format!("{}.uexp", r.rsplit_once('.').map_or(r, |x| x.0))) { b.extend(x?) }
        Ok(b)
    };
    let donde = |n: &str| en.get(&n.to_lowercase()).map(|r| format!("{base}{}", ruta_segura(r)));
    let del = |n: &str| { let r = en.get(&n.to_lowercase())?; material::leer(&paquete::clasico(&entero(r).ok()?, r).ok()?, conocida) };
    let vacia = |n: &str| { let r = en.get(&n.to_lowercase())?; recursos::alfa_vacio(&paquete::clasico(&entero(r).ok()?, r).ok()?) };
    let otros = Otros::nuevo(&donde, &del, &vacia);
    for t in rutas.chunks(32) {
        let h: Vec<Res<(Vec<Extraido>, Cuenta)>> = HILOS.ejecutar(|| t.par_iter().map(|r| protegido(|| {
            let madre = r.rsplit_once('.').map_or(&**r, |x| x.0);
            let b = entero(r)?;
            let ruta = format!("{base}{}", ruta_segura(r));
            let mut c = Cuenta::default();
            let p = paquete::clasico(&b, r)?;
            let v = convierte(&p, &ruta, &|e| lee(&format!("{madre}.{e}"))?.ok(), &otros, &mut c);
            Ok((v, c))
        }).map_err(|e| format!("{r}: {e}"))).collect()).unwrap_or_default();
        for x in h {
            match x {
                Ok((v, x)) => { v.into_iter().for_each(&mut *salida); c.junta(x); }
                Err(e) => { let e = e.rsplit_once(": ").map_or(&*e, |x| x.1).to_string(); *c.avisos.entry(format!("paquetes sin abrir: {e}")).or_default() += 1; }
            }
        }
    }
    c.cierra(base, inf, salida);
}
/// A la edición libre le faltan a la vez todos los archivos con Oodle de un contenedor: se dice una vez, con cuántos son.
#[derive(Default)]
struct SinOodle(usize);
impl SinOodle {
    fn es(&mut self, e: &str) -> bool {
        let si = cfg!(feature = "libre") && e.ends_with(iostore::SIN_OODLE);
        self.0 += si as usize;
        si
    }
    fn cierra(&self, r: &str, inf: &mut Informe) {
        if self.0 > 0 {
            inf.nota(format!("{r}: {} archivos sin extraer: {}", self.0, iostore::SIN_OODLE));
        }
    }
}
fn paks(a: &dyn Arbol, pasa: Pasa, conocida: bool, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    for r in a.rutas().iter().filter(|r| r.to_lowercase().ends_with(".pak")) {
        let Some(p) = pak::pie(a, r) else { continue };
        let v = match p.indice(a, r) {
            Ok(v) => v,
            Err(e) => {
                inf.falla(r, &e);
                continue;
            }
        };
        let cifradas = v.iter().filter(|e| e.cifrada).count();
        let mut abre = false;
        if cifradas > 0 {
            match p.comprueba(a, r, &v) {
                Ok(segura) => {
                    abre = true;
                    if !segura { inf.nota(format!("{r}: {cifradas} archivos descifrados sin poder comprobar que la clave sea esa: si no se entienden, no lo es")) }
                }
                Err(e) => inf.cifrados(r, cifradas, &e),
            }
        }
        let cerrada = |e: &pak::Entrada| e.cifrada && !abre;
        let base = format!("{}/", ruta_segura(r));
        let mut t = String::from("ruta,bytes,compresion,cifrado\n");
        for e in &v {
            t += &format!("{},{},{},{}\n", csv(&e.ruta), e.largo, if e.metodo == 0 { "" } else { p.metodo(e.metodo) }, if e.cifrada { "sí" } else { "no" });
        }
        salida(Extraido { ruta: format!("{base}indice.csv"), datos: t.into_bytes() });
        let v: Vec<_> = v.into_iter().filter(|e| pasa(&e.ruta)).collect();
        let utoc = format!("{}.utoc", r.rsplit_once('.').map_or(&**r, |x| x.0));
        if a.vecinos().contains(&utoc) && iostore::es(&a.trozo(&utoc, 0, 16)) {
            inf.nota(format!("{r}: los paquetes del juego están aparte, en {utoc}: ábrelo también para verlos"));
        }
        let mut oodle = SinOodle::default();
        for t in lotes(&v, |e| e.largo) {
            let h: Vec<_> = t.par_iter().filter(|e| !cerrada(e)).map(|e| (&e.ruta, protegido(|| p.contenido(a, r, e)))).collect();
            for (n, d) in h {
                match d {
                    Ok(datos) => {
                        let ruta = format!("{base}{}", ruta_segura(n));
                        if n.ends_with(".locres") {
                            traduccion(&ruta, &datos, inf, salida);
                        }
                        salida(Extraido { ruta, datos })
                    }
                    Err(e) if oodle.es(&e) => {}
                    Err(e) => inf.nota(format!("{base}{n}: {e}")),
                }
            }
        }
        oodle.cierra(r, inf);
        let en: HashMap<&str, usize> = v.iter().enumerate().filter(|e| !cerrada(e.1)).map(|(i, e)| (&*e.ruta, i)).collect();
        let rutas: Vec<String> = v.iter().filter(|e| !cerrada(e) && es_paquete(&e.ruta)).map(|e| e.ruta.clone()).collect();
        clasicos(&rutas, &|n| en.get(n).map(|i| protegido(|| p.contenido(a, r, &v[*i]))), &base, conocida, inf, salida);
    }
}
fn traduccion(ruta: &str, b: &[u8], inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    match protegido(|| recursos::locres(b)) {
        Ok(t) => salida(Extraido { ruta: format!("{ruta}.csv"), datos: t.into_bytes() }),
        Err(e) => inf.nota(format!("{ruta}: {e}")),
    }
}
fn almacenes(a: &dyn Arbol, pasa: Pasa, conocida: bool, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let mut v = vec![];
    for r in a.rutas().iter().filter(|r| r.to_lowercase().ends_with(".utoc") && iostore::es(&a.trozo(r, 0, 16))) {
        match protegido(|| Almacen::abrir(a, r)) {
            Ok(Almacen { cerrado: Some(e), .. }) => inf.falla(r, &e),
            Ok(x) if x.cifrado && !x.segura => {
                inf.nota(format!("{r}: descifrado sin poder comprobar que la clave sea esa: si no se entiende, no lo es"));
                v.push((r, x));
            }
            Ok(x) => v.push((r, x)),
            Err(e) => inf.nota(format!("{r}: {e}")),
        }
    }
    // De un contenedor suelto solo se entrega lo suyo; los de al lado dan los nombres del motor y de lo que importa.
    let mut cerca = vec![];
    if !v.is_empty() {
        for r in a.vecinos().iter().filter(|r| r.to_lowercase().ends_with(".utoc") && iostore::es(&a.trozo(r, 0, 16))) {
            if let Ok(x) = protegido(|| Almacen::abrir(a, r)) && x.cerrado.is_none() { cerca.push((r, x)) }
        }
    }
    // Primero los nombres del motor y qué importa cada paquete; después, qué ofrece cada uno.
    let mut g = Global::default();
    for (r, x) in v.iter().chain(&cerca) {
        for t in x.trozos.iter().filter(|t| matches!(t.clase, Clase::Guiones | Clase::Cabecera)) {
            let e = protegido(|| {
                let b = x.leer(a, t)?;
                if t.clase == Clase::Guiones { g.guiones.extend(iostore::guiones(&b)?) } else { g.importan.extend(paquete::cabecera(&b)?) }
                Ok(())
            });
            if let Err(e) = e {
                inf.nota(format!("{r}: nombres sin leer: {e}"));
            }
        }
    }
    if !v.is_empty() && g.guiones.is_empty() {
        inf.nota("falta global.utoc o no se pudo leer: las clases y funciones del motor salen con su número");
    }
    let g0 = &g;
    // De los contenedores de al lado, que pueden ser enormes, solo lo que hace falta.
    let citados: HashSet<u64> = if cerca.is_empty() { HashSet::new() } else {
        v.iter().flat_map(|x| &x.1.trozos).filter(|t| t.clase == Clase::Paquete).filter_map(|t| g0.importan.get(&t.id)).flatten().copied().collect()
    };
    let todos = v.iter().map(|x| (x, true)).chain(cerca.iter().map(|x| (x, false)));
    let ofrecen: Vec<_> = todos.flat_map(|((_, x), propio)| x.trozos.par_iter().filter(|t| t.clase == Clase::Paquete && (propio || citados.contains(&t.id))).filter_map(|t| protegido(|| {
        let b = x.leer(a, t)?;
        let (p, m) = paquete::nuevo(&b, t.id, x.version, g0)?;
        Ok((t.id, (p.nombre.clone(), m)))
    }).ok()).collect::<Vec<_>>()).collect();
    g.paquetes.extend(ofrecen);
    // Cada paquete por su nombre, para enlazar mallas, materiales y texturas aunque estén en contenedores distintos.
    let en: HashMap<String, (&str, &Almacen, &iostore::Trozo, bool)> = v.iter().map(|x| (x, true)).chain(cerca.iter().map(|x| (x, false)))
        .flat_map(|((r, x), propio)| x.trozos.iter().filter(|t| t.clase == Clase::Paquete).map(move |t| (&***r, x, t, propio)))
        .filter_map(|x| Some((g.paquetes.get(&x.2.id)?.0.to_lowercase(), x))).collect();
    let donde = |n: &str| en.get(&n.to_lowercase()).filter(|x| x.3 && pasa(&x.2.ruta) && !x.2.ruta.is_empty()).map(|x| format!("{}/{}", ruta_segura(x.0), ruta_segura(&x.2.ruta)));
    let del = |n: &str| { let (_, x, t, _) = en.get(&n.to_lowercase())?; material::leer(&paquete::nuevo(&x.leer(a, t).ok()?, t.id, x.version, &g).ok()?.0, conocida) };
    let vacia = |n: &str| { let (_, x, t, _) = en.get(&n.to_lowercase())?; recursos::alfa_vacio(&paquete::nuevo(&x.leer(a, t).ok()?, t.id, x.version, &g).ok()?.0) };
    let otros = Otros::nuevo(&donde, &del, &vacia);
    for (r, x) in &v {
        let base = format!("{}/", ruta_segura(r));
        let mut t = String::from("ruta,bytes\n");
        x.trozos.iter().filter(|t| !t.ruta.is_empty()).for_each(|x| t += &format!("{},{}\n", csv(&x.ruta), x.largo));
        salida(Extraido { ruta: format!("{base}indice.csv"), datos: t.into_bytes() });
        let sin_ruta = x.trozos.iter().filter(|t| t.ruta.is_empty() && matches!(t.clase, Clase::Otro)).count();
        if sin_ruta > 0 {
            inf.nota(format!("{r}: {sin_ruta} trozos sin nombre, casi siempre sombreadores ya compilados, no se extraen"));
        }
        let en: HashMap<&str, usize> = x.trozos.iter().enumerate().map(|(i, t)| (&*t.ruta, i)).collect();
        let (mut c, mut oodle) = (Cuenta::default(), SinOodle::default());
        let cuales: Vec<_> = x.trozos.iter().filter(|t| (!t.ruta.is_empty() || t.clase == Clase::Paquete) && pasa(&t.ruta)).collect();
        // Con cada paquete se leen también sus datos grandes.
        let ocupa = |t: &&iostore::Trozo| t.largo + t.ruta.rsplit_once('.').and_then(|m| en.get(&*format!("{}.ubulk", m.0))).map_or(0, |i| x.trozos[*i].largo);
        for t in lotes(&cuales, ocupa) {
            let h: Vec<(String, Res<(Vec<Extraido>, Cuenta)>)> = HILOS.ejecutar(|| t.par_iter().map(|t| {
                let ruta = format!("{base}{}", if t.ruta.is_empty() { format!("sin_nombre/{:016x}.uasset", t.id) } else { ruta_segura(&t.ruta) });
                let hecho = protegido(|| {
                    let b = x.leer(a, t)?;
                    let mut c = Cuenta::default();
                    let mut v = vec![];
                    if t.clase == Clase::Paquete {
                        let madre = t.ruta.rsplit_once('.').map_or("", |x| x.0);
                        match protegido(|| paquete::nuevo(&b, t.id, x.version, &g)) {
                            Ok((p, _)) => v = convierte(&p, &ruta, &|e| x.leer(a, &x.trozos[*en.get(&*format!("{madre}.{e}"))?]).ok(), &otros, &mut c),
                            Err(e) => *c.avisos.entry(format!("paquetes sin interpretar: {e}")).or_default() += 1,
                        }
                    }
                    v.push(Extraido { ruta: ruta.clone(), datos: b });
                    Ok((v, c))
                });
                (ruta, hecho)
            }).collect()).unwrap_or_default();
            for (ruta, h) in h {
                match h {
                    Ok((v, x)) => { v.into_iter().for_each(&mut *salida); c.junta(x); }
                    Err(e) if oodle.es(&e) => {}
                    Err(e) => inf.nota(format!("{ruta}: {e}")),
                }
            }
        }
        oodle.cierra(r, inf);
        c.cierra(&base, inf, salida);
    }
}
/// Qué archivos de los contenedores interesan, por su ruta.
type Pasa<'a> = &'a (dyn Fn(&str) -> bool + Sync);
pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    algunos(a, &|_| true, inf, salida);
}
pub fn algunos(a: &dyn Arbol, pasa: Pasa, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    let conocida = superficie::conocida(a);
    paks(a, pasa, conocida, inf, salida);
    almacenes(a, pasa, conocida, inf, salida);
    // Paquetes sueltos: juegos sin empaquetar y proyectos del editor.
    let marca = paquete::MARCA.to_le_bytes();
    let sueltos: Vec<String> = a.rutas().iter().filter(|r| es_paquete(r) && a.trozo(r, 0, 4) == marca).cloned().collect();
    if !sueltos.is_empty() {
        clasicos(&sueltos, &|r| a.leer(r).map(|b| Ok(b.to_vec())), "", conocida, inf, salida);
    }
    for r in a.rutas().iter().filter(|r| r.ends_with(".locres")) {
        if let Some(b) = a.leer(r) {
            traduccion(&ruta_segura(r), &b, inf, salida);
        }
    }
}
