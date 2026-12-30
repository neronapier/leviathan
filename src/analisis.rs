//! Flujo completo de análisis, compartido por la línea de órdenes y la ventana.
use crate::recursos::{self, Bruto, Recurso};
use rayon::prelude::*;
use crate::ficha::{self, Ficha};
use crate::identificar::{identificar_bytes, Clase};
use crate::modelo::Programa;
use crate::juegos;
use crate::motores::{self, Salida};
use crate::pegados;
use lev_juegos::{Arbol, Carpeta, ConClave, Memoria, Suelto};
use lev_paquetes::{Clave, Pega};
use crate::verificar::{Informe, Opciones};
use anyhow::{anyhow, bail, Context, Result};
use lev_comun::grafo::{Grafo, Obra};
use lev_proyecto::proyecto::Proyecto;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex, RwLock};

/// Lo que se sabe de otros análisis del mismo archivo, y lo que ha corregido el usuario.
#[derive(Default)]
pub struct Sesion {
    pub memoria: crate::memoria::Memoria,
    pub correcciones: crate::correcciones::Correcciones,
}

/// Progreso y cancelación, visibles desde otro hilo.
#[derive(Default)]
pub struct Control {
    pub cancelar: Arc<AtomicBool>,
    pub hechas: AtomicUsize,
    pub total: AtomicUsize,
    sesion: RwLock<Arc<Sesion>>,
    etapa: Mutex<String>,
    pega: Mutex<Option<Pega>>,
}
/// No se abre porque está cifrado y falta la clave, o la que se ha dado no sirve.
#[derive(Debug)]
pub struct Cerrado { pub pega: Pega, pub texto: String }
impl std::fmt::Display for Cerrado {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.texto) }
}
impl std::error::Error for Cerrado {}
impl Control {
    /// Lo que se queda cifrado, si hay algo.
    pub fn pega(&self) -> Option<Pega> { *self.pega.lock().unwrap_or_else(|e| e.into_inner()) }
    pub fn poner_pega(&self, p: Option<Pega>) {
        let mut g = self.pega.lock().unwrap_or_else(|e| e.into_inner());
        *g = (*g).max(p);
    }
    pub fn etapa(&self) -> String {
        self.etapa.lock().map(|e| e.clone()).unwrap_or_default()
    }
    pub fn fijar(&self, etapa: impl Into<String>, total: usize) -> Result<()> {
        self.comprobar()?;
        self.hechas.store(0, Relaxed);
        self.total.store(total, Relaxed);
        if let Ok(mut e) = self.etapa.lock() {
            *e = etapa.into();
        }
        Ok(())
    }
    pub fn sesion(&self) -> Arc<Sesion> {
        self.sesion.read().unwrap_or_else(|e| e.into_inner()).clone()
    }
    pub fn poner_sesion(&self, s: Sesion) {
        *self.sesion.write().unwrap_or_else(|e| e.into_inner()) = Arc::new(s);
    }
    pub fn comprobar(&self) -> Result<()> {
        if self.cancelar.load(Relaxed) {
            bail!("análisis cancelado");
        }
        Ok(())
    }
}

#[derive(Serialize, Deserialize)]
pub enum Contenido {
    /// Código máquina: C y un informe por función.
    Nativo { programa: Box<Programa>, informes: Option<Vec<Informe>>, aviso: Option<String> },
    /// Código de alto nivel recuperado de bytecode.
    Fuentes(#[serde(with = "motores::guardar")] Salida),
    /// Imágenes, audio, fuentes, bases de datos… que acompañan a los programas.
    Recursos(Vec<Recurso>),
    /// Todo lo anterior, relacionado. `programas` es la carpeta de cada unidad del proyecto y de cada programa del grafo.
    Proyecto { proyecto: Box<Proyecto>, programas: Vec<PathBuf>, grafo: Box<Grafo> },
    Fallo(String),
}

#[derive(Serialize, Deserialize)]
pub struct Documento {
    pub nombre: String,
    pub origen: PathBuf,
    pub dir: PathBuf,
    pub ficha: Ficha,
    pub contenido: Contenido,
}

fn hexa(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
pub fn sha256(b: &[u8]) -> String {
    hexa(&Sha256::digest(b))
}

/// Un programa encontrado dentro de un paquete, o el propio archivo.
struct Unidad {
    ruta: String,
    datos: Vec<u8>,
    formato: String,
    motor: Option<&'static motores::Motor>,
}
/// Paquetes dentro de paquetes que se siguen.
const NIVELES: u32 = 4;

/// Los archivos de datos de un juego se entregan enteros: en ellos importa también lo que no es programa ni recurso conocido.
fn de_datos(formato: &str) -> bool {
    matches!(formato, "MPQ" | "Mapa de Warcraft III" | "Cifrado con OpenSSL (enc)")
}
fn sin_formato(b: &[u8]) -> bool {
    identificar_bytes(b).clase == Clase::Desconocido && lev_paquetes::reconocer(b).is_none() && lev_recursos::reconocer(b).is_none()
}

/// Abre paquetes hasta encontrar programas. Lo ilegible se anota y no detiene el resto.
fn desempaquetar(ruta: String, datos: Vec<u8>, nivel: u32, us: &mut Vec<Unidad>, rs: &mut Vec<Bruto>, avisos: &mut Vec<String>, clave: Option<&Clave>, ctl: &Control) -> Result<()> {
    ctl.comprobar()?;
    let t = identificar_bytes(&datos);
    // Un APK o un JAR también son paquetes, pero su motor los entiende enteros.
    let abre = t.clase != Clase::Bytecode && nivel < NIVELES;
    if let Some(f) = lev_paquetes::reconocer(&datos).filter(|_| abre) {
        ctl.fijar(format!("Extrayendo {ruta} ({f})"), 0)?;
        match lev_paquetes::abrir_con_clave(&datos, lev_paquetes::Limites::default(), clave) {
            Ok(a) => {
                ctl.poner_pega(a.clave);
                avisos.extend(a.avisos.into_iter().map(|x| format!("{ruta}: {x}")));
                // Un ejecutable comprimido también puede llevar algo detrás.
                if a.formato == "UPX" && let Some(p) = pegados::buscar(&datos) { avisos.push(format!("{ruta}: {}", p.describir(datos.len()))) }
                drop(datos);
                for e in a.entradas {
                    if de_datos(a.formato) && sin_formato(&e.datos) {
                        rs.push(Bruto { ruta: format!("{ruta}/{}", e.ruta), datos: e.datos });
                        continue;
                    }
                    desempaquetar(format!("{ruta}/{}", e.ruta), e.datos, nivel + 1, us, rs, avisos, clave, ctl)?;
                }
                return Ok(());
            }
            // Un ejecutable con un añadido ilegible sigue siendo un ejecutable.
            Err(e) => {
                ctl.poner_pega(e.clave);
                avisos.push(format!("{ruta}: {e}"));
            }
        }
    }
    // En el primer nivel ya lo ha hecho quien llama.
    if t.clase == Clase::Bytecode && (1..NIVELES).contains(&nivel) && lev_paquetes::reconocer(&datos).is_some() {
        match lev_paquetes::abrir_con(&datos, lev_paquetes::Limites::default()) {
            Ok(a) => for e in a.entradas.into_iter().filter(|e| motores::ajeno(&e.ruta, &e.datos)) {
                desempaquetar(format!("{ruta}/{}", e.ruta), e.datos, NIVELES, us, rs, avisos, clave, ctl)?;
            },
            Err(e) => avisos.push(format!("{ruta}: {e}")),
        }
    }
    if matches!(t.clase, Clase::Nativo | Clase::Bytecode) {
        if let Some(p) = pegados::buscar(&datos) {
            avisos.push(format!("{ruta}: {}", p.describir(datos.len())));
            if let Some(i) = p.abre.filter(|_| nivel < NIVELES) {
                desempaquetar(format!("{ruta}.pegado"), datos[i..p.desde + p.largo].to_vec(), nivel + 1, us, rs, avisos, clave, ctl)?;
            }
        }
        us.push(Unidad { ruta, datos, formato: t.formato, motor: t.motor });
    } else if lev_recursos::reconocer(&datos).is_some() {
        rs.push(Bruto { ruta, datos });
    }
    Ok(())
}

/// Carpeta, dentro de la de resultados, con el proyecto que relaciona todo lo recuperado.
pub const PROYECTO: &str = "proyecto";

/// El último documento es el proyecto, si se pudo reconstruir.
pub fn analizar(ruta: &Path, salida: &Path, op: &Opciones, ctl: &Control) -> Result<Vec<Documento>> {
    let (mut docs, r) = analizar_con_proyecto(ruta, salida, op, ctl)?;
    if let Some(r) = r {
        docs.push(Documento {
            nombre: "Proyecto reconstruido".into(),
            origen: ruta.into(),
            dir: salida.join(PROYECTO),
            ficha: ficha::de_proyecto(),
            contenido: Contenido::Proyecto { proyecto: Box::new(r.proyecto), programas: r.programas, grafo: Box::new(r.grafo) },
        });
    }
    Ok(docs)
}

pub struct Reconstruido {
    pub proyecto: Proyecto,
    /// Carpeta de cada unidad, en el mismo orden.
    pub programas: Vec<PathBuf>,
    /// Lo que se sabe de todos ellos. Sus programas van en ese orden; detrás pueden ir los recursos.
    pub grafo: Grafo,
}

/// Reúne los programas en un solo proyecto y lo escribe. `None` si ninguno dio código.
fn reconstruir(nombre: &str, docs: &mut [Documento], salida: &Path, ctl: &Control) -> Result<Option<Reconstruido>> {
    let mut m = lev_proyecto::Material { nombre: nombre.into(), unidades: vec![] };
    let mut programas = vec![];
    let mut obras: Vec<Option<Obra>> = vec![];
    let mut recursos = Obra::default();
    for d in docs {
        if let Contenido::Recursos(v) = &d.contenido { for r in v { recursos.nodo(lev_comun::grafo::Clase::Recurso, &format!("r@{}", r.ruta), &r.ruta); } }
        let obra = match &mut d.contenido { Contenido::Fuentes(s) => s.grafo.take().map(|x| *x), _ => None };
        let u = match &mut d.contenido {
            Contenido::Nativo { programa, .. } => programa.unidad.take(),
            Contenido::Fuentes(s) => s.unidad.take(),
            Contenido::Recursos(_) | Contenido::Proyecto { .. } | Contenido::Fallo(_) => None,
        };
        if u.is_some() { programas.push(d.dir.clone()); obras.push(obra) }
        m.unidades.extend(u.map(|u| lev_proyecto::material::Unidad { nombre: d.nombre.clone(), ..*u }));
    }
    if m.unidades.is_empty() {
        return Ok(None);
    }
    ctl.fijar(format!("Reconstruyendo el proyecto de {nombre}"), 0)?;
    let mut p = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| lev_proyecto::reconstruir(&m, &Default::default()))).map_err(|_| anyhow!("fallo interno al reconstruir el proyecto"))?;
    ctl.comprobar()?;
    p.escribir(&m, &salida.join(PROYECTO)).context("no se pudo escribir el proyecto")?;
    // Las conclusiones, para otras herramientas. El texto de los archivos ya está en la carpeta.
    let j = serde_json::json!({
        "nombre": p.nombre, "modulos": p.modulos, "relaciones": p.relaciones, "tipos": p.tipos, "conclusiones": p.conclusiones, "renombres": p.renombres, "notas": p.notas,
        "archivos": p.archivos.iter().map(|a| &a.ruta).collect::<Vec<_>>(),
    });
    std::fs::write(salida.join("proyecto.json"), serde_json::to_vec(&j)?).context("no se pudo escribir proyecto.json")?;
    // De un programa nativo lo sabe el reconstructor; de los demás, su motor.
    let mut nativas = std::mem::take(&mut p.grafos).into_iter();
    let mut obras: Vec<(String, Obra)> = m.unidades.iter().zip(obras).map(|(u, o)| (u.nombre.clone(), { let n = nativas.next().unwrap_or_default(); o.unwrap_or(n) })).collect();
    if !recursos.vacia() { obras.push(("Recursos".into(), recursos)) }
    let grafo = lev_comun::grafo::unir(obras);
    Ok(Some(Reconstruido { proyecto: p, programas, grafo }))
}

/// Como `analizar`, con las conclusiones sobre el proyecto entero.
pub fn analizar_con_proyecto(ruta: &Path, salida: &Path, op: &Opciones, ctl: &Control) -> Result<(Vec<Documento>, Option<Reconstruido>)> {
    prioridad_baja();
    let clave = op.clave.as_ref();
    // Lista de nombres para los MPQ que no llevan la suya.
    if let Some(l) = std::env::var_os("LEVIATHAN_NOMBRES").and_then(|n| std::fs::read(n).ok()) { let _ = lev_paquetes::NOMBRES_MPQ.set(l); }
    let nombre = ruta.file_name().unwrap_or_default().to_string_lossy().into_owned();
    ctl.fijar(format!("Identificando {nombre}"), 0)?;
    let (mut us, mut rs, mut avisos, mut juego, mut ms) = (vec![], vec![], vec![], None, vec![]);
    let mut porque_no = None;
    let (mut visto, mut paquete) = (String::new(), None);
    if ruta.is_dir() {
        std::fs::create_dir_all(salida)?;
        let a = Carpeta::abrir(ruta).map_err(|e| anyhow!("{nombre}: {e}"))?;
        juego = abrir_juego(&a, ruta, salida, clave, ctl, &mut ms)?;
        let mut nativos = 0;
        for r in a.rutas() {
            ctl.comprobar()?;
            if juego.is_some() {
                // Del motor del juego no interesa su código, que es siempre el mismo.
                let inicio = a.trozo(r, 0, 1 << 20);
                // Un ELF cortado no se reconoce: sus tablas van al final.
                let propio = juegos::nativo_propio(&ms, r) && (inicio.starts_with(b"\x7fELF") || identificar_bytes(&inicio).clase == Clase::Nativo);
                if propio && a.largo(r) > juegos::MAX_NATIVO {
                    avisos.push(grande(r, a.largo(r)));
                    continue;
                }
                match identificar_bytes(&inicio).clase {
                    _ if propio => {}
                    Clase::Nativo if a.leer(r).is_some_and(|b| identificar_bytes(&b).clase == Clase::Nativo) => { nativos += 1; continue }
                    Clase::Nativo | Clase::Bytecode if juegos::propio(r) && !a.leer(r).is_some_and(|b| juegos::entregado(&ms, &b)) => {}
                    _ => continue,
                }
            }
            match a.leer(r) {
                Some(b) => desempaquetar(format!("{nombre}/{r}"), std::sync::Arc::unwrap_or_clone(b), 1, &mut us, &mut rs, &mut avisos, clave, ctl)?,
                None => avisos.push(format!("{r}: no se pudo leer o es demasiado grande")),
            }
        }
        if nativos > 0 {
            avisos.push(format!("{nativos} programas nativos de la carpeta no se decompilan porque suelen ser el motor del juego; se pueden abrir sueltos"));
        }
    } else if op.bruto.is_none() && let Some(c) = lev_juegos::unreal::suelto::reconocer(ruta) {
        // Pueden ocupar más que la memoria: se leen del disco según hacen falta.
        let entrada = c.entrada.map_err(|e| anyhow!("{nombre}: {e}"))?;
        std::fs::create_dir_all(salida)?;
        juego = abrir_juego(&Suelto::en_disco(&entrada), ruta, salida, clave, ctl, &mut ms)?;
    } else {
        let b = std::fs::read(ruta).with_context(|| format!("no se pudo leer {}", ruta.display()))?;
        let raro = if op.bruto.is_none() && identificar_bytes(&b).clase == Clase::Desconocido { crate::identificar::parece(&b) } else { None };
        // De un programa roto no se sacan recursos sueltos como si fuera uno entero.
        if let Some((_, porque, true)) = raro && !juegos::contenedor(&b) { bail!("{nombre}: {porque}") }
        porque_no = raro.map(|x| x.1);
        paquete = lev_paquetes::reconocer(&b);
        if raro.is_none() && op.bruto.is_none() && identificar_bytes(&b).clase == Clase::Desconocido {
            let v = crate::firmas::mirar(&b);
            visto = format!(": {}. El archivo {}", v.conclusion, v.pistas.join("; "));
        }
        std::fs::create_dir_all(salida)?;
        if let Some(x) = op.bruto {
            us.push(Unidad { ruta: nombre.clone(), datos: crate::bruto::envolver(&b, x)?, formato: ficha::BRUTO.into(), motor: None });
        } else if lev_paquetes::reconocer(&b).is_some() && identificar_bytes(&b).clase != Clase::Nativo {
            ctl.fijar(format!("Extrayendo {nombre}"), 0)?;
            match lev_paquetes::abrir_con_clave(&b, lev_paquetes::Limites::default(), clave) {
                Ok(p) => {
                    ctl.poner_pega(p.clave);
                    avisos.extend(p.avisos.into_iter().map(|x| format!("{nombre}: {x}")));
                    let todo = de_datos(p.formato);
                    let a = Memoria::nueva(p.entradas.into_iter().map(|e| (e.ruta, e.datos)));
                    juego = abrir_juego(&a, ruta, salida, clave, ctl, &mut ms)?;
                    // Un APK o un JAR también son paquetes, pero su motor los entiende enteros.
                    if identificar_bytes(&b).clase == Clase::Bytecode {
                        desempaquetar(nombre.clone(), b, 0, &mut us, &mut rs, &mut avisos, clave, ctl)?;
                        // Unity con Mono lleva sus ensamblados de .NET dentro del APK.
                        let mut nativos = HashSet::new();
                        for (r, d) in a.soltar() {
                            if juego.is_none() {
                                if motores::ajeno(&r, &d) {
                                    desempaquetar(format!("{nombre}/{r}"), d, NIVELES, &mut us, &mut rs, &mut avisos, clave, ctl)?;
                                }
                                continue;
                            }
                            if !juegos::propio(&r) {
                                continue;
                            }
                            if juegos::nativo_propio(&ms, &r) && identificar_bytes(&d).clase == Clase::Nativo {
                                // La misma biblioteca va una vez por procesador: basta una, y la primera es la de arm64.
                                if !nativos.insert(r.rsplit('/').next().unwrap_or(&r).to_string()) {
                                } else if d.len() as u64 > juegos::MAX_NATIVO {
                                    avisos.push(grande(&r, d.len() as u64));
                                } else {
                                    desempaquetar(format!("{nombre}/{r}"), d, 1, &mut us, &mut rs, &mut avisos, clave, ctl)?;
                                }
                                continue;
                            }
                            if !d.starts_with(b"MZ") {
                                continue;
                            }
                            if identificar_bytes(&d).clase == Clase::Bytecode {
                                desempaquetar(format!("{nombre}/{r}"), d, 1, &mut us, &mut rs, &mut avisos, clave, ctl)?;
                            }
                        }
                    } else {
                        drop(b);
                        let mut nativos = 0;
                        for (r, d) in a.soltar() {
                            if juego.is_some() {
                                match identificar_bytes(&d).clase {
                                    Clase::Bytecode if juegos::propio(&r) && !juegos::entregado(&ms, &d) => {}
                                    Clase::Nativo if juegos::nativo_propio(&ms, &r) => {
                                        if d.len() as u64 > juegos::MAX_NATIVO {
                                            avisos.push(grande(&r, d.len() as u64));
                                            continue;
                                        }
                                    }
                                    Clase::Nativo => { nativos += 1; continue }
                                    _ => continue,
                                }
                            }
                            if todo && sin_formato(&d) {
                                rs.push(Bruto { ruta: format!("{nombre}/{r}"), datos: d });
                                continue;
                            }
                            desempaquetar(format!("{nombre}/{r}"), d, 1, &mut us, &mut rs, &mut avisos, clave, ctl)?;
                        }
                        if nativos > 0 {
                            avisos.push(format!("{nativos} programas nativos del paquete no se decompilan porque suelen ser el motor del juego; se pueden abrir sueltos"));
                        }
                    }
                }
                Err(e) => {
                    ctl.poner_pega(e.clave);
                    avisos.push(format!("{nombre}: {e}"));
                    desempaquetar(nombre.clone(), b, NIVELES, &mut us, &mut rs, &mut avisos, clave, ctl)?;
                }
            }
        } else if juegos::contenedor(&b) {
            let a = Suelto::nuevo(ruta, b);
            juego = abrir_juego(&a, ruta, salida, clave, ctl, &mut ms)?;
            if juego.is_none() {
                avisos.extend(juegos::aviso_de_carpeta(ruta));
                desempaquetar(nombre.clone(), a.soltar().1, 0, &mut us, &mut rs, &mut avisos, clave, ctl)?;
            }
        } else {
            if matches!(identificar_bytes(&b).clase, Clase::Nativo | Clase::Bytecode) { avisos.extend(juegos::aviso_de_carpeta(ruta)) }
            desempaquetar(nombre.clone(), b, 0, &mut us, &mut rs, &mut avisos, clave, ctl)?;
        }
    }
    let incrustados: Vec<_> = us.par_iter().filter_map(|u| recursos::de_ejecutable(&u.ruta, &u.datos)).collect();
    if us.is_empty() && rs.is_empty() && juego.is_none() {
        let porque = match porque_no {
            Some(p) if avisos.is_empty() => p.to_string(),
            _ if ruta.is_dir() && avisos.is_empty() => "en la carpeta no hay ningún programa reconocido".into(),
            _ if avisos.is_empty() && paquete.is_some() => format!("se ha abierto ({}), pero dentro no hay ningún programa reconocido", paquete.unwrap_or_default()),
            _ if avisos.is_empty() => format!("el contenido no corresponde a ningún formato de programa conocido{visto}. Si es código máquina suelto, ábrelo como código sin formato: en la ventana, desde el menú Archivo; en la consola, con «--bruto»"),
            _ => avisos.iter().map(|a| a.strip_prefix(&format!("{nombre}: ")).unwrap_or(a)).collect::<Vec<_>>().join("; "),
        };
        let texto = format!("{nombre}: {porque}");
        return Err(match ctl.pega() { Some(pega) => Cerrado { pega, texto }.into(), None => anyhow!(texto) });
    }
    // Las clases y los .pyc sueltos de un mismo paquete forman un solo programa.
    let mut grupos: Vec<Vec<Unidad>> = vec![];
    for u in us {
        let suelto = u.motor.is_some_and(|m| m.juntar.contains(&&u.formato[..]));
        match grupos.iter_mut().find(|g| suelto && g[0].formato == u.formato) {
            Some(g) => g.push(u),
            None => grupos.push(vec![u]),
        }
    }
    let varios = grupos.len() > 1;
    let varios = varios || juego.is_some();
    if let (Some(Documento { contenido: Contenido::Fuentes(s), .. }), false) = (&mut juego, avisos.is_empty()) {
        s.notas.append(&mut avisos);
    }
    let mut docs: Vec<Documento> = juego.into_iter().collect();
    // Cada programa usa ya todos los núcleos: hacerlos en orden da progreso claro y menos memoria.
    for (i, g) in grupos.into_iter().enumerate() {
        ctl.comprobar()?;
        let dir = if varios { salida.join(format!("{i:03}")) } else { salida.to_path_buf() };
        docs.push(documento(g, ruta, &nombre, &dir, op, ctl)?);
    }
    if !rs.is_empty() || !incrustados.is_empty() {
        ctl.fijar(format!("Interpretando los recursos de {nombre}"), 0)?;
        let dir = salida.join("recursos");
        // Sin ningún programa, los avisos no tienen otro sitio.
        let propio = (docs.is_empty() && !avisos.is_empty()).then(|| Recurso { ruta: nombre.clone(), formato: "Paquete".into(), metadatos: vec![], original: None, abiertos: vec![], notas: std::mem::take(&mut avisos) });
        let r = recursos::recuperar(rs, incrustados, propio, &dir);
        let contenido = r.map_or_else(|e| Contenido::Fallo(format!("{e:#}")), Contenido::Recursos);
        docs.push(Documento { nombre: "Recursos".into(), origen: ruta.into(), dir, ficha: ficha::de_recursos(), contenido });
    }
    // Sin proyecto sigue valiendo lo decompilado.
    let proyecto = reconstruir(&nombre, &mut docs, salida, ctl).unwrap_or_else(|e| {
        avisos.push(format!("{e:#}"));
        None
    });
    ctl.comprobar()?;
    match docs.first_mut().map(|d| &mut d.contenido) {
        Some(Contenido::Nativo { aviso, .. }) if !avisos.is_empty() => {
            let v: Vec<String> = aviso.take().into_iter().chain(avisos).collect();
            *aviso = Some(v.join("; "));
        }
        Some(Contenido::Fuentes(s)) => s.notas.append(&mut avisos),
        _ => {}
    }
    Ok((docs, proyecto))
}

fn grande(r: &str, n: u64) -> String {
    format!("{r}: contiene código propio del juego, pero ocupa {} MB; no se decompila con el resto porque tardaría mucho: ábrelo suelto", n >> 20)
}
/// `None` si ningún motor de juegos reconoce el conjunto.
fn abrir_juego(a: &dyn Arbol, ruta: &Path, salida: &Path, clave: Option<&Clave>, ctl: &Control, vistos: &mut Vec<lev_juegos::Deteccion>) -> Result<Option<Documento>> {
    ctl.fijar("Buscando un motor de juegos", 0)?;
    let ds = lev_juegos::detectar(a);
    let Some(d) = ds.first() else { return Ok(None) };
    vistos.extend(ds.iter().cloned());
    ctl.fijar(format!("Extrayendo el juego de {}", juegos::nombre(d.motor)), 0)?;
    let dir = salida.join("juego");
    let contenido = juegos::extraer(&ConClave(a, clave.cloned()), &ds, &dir.join("fuentes"), ctl).map_or_else(|e| Contenido::Fallo(format!("{e:#}")), Contenido::Fuentes);
    ctl.comprobar()?;
    Ok(Some(Documento { nombre: format!("Juego de {}", juegos::nombre(d.motor)), origen: ruta.into(), dir, ficha: ficha::de_juego(d), contenido }))
}

fn documento(g: Vec<Unidad>, ruta: &Path, paquete: &str, dir: &Path, op: &Opciones, ctl: &Control) -> Result<Documento> {
    std::fs::create_dir_all(dir)?;
    let u = &g[0];
    let nombre = if g.len() > 1 { format!("{paquete} ({} módulos)", g.len()) } else { u.ruta.rsplit('/').next().unwrap_or(&u.ruta).to_string() };
    let origen = match u.ruta.split_once('/') {
        Some((_, dentro)) if g.len() == 1 => ruta.join(dentro),
        _ => ruta.to_path_buf(),
    };
    let mut ficha = ficha::analizar(&u.datos);
    if let Some(x) = op.bruto {
        (ficha.formato, ficha.tipo) = (ficha::BRUTO.into(), format!("Se carga en 0x{:x}", x.base));
    }
    let r = if let Some(m) = u.motor {
        ctl.fijar(format!("Decompilando {nombre} ({})", u.formato), 0)?;
        let us: Vec<_> = g.into_iter().map(|u| (u.ruta, u.datos)).collect();
        motores::decompilar(&us, m, &dir.join("fuentes"), &ctl.sesion().correcciones.gestionados).map(Contenido::Fuentes)
    } else {
        nativo(&u.datos, &nombre, dir, op, ctl)
    };
    ctl.comprobar()?;
    let contenido = r.unwrap_or_else(|e| Contenido::Fallo(format!("{e:#}")));
    Ok(Documento { nombre, origen, dir: dir.into(), ficha, contenido })
}

/// Un hilo por núcleo lógico, con prioridad baja para no estorbar al resto del equipo.
fn prioridad_baja() {
    static UNA: std::sync::Once = std::sync::Once::new();
    UNA.call_once(|| {
        // Las expresiones muy anidadas se recorren con recursión acotada: hace falta pila de sobra.
        let _ = rayon::ThreadPoolBuilder::new()
            .stack_size(64 << 20)
            .start_handler(|_| {
                // En Linux la prioridad es de cada hilo; en otros sistemas afectaría a la ventana.
                #[cfg(target_os = "linux")]
                let _ = rustix::process::nice(10);
            })
            .build_global();
    });
}

fn nativo(b: &[u8], nombre: &str, salida: &Path, op: &Opciones, ctl: &Control) -> Result<Contenido> {
    let (programa, informes, notas) = crate::nativo::decompilar(b, nombre, op, ctl)?;
    std::fs::write(salida.join("informe.json"), serde_json::to_string_pretty(&informes)?)?;
    std::fs::write(salida.join(format!("{nombre}.c")), codigo_completo(&programa, nombre, Some(&informes)))?;
    let aviso = (!notas.is_empty()).then(|| notas.join("; "));
    Ok(Contenido::Nativo { programa: Box::new(programa), informes: Some(informes), aviso })
}

/// Todas las funciones en un solo archivo, cada una con su nivel de evidencia.
pub fn codigo_completo(p: &Programa, nombre: &str, inf: Option<&[Informe]>) -> String {
    let mut c = format!("/* {nombre}: {}. Los datos globales van al final. */\n{}", p.formato, p.cabecera);
    for (i, f) in p.funciones.iter().enumerate() {
        let estado = match inf.map(|v| &v[i]) {
            None => "SIN VERIFICAR".into(),
            Some(r) if r.diverge => format!("INCORRECTA: {}", r.contraejemplo.as_deref().unwrap_or("")),
            Some(r) => format!("{:?} {}", r.nivel, r.limitaciones.join("; ")),
        };
        c.push_str(&format!("\n/* 0x{:x} | {} */", f.dir, estado.trim().replace("*/", "* /")));
        c.push('\n');
        c.push_str(f.c.as_deref().unwrap_or("\n/* sin decompilar */\n"));
    }
    if !p.datos.is_empty() {
        c.push_str("\n/* Datos globales */\n");
        c.push_str(&p.datos);
    }
    c
}
