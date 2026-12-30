//! Ventana de Leviathan. Distribución de un desensamblador clásico: programa y símbolos a la
//! izquierda, desensamblado al centro, código decompilado a la derecha y detalle abajo.
mod clave;
mod codigo;
mod correcciones;
pub mod datos;
mod grafo;
mod paneles;
mod propuestas;
pub mod tema;
pub use codigo::reservada;

use crate::bruto::{Bruto, Maquina};
use crate::analisis::{Cerrado, sha256, Contenido, Control};
use crate::persistencia::{self, Abierto};
use crate::verificar::Opciones;
use anyhow::Result;
use datos::{Abierta, Objetivo, Vista};
use eframe::egui;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::Arc;
use std::time::Instant;
use tema::Cat;

#[derive(PartialEq, Clone, Copy)]
enum Lista {
    Funciones,
    Importaciones,
    Cadenas,
    Secciones,
}
/// Un sitio al que se puede volver.
#[derive(Clone, PartialEq)]
struct Lugar {
    doc: usize,
    donde: Donde,
    /// Id del objeto cuyas referencias se miraban, si no es el del sitio.
    foco: Option<String>,
}
#[derive(Clone, PartialEq)]
enum Donde {
    Funcion(usize),
    Archivo(usize, Option<usize>),
}
#[derive(PartialEq, Clone, Copy)]
enum Detalle {
    Evidencia,
    Referencias,
    Buscar,
    Consola,
    Propuestas,
}
enum Dialogo {
    IrA(String),
    Renombrar { objetivo: Objetivo, texto: String, error: Option<String> },
    Firma { dir: u64, texto: String, error: Option<String> },
    Comentar { dir: u64, texto: String, error: Option<String> },
    Dato { dir: u64, texto: String, error: Option<String> },
    /// `antes`: la que se cambia, si ya existía.
    Estructura { antes: Option<String>, texto: String, error: Option<String> },
    Bruto { ruta: PathBuf, maquina: Maquina, base: String, error: Option<String> },
    /// Quién lleva el modelo de la IA.
    Ia { con: crate::ia::proceso::Con, error: Option<String> },
    Clave(clave::Pedida),
    Atajos,
}
enum Aviso {
    Abrir(PathBuf),
    AbrirConClave(PathBuf),
    AbrirBruto(PathBuf),
    /// Qué documento, por su carpeta, y adónde: mientras se elegía el sitio se pudo pasar a otro.
    Exportar(PathBuf, PathBuf),
    ExportarCarpeta(PathBuf, PathBuf),
    ExportarGrafo(PathBuf),
    Servidor(PathBuf),
    Modelo(PathBuf),
    Listo(correcciones::Origen, Result<Abierto>),
}
struct Tarea {
    ctl: Arc<Control>,
    inicio: Instant,
    nombre: String,
    /// Función en la que se corrigió algo, si se repite por eso.
    correccion: Option<u64>,
    con_clave: bool,
}
#[derive(Serialize, Deserialize, Default)]
#[serde(default)]
struct Preferencias {
    recientes: Vec<PathBuf>,
    claro: bool,
    /// Quién lleva el modelo de la IA, si se ha elegido.
    ia: crate::ia::proceso::Con,
    ia_espanol: bool,
    ia_razona: crate::ia::Razona,
}

pub struct App {
    vistas: Vec<Vista>,
    doc: usize,
    funcion: Option<usize>,
    archivo: Option<usize>,
    abierta: Option<Rc<Abierta>>,
    /// Línea de C e instrucción seleccionadas.
    linea: Option<usize>,
    instr: Option<u64>,
    palabra: Option<String>,
    ir_linea: Option<usize>,
    ir_instr: Option<usize>,
    ir_lista: bool,
    /// Última búsqueda en la lista de símbolos (lista, tamaño, filtro) y lo que coincide.
    filtrados: ((usize, usize, String), Vec<usize>),
    /// Imagen del recurso abierto, ya en la tarjeta gráfica; `None` si no se puede dibujar.
    dibujo: (PathBuf, Option<egui::TextureHandle>),
    historial: Vec<Lugar>,
    pos: usize,
    mapa: grafo::Mapa,
    /// Se ve el grafo en lugar del desensamblado.
    en_grafo: bool,
    lista: Lista,
    detalle: Detalle,
    filtro: String,
    nivel: Option<Cat>,
    enfocar: Option<&'static str>,
    busqueda: String,
    hallazgos: Option<Vec<(usize, usize, String)>>,
    consola: Vec<(bool, String)>,
    dialogo: Option<Dialogo>,
    tarea: Option<Tarea>,
    error: Option<String>,
    /// Programas a la espera de que termine el análisis actual.
    cola: Vec<(PathBuf, Option<Bruto>, Option<u64>, Option<lev_paquetes::Clave>)>,
    /// Los nombres que se están poniendo en programas que no son nativos.
    puestos: Vec<correcciones::Puesto>,
    elegir_ruta: ElegirRuta,
    /// Lo último fue una tecla, no el ratón.
    teclado: bool,
    /// Por la carpeta de cada documento.
    origenes: std::collections::HashMap<PathBuf, correcciones::Origen>,
    tx: Sender<Aviso>,
    rx: Receiver<Aviso>,
    base: PathBuf,
    pref: Preferencias,
    ia: propuestas::Ia,
}

/// Una ruta que hay que preguntar. Las que se escriben llevan el nombre propuesto.
#[derive(Clone, Debug, PartialEq)]
pub enum Pedido { Abrir, AbrirBruto, AbrirConClave, AbrirCarpeta, CarpetaDestino, Programa(String), Grafo(String), Modelo, Servidor }
type ElegirRuta = std::sync::Arc<dyn Fn(Pedido) -> Option<PathBuf> + Send + Sync>;
/// El diálogo del sistema.
fn dialogo_del_sistema(p: Pedido) -> Option<PathBuf> {
    let d = |t: &str| rfd::FileDialog::new().set_title(t);
    match p {
        Pedido::Abrir => d("Abrir programa").pick_file(),
        Pedido::AbrirBruto => d("Abrir código máquina sin formato").pick_file(),
        Pedido::AbrirConClave => d("Abrir un archivo cifrado").pick_file(),
        Pedido::AbrirCarpeta => d("Abrir la carpeta de un programa o un juego").pick_folder(),
        Pedido::CarpetaDestino => d("Carpeta donde exportar el código").pick_folder(),
        Pedido::Modelo => d("Elegir un modelo GGUF").add_filter("Modelo GGUF", &["gguf"]).pick_file(),
        Pedido::Servidor => d("Elegir el programa llama-server").pick_file(),
        Pedido::Programa(n) => crate::exportar::FORMATOS.iter().fold(d("Exportar programa").set_file_name(n).add_filter("Código C", &["c"]), |d, (e, t)| d.add_filter(*t, &[*e])).save_file(),
        // El último es el del nombre propuesto: va el primero.
        Pedido::Grafo(n) => lev_comun::grafo::Formato::TODOS.iter().rev().fold(d("Exportar grafo").set_file_name(n), |d, f| d.add_filter(f.descripcion(), &[f.extension()])).save_file(),
    }
}

pub fn abrir(archivo: Option<PathBuf>) -> Result<()> {
    let op = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default().with_title(crate::TITULO).with_app_id("leviathan").with_icon(tema::icono()).with_inner_size([1440.0, 900.0]).with_min_inner_size([960.0, 600.0]),
        ..Default::default()
    };
    eframe::run_native(
        "leviathan",
        op,
        Box::new(move |cc| {
            tema::instalar(&cc.egui_ctx);
            let mut app = App::nueva(crate::carpeta_datos());
            cc.egui_ctx.set_theme(if app.pref.claro { egui::Theme::Light } else { egui::Theme::Dark });
            if let Some(a) = archivo {
                app.analizar(a, &cc.egui_ctx);
            }
            Ok(Box::new(app))
        }),
    )
    .map_err(|e| anyhow::anyhow!("no se pudo abrir la ventana: {e}"))
}

/// Copia una carpeta dentro de otra, con un nombre que no exista: nunca escribe sobre lo que ya hay.
/// Cuántos programas hay, sin contar el proyecto que los reúne.
fn programas(docs: &[crate::analisis::Documento]) -> String {
    match docs.iter().filter(|d| !matches!(d.contenido, Contenido::Proyecto { .. })).count() { 1 => "1 programa".into(), n => format!("{n} programas") }
}
pub(crate) fn copiar_nueva(de: &Path, en: &Path, nombre: &str) -> std::io::Result<PathBuf> {
    fn copia(de: &Path, a: &Path) -> std::io::Result<()> {
        std::fs::create_dir(a)?;
        for e in std::fs::read_dir(de)? {
            let e = e?;
            let d = a.join(e.file_name());
            if e.file_type()?.is_dir() { copia(&e.path(), &d)? } else { std::fs::copy(e.path(), d)?; }
        }
        Ok(())
    }
    let d = std::iter::once(nombre.to_string()).chain((2..).map(|k| format!("{nombre}_{k}"))).map(|n| en.join(n)).find(|d| !d.exists()).unwrap_or_else(|| en.join(nombre));
    copia(de, &d)?;
    Ok(d)
}

impl eframe::App for App {
    fn ui(&mut self, ui: &mut egui::Ui, _: &mut eframe::Frame) {
        self.pintar(ui);
    }
    /// Al cerrar, espera a que el análisis pare para no dejar procesos sueltos.
    fn on_exit(&mut self, _: Option<&eframe::glow::Context>) {
        self.cancelar();
        self.cerrar_ia();
        let fin = Instant::now() + std::time::Duration::from_secs(5);
        while self.tarea.is_some() && Instant::now() < fin {
            match self.rx.recv_timeout(std::time::Duration::from_millis(200)) {
                Ok(Aviso::Listo(..)) => self.tarea = None,
                _ => continue,
            }
        }
    }
}

impl App {
    pub fn nueva(base: PathBuf) -> Self {
        let (tx, rx) = channel();
        let pref = std::fs::read(base.join("preferencias.json")).ok().and_then(|b| serde_json::from_slice(&b).ok()).unwrap_or_default();
        Self {
            puestos: vec![], teclado: false, elegir_ruta: std::sync::Arc::new(dialogo_del_sistema), vistas: vec![], doc: 0, funcion: None, archivo: None, abierta: None, linea: None, instr: None, palabra: None, ir_linea: None, ir_instr: None,
            ir_lista: false, filtrados: Default::default(), dibujo: Default::default(), historial: vec![], pos: 0, mapa: Default::default(), en_grafo: false, lista: Lista::Funciones, detalle: Detalle::Evidencia, filtro: String::new(), nivel: None, enfocar: None,
            busqueda: String::new(), hallazgos: None, consola: vec![], dialogo: None, tarea: None, error: None, cola: vec![], origenes: Default::default(), tx, rx, base, pref, ia: Default::default(),
        }
    }
    /// De las posiciones del dibujo del grafo a las de la ventana.
    pub fn escena(&self) -> egui::emath::TSTransform {
        self.mapa.escala
    }
    /// Elige un nombre donde primero aparece en el código que se ve, como al pulsar en él.
    pub fn elegir(&mut self, w: &str) {
        let Some(i) = self.abierta.as_ref().and_then(|a| a.lineas.iter().position(|l| l.split(|c: char| !codigo::es_ident(c)).any(|x| x == w))) else { return };
        self.marcar_linea(i);
        (self.palabra, self.ir_linea) = (Some(w.into()), Some(i));
        self.seguir();
    }
    /// El código que se ve.
    pub fn codigo_visto(&self) -> String {
        self.abierta.as_ref().map(|a| a.lineas.join("\n")).unwrap_or_default()
    }
    /// La línea elegida, el nombre elegido en ella y el archivo que se ve.
    pub fn elegido(&self) -> (String, Option<String>, Option<PathBuf>) {
        let l = self.linea.and_then(|i| self.abierta.as_ref()?.lineas.get(i).cloned()).unwrap_or_default();
        (l, self.palabra.clone(), self.archivo.and_then(|k| self.vista()?.archivos.get(k).cloned()))
    }
    pub fn error(&self) -> Option<&str> {
        self.error.as_deref()
    }
    /// Cómo se llama el programa que se ve.
    pub fn documento(&self) -> Option<String> {
        Some(self.vista()?.doc.nombre.clone())
    }
    /// Cuántos archivos tiene el programa que se ve.
    pub fn archivos(&self) -> usize {
        self.vista().map_or(0, |v| v.archivos.len())
    }
    pub fn ocupada(&self) -> bool {
        self.tarea.is_some()
    }

    fn vista(&self) -> Option<&Vista> {
        self.vistas.get(self.doc)
    }

    /// Analiza en segundo plano. El resultado se guarda según el contenido del archivo.
    pub fn analizar(&mut self, ruta: PathBuf, ctx: &egui::Context) {
        self.analizar_como(ruta, None, ctx);
    }
    /// Con `bruto`, el archivo es código máquina sin formato.
    pub fn analizar_como(&mut self, ruta: PathBuf, bruto: Option<Bruto>, ctx: &egui::Context) {
        self.repetir(ruta, bruto, None, None, ctx);
    }
    /// Con `correccion`, ya está abierto y se vuelve a la misma función.
    fn repetir(&mut self, ruta: PathBuf, bruto: Option<Bruto>, correccion: Option<u64>, clave: Option<lev_paquetes::Clave>, ctx: &egui::Context) {
        if self.tarea.is_some() {
            // Una sola repetición recoge todas las correcciones que haya.
            self.cola.retain(|x| correccion.is_none() || x.2.is_none() || (&x.0, x.1) != (&ruta, bruto));
            self.cola.push((ruta, bruto, correccion, clave));
            return;
        }
        self.error = None;
        let nombre = ruta.file_name().unwrap_or_default().to_string_lossy().into_owned();
        let ctl = Arc::new(Control::default());
        self.tarea = Some(Tarea { ctl: ctl.clone(), inicio: Instant::now(), nombre: nombre.clone(), correccion, con_clave: clave.is_some() });
        if correccion.is_none() {
            self.consola.push((false, format!("Analizando {}", ruta.display())));
        }
        let (tx, ctx, base) = (self.tx.clone(), ctx.clone(), self.base.join("proyectos"));
        std::thread::spawn(move || {
            let huella = if ruta.is_dir() {
                // De una carpeta basta con saber si es la misma: leerla entera costaría lo que el análisis.
                Ok(sha256(std::path::absolute(&ruta).unwrap_or(ruta.clone()).as_os_str().as_encoded_bytes()))
            } else {
                persistencia::huella(&ruta)
            };
            let mut salida = PathBuf::new();
            let r = huella.and_then(|h| {
                let limpio: String = nombre.chars().map(|c| if c.is_alphanumeric() || c == '-' || c == '_' { c } else { '_' }).take(60).collect();
                salida = base.join(format!("{limpio}-{}{}", &h[..12], bruto.map_or(String::new(), |x| format!("-{}-{:x}", x.maquina.nombre(), x.base))));
                // Un fallo interno con un archivo raro se informa, no deja la ventana esperando.
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| persistencia::abrir(&ruta, &salida, &Opciones { bruto, clave, ..Default::default() }, false, &ctl)))
                    .unwrap_or_else(|_| Err(anyhow::anyhow!("fallo interno al analizar {}", ruta.display())))
            });
            let _ = tx.send(Aviso::Listo(correcciones::Origen { ruta, bruto, salida, cerrado: matches!(&r, Ok(a) if a.pega.is_some()) }, r));
            ctx.request_repaint();
        });
    }

    fn recibir(&mut self, ctx: &egui::Context) {
        while let Ok(a) = self.rx.try_recv() {
            match a {
                Aviso::Abrir(p) => self.analizar(p, ctx),
                Aviso::AbrirConClave(ruta) => self.preguntar_clave(ruta),
                Aviso::AbrirBruto(ruta) => self.preguntar_bruto(ruta),
                Aviso::Exportar(de, p) => {
                    let r = self.de_carpeta(&de).and_then(|v| persistencia::escribir_entero(&p, v.exportar_como(p.extension().and_then(|e| e.to_str()).unwrap_or("c")).as_bytes()).map_err(|e| format!("{e:#}")));
                    self.exportado("", &p.clone(), r.map(|()| p));
                }
                Aviso::ExportarCarpeta(de, p) => {
                    let r = self.de_carpeta(&de).and_then(|v| v.carpeta_exportable().ok_or_else(|| "no tiene código que exportar".into())).and_then(|(de, nombre)| copiar_nueva(&de, &p, &nombre).map_err(|e| e.to_string()));
                    self.exportado("", &p, r);
                }
                Aviso::Servidor(p) => if let Some(Dialogo::Ia { con, error }) = &mut self.dialogo { (con.servidor, con.abierto, *error) = (Some(p), false, None) } else { self.elegida_ia(crate::ia::proceso::Pieza::Servidor, p) },
                Aviso::Modelo(p) => if let Some(Dialogo::Ia { con, error }) = &mut self.dialogo { (con.modelo, con.abierto, *error) = (Some(p), false, None) } else { self.elegida_ia(crate::ia::proceso::Pieza::Modelo, p) },
                Aviso::ExportarGrafo(p) => {
                    let r = self.exportar_grafo(&p);
                    self.exportado("el grafo ", &p.clone(), r.map(|()| p));
                }
                Aviso::Listo(origen, r) => {
                    let Some(tarea) = self.tarea.take() else { continue };
                    let (t, cancelado) = (tarea.inicio.elapsed().as_secs_f32(), tarea.ctl.cancelar.load(Relaxed));
                    match r {
                        Ok(Abierto { docs, guardado, calculadas, avisos, pega, .. }) => {
                            self.consola.push((false, match (tarea.correccion, guardado) {
                                (Some(_), _) if !docs.iter().any(|d| matches!(d.contenido, Contenido::Nativo { .. })) => format!("Programa vuelto a escribir en {t:.1} s"),
                                (Some(_), _) => format!("Corrección aplicada en {t:.1} s: {calculadas} funciones calculadas de nuevo"),
                                (None, true) => format!("Análisis guardado, reabierto en {t:.1} s: {}", programas(&docs)),
                                _ => format!("Análisis terminado en {t:.1} s: {}", programas(&docs)),
                            }));
                            self.consola.extend(avisos.into_iter().map(|a| (true, a)));
                            self.recordar(&origen.ruta);
                            self.leer_propuestas(&origen.salida);
                            let sitio = tarea.correccion.and_then(|_| self.sitio());
                            let foco = self.mapa.foco.take().map(|f| f.id);
                            self.mapa.olvidar();
                            let sigue = self.cola.iter().any(|x| x.2.is_some());
                            let mut primero = None;
                            for d in docs {
                                self.origenes.insert(d.dir.clone(), origen.clone());
                                // Reabrir un programa sustituye a la copia ya abierta.
                                match self.vistas.iter().position(|v| v.doc.dir == d.dir) {
                                    Some(j) => {
                                        let mut n = Vista::nueva(d);
                                        correcciones::heredar(&mut n, &self.vistas[j], sigue);
                                        self.recolocar(j, &n.archivos);
                                        self.vistas[j] = n;
                                        primero.get_or_insert(j);
                                    }
                                    None => {
                                        self.vistas.push(Vista::nueva(d));
                                        primero.get_or_insert(self.vistas.len() - 1);
                                    }
                                }
                            }
                            if let (Some(s), Some(de)) = (sitio, tarea.correccion) {
                                self.volver(s);
                                if let Some(id) = foco { self.recuperar_foco(&id) }
                                self.contar(de);
                                if !sigue { self.nombres_puestos(ctx) }
                            } else if let Some(i) = primero {
                                self.elegir_doc(i);
                            }
                            if let Some(p) = pega {
                                let c = Cerrado { pega: p, texto: format!("{} tiene partes cifradas sin abrir. Para abrirlas, usa Archivo > Dar la clave.", tarea.nombre) };
                                if tarea.con_clave || !guardado { self.pedir_clave_de(&origen, None, &c, tarea.con_clave); }
                                self.consola.push((true, c.texto));
                            }
                        }
                        Err(_) if cancelado => {
                            if tarea.correccion.is_some() { self.quitar_puestos() }
                            self.consola.push((false, format!("Análisis de {} cancelado", tarea.nombre)));
                        }
                        Err(e) if e.downcast_ref::<Cerrado>().is_some_and(|c| self.pedir_clave_de(&origen, tarea.correccion, c, tarea.con_clave)) => self.consola.push((true, format!("{e:#}"))),
                        Err(e) => {
                            if tarea.correccion.is_some() { self.quitar_puestos() }
                            let e = format!("{e:#}");
                            let m = format!("No se pudo abrir {}: {}.", tarea.nombre, e.strip_prefix(&format!("{}: ", tarea.nombre)).unwrap_or(&e));
                            self.consola.push((true, m.clone()));
                            self.error = Some(m);
                        }
                    }
                    if !self.cola.is_empty() {
                        let sig = self.cola.remove(0);
                        let error = self.error.take();
                        self.repetir(sig.0, sig.1, sig.2, sig.3, ctx);
                        self.error = error;
                    }
                }
            }
        }
    }
    fn recordar(&mut self, p: &Path) {
        let p = std::path::absolute(p).unwrap_or(p.into());
        self.pref.recientes.retain(|x| *x != p);
        self.pref.recientes.insert(0, p);
        self.pref.recientes.truncate(8);
        self.guardar_pref();
    }
    fn guardar_pref(&self) {
        let _ = std::fs::create_dir_all(&self.base);
        if let Ok(b) = serde_json::to_vec_pretty(&self.pref) {
            let _ = std::fs::write(self.base.join("preferencias.json"), b);
        }
    }

    fn elegir_doc(&mut self, i: usize) {
        self.doc = i;
        (self.funcion, self.archivo, self.abierta, self.linea, self.instr, self.palabra) = (None, None, None, None, None, None);
        self.lista = Lista::Funciones;
        self.soltar();
        let Some(v) = self.vista() else { return };
        if let Some(p) = v.programa() {
            let ini = ["main", "WinMain", "_main", "entry", "_start"].iter().find_map(|n| p.funciones.iter().position(|f| f.nombre == *n));
            if !p.funciones.is_empty() {
                self.ir_a(i, ini.unwrap_or(0));
            }
        } else if v.proyecto().is_some() {
            // El informe resume el proyecto: es por donde conviene empezar.
            let k = v.archivos.iter().position(|a| a.ends_with("INFORME.md")).unwrap_or(0);
            self.detalle = Detalle::Evidencia;
            self.abrir_archivo(k);
        } else if !v.archivos.is_empty() {
            let sirve = |a: &PathBuf| !a.to_string_lossy().contains("AssemblyInfo") && !a.to_string_lossy().contains("META-INF");
            // Un juego trae también imágenes y binarios: se empieza por su código.
            let cabecera = |a: &PathBuf| a.extension().is_some_and(|e| e == "h");
            let k = v.archivos.iter().position(|a| paneles::es_codigo(a) && sirve(a) && !cabecera(a)).or_else(|| v.archivos.iter().position(|a| paneles::es_codigo(a) && sirve(a))).or_else(|| v.archivos.iter().position(sirve)).unwrap_or(0);
            self.abrir_archivo(k);
        }
    }

    /// Al cambiar de documento, lo que se buscaba en el otro ya no vale.
    fn soltar(&mut self) {
        (self.hallazgos, self.nivel, self.mapa.foco) = (None, None, None);
        self.filtro.clear();
        self.mapa.olvidar();
    }
    /// Dónde se está, para poder volver.
    fn lugar(&self) -> Option<Lugar> {
        let donde = match (self.funcion, self.archivo) {
            (Some(f), _) => Donde::Funcion(f),
            (_, Some(k)) => Donde::Archivo(k, self.linea),
            _ => return None,
        };
        Some(Lugar { doc: self.doc, donde, foco: self.mapa.foco.as_ref().map(|f| f.id.clone()) })
    }
    fn apuntar(&mut self, l: Lugar) {
        if let Some(x) = self.historial.get_mut(self.pos) {
            if *x == l { return }
            // Al ir a otro sitio, lo que falló en el anterior ya no dice nada.
            if x.doc != l.doc || x.donde != l.donde { self.error = None }
            // El mismo sitio, con más detalle: no es un paso más.
            if x.doc == l.doc && x.donde == l.donde && x.foco.is_none() { *x = l; return }
        }
        self.historial.truncate(self.pos + 1);
        self.historial.push(l);
        self.pos = self.historial.len() - 1;
    }
    /// Abre un sitio sin tocar el historial.
    fn llegar(&mut self, l: Lugar) {
        if l.doc >= self.vistas.len() { return }
        if l.doc != self.doc {
            self.doc = l.doc;
            self.lista = Lista::Funciones;
            self.soltar();
        }
        match l.donde {
            Donde::Funcion(f) => {
                if self.funcion == Some(f) && self.archivo.is_none() { self.ir_lista = true } else { self.mostrar(l.doc, f) }
            }
            Donde::Archivo(k, linea) => {
                self.funcion = None;
                self.abrir_archivo(k);
                if let Some(i) = linea {
                    self.marcar_linea(i);
                    self.ir_linea = Some(i);
                }
            }
        }
        match l.foco { Some(id) => self.recuperar_foco(&id), None => self.seguir() }
    }
    /// Abre una función y la añade al historial.
    fn ir_a(&mut self, doc: usize, f: usize) {
        self.apuntar(Lugar { doc, donde: Donde::Funcion(f), foco: None });
        self.mostrar(doc, f);
        self.seguir();
    }
    /// Abre un archivo y lo añade al historial.
    fn ir_a_archivo(&mut self, k: usize) {
        self.apuntar(Lugar { doc: self.doc, donde: Donde::Archivo(k, None), foco: None });
        self.abrir_archivo(k);
    }
    fn mostrar(&mut self, doc: usize, f: usize) {
        self.doc = doc;
        (self.funcion, self.archivo) = (Some(f), None);
        (self.linea, self.instr, self.palabra) = (None, None, None);
        (self.ir_linea, self.ir_instr, self.ir_lista) = (Some(0), Some(0), true);
        self.refrescar();
    }
    fn refrescar(&mut self) {
        self.abierta = self.funcion.and_then(|f| self.vista().map(|v| Rc::new(v.abrir(f))));
    }
    fn mover_historial(&mut self, paso: isize) {
        if let Some(l) = self.pos.checked_add_signed(paso).and_then(|p| self.historial.get(p)).cloned() {
            self.pos = self.pos.saturating_add_signed(paso);
            self.llegar(l);
        }
    }
    fn abrir_archivo(&mut self, k: usize) {
        let Some(r) = self.vista().and_then(|v| v.archivos.get(k).cloned()) else { return };
        let t = if self.vista().is_some_and(|v| v.imagen(k).is_some() || v.recurso(k).is_some()) { String::new() } else { datos::leer_texto(&r) };
        let descrito = self.vista().and_then(|v| v.describir(k));
        let lineas: Vec<String> = if let Some(d) = descrito { d } else { t.lines().map(|l| l.trim_start_matches('\u{feff}').replace('\t', "    ")).collect() };
        self.archivo = Some(k);
        (self.linea, self.palabra, self.ir_linea) = (None, None, Some(0));
        let dirs = vec![vec![]; lineas.len()];
        self.abierta = Some(Rc::new(Abierta::nueva(lineas, dirs)));
        self.seguir();
    }

    /// Va a una dirección (0x...) o a un símbolo por su nombre.
    fn ir_a_texto(&mut self, t: &str) -> bool {
        let t = t.trim();
        if self.vista().is_some_and(|v| v.proyecto().is_some()) {
            return self.ir_a_programa(t);
        }
        let Some(p) = self.vista().and_then(|v| v.programa()) else { return false };
        let v = &self.vistas[self.doc];
        if let Some(i) = p.funciones.iter().position(|f| f.nombre == t || v.nombre(f) == t || crate::modelo::sanear(&f.nombre) == t) {
            self.ir_a(self.doc, i);
            return true;
        }
        let Some(d) = crate::modelo::parse_hex(t) else { return false };
        let i = v.por_dir.get(&d).copied().or_else(|| p.funciones.iter().position(|f| f.instrucciones.iter().any(|x| x.dir == d)));
        let Some(i) = i else { return false };
        self.ir_a(self.doc, i);
        self.marcar_instr(d);
        true
    }
    /// Desde el proyecto, abre una función en el programa del que salió.
    fn ir_a_programa(&mut self, t: &str) -> bool {
        let Some(Contenido::Proyecto { programas, .. }) = self.vista().map(|v| &v.doc.contenido) else { return false };
        let actual = self.doc;
        for d in programas.clone() {
            let Some(i) = self.vistas.iter().position(|v| v.doc.dir == d && v.programa().is_some()) else { continue };
            self.doc = i;
            if self.ir_a_texto(t) {
                self.lista = Lista::Funciones;
                return true;
            }
        }
        self.doc = actual;
        false
    }
    /// Selecciona una instrucción y centra la línea de C de la que procede.
    fn marcar_instr(&mut self, d: u64) {
        self.instr = Some(d);
        self.linea = self.abierta.as_ref().and_then(|a| a.dirs.iter().position(|ds| ds.contains(&d)));
        self.ir_linea = self.linea;
        self.ir_instr = self.funcion.and_then(|f| self.vista()?.programa()?.funciones[f].instrucciones.iter().position(|x| x.dir == d));
    }

    fn buscar(&mut self) {
        self.hallazgos = self.vista().filter(|_| !self.busqueda.is_empty()).map(|v| v.buscar(&self.busqueda, 1000));
    }

    /// Pregunta una ruta sin parar la ventana. Lo que se hace con ella llega después, como cualquier otro aviso.
    fn pedir_ruta(&self, ctx: &egui::Context, p: Pedido, aviso: impl FnOnce(PathBuf) -> Aviso + Send + 'static) {
        let (tx, ctx, elegir) = (self.tx.clone(), ctx.clone(), self.elegir_ruta.clone());
        std::thread::spawn(move || {
            if let Some(p) = elegir(p) {
                let _ = tx.send(aviso(p));
                ctx.request_repaint();
            }
        });
    }
    /// Quién elige las rutas, en lugar del diálogo del sistema.
    pub fn con_rutas(mut self, f: impl Fn(Pedido) -> Option<PathBuf> + Send + Sync + 'static) -> App {
        self.elegir_ruta = std::sync::Arc::new(f);
        self
    }
    fn de_carpeta(&self, dir: &Path) -> Result<&Vista, String> {
        self.vistas.iter().find(|v| v.doc.dir == dir).ok_or_else(|| "el programa ya se había cerrado".into())
    }
    /// Dice cómo acabó una exportación, donde se vea.
    fn exportado(&mut self, que: &str, a: &Path, r: Result<PathBuf, String>) {
        match r {
            Ok(d) => {
                self.consola.push((false, format!("Se ha exportado {que}a {}", d.display())));
                (self.detalle, self.error) = (Detalle::Consola, None);
            }
            Err(e) => self.error = Some(format!("No se pudo exportar {que}a {}: {e}", a.display())),
        }
    }
    fn pedir_archivo(&self, ctx: &egui::Context) {
        self.pedir_ruta(ctx, Pedido::Abrir, Aviso::Abrir);
    }
    /// Pregunta qué procesador es y dónde se carga.
    pub fn preguntar_bruto(&mut self, ruta: PathBuf) {
        self.preguntar(Dialogo::Bruto { ruta, maquina: Maquina::X86_64, base: "0x0".into(), error: None });
    }
    fn pedir_bruto(&self, ctx: &egui::Context) {
        self.pedir_ruta(ctx, Pedido::AbrirBruto, Aviso::AbrirBruto);
    }
    /// Abre el diálogo de la clave si no hay otro delante.
    fn pedir_clave_de(&mut self, o: &correcciones::Origen, correccion: Option<u64>, c: &Cerrado, dada: bool) -> bool {
        if self.dialogo.is_some() { return false }
        // Una sola repetición recoge todas las correcciones que haya.
        if correccion.is_some() { self.cola.retain(|x| x.2.is_none() || (&x.0, x.1) != (&o.ruta, o.bruto)) }
        let a_medias = correccion.is_none() && self.origenes.values().any(|x| x.salida == o.salida);
        let mut p = clave::Pedida::nueva(o.ruta.clone(), o.bruto, correccion).tras(c, dada);
        p.a_medias = a_medias;
        self.preguntar(Dialogo::Clave(p));
        true
    }
    /// El programa que se ve, si le quedan partes cifradas.
    fn cerrado(&self) -> Option<&correcciones::Origen> {
        self.origenes.get(&self.vista()?.doc.dir).filter(|o| o.cerrado)
    }
    fn dar_clave(&mut self) {
        let Some(o) = self.cerrado().cloned() else { return };
        self.pedir_clave_de(&o, None, &Cerrado { pega: lev_paquetes::Pega::Falta, texto: String::new() }, false);
    }
    fn pedir_con_clave(&self, ctx: &egui::Context) {
        self.pedir_ruta(ctx, Pedido::AbrirConClave, Aviso::AbrirConClave);
    }
    fn pedir_carpeta(&self, ctx: &egui::Context) {
        self.pedir_ruta(ctx, Pedido::AbrirCarpeta, Aviso::Abrir);
    }
    fn pedir_exportar(&self, ctx: &egui::Context) {
        let Some(v) = self.vista() else { return };
        let de = v.doc.dir.clone();
        if v.carpeta_exportable().is_some() { return self.pedir_ruta(ctx, Pedido::CarpetaDestino, |p| Aviso::ExportarCarpeta(de, p)) }
        if v.programa().is_some() { self.pedir_ruta(ctx, Pedido::Programa(format!("{}.c", v.doc.nombre)), |p| Aviso::Exportar(de, p)) }
    }
    fn pedir_exportar_grafo(&self, ctx: &egui::Context) {
        let Some(v) = self.vista() else { return };
        self.pedir_ruta(ctx, Pedido::Grafo(format!("{}.graphml", v.doc.nombre)), Aviso::ExportarGrafo);
    }

    fn pedir_renombrar(&mut self) {
        if self.archivo.is_some() { return self.pedir_nombre_gestionado() }
        let (Some(f), Some(v)) = (self.funcion, self.vista()) else { return };
        let w = self.palabra.clone().unwrap_or_else(|| v.programa().map_or(String::new(), |p| v.nombre(&p.funciones[f])));
        match v.objetivo(f, &w) {
            Some(objetivo) => self.preguntar(Dialogo::Renombrar { objetivo, texto: w, error: None }),
            None => self.error = Some(format!("{w} no se puede renombrar: elige una función, una variable o un parámetro.")),
        }
    }
    fn pedir_comentario(&mut self) {
        let dir = self.instr.or_else(|| self.abierta.as_ref()?.dirs.get(self.linea?)?.first().copied());
        let (Some(dir), Some(v)) = (dir, self.vista()) else {
            self.error = Some("Selecciona primero una instrucción o una línea de C con código.".into());
            return;
        };
        let texto = v.notas.comentarios.get(&datos::clave(dir)).cloned().unwrap_or_default();
        self.preguntar(Dialogo::Comentar { dir, texto, error: None });
    }

    fn atajos(&mut self, ctx: &egui::Context) {
        use egui::{Key, Modifiers as M};
        if self.dialogo.is_some() {
            return;
        }
        let k = |m: M, k: Key| ctx.input_mut(|i| i.consume_key(m, k));
        if k(M::COMMAND | M::SHIFT, Key::F) {
            (self.detalle, self.enfocar) = (Detalle::Buscar, Some("buscar"));
        }
        if k(M::COMMAND, Key::F) {
            // Con un solo archivo no hay lista que filtrar: se busca en él.
            if self.vista().is_some_and(|v| v.programa().is_none() && v.archivos.len() < 2) { (self.detalle, self.enfocar) = (Detalle::Buscar, Some("buscar")) } else { self.enfocar = Some("filtro") }
        }
        if k(M::COMMAND, Key::O) {
            self.pedir_archivo(ctx);
        }
        if k(M::COMMAND, Key::E) {
            self.pedir_exportar(ctx);
        }
        if k(M::ALT, Key::ArrowLeft) {
            self.mover_historial(-1);
        }
        if k(M::ALT, Key::ArrowRight) {
            self.mover_historial(1);
        }
        if k(M::COMMAND, Key::W) { self.cerrar() }
        if k(M::NONE, Key::F1) { self.dialogo = Some(Dialogo::Atajos) }
        let nativo = self.vista().is_some_and(|v| v.programa().is_some());
        for (t, d) in [(Key::Num1, Detalle::Evidencia), (Key::Num2, Detalle::Referencias), (Key::Num3, Detalle::Buscar), (Key::Num4, Detalle::Consola), (Key::Num5, Detalle::Propuestas)] {
            if k(M::COMMAND, t) && (d != Detalle::Propuestas || nativo) {
                self.detalle = d;
                if d == Detalle::Buscar { self.enfocar = Some("buscar") }
            }
        }
        for (t, paso) in [(Key::PageDown, 1), (Key::PageUp, -1)] {
            if k(M::COMMAND, t) && let Some(i) = self.doc.checked_add_signed(paso).filter(|i| *i < self.vistas.len()) { self.elegir_doc(i) }
        }
        // Las teclas sueltas no deben actuar mientras se escribe.
        if ctx.text_edit_focused() {
            return;
        }
        let suelto = ctx.memory(|m| m.focused().is_none());
        if suelto && self.tarea.is_some() && k(M::NONE, Key::Escape) { self.cancelar() }
        if suelto && self.ia_ocupada() && k(M::NONE, Key::Escape) { self.cancelar_ia() }
        if nativo && k(M::NONE, Key::P) { self.pedir_propuestas(false, ctx) }
        if k(M::NONE, Key::G) && (nativo || self.hay_grafo()) {
            self.preguntar(Dialogo::IrA(String::new()));
        }
        if k(M::NONE, Key::L) {
            self.pedir_renombrar();
        }
        if k(M::NONE, Key::Y) {
            self.pedir_firma();
        }
        if k(M::NONE, Key::X) {
            self.ver_referencias();
        }
        if k(M::NONE, Key::T) {
            self.pedir_estructura();
        }
        // Con el foco del teclado en un control, el espacio lo pulsa.
        if ctx.memory(|m| m.focused().is_none()) && self.hay_grafo() && k(M::NONE, Key::Space) {
            self.en_grafo ^= true;
        }
        if k(M::NONE, Key::Semicolon) {
            self.pedir_comentario();
        }
        for (t, paso) in [(Key::ArrowDown, 1), (Key::ArrowUp, -1)] {
            if k(M::COMMAND, t) {
                if let Some(n) = self.archivo {
                    if let Some(n) = n.checked_add_signed(paso).filter(|n| self.vista().is_some_and(|v| *n < v.archivos.len())) {
                        self.ir_a_archivo(n);
                        self.ir_lista = true;
                    }
                    continue;
                }
                let v = self.visibles();
                let i = self.funcion.and_then(|f| v.iter().position(|x| *x == f));
                if let Some(&f) = i.and_then(|i| i.checked_add_signed(paso)).and_then(|i| v.get(i)) {
                    self.ir_a(self.doc, f);
                }
            }
            // Con el foco en un control, las flechas son suyas.
            if suelto && k(M::NONE, t) {
                let n = self.abierta.as_ref().map_or(0, |a| a.lineas.len());
                let i = self.linea.map_or(Some(0), |l| l.checked_add_signed(paso));
                if let Some(i) = i.filter(|i| *i < n) {
                    self.marcar_linea(i);
                    self.palabra = None;
                    self.ir_linea = Some(i);
                }
            }
        }
        for (t, paso) in [(Key::ArrowRight, 1), (Key::ArrowLeft, -1)] { if suelto && k(M::NONE, t) { self.mover_palabra(paso) } }
        if suelto && k(M::NONE, Key::Enter) && let Some(w) = self.palabra.clone() { self.seguir_palabra(&w) }
    }
    /// Selecciona una línea de C y muestra sus instrucciones.
    fn marcar_linea(&mut self, i: usize) {
        self.linea = Some(i);
        self.instr = None;
        let d = self.abierta.as_ref().and_then(|a| a.dirs.get(i)?.first().copied());
        if let (Some(d), Some(f), Some(p)) = (d, self.funcion, self.vista().and_then(|v| v.programa())) {
            self.ir_instr = p.funciones[f].instrucciones.iter().position(|x| x.dir == d);
        }
        // En un archivo, la línea dice en qué función se está.
        if self.archivo.is_some() {
            self.palabra = None;
            self.seguir();
        }
    }

    /// Funciones que pasan el filtro de texto y de nivel.
    fn visibles(&self) -> Vec<usize> {
        let Some(v) = self.vista() else { return vec![] };
        let Some(p) = v.programa() else { return vec![] };
        let b = self.filtro.to_lowercase();
        (0..p.funciones.len())
            .filter(|&i| self.nivel.is_none_or(|n| v.cat(i) == n))
            .filter(|&i| b.is_empty() || v.nombre(&p.funciones[i]).to_lowercase().contains(&b) || format!("0x{:x}", p.funciones[i].dir).contains(&b))
            .collect()
    }

    pub fn pintar(&mut self, ui: &mut egui::Ui) {
        let ctx = ui.ctx().clone();
        self.recibir(&ctx);
        self.recibir_ia();
        for p in ctx.input(|i| i.raw.dropped_files.iter().map(|f| f.path().to_path_buf()).collect::<Vec<_>>()) {
            self.analizar(p, &ctx);
        }
        let vienen = ctx.input(|i| i.raw.hovered_files.len());
        self.atajos(&ctx);
        if self.tarea.is_some() {
            ctx.request_repaint_after(std::time::Duration::from_millis(100));
        }
        // El foco solo se marca a quien se mueve con el teclado.
        ctx.input(|i| if i.pointer.any_pressed() { self.teclado = false } else if i.events.iter().any(|e| matches!(e, egui::Event::Key { pressed: true, .. })) { self.teclado = true });
        self.barras(ui);
        if self.vistas.is_empty() {
            self.inicio(ui);
        } else {
            self.trabajo(ui);
        }
        self.dialogos(&ctx);
        if vienen > 0 { paneles::soltar(&ctx, vienen) }
        if self.teclado && let Some(r) = ctx.memory(|m| m.focused()).and_then(|id| ctx.read_response(id)).filter(|r| r.interact_rect.is_positive()) {
            let q = if ctx.global_style().visuals.dark_mode { &tema::OSCURO } else { &tema::CLARO };
            let p = ctx.layer_painter(egui::LayerId::new(egui::Order::Tooltip, egui::Id::unique("foco")));
            p.rect_stroke(r.interact_rect.intersect(ctx.content_rect().shrink(2.0)), 3.0, egui::Stroke::new(2.0, q.acento), egui::StrokeKind::Inside);
        }
    }
    fn cerrar(&mut self) {
        if self.doc >= self.vistas.len() { return }
        self.vistas.remove(self.doc);
        // El proyecto reconstruido se va con el último de sus programas.
        let quedan: Vec<PathBuf> = self.vistas.iter().map(|v| v.doc.dir.clone()).collect();
        self.vistas.retain(|v| !matches!(&v.doc.contenido, Contenido::Proyecto { programas, .. } if !programas.iter().any(|d| quedan.contains(d))));
        self.historial.clear();
        (self.pos, self.error) = (0, None);
        self.elegir_doc(self.doc.min(self.vistas.len().saturating_sub(1)));
    }
    /// Abre lo que se llama así: en el programa o, si no es una función nativa, donde diga el grafo.
    fn seguir_palabra(&mut self, w: &str) {
        if self.archivo.is_none() && self.ir_a_texto(w) { return }
        let r = match self.mapa.foco.clone().filter(|_| self.nodo_de_palabra(w).is_some()) { Some(f) => { self.ir_a_nodo(f.nodo); Ok(()) } None => Err(()) };
        if r.is_err() { self.error = Some(format!("«{w}» no es algo de este programa que se pueda abrir.")) }
    }
    fn ir_a_nombre(&mut self, t: &str) -> Result<(), String> {
        let nada = || format!("No hay nada que se llame «{t}».");
        let (_, g, _) = self.grafo().ok_or_else(nada)?;
        let n = crate::consultar::nombrable(g, t).map_err(|e| {
            // Con muchos, los primeros dan idea de cómo decirlo mejor.
            let l: Vec<&str> = e.lines().collect();
            if l.len() > 5 { format!("{} {}…", l[0], l[1..5].iter().map(|x| x.trim()).collect::<Vec<_>>().join("; ")) } else { e }
        })?;
        self.ir_a_nodo(n);
        Ok(())
    }
    /// Los nombres de la línea elegida, de izquierda a derecha y sin repetir.
    fn mover_palabra(&mut self, paso: isize) {
        let Some(l) = self.linea.and_then(|i| self.abierta.as_ref()?.lineas.get(i)) else { return };
        let leng = self.archivo.and_then(|k| self.vista()?.archivos.get(k)).map_or(codigo::Lengua::C, |p| paneles::lengua(p));
        let mut v: Vec<&str> = vec![];
        for w in l.split(|c: char| !codigo::es_ident(c)).filter(|w| w.starts_with(|c: char| c.is_alphabetic() || c == '_')) { if !v.contains(&w) && !codigo::del_lenguaje(leng, w) { v.push(w) } }
        if v.is_empty() { return }
        let k = self.palabra.as_deref().and_then(|p| v.iter().position(|w| *w == p));
        let k = k.map_or(if paso > 0 { 0 } else { v.len() - 1 }, |k| k.saturating_add_signed(paso).min(v.len() - 1));
        self.palabra = Some(v[k].into());
        self.seguir();
    }
    fn preguntar(&mut self, d: Dialogo) {
        self.error = None;
        (self.dialogo, self.enfocar) = (Some(d), Some("campo"));
    }
    fn cancelar(&self) {
        if let Some(t) = &self.tarea {
            t.ctl.cancelar.store(true, Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analisis::Documento;
    use crate::modelo::Programa;
    use egui_kittest::Harness;

    fn programa() -> Programa {
        static P: std::sync::OnceLock<Programa> = std::sync::OnceLock::new();
        P.get_or_init(|| {
            let b = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../corpus/bin/basico_pe_O2.exe")).unwrap();
            crate::nativo::decompilar(&b, "prueba.exe", &Default::default(), &Default::default()).unwrap().0
        }).clone()
    }
    fn app(p: Programa, d: &Path) -> App {
        let mut a = App::nueva(d.into());
        let ficha = crate::ficha::analizar(b"MZ");
        a.vistas.push(Vista::nueva(Documento {
            nombre: "prueba.exe".into(),
            origen: "prueba.exe".into(),
            dir: d.into(),
            ficha,
            contenido: Contenido::Nativo { programa: Box::new(p), informes: None, aviso: None },
        }));
        a.elegir_doc(0);
        a
    }

    #[test]
    fn renombrar_y_comentar_se_guardan() {
        let d = tempfile::tempdir().unwrap();
        let mut a = app(programa(), d.path());
        assert!(a.ir_a_texto("suma"));
        let f = a.funcion.unwrap();
        let dir = a.vistas[0].programa().unwrap().funciones[f].dir;
        let o = a.vistas[0].objetivo(f, "suma").unwrap();
        assert!(a.vistas[0].renombrar(&o, "maximo").is_err(), "nombre ya usado");
        assert!(a.vistas[0].renombrar(&o, "9mal").is_err());
        assert!(a.vistas[0].renombrar(&o, "while").is_err());
        a.vistas[0].renombrar(&o, "sumar_dos").unwrap();
        let l = a.vistas[0].objetivo(f, "param_1").unwrap();
        assert!(a.vistas[0].renombrar(&l, "param_2").is_err());
        a.vistas[0].renombrar(&l, "izquierdo").unwrap();
        a.vistas[0].comentar(dir, "comentario de prueba").unwrap();
        assert!(a.vistas[0].objetivo(f, "return").is_none());

        let b = app(programa(), d.path());
        let t = b.vistas[0].abrir(f).lineas.join("\n");
        assert!(t.contains("sumar_dos(") && t.contains("izquierdo") && !t.contains("param_1"), "{t}");
        assert!(b.vistas[0].exportar().contains("sumar_dos("));
        // Los nombres nuevos se propagan a quien la llama.
        let m = b.vistas[0].programa().unwrap().funciones.iter().position(|x| x.nombre == "main").unwrap();
        assert!(!b.vistas[0].abrir(m).lineas.join("\n").contains(" suma("));
    }

    #[test]
    fn historial_y_direcciones() {
        let d = tempfile::tempdir().unwrap();
        let mut a = app(programa(), d.path());
        let ini = a.funcion;
        assert!(a.ir_a_texto("maximo"));
        let dir = a.vistas[0].programa().unwrap().funciones[a.funcion.unwrap()].dir;
        a.mover_historial(-1);
        assert_eq!(a.funcion, ini);
        a.mover_historial(-1);
        assert_eq!(a.funcion, ini, "no pasa del principio");
        assert!(a.ir_a_texto(&format!("0x{dir:x}")));
        assert!(!a.ir_a_texto("0xffffffffffffffff") && !a.ir_a_texto("") && !a.ir_a_texto("no existe"));
        a.busqueda = "RETURN".into();
        a.buscar();
        assert!(!a.hallazgos.as_ref().unwrap().is_empty());
    }

    fn esperar(a: &mut App, ctx: &egui::Context) {
        let fin = Instant::now() + std::time::Duration::from_secs(300);
        while a.ocupada() {
            assert!(Instant::now() < fin, "el análisis no termina");
            std::thread::sleep(std::time::Duration::from_millis(20));
            a.recibir(ctx);
        }
    }
    #[test]
    fn corregir_repite_sin_mover_de_sitio() {
        let d = tempfile::tempdir().unwrap();
        let (exe, ctx) = (d.path().join("cuentas"), egui::Context::default());
        let s = std::process::Command::new("gcc").args(["-O2", "-w", "-o"]).arg(&exe).arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/persistencia/cuentas.c")).status().expect("hace falta gcc");
        assert!(s.success());
        let mut a = App::nueva(d.path().join("datos"));
        a.analizar(exe.clone(), &ctx);
        esperar(&mut a, &ctx);
        let nativo = a.vistas.iter().position(|v| v.programa().is_some()).unwrap();
        a.elegir_doc(nativo);
        assert!(a.ir_a_texto("mezclar"));
        let (f, dir) = (a.funcion, a.vista().unwrap().programa().unwrap().funciones[a.funcion.unwrap()].dir);
        a.marcar_linea(2);
        let texto = |a: &App| a.abierta.as_ref().unwrap().lineas.join("\n");

        // Una local con nombre propio lo conserva después de corregir.
        let o = a.vista().unwrap().objetivo(f.unwrap(), "param_2").unwrap();
        a.renombrar(&o, "segundo", &ctx).unwrap();
        // El nombre se ve al momento y queda en el programa.
        a.renombrar(&Objetivo::Simbolo(dir), "combinar", &ctx).unwrap();
        a.refrescar();
        assert!(a.ocupada() && texto(&a).contains("combinar("));
        // Mientras se repite se puede seguir corrigiendo: se recoge todo.
        a.firmar(dir, "uint64_t combinar(int64_t a, int64_t b)", &ctx).unwrap();
        a.firmar(dir, "int64_t combinar(int64_t a, uint64_t b)", &ctx).unwrap();
        assert_eq!(a.cola.len(), 1);
        esperar(&mut a, &ctx);
        assert!(a.error.is_none(), "{:?}", a.error);
        assert_eq!((a.doc, a.funcion, a.linea), (nativo, f, Some(2)));
        let v = a.vista().unwrap();
        assert_eq!(v.programa().unwrap().funciones[f.unwrap()].id, "combinar");
        assert!(v.notas.simbolos.is_empty(), "ya no es una anotación");
        assert!(texto(&a).contains("combinar("), "{}", texto(&a));
        assert!(!v.informe(f.unwrap()).unwrap().correcciones.is_empty());

        // Lo que el código contradice se dice, y lo mal escrito no se guarda.
        assert!(a.firmar(dir, "int64_t combinar(", &ctx).is_err() && !a.ocupada());
        a.firmar(dir, "double combinar(void)", &ctx).unwrap();
        esperar(&mut a, &ctx);
        assert!(a.error.as_ref().is_some_and(|e| e.contains("no se aplica")), "{:?}", a.error);

        // Otra ventana lo abre como estaba, sin repetirlo.
        let mut b = App::nueva(d.path().join("datos"));
        b.analizar(exe, &ctx);
        esperar(&mut b, &ctx);
        assert!(b.consola.iter().any(|c| c.1.starts_with("Análisis guardado")), "{:?}", b.consola);
        assert!(b.vistas[nativo].programa().unwrap().funciones.iter().any(|f| f.id == "combinar"));
    }
    #[test]
    fn las_locales_siguen_a_su_codigo() {
        let d = tempfile::tempdir().unwrap();
        let mut a = app(programa(), d.path());
        // Una función con al menos dos locales que aparecen en instrucciones distintas.
        let locales = |c: &str| c[c.find('{').unwrap()..].lines().skip(1).take_while(|l| !l.trim().is_empty()).filter_map(|l| l.trim_end_matches(';').rsplit([' ', '*']).next().map(String::from)).collect::<Vec<_>>();
        let (f, v) = a.vistas[0].programa().unwrap().funciones.iter().enumerate().filter_map(|(k, f)| Some((k, locales(f.c.as_deref()?)))).find(|x| x.1.len() > 2).unwrap();
        let o = a.vistas[0].objetivo(f, &v[0]).unwrap();
        a.vistas[0].renombrar(&o, "acumulado").unwrap();
        let antes = a.vistas[0].abrir(f).lineas.join("\n");
        assert!(antes.contains("acumulado"));
        // El mismo código con las locales numeradas de otra forma.
        let mut p = programa();
        let c = p.funciones[f].c.take().unwrap();
        let c = c.split_inclusive(|x: char| !codigo::es_ident(x)).map(|w| {
            let n = w.trim_end_matches(|x: char| !codigo::es_ident(x));
            match v.iter().position(|x| x == n) { Some(k) => w.replacen(n, &v[(k + 1) % v.len()], 1), None => w.into() }
        }).collect::<String>();
        p.funciones[f].c = Some(c);
        let b = app(p, d.path());
        let quien = |a: &App, i: usize| a.vistas[0].abrir(f).lineas.iter().map(|l| l.contains("acumulado")).collect::<Vec<_>>()[i];
        let n = antes.lines().count();
        let mal = (0..n).filter(|i| antes.lines().nth(*i).unwrap().contains("acumulado") != quien(&b, *i)).count();
        assert!(mal == 0, "el nombre ha ido a otra variable:\n{antes}\n---\n{}", b.vistas[0].abrir(f).lineas.join("\n"));
    }

    /// Una función a la que llaman todas, en un programa de miles: ni la lista ni el dibujo pueden notarlo.
    #[test]
    fn grafo_enorme_fluido() {
        use lev_comun::grafo::{unir, Certeza, Clase, Fuente, Obra, Relacion};
        let d = tempfile::tempdir().unwrap();
        let p = programa();
        let (base, total) = (p.funciones[0].dir, 60_000u64);
        let mut o = Obra::default();
        let ids: Vec<_> = (0..total).map(|k| {
            let dir = p.funciones.get(k as usize).map_or(base + 0x100_0000 + k * 16, |f| f.dir);
            o.nodo(Clase::Funcion, &format!("f@{dir:x}"), &format!("funcion_{k}"))
        }).collect();
        for k in 1..total {
            o.une(ids[k as usize], Relacion::Llama, ids[0], if k % 3 == 0 { Certeza::Deducida } else { Certeza::Segura }, Fuente::Codigo);
            o.une(ids[k as usize], Relacion::Llama, ids[(k * 7919 % total) as usize], Certeza::Segura, Fuente::Codigo);
        }
        let grafo = Box::new(unir(vec![("prueba.exe".into(), o)]));
        let mut a = app(p, d.path());
        a.vistas.push(Vista::nueva(Documento {
            nombre: "Proyecto".into(), origen: "prueba.exe".into(), dir: d.path().join("proyecto"), ficha: crate::ficha::de_proyecto(),
            contenido: Contenido::Proyecto { proyecto: Default::default(), programas: vec![d.path().into()], grafo },
        }));
        a.elegir_doc(0);
        a.ir_a(0, 0);
        a.detalle = Detalle::Referencias;
        a.mapa.saltos = 3;
        let mut h = Harness::builder().with_size([1440.0, 900.0]).build_ui_state(|ui, a: &mut App| { tema::instalar(ui.ctx()); a.pintar(ui) }, a);
        let tope = if cfg!(debug_assertions) { 400 } else { 33 };
        for grafo in [false, true] {
            h.state_mut().en_grafo = grafo;
            h.run_steps(2);
            let mide = |h: &mut Harness<App>| { let t = Instant::now(); h.run_steps(1); t.elapsed().as_millis() };
            let ms = (0..10).map(|_| mide(&mut h)).min().unwrap();
            // Pasar a otra función rehace la lista y el dibujo.
            let cambio = (0..6).map(|k| { h.state_mut().ir_a(0, (k + 1) % 2); mide(&mut h) }).skip(1).step_by(2).min().unwrap();
            println!("{total} funciones, grafo {grafo}: {ms} ms por fotograma, {cambio} ms al cambiar de función");
            assert!(ms < tope && cambio < 3 * tope, "{ms} y {cambio} ms");
        }
        let (v, _) = h.state().mapa.visibles();
        assert!(v > 20 && v <= 1 + 6 * 14, "{v} nodos dibujados");
    }

    /// Un programa con decenas de miles de funciones debe seguir respondiendo al instante.
    #[test]
    fn programa_enorme_fluido() {
        let d = tempfile::tempdir().unwrap();
        let mut p = programa();
        let (base, cadenas) = (p.funciones.clone(), p.cadenas.clone());
        for k in 1..800u64 {
            p.funciones.extend(base.iter().cloned().map(|mut f| {
                f.dir += k << 24;
                f.nombre = format!("{}_{k}", f.nombre);
                f
            }));
            p.cadenas.extend(cadenas.iter().cloned());
        }
        let n = p.funciones.len();
        let mut h = Harness::builder().with_size([1440.0, 900.0]).build_ui_state(
            |ui, a: &mut App| {
                tema::instalar(ui.ctx());
                a.pintar(ui)
            },
            app(p, d.path()),
        );
        for l in [Lista::Funciones, Lista::Importaciones, Lista::Cadenas] {
            h.state_mut().lista = l;
            h.state_mut().filtro = "a".into();
            h.run_steps(2);
            // El mejor de varios: la media dependería de lo que hagan otros procesos.
            let ms = (0..10).map(|_| {
                let t = Instant::now();
                h.run_steps(1);
                t.elapsed().as_millis()
            }).min().unwrap();
            println!("{n} funciones: {ms} ms por fotograma");
            assert!(ms < if cfg!(debug_assertions) { 400 } else { 33 }, "{ms} ms");
        }
    }
}
