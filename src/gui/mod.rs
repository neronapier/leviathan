//! Ventana de Leviathan. Distribución de un desensamblador clásico: programa y símbolos a la
//! izquierda, desensamblado al centro, código decompilado a la derecha y detalle abajo.
mod codigo;
mod datos;
mod paneles;
pub mod tema;
pub use codigo::reservada;

use crate::bruto::{Bruto, Maquina};
use crate::analisis::{analizar, sha256, Contenido, Control, Documento};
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
#[derive(PartialEq, Clone, Copy)]
enum Detalle {
    Evidencia,
    Referencias,
    Buscar,
    Consola,
}
enum Dialogo {
    IrA(String),
    Renombrar { objetivo: Objetivo, texto: String, error: Option<String> },
    Comentar { dir: u64, texto: String, error: Option<String> },
    Bruto { ruta: PathBuf, maquina: Maquina, base: String, error: Option<String> },
    Atajos,
}
enum Aviso {
    Abrir(PathBuf),
    AbrirBruto(PathBuf),
    Exportar(PathBuf),
    ExportarProyecto(PathBuf),
    Listo(PathBuf, Result<Vec<Documento>>),
}
struct Tarea {
    ctl: Arc<Control>,
    inicio: Instant,
    nombre: String,
}
#[derive(Serialize, Deserialize, Default)]
#[serde(default)]
struct Preferencias {
    recientes: Vec<PathBuf>,
    claro: bool,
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
    historial: Vec<(usize, usize)>,
    pos: usize,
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
    cola: Vec<(PathBuf, Option<Bruto>)>,
    tx: Sender<Aviso>,
    rx: Receiver<Aviso>,
    base: PathBuf,
    pref: Preferencias,
}

pub fn abrir(archivo: Option<PathBuf>) -> Result<()> {
    let op = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default().with_title("Leviathan").with_app_id("leviathan").with_icon(tema::icono()).with_inner_size([1440.0, 900.0]).with_min_inner_size([960.0, 600.0]),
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
fn copiar_nueva(de: &Path, en: &Path) -> std::io::Result<PathBuf> {
    fn copia(de: &Path, a: &Path) -> std::io::Result<()> {
        std::fs::create_dir(a)?;
        for e in std::fs::read_dir(de)? {
            let e = e?;
            let d = a.join(e.file_name());
            if e.file_type()?.is_dir() { copia(&e.path(), &d)? } else { std::fs::copy(e.path(), d)?; }
        }
        Ok(())
    }
    let d = std::iter::once("proyecto".to_string()).chain((2..).map(|k| format!("proyecto_{k}"))).map(|n| en.join(n)).find(|d| !d.exists()).unwrap_or_else(|| en.join("proyecto"));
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
            vistas: vec![], doc: 0, funcion: None, archivo: None, abierta: None, linea: None, instr: None, palabra: None, ir_linea: None, ir_instr: None,
            ir_lista: false, filtrados: Default::default(), dibujo: Default::default(), historial: vec![], pos: 0, lista: Lista::Funciones, detalle: Detalle::Evidencia, filtro: String::new(), nivel: None, enfocar: None,
            busqueda: String::new(), hallazgos: None, consola: vec![], dialogo: None, tarea: None, error: None, cola: vec![], tx, rx, base, pref,
        }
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
        if self.tarea.is_some() {
            self.cola.push((ruta, bruto));
            return;
        }
        self.error = None;
        let nombre = ruta.file_name().unwrap_or_default().to_string_lossy().into_owned();
        let ctl = Arc::new(Control::default());
        self.tarea = Some(Tarea { ctl: ctl.clone(), inicio: Instant::now(), nombre: nombre.clone() });
        self.consola.push((false, format!("Analizando {}", ruta.display())));
        let (tx, ctx, base) = (self.tx.clone(), ctx.clone(), self.base.join("proyectos"));
        std::thread::spawn(move || {
            let huella = if ruta.is_dir() {
                // De una carpeta basta con saber si es la misma: leerla entera costaría lo que el análisis.
                Ok(sha256(std::path::absolute(&ruta).unwrap_or(ruta.clone()).as_os_str().as_encoded_bytes()))
            } else {
                std::fs::read(&ruta).map(|b| sha256(&b)).map_err(anyhow::Error::from)
            };
            let r = huella.and_then(|h| {
                let limpio: String = nombre.chars().map(|c| if c.is_alphanumeric() || c == '-' || c == '_' { c } else { '_' }).take(60).collect();
                let salida = base.join(format!("{limpio}-{}{}", &h[..12], bruto.map_or(String::new(), |x| format!("-{}-{:x}", x.maquina.nombre(), x.base))));
                // Un fallo interno con un archivo raro se informa, no deja la ventana esperando.
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| analizar(&ruta, &salida, &Opciones { bruto, ..Default::default() }, &ctl)))
                    .unwrap_or_else(|_| Err(anyhow::anyhow!("fallo interno al analizar {}", ruta.display())))
            });
            let _ = tx.send(Aviso::Listo(ruta, r));
            ctx.request_repaint();
        });
    }

    fn recibir(&mut self, ctx: &egui::Context) {
        while let Ok(a) = self.rx.try_recv() {
            match a {
                Aviso::Abrir(p) => self.analizar(p, ctx),
                Aviso::AbrirBruto(ruta) => self.preguntar_bruto(ruta),
                Aviso::Exportar(p) => {
                    let Some(v) = self.vista() else { continue };
                    match std::fs::write(&p, v.exportar_como(p.extension().and_then(|e| e.to_str()).unwrap_or("c"))) {
                        Ok(()) => self.consola.push((false, format!("Exportado a {}", p.display()))),
                        Err(e) => self.error = Some(format!("No se pudo exportar a {}: {e}", p.display())),
                    }
                }
                Aviso::ExportarProyecto(p) => {
                    let Some(v) = self.vista().filter(|v| v.proyecto().is_some()) else { continue };
                    match copiar_nueva(&v.doc.dir, &p) {
                        Ok(d) => self.consola.push((false, format!("Proyecto exportado a {}", d.display()))),
                        Err(e) => self.error = Some(format!("No se pudo exportar a {}: {e}", p.display())),
                    }
                }
                Aviso::Listo(ruta, r) => {
                    let Some(tarea) = self.tarea.take() else { continue };
                    let (t, cancelado) = (tarea.inicio.elapsed().as_secs_f32(), tarea.ctl.cancelar.load(Relaxed));
                    match r {
                        Ok(docs) => {
                            self.consola.push((false, format!("Análisis terminado en {t:.1} s: {} programa(s)", docs.len())));
                            self.recordar(&ruta);
                            let mut primero = None;
                            for d in docs {
                                // Reabrir un programa sustituye a la copia ya abierta.
                                match self.vistas.iter().position(|v| v.doc.dir == d.dir) {
                                    Some(j) => {
                                        self.vistas[j] = Vista::nueva(d);
                                        primero.get_or_insert(j);
                                    }
                                    None => {
                                        self.vistas.push(Vista::nueva(d));
                                        primero.get_or_insert(self.vistas.len() - 1);
                                    }
                                }
                            }
                            if let Some(i) = primero {
                                self.elegir_doc(i);
                            }
                        }
                        Err(_) if cancelado => self.consola.push((false, format!("Análisis de {} cancelado", tarea.nombre))),
                        Err(e) => {
                            let m = format!("No se pudo analizar {}: {e:#}", tarea.nombre);
                            self.consola.push((true, m.clone()));
                            self.error = Some(m);
                        }
                    }
                    if !self.cola.is_empty() {
                        let sig = self.cola.remove(0);
                        let error = self.error.take();
                        self.analizar_como(sig.0, sig.1, ctx);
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
        (self.hallazgos, self.nivel) = (None, None);
        self.filtro.clear();
        self.lista = Lista::Funciones;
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
            let k = v.archivos.iter().position(|a| paneles::es_codigo(a) && sirve(a)).or_else(|| v.archivos.iter().position(sirve)).unwrap_or(0);
            self.abrir_archivo(k);
        }
    }

    /// Abre una función y la añade al historial.
    fn ir_a(&mut self, doc: usize, f: usize) {
        if self.historial.get(self.pos) != Some(&(doc, f)) {
            self.historial.truncate(self.pos + 1);
            self.historial.push((doc, f));
            self.pos = self.historial.len() - 1;
        }
        self.mostrar(doc, f);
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
        if let Some(&(d, f)) = self.pos.checked_add_signed(paso).and_then(|p| self.historial.get(p)) {
            self.pos = self.pos.saturating_add_signed(paso);
            self.mostrar(d, f);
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
        let b = self.busqueda.to_lowercase();
        let Some(v) = self.vista().filter(|_| !b.is_empty()) else {
            self.hallazgos = None;
            return;
        };
        let mut r = vec![];
        let n = v.programa().map_or(v.archivos.len(), |p| p.funciones.len());
        'fuera: for i in 0..n {
            let ls = if v.programa().is_some() {
                v.abrir(i).lineas
            } else if let Some(d) = v.describir(i) {
                d
            } else {
                if v.imagen(i).is_some() { continue }
                datos::leer_texto(&v.archivos[i]).lines().map(String::from).collect()
            };
            for (k, l) in ls.iter().enumerate().filter(|(_, l)| l.to_lowercase().contains(&b)) {
                r.push((i, k, l.trim().chars().take(200).collect()));
                if r.len() == 1000 {
                    break 'fuera;
                }
            }
        }
        self.hallazgos = Some(r);
    }

    fn pedir_archivo(&self, ctx: &egui::Context) {
        let (tx, ctx) = (self.tx.clone(), ctx.clone());
        std::thread::spawn(move || {
            if let Some(p) = rfd::FileDialog::new().set_title("Abrir programa").pick_file() {
                let _ = tx.send(Aviso::Abrir(p));
                ctx.request_repaint();
            }
        });
    }
    /// Pregunta qué procesador es y dónde se carga.
    pub fn preguntar_bruto(&mut self, ruta: PathBuf) {
        self.preguntar(Dialogo::Bruto { ruta, maquina: Maquina::X86_64, base: "0x0".into(), error: None });
    }
    fn pedir_bruto(&self, ctx: &egui::Context) {
        let (tx, ctx) = (self.tx.clone(), ctx.clone());
        std::thread::spawn(move || {
            if let Some(p) = rfd::FileDialog::new().set_title("Abrir código máquina sin formato").pick_file() {
                let _ = tx.send(Aviso::AbrirBruto(p));
                ctx.request_repaint();
            }
        });
    }
    fn pedir_carpeta(&self, ctx: &egui::Context) {
        let (tx, ctx) = (self.tx.clone(), ctx.clone());
        std::thread::spawn(move || {
            if let Some(p) = rfd::FileDialog::new().set_title("Abrir la carpeta de un programa o un juego").pick_folder() {
                let _ = tx.send(Aviso::Abrir(p));
                ctx.request_repaint();
            }
        });
    }
    fn pedir_exportar(&self, ctx: &egui::Context) {
        if self.vista().is_some_and(|v| v.proyecto().is_some()) {
            let (tx, ctx) = (self.tx.clone(), ctx.clone());
            std::thread::spawn(move || {
                if let Some(p) = rfd::FileDialog::new().set_title("Carpeta donde exportar el proyecto").pick_folder() {
                    let _ = tx.send(Aviso::ExportarProyecto(p));
                    ctx.request_repaint();
                }
            });
            return;
        }
        let Some(v) = self.vista().filter(|v| v.programa().is_some()) else { return };
        let (tx, ctx, n) = (self.tx.clone(), ctx.clone(), format!("{}.c", v.doc.nombre));
        std::thread::spawn(move || {
            let d = rfd::FileDialog::new().set_title("Exportar programa").set_file_name(n).add_filter("Código C", &["c"]);
            if let Some(p) = crate::exportar::FORMATOS.iter().fold(d, |d, (e, t)| d.add_filter(*t, &[*e])).save_file() {
                let _ = tx.send(Aviso::Exportar(p));
                ctx.request_repaint();
            }
        });
    }

    fn pedir_renombrar(&mut self) {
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
            self.enfocar = Some("filtro");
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
        // Las teclas sueltas no deben actuar mientras se escribe.
        if ctx.text_edit_focused() {
            return;
        }
        if k(M::NONE, Key::G) {
            self.preguntar(Dialogo::IrA(String::new()));
        }
        if k(M::NONE, Key::L) {
            self.pedir_renombrar();
        }
        if k(M::NONE, Key::Semicolon) {
            self.pedir_comentario();
        }
        for (t, paso) in [(Key::ArrowDown, 1), (Key::ArrowUp, -1)] {
            if k(M::COMMAND, t) {
                let v = self.visibles();
                let i = self.funcion.and_then(|f| v.iter().position(|x| *x == f));
                if let Some(&f) = i.and_then(|i| i.checked_add_signed(paso)).and_then(|i| v.get(i)) {
                    self.ir_a(self.doc, f);
                }
            }
            if k(M::NONE, t) {
                let n = self.abierta.as_ref().map_or(0, |a| a.lineas.len());
                let i = self.linea.map_or(Some(0), |l| l.checked_add_signed(paso));
                if let Some(i) = i.filter(|i| *i < n) {
                    self.marcar_linea(i);
                    self.ir_linea = Some(i);
                }
            }
        }
    }
    /// Selecciona una línea de C y muestra sus instrucciones.
    fn marcar_linea(&mut self, i: usize) {
        self.linea = Some(i);
        self.instr = None;
        let d = self.abierta.as_ref().and_then(|a| a.dirs.get(i)?.first().copied());
        if let (Some(d), Some(f), Some(p)) = (d, self.funcion, self.vista().and_then(|v| v.programa())) {
            self.ir_instr = p.funciones[f].instrucciones.iter().position(|x| x.dir == d);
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
        for p in ctx.input(|i| i.raw.dropped_files.iter().map(|f| f.path().to_path_buf()).collect::<Vec<_>>()) {
            self.analizar(p, &ctx);
        }
        self.atajos(&ctx);
        if self.tarea.is_some() {
            ctx.request_repaint_after(std::time::Duration::from_millis(100));
        }
        self.barras(ui);
        if self.vistas.is_empty() {
            self.inicio(ui);
        } else {
            self.trabajo(ui);
        }
        self.dialogos(&ctx);
    }
    fn preguntar(&mut self, d: Dialogo) {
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
