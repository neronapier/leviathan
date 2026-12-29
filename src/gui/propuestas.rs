//! El panel de propuestas de la IA: pedirlas, ver cómo van y responder a cada una o a las que se ven.
//!
//! El modelo se lleva en otro hilo, que habla con su proceso. Aquí solo llegan propuestas ya comprobadas, y ninguna se
//! aplica sin que se acepte.
use super::paneles::{cuantos, lista, vacio};
use super::{tema, App, Aviso, Detalle, Dialogo, Pedido};
use crate::ia::{self, contraste::Hechos, proceso::{self, Ajustes, Fallo}, Clase, DeFuncion, Encargo, Idioma, Propuestas, Suceso};
use eframe::egui::{self, text::LayoutJob, Align, Button, Frame, Key, Layout, Rect, RichText, Sense, Ui, Vec2};
use egui_phosphor::regular as ic;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError, Sender};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Sin preguntas durante este tiempo, el modelo deja libre la memoria que ocupa.
const DESCANSO: Duration = Duration::from_secs(120);

struct Trabajo { ajustes: Ajustes, encargos: Vec<Encargo>, cancelar: Arc<AtomicBool> }
pub(super) enum Noticia {
    Listo(String),
    Hecha(String, u64, DeFuncion),
    Fallo(String, String),
    Fin(Result<(), Fallo>),
    Bajado(u64, u64),
    Modelo(Result<PathBuf, Fallo>),
}
struct Marcha { cancelar: Arc<AtomicBool>, hechas: usize, total: usize, propuestas: usize, fallos: usize, inicio: Instant, salida: PathBuf, que: String, baja: Option<(u64, u64)> }

/// Una propuesta como se ve en la lista.
#[derive(Clone)]
struct Fila { dir: u64, de: String, que: &'static str, antes: String, texto: String, motivo: String, modelo: String, grupo: bool }
type Vista_ = (usize, Option<usize>, bool, [bool; 3], u64);
/// Lo que solo se acepta en grupo si se marca.
const APARTE: [(Clase, &str); 3] = [(Clase::Funciones, "funciones"), (Clase::Parametros, "parámetros"), (Clase::Campos, "campos")];

#[derive(Default)]
pub(super) struct Ia {
    motor: Option<PathBuf>,
    hilo: Option<Sender<Trabajo>>,
    canal: Option<(Sender<Noticia>, Receiver<Noticia>)>,
    marcha: Option<Marcha>,
    /// Carpeta de resultados -> lo propuesto en ella.
    guardadas: HashMap<PathBuf, Propuestas>,
    sin_guardar: Option<Instant>,
    /// Sube con cada cambio de lo propuesto.
    vez: u64,
    /// Se ven las de todo el programa, no solo las de la función abierta.
    todas: bool,
    /// Cuáles de `APARTE` entran al aceptar en grupo. Vale para una vez.
    incluye: [bool; 3],
    filas: (Option<Vista_>, Arc<Vec<Fila>>),
}

fn trabajador(rx: Receiver<Trabajo>, tx: Sender<Noticia>, ctx: egui::Context) {
    let mut proceso = None;
    loop {
        let t = match rx.recv_timeout(DESCANSO) {
            Ok(t) => t,
            Err(RecvTimeoutError::Timeout) => { proceso = None; continue }
            Err(RecvTimeoutError::Disconnected) => return,
        };
        let di = |n| { let _ = tx.send(n); ctx.request_repaint() };
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ia::trabajar(&t.ajustes, &t.encargos, &mut proceso, &t.cancelar, &mut |s| di(match s {
            Suceso::Listo(l) => Noticia::Listo(format!("{} en {}", l.modelo, l.donde)),
            Suceso::Hecha { huella, dir, de } => Noticia::Hecha(huella, dir, de),
            Suceso::Fallo { nombre, motivo } => Noticia::Fallo(nombre, motivo),
        })))).unwrap_or_else(|_| Err(Fallo::Proceso("fallo interno al preguntar".into())));
        di(Noticia::Fin(r));
    }
}

impl App {
    /// ¿Hay algo que cancelar en la IA?
    pub(super) fn ia_ocupada(&self) -> bool { self.ia.marcha.is_some() }
    /// Las que esperan respuesta en el programa que se ve.
    pub fn propuestas(&self) -> usize {
        let Some((s, h)) = self.sitio_ia() else { return 0 };
        self.ia.guardadas.get(&s).map_or(0, |p| p.pendientes(&h).len())
    }
    pub fn ia_trabajando(&self) -> bool { self.ia_ocupada() }
    /// Otro programa que lleve el modelo, en lugar del que está junto a Leviathan.
    pub fn con_motor(mut self, m: PathBuf) -> App {
        self.ia.motor = Some(m);
        self
    }
    fn motor_ia(&self) -> Result<PathBuf, String> {
        self.ia.motor.clone().or_else(proceso::motor).ok_or_else(|| "No está «leviathan-ia», el programa que lleva el modelo: ponlo en la carpeta de Leviathan.".into())
    }
    fn sitio_ia(&self) -> Option<(PathBuf, String)> {
        let v = self.vista()?;
        Some((self.origenes.get(&v.doc.dir)?.salida.clone(), v.programa()?.huella.clone()))
    }
    /// Lee las que ya había de un programa que se acaba de abrir.
    pub(super) fn leer_propuestas(&mut self, salida: &Path) {
        if !self.ia.guardadas.contains_key(salida) { self.ia.guardadas.insert(salida.into(), Propuestas::cargar(salida)); }
        self.ia.vez += 1;
    }
    pub(super) fn cancelar_ia(&mut self) {
        if let Some(m) = &self.ia.marcha { m.cancelar.store(true, Relaxed) }
    }
    /// Al cerrar: que no quede el proceso con el modelo cargado.
    pub(super) fn cerrar_ia(&mut self) {
        self.cancelar_ia();
        self.guardar_propuestas();
        self.ia.hilo = None;
        let fin = Instant::now() + Duration::from_secs(3);
        let Some((tx, rx)) = self.ia.canal.take() else { return };
        // El hilo suelta su extremo cuando ya ha cerrado el proceso.
        drop(tx);
        while Instant::now() < fin && !matches!(rx.recv_timeout(Duration::from_millis(50)), Err(RecvTimeoutError::Disconnected)) {}
    }
    fn guardar_propuestas(&mut self) {
        if self.ia.sin_guardar.take().is_none() { return }
        let Some(s) = self.ia.marcha.as_ref().map(|m| m.salida.clone()) else { return };
        if let Some(Err(e)) = self.ia.guardadas.get(&s).map(|p| p.guardar(&s)) { self.error = Some(e) }
    }
    fn canal_ia(&mut self) -> Sender<Noticia> {
        self.ia.canal.get_or_insert_with(channel).0.clone()
    }

    /// Pide propuestas para la función abierta o para todas las que no tienen nombre.
    pub(super) fn pedir_propuestas(&mut self, todas: bool, ctx: &egui::Context) {
        self.detalle = Detalle::Propuestas;
        if self.ia_ocupada() { self.error = Some("La IA ya está leyendo otras funciones: espera a que acabe o cancélalo.".into()); return }
        let (Some((salida, _)), Some(v)) = (self.sitio_ia(), self.vista()) else { return };
        let Some(p) = v.programa() else { return };
        let Some(modelo) = self.pref.ia_modelo.clone() else { return };
        let idioma = if self.pref.ia_espanol { Idioma::Espanol } else { Idioma::Ingles };
        let cuales = if todas { ia::orden(p, &(0..p.funciones.len()).filter(|i| ia::sin_nombre(v, &p.funciones[*i])).collect::<Vec<_>>()) } else { self.funcion.into_iter().collect() };
        let h = Hechos::de(v, &cuales);
        let encargos: Vec<Encargo> = cuales.into_iter().filter_map(|i| ia::encargo(v, &h, i, idioma, ia::MINIMO)).collect();
        if encargos.is_empty() {
            self.error = Some(if todas { "Todas las funciones con código tienen ya nombre." } else { "Esta función no se pudo decompilar: no hay código que leer." }.into());
            return;
        }
        let motor = match self.motor_ia() { Ok(m) => m, Err(e) => { self.error = Some(e); return } };
        if let Err(e) = proceso::comprobar_modelo(&modelo) { self.error = Some(format!("No se puede usar el modelo elegido: {e}.")); return }
        self.error = None;
        let cancelar = Arc::new(AtomicBool::new(false));
        let que = if todas { "todas las funciones sin nombre".into() } else { encargos[0].nombre.clone() };
        self.ia.marcha = Some(Marcha { cancelar: cancelar.clone(), hechas: 0, total: encargos.len(), propuestas: 0, fallos: 0, inicio: Instant::now(), salida, que, baja: None });
        self.ia.todas = todas;
        let tx = self.canal_ia();
        let t = Trabajo { ajustes: Ajustes { motor, modelo, cpu: false }, encargos, cancelar };
        let hilo = self.ia.hilo.get_or_insert_with(|| {
            let (h, rx) = channel();
            let ctx = ctx.clone();
            std::thread::spawn(move || trabajador(rx, tx, ctx));
            h
        });
        if hilo.send(t).is_err() { (self.ia.hilo, self.ia.marcha) = (None, None) }
    }
    pub(super) fn bajar_modelo(&mut self, id: String, carpeta: PathBuf, ctx: &egui::Context) {
        let Some(motor) = self.motor_ia().ok().filter(|_| !self.ia_ocupada()) else { return };
        let cancelar = Arc::new(AtomicBool::new(false));
        self.ia.marcha = Some(Marcha { cancelar: cancelar.clone(), hechas: 0, total: 0, propuestas: 0, fallos: 0, inicio: Instant::now(), salida: PathBuf::new(), que: id.clone(), baja: Some((0, 0)) });
        self.detalle = Detalle::Propuestas;
        let (tx, ctx) = (self.canal_ia(), ctx.clone());
        std::thread::spawn(move || {
            let r = proceso::descargar(&motor, &id, &carpeta, &cancelar, &mut |h, t| { let _ = tx.send(Noticia::Bajado(h, t)); ctx.request_repaint() });
            let _ = tx.send(Noticia::Modelo(r));
            ctx.request_repaint();
        });
    }

    pub(super) fn recibir_ia(&mut self) {
        let mut v = vec![];
        if let Some((_, rx)) = &self.ia.canal { while let Ok(n) = rx.try_recv() { v.push(n) } }
        for n in v {
            match n {
                Noticia::Listo(t) => self.consola.push((false, format!("IA: {t}"))),
                Noticia::Hecha(huella, dir, de) => {
                    let Some(m) = &mut self.ia.marcha else { continue };
                    m.hechas += 1;
                    m.propuestas += de.propuestas.len();
                    self.ia.guardadas.entry(m.salida.clone()).or_default().poner(&huella, dir, de);
                    self.ia.vez += 1;
                    self.ia.sin_guardar.get_or_insert_with(Instant::now);
                    if self.ia.sin_guardar.is_some_and(|t| t.elapsed() > Duration::from_secs(2)) { self.guardar_propuestas() }
                }
                Noticia::Fallo(n, e) => {
                    self.consola.push((true, format!("IA: {n}: {e}")));
                    if let Some(m) = &mut self.ia.marcha { (m.hechas, m.fallos) = (m.hechas + 1, m.fallos + 1) }
                }
                Noticia::Fin(r) => {
                    self.guardar_propuestas();
                    let Some(m) = self.ia.marcha.take() else { continue };
                    let t = m.inicio.elapsed().as_secs_f32();
                    match r {
                        Err(Fallo::Cancelado) => self.consola.push((false, format!("IA: cancelado tras {} de {} funciones; lo ya propuesto se conserva", m.hechas, m.total))),
                        Err(Fallo::Proceso(e) | Fallo::Pregunta(e)) => self.error = Some(format!("La IA no ha podido seguir: {e}. El análisis no se ha tocado; puedes volver a pedirlo o elegir otro modelo.")),
                        Ok(()) if m.hechas == m.fallos => self.error = Some("La IA no ha podido leer esta función. El motivo está en Consola.".into()),
                        Ok(()) => self.consola.push((false, format!("IA: {} para {} en {t:.1} s{}", cuantos(m.propuestas, "propuesta", "propuestas"), cuantos(m.hechas, "función", "funciones"), if m.fallos > 0 { format!("; {} no se han podido leer", m.fallos) } else { String::new() }))),
                    }
                }
                Noticia::Bajado(h, t) => if let Some(m) = &mut self.ia.marcha { m.baja = Some((h, t)) },
                Noticia::Modelo(r) => {
                    self.ia.marcha = None;
                    match r {
                        Ok(p) => {
                            self.consola.push((false, format!("Modelo guardado en {}", p.display())));
                            self.elegido_modelo(p);
                        }
                        Err(Fallo::Cancelado) => self.consola.push((false, "Descarga cancelada".into())),
                        Err(Fallo::Proceso(e) | Fallo::Pregunta(e)) => self.error = Some(format!("No se pudo descargar el modelo: {e}. Vuelve a intentarlo.")),
                    }
                }
            }
        }
    }
    pub(super) fn elegido_modelo(&mut self, p: PathBuf) {
        match proceso::comprobar_modelo(&p) {
            Ok(()) => { (self.pref.ia_modelo, self.error) = (Some(p), None); self.guardar_pref() }
            Err(e) => self.error = Some(format!("No se puede usar: {e}.")),
        }
    }
    pub(super) fn ofrecer_modelos(&mut self) {
        match self.motor_ia().and_then(|m| proceso::descargables(&m)) { Ok(v) => self.preguntar(Dialogo::Modelos(v)), Err(e) => self.error = Some(e) }
    }

    fn responder_ia(&mut self, cuales: &[(u64, String)], acepta: bool, ctx: &egui::Context) {
        let Some((salida, huella)) = self.sitio_ia() else { return };
        let Some(ps) = self.ia.guardadas.get_mut(&salida) else { return };
        self.ia.vez += 1;
        if !acepta {
            if let Err(e) = ia::rechazar(ps, &salida, &huella, cuales) { self.error = Some(e) }
            return;
        }
        let r = match ia::aceptar(&mut self.vistas[self.doc], ps, &salida, cuales) { Ok(r) => r, Err(e) => { self.error = Some(e); return } };
        // Se ven ya: el resto llega cuando termine de repetirse.
        for (d, n) in &r.nombres { let _ = self.vistas[self.doc].adelantar(*d, n); }
        self.error = r.fallos.first().map(|(q, e)| match r.fallos.len() { 1 => format!("{q}: {e}."), n => format!("{n} propuestas no se han podido aplicar y siguen en la lista. La primera, {q}: {e}.") });
        self.consola.extend(r.fallos.iter().map(|(q, e)| (true, format!("IA: {q}: {e}"))));
        self.refrescar();
        if r.repetir && let Some(o) = self.vista().and_then(|v| self.origenes.get(&v.doc.dir)).cloned() {
            let de = self.funcion.and_then(|f| Some(self.vista()?.programa()?.funciones.get(f)?.dir)).unwrap_or(0);
            let e = self.error.take();
            self.repetir(o.ruta, o.bruto, Some(de), ctx);
            self.error = e;
        }
    }
    fn filas_ia(&mut self) -> Arc<Vec<Fila>> {
        let clave = (self.doc, self.funcion, self.ia.todas, self.ia.incluye, self.ia.vez);
        if self.ia.filas.0 != Some(clave) {
            let suya = self.funcion.and_then(|f| Some(self.vista()?.programa()?.funciones.get(f)?.dir));
            let incluye: Vec<Clase> = APARTE.iter().zip(self.ia.incluye).filter(|x| x.1).map(|x| x.0.0).collect();
            let v = self.sitio_ia().and_then(|(s, h)| Some(self.ia.guardadas.get(&s)?.pendientes(&h).into_iter().filter(|(d, _, _)| self.ia.todas || Some(*d) == suya).map(|(d, f, p)| Fila {
                dir: d, de: p.de.clone(), que: p.que(), antes: p.antes.clone(), texto: p.texto.clone(), motivo: p.motivo.clone(), modelo: f.modelo.clone(), grupo: p.en_grupo(&incluye),
            }).collect())).unwrap_or_default();
            self.ia.filas = (Some(clave), Arc::new(v));
        }
        self.ia.filas.1.clone()
    }

    pub(super) fn panel_propuestas(&mut self, ui: &mut Ui) {
        let ctx = ui.ctx().clone();
        let q = tema::p(ui);
        let filas = self.filas_ia();
        // Que el panel no encoja cuando hay poco que decir.
        ui.set_min_height(ui.available_height());
        ui.add_space(6.0);
        let mut responde: Option<(Vec<(u64, String)>, bool)> = None;
        ui.horizontal(|ui| {
            ui.add_space(8.0);
            if let Some(m) = &self.ia.marcha {
                let parado = m.cancelar.load(Relaxed);
                ui.spinner();
                let t = match m.baja {
                    Some((_, 0)) => "Empezando la descarga".into(),
                    Some((h, t)) => format!("Descargando el modelo: {:.1} de {:.1} GB", h as f64 / 1e9, t as f64 / 1e9),
                    None if m.hechas == 0 => format!("Cargando el modelo y leyendo {}", m.que),
                    None => format!("Leídas {} de {}, {}", m.hechas, cuantos(m.total, "función", "funciones"), cuantos(m.propuestas, "propuesta", "propuestas")),
                };
                ui.scope(|ui| {
                    ui.set_max_width((ui.available_width() - 330.0).max(120.0));
                    ui.add(egui::Label::new(&t).truncate()).on_hover_text(&t);
                });
                if ui.add_enabled(!parado, Button::new(if parado { "Cancelando…" } else { "Cancelar" })).on_hover_text("Esc").clicked() { m.cancelar.store(true, Relaxed) }
                ctx.request_repaint_after(Duration::from_millis(100));
            } else if self.pref.ia_modelo.is_some() {
                if ui.button("Pedir para esta función").on_hover_text("P").clicked() { self.pedir_propuestas(false, &ctx) }
                if ui.button("Pedir para todas").on_hover_text("Las que no tienen nombre. Con muchas puede tardar; se puede cancelar.").clicked() { self.pedir_propuestas(true, &ctx) }
            }
            if self.pref.ia_modelo.is_none() { return }
            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                ui.add_space(8.0);
                self.opciones_ia(ui, &ctx);
                if filas.is_empty() || self.ia.marcha.is_some() { return }
                ui.with_layout(Layout::left_to_right(Align::Center), |ui| {
                    ui.add_space(8.0);
                    let t = format!("Sin comprobar: {}", ia::ACIERTO);
                    ui.add(egui::Label::new(RichText::new(&t).color(q.tenue)).truncate()).on_hover_text(format!("{t}. Medido con programas de nombres conocidos.\nModelo: {}", filas[0].modelo));
                });
            });
        });
        ui.add_space(4.0);
        if self.pref.ia_modelo.is_none() {
            Frame::NONE.inner_margin(egui::Margin::symmetric(10, 0)).show(ui, |ui| {
                ui.add(egui::Label::new("Una IA puede proponer nombres y un resumen de cada función. Se ejecuta en este equipo y nada del programa sale de él. Lo que propone no cambia nada hasta que lo aceptas.").wrap());
                ui.add_space(8.0);
                if self.ia.marcha.is_some() { return }
                ui.horizontal(|ui| {
                    if ui.button("Elegir modelo…").on_hover_text("Un archivo GGUF de la familia Qwen2.5 o Qwen3").clicked() { self.pedir_modelo(&ctx) }
                    if ui.button("Descargar uno…").clicked() { self.ofrecer_modelos() }
                });
            });
            return;
        }
        ui.horizontal(|ui| {
            ui.add_space(8.0);
            if ui.selectable_label(!self.ia.todas, "Esta función").clicked() { self.ia.todas = false }
            if ui.selectable_label(self.ia.todas, "Todo el programa").clicked() { self.ia.todas = true }
            if filas.is_empty() { return }
            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                ui.add_space(8.0);
                if filas.len() > 1 {
                    let de = |f: &Fila| (f.dir, f.de.clone());
                    if ui.button(format!("Rechazar las {}", filas.len())).clicked() { responde = Some((filas.iter().map(de).collect(), false)) }
                    let grupo: Vec<_> = filas.iter().filter(|f| f.grupo).map(de).collect();
                    self.grupo_ia(ui);
                    let que = if self.ia.incluye == [false; 3] { "resúmenes y variables" } else { "marcadas" };
                    if ui.add_enabled(!grupo.is_empty(), Button::new(format!("Aceptar {que} ({})", grupo.len()))).clicked() { responde = Some((grupo, true)) }
                }
            });
        });
        ui.add_space(4.0);
        if filas.is_empty() {
            let t = if self.ia.marcha.is_some() { "Las propuestas aparecerán aquí a medida que lleguen." }
                else if self.propuestas() > 0 { "Esta función no tiene propuestas en espera; otras sí. Están en «Todo el programa»." }
                else { "No hay propuestas en espera. Pídelas y decide cuáles se aplican: ninguna cambia el código hasta que la aceptas." };
            return vacio(ui, t);
        }
        ui.spacing_mut().item_spacing.y = 0.0;
        let mut ir = None;
        let nombres: HashMap<u64, String> = if self.ia.todas { self.vista().and_then(|v| Some((v, v.programa()?))).map(|(v, p)| filas.iter().filter_map(|f| Some((f.dir, v.nombre(&p.funciones[*v.por_dir.get(&f.dir)?])))).collect()).unwrap_or_default() } else { HashMap::new() };
        lista(ui, "propuestas", filas.len(), None, None, |ui, k, r| {
            let f = &filas[k];
            let r = fila(ui, r, f, nombres.get(&f.dir).map(String::as_str), &mut |si| responde = Some((vec![(f.dir, f.de.clone())], si)));
            if r.has_focus() {
                let (si, no) = ui.input_mut(|i| (i.consume_key(egui::Modifiers::NONE, Key::A), i.consume_key(egui::Modifiers::NONE, Key::Delete)));
                if si || no { responde = Some((vec![(f.dir, f.de.clone())], si)) }
            }
            if r.clicked() { ir = Some(f.clone()) }
        });
        if let Some(f) = ir && let Some(i) = self.vista().and_then(|v| v.por_dir.get(&f.dir).copied()) {
            if self.funcion != Some(i) { self.ir_a(self.doc, i) }
            let w = if f.que == "Campo" { f.antes.rsplit('.').next().unwrap_or_default() } else { &f.antes[..] };
            if !w.is_empty() { self.elegir(w) }
        }
        if let Some((v, si)) = responde {
            if si && v.len() > 1 { self.ia.incluye = [false; 3] }
            self.responder_ia(&v, si, &ctx)
        }
    }
    /// Qué más entra al aceptar en grupo.
    fn grupo_ia(&mut self, ui: &mut Ui) {
        use egui::containers::menu::{MenuButton, MenuConfig};
        let sigue = MenuConfig::new().close_behavior(egui::PopupCloseBehavior::CloseOnClickOutside);
        let r = MenuButton::new(RichText::new(ic::CARET_DOWN).size(14.0)).config(sigue).ui(ui, |ui| {
            ui.set_max_width(290.0);
            ui.label("Aceptar en grupo también:");
            for ((_, t), si) in APARTE.iter().zip(&mut self.ia.incluye) { ui.checkbox(si, format!("Nombres de {t}")); }
            ui.add(egui::Label::new(RichText::new("Se leen desde otras funciones: uno equivocado engaña en todas. Mejor de uno en uno.").color(tema::p(ui).tenue)).wrap());
        }).0.on_hover_text("Qué se acepta en grupo");
        r.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, "Qué se acepta en grupo"));
    }
    pub(super) fn pedir_modelo(&self, ctx: &egui::Context) { self.pedir_ruta(ctx, Pedido::Modelo, Aviso::Modelo) }
    fn opciones_ia(&mut self, ui: &mut Ui, ctx: &egui::Context) {
        let n = self.pref.ia_modelo.as_ref().map(|p| p.file_stem().unwrap_or_default().to_string_lossy().into_owned()).unwrap_or_default();
        let r = ui.menu_button(RichText::new(ic::GEAR_SIX).size(16.0), |ui| {
            ui.label(RichText::new(format!("Modelo: {n}")).color(tema::p(ui).tenue));
            let libre = self.ia.marcha.is_none();
            if ui.add_enabled(libre, Button::new("Elegir otro modelo…")).clicked() { self.pedir_modelo(ctx); ui.close() }
            if ui.add_enabled(libre, Button::new("Descargar un modelo…")).clicked() { self.ofrecer_modelos(); ui.close() }
            ui.separator();
            for (es, t) in [(false, "Nombres en inglés"), (true, "Nombres en español")] {
                if ui.radio(self.pref.ia_espanol == es, t).clicked() { self.pref.ia_espanol = es; self.guardar_pref(); ui.close() }
            }
        }).response.on_hover_text("Modelo e idioma de los nombres");
        r.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, "Modelo e idioma de los nombres"));
    }
}

/// Qué es, cómo se llama y cómo se llamaría, y por qué.
fn fila(ui: &mut Ui, resp: egui::Response, f: &Fila, funcion: Option<&str>, responde: &mut dyn FnMut(bool)) -> egui::Response {
    let q = tema::p(ui);
    let r = resp.rect;
    let que = if f.antes.is_empty() { format!("{}: {}", ia::SIN_COMPROBAR, f.texto) } else { format!("{} {}: {}. {}", f.que, f.antes, f.texto, f.motivo) };
    resp.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, format!("Propuesta de la IA. {que}")));
    if resp.hovered() || resp.has_focus() { ui.painter().rect_filled(r, 0.0, q.sobre); }
    let texto = |ui: &Ui, t: &str, fuente: egui::FontId, c: egui::Color32, x: f32, ancho: f32| -> f32 {
        let mut j = LayoutJob::simple_singleline(t.into(), fuente, c);
        j.wrap = egui::text::TextWrapping::truncate_at_width(ancho.max(0.0));
        let g = ui.painter().layout_job(j);
        let w = g.size().x;
        ui.painter().galley(egui::pos2(x, r.center().y - g.size().y / 2.0), g, c);
        x + w
    };
    let cuerpo = egui::FontId::proportional(13.0);
    let mut fin = r.right() - 8.0;
    for (icono, t, si) in [(ic::X, "Rechazar (Supr)", false), (ic::CHECK, "Aceptar (A)", true)] {
        let b = ui.put(Rect::from_min_max(egui::pos2(fin - 26.0, r.top() + 1.0), egui::pos2(fin, r.bottom() - 1.0)), Button::new(RichText::new(icono).size(14.0)).sense(Sense::CLICK).min_size(Vec2::new(26.0, 21.0))).on_hover_text(t);
        let quien = format!("{} {}", if si { "Aceptar" } else { "Rechazar" }, f.texto);
        b.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, &quien));
        if b.clicked() { responde(si) }
        fin -= 30.0;
    }
    fin -= 10.0;
    let mut x = r.left() + 10.0;
    if let Some(n) = funcion { texto(ui, n, tema::mono(), q.tenue, x, 150.0); x += 160.0 }
    texto(ui, f.que, cuerpo.clone(), q.tenue, x, 70.0);
    x += 76.0;
    if !f.antes.is_empty() {
        let mitad = (fin - x) * 0.6;
        x = texto(ui, &f.antes, tema::mono(), q.tenue, x, mitad * 0.5) + 8.0;
        x = texto(ui, ic::ARROW_RIGHT, cuerpo.clone(), q.tenue, x, 20.0) + 8.0;
        x = texto(ui, &f.texto, tema::mono(), q.texto, x, mitad * 0.5) + 16.0;
        texto(ui, &f.motivo, cuerpo, q.tenue, x, fin - x);
        resp.on_hover_text(if f.motivo.is_empty() { "La IA no ha dado un motivo.".into() } else { f.motivo.clone() })
    } else {
        x = texto(ui, "Sin comprobar:", cuerpo.clone(), q.tenue, x, fin - x) + 6.0;
        texto(ui, &f.texto, cuerpo, q.texto, x, fin - x);
        resp.on_hover_text(format!("{}: {}", ia::SIN_COMPROBAR, f.texto))
    }
}
