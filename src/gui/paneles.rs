//! Dibujo de cada zona de la ventana.
use rayon::prelude::*;
use super::codigo::{Accion, cabecera, colorear, filas, formato, Aspecto, Lengua};
use super::datos::{clave, Vista};
use super::tema::{self, marca, media, mono, Cat};
use crate::bruto::{Bruto, Maquina};
use super::{App, Detalle, Dialogo, Lista};
use crate::analisis::Contenido;
use crate::modelo::parse_hex;
use eframe::egui::{self, text::LayoutJob, Align, Button, CentralPanel, Frame, Key, Layout, Panel, Rect, RichText, ScrollArea, Sense, Stroke, TextEdit, Ui, Vec2};
use egui_phosphor::regular as ic;
use lev_proyecto::proyecto::{Certeza, ClaseRelacion, Origen, Sujeto};
use std::collections::HashSet;
use std::sync::atomic::Ordering::Relaxed;

pub(super) fn lengua(p: &std::path::Path) -> Lengua {
    match p.extension().and_then(|e| e.to_str()) {
        Some("java" | "kt") => Lengua::Java,
        Some("cs") => Lengua::CSharp,
        Some("py" | "rpy") => Lengua::Python,
        Some("js" | "mjs" | "cjs" | "jsx" | "ts" | "tsx") => Lengua::JavaScript,
        Some("gd") => Lengua::GDScript,
        Some("lua") => Lengua::Lua,
        Some("gml" | "as") => Lengua::JavaScript,
        Some("c" | "h") => Lengua::C,
        _ => Lengua::Texto,
    }
}

pub fn es_codigo(p: &std::path::Path) -> bool {
    lengua(p) != Lengua::Texto
}

const ALTO: f32 = 23.0;

/// Filas que se recorren con el teclado. Son una sola parada del tabulador: arriba, abajo, página, inicio y fin llevan el
/// foco de una a otra y la lista lo sigue. `ir` pone una a la vista; `pinta` recibe cuál es y su sitio.
pub(super) fn lista(ui: &mut Ui, id: &str, n: usize, ir: Option<usize>, sel: Option<usize>, mut pinta: impl FnMut(&mut Ui, usize, egui::Response)) {
    if n == 0 { return }
    ui.spacing_mut().item_spacing.y = 0.0;
    let base = egui::Id::unique(("lista", id));
    let (mut k, mut visto) = ui.data(|d| d.get_temp::<(usize, (f32, f32))>(base)).unwrap_or((sel.unwrap_or(0), (0.0, 0.0)));
    k = ir.unwrap_or(k).min(n - 1);
    let mut area = ScrollArea::vertical().id_salt(id).auto_shrink(false);
    if let Some(i) = ir { area = area.vertical_scroll_offset((i as f32 * ALTO - ui.available_height() / 2.0).max(0.0)) }
    if ui.memory(|m| m.focused()) == Some(base.with(k)) {
        ui.memory_mut(|m| m.set_focus_lock_filter(base.with(k), egui::EventFilter { vertical_arrows: true, ..Default::default() }));
        let pagina = ((visto.1 / ALTO) as usize).max(2) - 1;
        let a = ui.input_mut(|i| {
            let mut k = k;
            for (t, f) in [(Key::ArrowDown, 1isize), (Key::ArrowUp, -1), (Key::PageDown, pagina as isize), (Key::PageUp, -(pagina as isize)), (Key::Home, isize::MIN / 2), (Key::End, isize::MAX / 2)] {
                if i.consume_key(egui::Modifiers::NONE, t) { k = (k as isize).saturating_add(f).clamp(0, n as isize - 1) as usize }
            }
            k
        });
        if a != k {
            k = a;
            ui.memory_mut(|m| m.request_focus(base.with(k)));
            let y = k as f32 * ALTO;
            if y < visto.0 || y + ALTO > visto.0 + visto.1 { area = area.vertical_scroll_offset(if y < visto.0 { y } else { y + ALTO - visto.1 }) }
        }
    }
    let o = area.show_rows(ui, ALTO, n, |ui, rango| {
        // Si la suya no está a la vista, el tabulador entra por la primera que sí.
        let parada = if rango.contains(&k) { k } else { rango.start };
        for i in rango {
            let (r, _) = ui.allocate_exact_size(Vec2::new(ui.available_width(), ALTO), Sense::hover());
            let resp = ui.interact(r, base.with(i), if i == parada { Sense::click() } else { Sense::CLICK });
            if resp.clicked() || resp.has_focus() { k = i }
            pinta(ui, i, resp);
        }
    });
    visto = (o.state.clamped_offset().y, o.inner_rect.height());
    ui.data_mut(|d| d.insert_temp(base, (k, visto)));
}
/// En Wayland, winit 0.30 no avisa de lo que se suelta: mejor no prometerlo.
fn se_puede_soltar() -> bool {
    !cfg!(target_os = "linux") || ["WAYLAND_DISPLAY", "WAYLAND_SOCKET"].iter().all(|v| std::env::var_os(v).is_none_or(|x| x.is_empty()))
}
/// Mientras se arrastra algo por encima: que se sepa que se puede soltar, y qué pasará.
pub(super) fn soltar(ctx: &egui::Context, n: usize) {
    let q = if ctx.global_style().visuals.dark_mode { &tema::OSCURO } else { &tema::CLARO };
    let r = ctx.content_rect();
    let p = ctx.layer_painter(egui::LayerId::new(egui::Order::Foreground, egui::Id::unique("soltar")));
    p.rect_filled(r, 0.0, q.hoja.gamma_multiply(0.9));
    p.rect_stroke(r.shrink(12.0), 6.0, Stroke::new(2.0, q.acento), egui::StrokeKind::Inside);
    p.text(r.center(), egui::Align2::CENTER_CENTER, if n == 1 { "Suelta para abrirlo".into() } else { format!("Suelta para abrir los {n}") }, egui::FontId::proportional(20.0), q.texto);
}
/// El sitio de una fila que no está en una lista.
fn suelta(ui: &mut Ui) -> egui::Response {
    ui.allocate_exact_size(Vec2::new(ui.available_width(), ALTO), Sense::click()).1
}

/// Fila de lista: marca opcional, texto recortado y dato a la derecha.
fn fila(ui: &mut Ui, resp: egui::Response, sel: bool, cat: Option<Cat>, texto: &str, dato: &str) -> egui::Response {
    fila_(ui, resp, sel, cat, texto, dato, false)
}
/// Lo que cabe de un nombre, contando desde el final, si no cabe entero.
pub(super) fn el_final(ui: &Ui, texto: &str, hueco: f32) -> Option<String> {
    let caben = (hueco / ui.painter().layout_no_wrap("0".into(), mono(), egui::Color32::WHITE).size().x) as usize;
    let largo = texto.chars().count();
    (largo > caben).then(|| format!("…{}", texto.chars().skip(largo + 1 - caben.max(1)).collect::<String>()))
}
/// `ruta`: si no cabe pierde el principio, porque lo que la distingue va al final.
fn fila_(ui: &mut Ui, resp: egui::Response, sel: bool, cat: Option<Cat>, texto: &str, dato: &str, ruta: bool) -> egui::Response {
    let q = tema::p(ui);
    let r = resp.rect;
    resp.widget_info(|| egui::WidgetInfo::selected(egui::Role::Button, true, sel, texto));
    let fondo = if sel { Some(q.seleccion) } else if resp.hovered() { Some(q.sobre) } else { None };
    if let Some(f) = fondo {
        ui.painter().rect_filled(r, 0.0, f);
    }
    let mut x = r.left() + 10.0;
    if let Some(c) = cat {
        marca(ui.painter(), egui::pos2(x + 5.0, r.center().y), c, q);
        x += 18.0;
    }
    let d = ui.painter().layout_no_wrap(dato.into(), egui::FontId::new(12.0, egui::FontFamily::Monospace), q.tenue);
    let fin = r.right() - 10.0 - d.size().x;
    ui.painter().galley(egui::pos2(fin, r.center().y - d.size().y / 2.0), d, q.tenue);
    let hueco = (fin - x - 10.0).max(20.0);
    let final_ = if ruta { el_final(ui, texto, hueco) } else { None };
    let sin_principio = final_.is_some();
    let visible = final_.unwrap_or_else(|| texto.replace('\n', "↵"));
    let mut job = LayoutJob::single_section(visible, formato(q.texto));
    job.wrap = egui::text::TextWrapping::truncate_at_width(hueco);
    let g = ui.painter().layout_job(job);
    let cortado = g.elided || sin_principio;
    ui.painter().galley(egui::pos2(x, r.center().y - g.size().y / 2.0), g, q.texto);
    if cortado { resp.on_hover_text(texto.chars().take(600).collect::<String>()) } else { resp }
}

/// Caracteres que se dibujan de una línea.
const LARGO: usize = 4000;
const NATIVO: &[(Accion, &str, &str)] = &[(Accion::Ir, "Ir a la función", "Intro"), (Accion::Renombrar, "Renombrar…", "L"), (Accion::Firma, "Cambiar firma…", "Y"), (Accion::Comentar, "Comentar…", ";")];
const GESTIONADO: &[(Accion, &str, &str)] = &[(Accion::Ir, "Ir a donde se define", "Intro"), (Accion::Renombrar, "Renombrar…", "L")];

pub(super) fn cuantos(n: usize, uno: &str, varios: &str) -> String {
    format!("{n} {}", if n == 1 { uno } else { varios })
}

fn origen(v: &Vista, m: usize) -> &'static str {
    match v.proyecto().and_then(|p| p.modulos.get(m)).map(|m| m.origen) {
        Some(Origen::Propio) => "propio",
        Some(Origen::Arranque) => "arranque",
        Some(Origen::Biblioteca) => "biblioteca",
        Some(Origen::Compilador) => "compilador",
        None => "",
    }
}

pub(super) fn vacio(ui: &mut Ui, t: &str) {
    Frame::NONE.inner_margin(egui::Margin::symmetric(10, 8)).show(ui, |ui| ui.add(egui::Label::new(RichText::new(t).color(tema::p(ui).tenue)).wrap()));
}

fn hoja(ui: &Ui) -> Frame {
    Frame::NONE.fill(tema::p(ui).hoja)
}
fn panel(ui: &Ui) -> Frame {
    Frame::NONE.fill(tema::p(ui).panel)
}

impl App {
    pub(super) fn barras(&mut self, ui: &mut Ui) {
        let ctx = ui.ctx().clone();
        let nativo = self.vista().is_some_and(|v| v.programa().is_some());
        let proyecto = self.vista().is_some_and(|v| v.proyecto().is_some());
        let exportable = nativo || proyecto || self.vista().is_some_and(|v| matches!(v.doc.contenido, Contenido::Fuentes(_)));
        let buscable = nativo || self.hay_grafo();
        Panel::top("menu").frame(panel(ui).inner_margin(egui::Margin::symmetric(6, 2))).show(ui, |ui| {
            egui::MenuBar::new().ui(ui, |ui| {
                let op = |ui: &mut Ui, t: &str, a: &str, activo: bool| {
                    let b = Button::new(t).wrap_mode(egui::TextWrapMode::Extend);
                    let r = ui.add_enabled(activo, if a.is_empty() { b } else { b.shortcut_text(a) }).clicked();
                    // Con el ratón se cierra solo; con Intro hay que pedirlo.
                    if r { ui.close() }
                    r
                };
                ui.menu_button("Archivo", |ui| {
                    if op(ui, "Abrir programa…", "Ctrl+O", true) {
                        self.pedir_archivo(&ctx);
                    }
                    if op(ui, "Abrir carpeta…", "", true) {
                        self.pedir_carpeta(&ctx);
                    }
                    if op(ui, "Abrir con clave…", "", true) {
                        self.pedir_con_clave(&ctx);
                    }
                    let cerrado = self.cerrado().is_some();
                    if op(ui, "Dar la clave…", "", cerrado) {
                        self.dar_clave();
                    }
                    if op(ui, "Abrir código sin formato…", "", true) {
                        self.pedir_bruto(&ctx);
                    }
                    let mut abrir = None;
                    ui.add_enabled_ui(!self.pref.recientes.is_empty(), |ui| {
                        ui.menu_button("Abrir reciente", |ui| {
                            for r in &self.pref.recientes {
                                if ui.button(r.file_name().unwrap_or_default().to_string_lossy()).on_hover_text(r.display().to_string()).clicked() {
                                    abrir = Some(r.clone());
                                }
                            }
                        });
                    });
                    if let Some(r) = abrir {
                        self.analizar(r, &ctx);
                    }
                    ui.separator();
                    if op(ui, if proyecto { "Exportar proyecto…" } else { "Exportar programa…" }, "Ctrl+E", exportable) {
                        self.pedir_exportar(&ctx);
                    }
                    if op(ui, "Exportar grafo…", "", self.hay_grafo()) {
                        self.pedir_exportar_grafo(&ctx);
                    }
                    if op(ui, "Cerrar programa", "Ctrl+W", !self.vistas.is_empty()) {
                        self.cerrar();
                    }
                    ui.separator();
                    if op(ui, "Salir", "", true) {
                        ctx.send_viewport_cmd(egui::ViewportCommand::Close);
                    }
                });
                ui.menu_button("Editar", |ui| {
                    if op(ui, "Renombrar…", "L", buscable) {
                        self.pedir_renombrar();
                    }
                    if op(ui, "Cambiar firma o tipo…", "Y", nativo) {
                        self.pedir_firma();
                    }
                    if op(ui, "Definir estructura…", "T", nativo) {
                        self.pedir_estructura();
                    }
                    if op(ui, "Comentar…", ";", nativo) {
                        self.pedir_comentario();
                    }
                    ui.separator();
                    if op(ui, "Pedir propuestas a la IA", "P", nativo) {
                        self.pedir_propuestas(false, &ctx);
                    }
                });
                ui.menu_button("Navegar", |ui| {
                    if op(ui, "Ir a…", "G", buscable) {
                        self.preguntar(Dialogo::IrA(String::new()));
                    }
                    if op(ui, "Atrás", "Alt+Izquierda", self.pos > 0) {
                        self.mover_historial(-1);
                    }
                    if op(ui, "Adelante", "Alt+Derecha", self.pos + 1 < self.historial.len()) {
                        self.mover_historial(1);
                    }
                    ui.separator();
                    if op(ui, "Referencias", "X", !self.vistas.is_empty()) {
                        self.ver_referencias();
                    }
                    if op(ui, if self.en_grafo { "Cerrar grafo" } else { "Ver grafo" }, "Espacio", self.hay_grafo()) {
                        self.en_grafo ^= true;
                    }
                    if op(ui, "Buscar en el código", "Ctrl+Mayús+F", !self.vistas.is_empty()) {
                        (self.detalle, self.enfocar) = (Detalle::Buscar, Some("buscar"));
                    }
                });
                ui.menu_button("Ver", |ui| {
                    let oscuro = ui.visuals().dark_mode;
                    if op(ui, if oscuro { "Tema claro" } else { "Tema oscuro" }, "", true) {
                        ctx.set_theme(if oscuro { egui::Theme::Light } else { egui::Theme::Dark });
                        self.pref.claro = oscuro;
                        self.guardar_pref();
                    }
                });
                ui.menu_button("Ayuda", |ui| {
                    if op(ui, "Atajos de teclado", "F1", true) {
                        self.dialogo = Some(Dialogo::Atajos);
                    }
                });
            });
        });
        Panel::top("herramientas").frame(panel(ui).inner_margin(egui::Margin::symmetric(8, 5))).show(ui, |ui| {
            ui.horizontal(|ui| {
                let b = |ui: &mut Ui, i: &str, t: &str, activo: bool| {
                    let r = ui.add_enabled(activo, Button::new(RichText::new(i).size(16.0)).min_size(Vec2::new(30.0, 26.0))).on_hover_text(t);
                    // Un lector de pantalla no sabe leer el icono.
                    r.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, activo, t));
                    r.clicked()
                };
                if b(ui, ic::FOLDER_OPEN, "Abrir programa (Ctrl+O)", true) {
                    self.pedir_archivo(&ctx);
                }
                if b(ui, ic::EXPORT, if proyecto { "Exportar proyecto (Ctrl+E)" } else { "Exportar programa (Ctrl+E)" }, exportable) {
                    self.pedir_exportar(&ctx);
                }
                ui.separator();
                if b(ui, ic::ARROW_LEFT, "Atrás (Alt+Izquierda)", self.pos > 0) {
                    self.mover_historial(-1);
                }
                if b(ui, ic::ARROW_RIGHT, "Adelante (Alt+Derecha)", self.pos + 1 < self.historial.len()) {
                    self.mover_historial(1);
                }
                let grafo = Button::selectable(self.en_grafo, RichText::new(ic::GRAPH).size(16.0)).min_size(Vec2::new(30.0, 26.0));
                let (hay, t) = (self.hay_grafo(), "Ver lo que rodea a lo elegido (Espacio)");
                let r = ui.add_enabled(hay, grafo).on_hover_text(t);
                r.widget_info(|| egui::WidgetInfo::selected(egui::Role::Button, hay, self.en_grafo, t));
                if r.clicked() {
                    self.en_grafo ^= true;
                }
                if b(ui, ic::CROSSHAIR, "Ir a una dirección o símbolo (G)", buscable) {
                    self.preguntar(Dialogo::IrA(String::new()));
                }
                ui.separator();
                if b(ui, ic::PENCIL_SIMPLE, "Renombrar lo seleccionado (L)", buscable) {
                    self.pedir_renombrar();
                }
                if b(ui, ic::CHAT_TEXT, "Comentar (;)", nativo) {
                    self.pedir_comentario();
                }
                if let Some(t) = &self.tarea {
                    ui.separator();
                    let (h, n) = (t.ctl.hechas.load(Relaxed), t.ctl.total.load(Relaxed));
                    ui.spinner();
                    let etapa = t.ctl.etapa();
                    let etapa = if etapa.is_empty() { format!("Abriendo {}", t.nombre) } else { etapa };
                    let avance = if n > 0 { format!("{h} de {n}") } else { format!("{} s", t.inicio.elapsed().as_secs()) };
                    // «Cancelar» siempre a la vista, por largo que sea el nombre del archivo.
                    let parado = t.ctl.cancelar.load(Relaxed);
                    ui.scope(|ui| {
                        ui.set_max_width((ui.available_width() - 260.0).max(120.0));
                        ui.add(egui::Label::new(&etapa).truncate()).on_hover_text(&etapa);
                    });
                    ui.label(RichText::new(avance).color(tema::p(ui).tenue));
                    if !self.cola.is_empty() {
                        ui.label(RichText::new(format!("{} en espera", self.cola.len())).color(tema::p(ui).tenue));
                    }
                    if ui.add_enabled(!parado, Button::new(if parado { "Cancelando…" } else { "Cancelar" })).on_hover_text("Esc").clicked() {
                        self.cancelar();
                    }
                }
            });
        });
        if let Some(e) = self.error.clone() {
            let q = tema::p(ui);
            Panel::top("error").frame(Frame::NONE.fill(q.hoja).stroke(Stroke::new(1.0, q.mal)).inner_margin(egui::Margin::symmetric(10, 6))).show(ui, |ui| {
                ui.horizontal(|ui| {
                    ui.label(RichText::new(ic::WARNING).size(16.0).color(q.mal));
                    ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                        if ui.button("Cerrar").clicked() {
                            self.error = None;
                        }
                        ui.with_layout(Layout::left_to_right(Align::Center), |ui| ui.add(egui::Label::new(e).wrap()));
                    });
                });
            });
        }
    }

    pub(super) fn inicio(&mut self, ui: &mut Ui) {
        let ctx = ui.ctx().clone();
        CentralPanel::default().frame(hoja(ui)).show(ui, |ui| {
            let q = tema::p(ui);
            let ancho = 440.0;
            let r = ui.max_rect();
            let caja = Rect::from_min_size(egui::pos2(r.center().x - ancho / 2.0, r.top() + (r.height() * 0.2).max(24.0)), Vec2::new(ancho, r.height() * 0.8));
            let mut u = ui.new_child(egui::UiBuilder::new().max_rect(caja).layout(Layout::top_down(Align::Min)));
            let ui = &mut u;
            tema::logotipo(ui, 96.0, q);
            ui.add_space(16.0);
            ui.label(RichText::new(if se_puede_soltar() { "Suelta aquí un programa o un paquete. El formato se reconoce por el contenido, no por la extensión." } else { "Abre un programa o un paquete. El formato se reconoce por el contenido, no por la extensión." }).color(q.tenue));
            ui.add_space(12.0);
            let boton = Button::new(RichText::new("Abrir programa").font(media(14.0)).color(q.sobre_acento)).fill(q.acento);
            if ui.add_sized([140.0, 32.0], boton).clicked() {
                self.pedir_archivo(&ctx);
            }
            if !self.pref.recientes.is_empty() {
                ui.add_space(24.0);
                ui.label(RichText::new("Recientes").font(media(13.5)));
                ui.add_space(2.0);
                let mut abrir = None;
                for r in &self.pref.recientes {
                    let dir = r.parent().map(|p| p.display().to_string()).unwrap_or_default();
                    let n = r.file_name().unwrap_or_default().to_string_lossy();
                    let s = suelta(ui);
                    if fila(ui, s, false, None, &n, "").on_hover_text(dir).clicked() {
                        abrir = Some(r.clone());
                    }
                }
                if let Some(r) = abrir {
                    self.analizar(r, &ctx);
                }
            }
        });
    }

    pub(super) fn trabajo(&mut self, ui: &mut Ui) {
        let nativo = self.vista().is_some_and(|v| v.programa().is_some());
        self.estado(ui);
        Panel::left("izquierda").default_size(300.0).size_range(220.0..=520.0).frame(panel(ui)).show(ui, |ui| self.izquierda(ui));
        Panel::bottom("detalle").default_size(210.0).size_range(90.0..=460.0).resizable(true).frame(hoja(ui)).show(ui, |ui| self.abajo(ui));
        let w = ui.available_width();
        if self.en_grafo && self.hay_grafo() {
            // El código sigue al lado, si queda sitio para que se lean los dos.
            if w > 820.0 {
                Panel::right("junto_al_grafo").default_size(w * 0.36).size_range(320.0..=w - 400.0).frame(hoja(ui)).show(ui, |ui| if nativo { self.decompilado(ui) } else { self.fuente(ui) });
            }
            CentralPanel::default().frame(hoja(ui)).show(ui, |ui| {
                cabecera(ui, "Grafo", |ui| {
                    ui.with_layout(Layout::right_to_left(Align::Center), |ui| if ui.button("Cerrar grafo").clicked() { self.en_grafo = false });
                });
                self.dibujo(ui)
            });
        } else if nativo {
            Panel::right("decompilado").default_size(w * 0.56).size_range(320.0..=(w - 260.0).max(330.0)).frame(hoja(ui)).show(ui, |ui| self.decompilado(ui));
            CentralPanel::default().frame(hoja(ui)).show(ui, |ui| self.desensamblado(ui));
        } else {
            CentralPanel::default().frame(hoja(ui)).show(ui, |ui| self.fuente(ui));
        }
    }

    /// Recuento por nivel. Cada nivel filtra la lista de funciones.
    fn estado(&mut self, ui: &mut Ui) {
        Panel::bottom("estado").frame(panel(ui).inner_margin(egui::Margin::symmetric(8, 3))).show(ui, |ui| {
            ui.horizontal(|ui| {
                let q = tema::p(ui);
                let Some(v) = self.vistas.get(self.doc) else { return };
                let Some(p) = v.programa() else {
                    let t = match &v.doc.contenido {
                        Contenido::Fallo(_) => "Sin código recuperado",
                        Contenido::Recursos(_) => "Recursos del programa, copiados tal cual y en formatos abiertos",
                        Contenido::Proyecto { proyecto: p, .. } => &[(p.archivos.len(), "archivo", "archivos"), (p.modulos.len(), "módulo", "módulos"), (p.tipos.len(), "tipo", "tipos"), (p.conclusiones.len(), "conclusión", "conclusiones")].iter().filter(|x| x.0 > 0).map(|x| cuantos(x.0, x.1, x.2)).collect::<Vec<_>>().join(", "),
                        _ => "Código recuperado de un formato de alto nivel: no pasa por el verificador",
                    };
                    ui.label(RichText::new(t).color(q.tenue));
                    return;
                };
                ui.label(format!("{} funciones", p.funciones.len()));
                for c in Cat::TODAS {
                    let n = (0..p.funciones.len()).filter(|&i| v.cat(i) == c).count();
                    if n == 0 {
                        continue;
                    }
                    ui.add_space(8.0);
                    let (r, _) = ui.allocate_exact_size(Vec2::new(10.0, 18.0), Sense::hover());
                    marca(ui.painter(), r.center(), c, q);
                    ui.add_space(-8.0);
                    let sel = self.nivel == Some(c);
                    if ui.selectable_label(sel, format!("{} {n}", c.nombre())).on_hover_text(format!("{}. Clic para filtrar.", c.significado())).clicked() {
                        self.nivel = if sel { None } else { Some(c) };
                        self.lista = Lista::Funciones;
                    }
                }
                ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                    if let Some(d) = self.instr {
                        ui.label(RichText::new(clave(d)).font(mono()));
                    } else if let Some(f) = self.funcion {
                        ui.label(RichText::new(clave(p.funciones[f].dir)).font(mono()));
                    }
                });
            });
        });
    }

    fn izquierda(&mut self, ui: &mut Ui) {
        cabecera(ui, "Programa", |_| {});
        let mut elegir = None;
        ScrollArea::vertical().id_salt("docs").max_height(150.0).auto_shrink([false, true]).show(ui, |ui| {
            ui.spacing_mut().item_spacing.y = 0.0;
            for (i, v) in self.vistas.iter().enumerate() {
                let s = suelta(ui);
                if fila(ui, s, i == self.doc, None, &v.doc.nombre, "").on_hover_text(v.doc.origen.display().to_string()).clicked() {
                    elegir = Some(i);
                }
            }
        });
        if let Some(i) = elegir.filter(|i| *i != self.doc) {
            self.elegir_doc(i);
        }
        let q = tema::p(ui);
        let f = &self.vistas[self.doc].doc.ficha;
        ui.add_space(4.0);
        egui::Grid::new("ficha").num_columns(2).spacing([10.0, 3.0]).min_col_width(84.0).show(ui, |ui| {
            let mut par = |k: &str, v: &str| {
                if v == "No aplica" {
                    return;
                }
                ui.horizontal(|ui| {
                    ui.add_space(10.0);
                    ui.label(RichText::new(k).color(q.tenue));
                });
                ui.add(egui::Label::new(v).truncate()).on_hover_text(v);
                ui.end_row();
            };
            par("Formato", &f.formato);
            par("Arquitectura", &f.arquitectura);
            par("Tipo", &f.tipo);
            par("Compilador", &f.compilador);
            par("Lenguaje", &f.lenguaje);
            if let Some(p) = &f.proteccion {
                par("Protección", p);
            }
        });
        ui.add_space(8.0);
        let nativo = self.vista().is_some_and(|v| v.programa().is_some());
        cabecera(ui, if nativo { "Símbolos" } else { "Archivos" }, |_| {});
        if !nativo {
            if self.vista().is_some_and(|v| v.archivos.len() > 1) {
                ui.add_space(4.0);
                self.campo_filtro(ui);
                ui.add_space(4.0);
            }
            self.lista_archivos(ui);
            return;
        }
        ui.add_space(4.0);
        ui.horizontal(|ui| {
            ui.add_space(6.0);
            ui.spacing_mut().item_spacing.x = 2.0;
            for (l, t, h) in [
                (Lista::Funciones, "Funciones", "Funciones del programa"),
                (Lista::Importaciones, "Import.", "Funciones importadas de bibliotecas"),
                (Lista::Cadenas, "Cadenas", "Textos del programa y dónde se usan"),
                (Lista::Secciones, "Secciones", "Regiones de memoria del archivo"),
            ] {
                if ui.selectable_label(self.lista == l, t).on_hover_text(h).clicked() {
                    self.lista = l;
                }
            }
        });
        self.campo_filtro(ui);
        if let Some(n) = self.nivel.filter(|_| self.lista == Lista::Funciones) {
            ui.horizontal(|ui| {
                ui.add_space(8.0);
                ui.label(RichText::new(format!("Solo {}", n.nombre())).color(n.color(q)));
                if ui.button("Quitar filtro").clicked() {
                    self.nivel = None;
                }
            });
        }
        ui.add_space(4.0);
        ui.spacing_mut().item_spacing.y = 0.0;
        match self.lista {
            Lista::Funciones => self.lista_funciones(ui),
            _ => self.lista_simbolos(ui),
        }
    }

    fn campo_filtro(&mut self, ui: &mut Ui) {
        ui.horizontal(|ui| {
            ui.add_space(8.0);
            let r = ui.add(TextEdit::singleline(&mut self.filtro).id_salt("filtro").hint_text("Filtrar (Ctrl+F)").desired_width(ui.available_width() - 10.0));
            if self.enfocar == Some("filtro") {
                r.request_focus();
                self.enfocar = None;
            }
        });
    }

    fn lista_funciones(&mut self, ui: &mut Ui) {
        let vis = self.visibles();
        if vis.is_empty() {
            return vacio(ui, "Ninguna función coincide con el filtro.");
        }
        let elegida = self.funcion.and_then(|f| vis.iter().position(|x| *x == f));
        let mut ir = None;
        let a = if std::mem::take(&mut self.ir_lista) { elegida } else { None };
        lista(ui, "funciones", vis.len(), a, elegida, |ui, k, r| {
            let v = &self.vistas[self.doc];
            let Some(p) = v.programa() else { return };
            {
                let i = vis[k];
                let f = &p.funciones[i];
                if fila(ui, r, self.funcion == Some(i), Some(v.cat(i)), &v.nombre(f), &format!("{:x}", f.dir)).clicked() {
                    ir = Some(i);
                }
            }
        });
        if let Some(i) = ir {
            self.ir_a(self.doc, i);
            self.ir_lista = false; // ya está a la vista: no mover la lista bajo el cursor
        }
    }

    fn lista_simbolos(&mut self, ui: &mut Ui) {
        let b = self.filtro.to_lowercase();
        let v = &self.vistas[self.doc];
        let todos = match self.lista {
            Lista::Importaciones => &v.importaciones,
            Lista::Cadenas => &v.cadenas,
            _ => &v.secciones,
        };
        // Filtrar cientos de miles de textos en cada fotograma se nota: se repite solo si algo cambia.
        let clave = (todos.as_ptr() as usize, todos.len(), b);
        if self.filtrados.0 != clave {
            let v = todos.par_iter().enumerate().filter(|(_, x)| clave.2.is_empty() || x.texto.to_lowercase().contains(&clave.2)).map(|x| x.0).collect();
            self.filtrados = (clave, v);
        }
        let ((_, _, b), l) = &self.filtrados;
        if l.is_empty() {
            return vacio(ui, if b.is_empty() { "El programa no tiene elementos de este tipo." } else { "Nada coincide con el filtro." });
        }
        let mut ir = None;
        let id = match self.lista { Lista::Importaciones => "importaciones", Lista::Cadenas => "cadenas", _ => "secciones" };
        lista(ui, id, l.len(), None, None, |ui, i, r| {
            let s = &todos[l[i]];
            if fila(ui, r, false, None, &s.texto, &s.dato).on_hover_text(&s.ayuda).clicked() {
                ir = Some((s.funcion, s.texto.clone(), s.dato.clone()));
            }
        });
        if let Some((i, nombre, dir)) = ir {
            if let Some(i) = i { self.ir_a(self.doc, i) }
            // Se han pedido todos sus usos, no solo el primero.
            self.enfocar_simbolo(self.lista, &nombre, &dir);
        }
    }

    fn lista_archivos(&mut self, ui: &mut Ui) {
        let v = &self.vistas[self.doc];
        if v.archivos.is_empty() {
            return vacio(ui, "No hay archivos de código.");
        }
        let base = if matches!(v.doc.contenido, Contenido::Recursos(_) | Contenido::Proyecto { .. }) { v.doc.dir.clone() } else { v.doc.dir.join("fuentes") };
        let b = self.filtro.to_lowercase();
        let nombre = |i: usize| v.archivos[i].strip_prefix(&base).unwrap_or(&v.archivos[i]).display().to_string();
        let vis: Vec<usize> = if b.is_empty() { (0..v.archivos.len()).collect() } else { (0..v.archivos.len()).filter(|i| nombre(*i).to_lowercase().contains(&b)).collect() };
        if vis.is_empty() { return vacio(ui, "Ningún archivo coincide con el filtro.") }
        let elegido = self.archivo.and_then(|k| vis.iter().position(|x| *x == k));
        let a = if std::mem::take(&mut self.ir_lista) { elegido } else { None };
        let mut ir = None;
        lista(ui, "archivos", vis.len(), a, elegido, |ui, k, r| {
            let i = vis[k];
            if fila_(ui, r, self.archivo == Some(i), None, &nombre(i), v.modulo(i).map_or("", |m| origen(v, m)), true).clicked() {
                ir = Some(i);
            }
        });
        if let Some(i) = ir {
            self.ir_a_archivo(i);
            self.ir_lista = false;
        }
    }

    fn desensamblado(&mut self, ui: &mut Ui) {
        cabecera(ui, "Desensamblado", |_| {});
        let q = tema::p(ui);
        let (Some(f), Some(a)) = (self.funcion, self.abierta.clone()) else { return vacio(ui, "Elige una función.") };
        let v = &self.vistas[self.doc];
        let Some(p) = v.programa() else { return };
        let is = &p.funciones[f].instrucciones;
        if is.is_empty() {
            return vacio(ui, "No hay instrucciones para esta función.");
        }
        let enlazadas: HashSet<u64> = self.linea.and_then(|l| a.dirs.get(l)).into_iter().flatten().copied().collect();
        let bloques: HashSet<u64> = p.funciones[f].bloques_basicos.iter().filter_map(|b| parse_hex(b)).collect();
        // La columna se ajusta al mnemónico más largo de la función, sin dejar que uno raro empuje a todos.
        let ancho = is.iter().map(|x| x.nem.len()).max().unwrap_or(0).clamp(7, 11);
        let ev = filas(
            ui, "asm", is.len(), NATIVO, self.ir_instr.take(), 620.0,
            |i| Aspecto {
                fondo: if self.instr == Some(is[i].dir) { Some(q.seleccion) } else if enlazadas.contains(&is[i].dir) { Some(q.enlace) } else { None },
                corte: i > 0 && bloques.contains(&is[i].dir),
            },
            |i| {
                let x = &is[i];
                let mut j = LayoutJob::default();
                j.append(&format!("{:x}  ", x.dir), 0.0, formato(q.tenue));
                let n = x.nem.as_str();
                let control = n.starts_with('J') || n.starts_with("CALL") || n.starts_with("RET") || n.starts_with('B') && x.destino.is_some();
                j.append(&format!("{n:<ancho$} "), 0.0, formato(if control { q.funcion } else { q.clave }));
                let destino = x.destino.as_ref().and_then(|d| parse_hex(d));
                let nombre = destino.and_then(|d| v.por_dir.get(&d).map(|&k| v.nombre(&p.funciones[k])).or_else(|| p.externas.iter().find(|e| e.dir == d).map(|e| e.nombre.clone())));
                match (nombre, destino) {
                    (Some(n), _) => j.append(&n, 0.0, formato(q.funcion)),
                    (None, Some(d)) => j.append(&format!("{d:x}"), 0.0, formato(q.acento)),
                    _ => j.append(&x.ops, 0.0, formato(q.texto)),
                }
                if let Some(c) = v.notas.comentarios.get(&clave(x.dir)) {
                    j.append(&format!("  ; {c}"), 0.0, formato(q.comentario));
                }
                j
            },
        );
        if let Some(i) = ev.clic {
            let (dir, destino) = (is[i].dir, is[i].destino.as_ref().and_then(|d| parse_hex(d)));
            self.marcar_instr(dir);
            self.ir_instr = None;
            if ev.doble {
                if let Some(d) = destino {
                    self.ir_a_texto(&clave(d));
                }
            } else {
                // La llamada queda como símbolo elegido para el menú y los atajos.
                self.palabra = destino.and_then(|d| Some(self.vista()?.nombre(&self.vista()?.programa()?.funciones[*self.vista()?.por_dir.get(&d)?])));
                self.seguir();
            }
        }
        self.accion(ev.accion);
    }

    fn decompilado(&mut self, ui: &mut Ui) {
        let q = tema::p(ui);
        let (Some(f), Some(a)) = (self.funcion, self.abierta.clone()) else {
            cabecera(ui, "Decompilado", |_| {});
            return vacio(ui, "Elige una función.");
        };
        let v = &self.vistas[self.doc];
        let Some(p) = v.programa() else { return };
        let (nombre, cat, inf) = (v.nombre(&p.funciones[f]), v.cat(f), v.informe(f).cloned());
        cabecera(ui, "Decompilado", |ui| {
            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                if ui.button("Copiar C").clicked() {
                    ui.ctx().copy_text(a.lineas.join("\n"));
                }
                ui.with_layout(Layout::left_to_right(Align::Center), |ui| ui.add(egui::Label::new(RichText::new(nombre).font(mono()).color(q.funcion)).truncate()));
            });
        });
        ui.spacing_mut().item_spacing.y = 0.0;
        // La evidencia va pegada al código: es lo que indica si se puede confiar en él.
        let r = Frame::NONE.fill(q.panel).inner_margin(egui::Margin::symmetric(10, 5)).show(ui, |ui| {
            ui.set_width(ui.available_width());
            ui.horizontal(|ui| {
                let (r, _) = ui.allocate_exact_size(Vec2::new(12.0, 18.0), Sense::hover());
                marca(ui.painter(), r.center(), cat, q);
                ui.label(RichText::new(cat.nombre()).font(media(13.5)).color(cat.color(q)));
                let resumen = match &inf {
                    Some(r) if r.diverge => r.contraejemplo.clone().unwrap_or_default(),
                    Some(r) if !r.limitaciones.is_empty() => r.limitaciones.join("; "),
                    Some(r) if cat == Cat::N3 => format!("Equivalencia demostrada, y {} entradas sin diferencias", r.entradas_validas),
                    Some(r) => format!("{} entradas sin diferencias, {:.0} % de las instrucciones ejecutadas", r.entradas_validas, r.cobertura * 100.0),
                    None => cat.significado().into(),
                };
                ui.add(egui::Label::new(&resumen).truncate()).on_hover_text(resumen);
            });
        });
        if r.response.interact(Sense::click()).clicked() {
            self.detalle = Detalle::Evidencia;
        }
        self.texto(ui, &a, Lengua::C);
    }

    fn accion(&mut self, a: Option<Accion>) {
        match a {
            Some(Accion::Ir) => {
                let w = self.palabra.clone().unwrap_or_default();
                self.seguir_palabra(&w);
            }
            Some(Accion::Renombrar) => self.pedir_renombrar(),
            Some(Accion::Firma) => self.pedir_firma(),
            Some(Accion::Comentar) => self.pedir_comentario(),
            None => {}
        }
    }

    fn fuente(&mut self, ui: &mut Ui) {
        let v = &self.vistas[self.doc];
        if let Contenido::Fallo(e) = &v.doc.contenido {
            cabecera(ui, "Código", |_| {});
            return vacio(ui, &format!("No se pudo decompilar: {}.", e.strip_prefix("no se recuperó código: ").unwrap_or(e)));
        }
        let (Some(a), Some(k)) = (self.abierta.clone(), self.archivo) else {
            cabecera(ui, "Código", |_| {});
            return vacio(ui, "Elige un archivo.");
        };
        // El documento pudo cambiar en este mismo fotograma, desde el panel de abajo.
        let Some(r) = v.archivos.get(k).cloned() else { return };
        let imagen = v.imagen(k).map(|p| p.to_path_buf());
        cabecera(ui, if imagen.is_some() || v.recurso(k).is_some() { "Recurso" } else { "Código" }, |ui| {
            let n = r.file_name().unwrap_or_default().to_string_lossy();
            ui.add(egui::Label::new(RichText::new(n).font(mono())).truncate());
        });
        if let Some(p) = imagen {
            self.dibujar(ui, p);
        }
        self.texto(ui, &a, lengua(&r));
    }

    /// Muestra una imagen a su tamaño, o reducida si no cabe en la mitad del panel.
    fn dibujar(&mut self, ui: &mut Ui, ruta: std::path::PathBuf) {
        if self.dibujo.0 != ruta {
            let t = leer_imagen(&ruta).map(|i| ui.ctx().load_texture("recurso", i, Default::default()));
            self.dibujo = (ruta, t);
        }
        let Some(t) = &self.dibujo.1 else { return };
        let hueco = Vec2::new(ui.available_width() - 20.0, ui.available_height() * 0.6);
        let s = t.resolution_vec2();
        let k = (hueco.x / s.x).min(hueco.y / s.y).min(1.0);
        Frame::NONE.inner_margin(10).show(ui, |ui| ui.add(egui::Image::new(t).fit_to_exact_size(s * k)));
    }

    fn texto(&mut self, ui: &mut Ui, a: &super::Abierta, leng: Lengua) {
        let q = tema::p(ui);
        let n = a.lineas.len();
        let cifras = n.to_string().len();
        let ancho = a.ancho.min(LARGO + 40) as f32 * 7.9 + 80.0;
        let ev = filas(
            ui, "texto", n, if self.funcion.is_some() { NATIVO } else if self.vista().is_some_and(|v| matches!(v.doc.contenido, Contenido::Recursos(_))) { &[] } else { GESTIONADO }, self.ir_linea.take(), ancho,
            |i| Aspecto { fondo: (self.linea == Some(i)).then_some(q.seleccion), corte: false },
            |i| {
                // Un programa minimizado puede ser una sola línea de varios megas: dibujarla entera pararía la ventana.
                let l = &a.lineas[i];
                let corte = l.char_indices().nth(LARGO).map(|x| x.0);
                let mut j = colorear(&l[..corte.unwrap_or(l.len())], leng, a.en_comentario[i], q);
                if let Some(c) = corte { j.append(&format!(" … y {} caracteres más", l[c..].chars().count()), 0.0, formato(q.tenue)) }
                if let Some(w) = &self.palabra {
                    resaltar(&mut j, w, q.sobre, q.acento);
                }
                let mut k = LayoutJob::default();
                k.append(&format!("{:>cifras$}  ", i + 1), 0.0, formato(q.tenue.gamma_multiply(0.75)));
                let base = k.text.len();
                k.text.push_str(&j.text);
                k.sections.extend(j.sections.into_iter().map(|mut s| {
                    s.byte_range = s.byte_range.start + base..s.byte_range.end + base;
                    s
                }));
                k
            },
        );
        if let Some(i) = ev.clic {
            self.marcar_linea(i);
            self.palabra = ev.palabra.filter(|w| !w.chars().all(|c| c.is_ascii_digit()));
            self.seguir();
            if ev.doble {
                if let Some(w) = self.palabra.clone() { self.seguir_palabra(&w) }
            }
        }
        self.accion(ev.accion);
    }

    fn abajo(&mut self, ui: &mut Ui) {
        let nativo = self.vista().is_some_and(|v| v.programa().is_some());
        let proyecto = self.vista().is_some_and(|v| v.proyecto().is_some());
        if !nativo && (self.detalle == Detalle::Propuestas || !proyecto && self.detalle == Detalle::Evidencia) {
            self.detalle = Detalle::Consola;
        }
        Frame::NONE.fill(tema::p(ui).panel).inner_margin(egui::Margin::symmetric(6, 3)).show(ui, |ui| {
            ui.set_width(ui.available_width());
            ui.horizontal(|ui| {
                ui.spacing_mut().item_spacing.x = 2.0;
                for (d, t, solo) in [(Detalle::Evidencia, "Evidencia", true), (Detalle::Referencias, "Referencias", false), (Detalle::Buscar, "Buscar", false), (Detalle::Consola, "Consola", false), (Detalle::Propuestas, "Propuestas de la IA", true)] {
                    let t = if proyecto && d == Detalle::Evidencia { "Conclusiones" } else { t };
                    let esperan = if d == Detalle::Propuestas && nativo { self.propuestas() } else { 0 };
                    let t = if esperan > 0 { format!("{t} ({esperan})") } else { t.into() };
                    if (nativo || !solo || proyecto && d == Detalle::Evidencia) && ui.selectable_label(self.detalle == d, t).clicked() {
                        self.detalle = d;
                    }
                }
            });
        });
        match self.detalle {
            Detalle::Evidencia if proyecto => self.conclusiones(ui),
            Detalle::Evidencia => self.evidencia(ui),
            Detalle::Referencias => self.cruces(ui),
            Detalle::Buscar => self.panel_buscar(ui),
            Detalle::Propuestas => self.panel_propuestas(ui),
            Detalle::Consola => {
                let q = tema::p(ui);
                ScrollArea::both().id_salt("consola").auto_shrink(false).stick_to_bottom(true).show(ui, |ui| {
                    Frame::NONE.inner_margin(10).show(ui, |ui| {
                        if let Some(Vista { doc, .. }) = self.vistas.get(self.doc) {
                            match &doc.contenido {
                                Contenido::Fuentes(s) => {
                                    ui.label(format!("Lenguaje recuperado: {}. Archivos: {}", s.lenguaje, s.archivos));
                                    s.notas.iter().for_each(|n| {
                                        ui.label(RichText::new(n).color(q.n1));
                                    });
                                }
                                Contenido::Nativo { aviso: Some(a), .. } => {
                                    ui.label(RichText::new(a).color(q.n1));
                                }
                                _ => {}
                            }
                        }
                        for (mal, t) in &self.consola {
                            ui.label(RichText::new(t).font(mono()).color(if *mal { q.mal } else { q.texto }));
                        }
                    });
                });
            }
        }
    }

    fn evidencia(&mut self, ui: &mut Ui) {
        let q = tema::p(ui);
        let Some(f) = self.funcion else { return vacio(ui, "Elige una función.") };
        let v = &self.vistas[self.doc];
        let cat = v.cat(f);
        ScrollArea::vertical().id_salt("evidencia").auto_shrink(false).show(ui, |ui| {
            Frame::NONE.inner_margin(10).show(ui, |ui| {
                ui.label(RichText::new(format!("{}: {}", cat.nombre(), cat.significado())).font(media(14.0)).color(cat.color(q)));
                let Some(r) = v.informe(f) else { return };
                ui.add_space(4.0);
                egui::Grid::new("ev").num_columns(2).spacing([16.0, 4.0]).show(ui, |ui| {
                    ui.label(RichText::new("Entradas válidas").color(q.tenue));
                    ui.label(r.entradas_validas.to_string());
                    ui.end_row();
                    ui.label(RichText::new("Instrucciones ejecutadas").color(q.tenue));
                    ui.label(format!("{:.0} %", r.cobertura * 100.0));
                    ui.end_row();
                });
                if let Some(c) = &r.contraejemplo {
                    ui.add_space(6.0);
                    ui.label(RichText::new("Contraejemplo").font(media(13.5)));
                    ui.add(egui::Label::new(RichText::new(c).font(mono())).wrap());
                }
                if cat == Cat::N3 {
                    ui.add_space(6.0);
                    ui.label(RichText::new("La demostración supone que").font(media(13.5)));
                    for s in lev_logica::funciones::SUPUESTOS {
                        ui.add(egui::Label::new(format!("• {s}")).wrap());
                    }
                }
                if !r.correcciones.is_empty() {
                    ui.add_space(6.0);
                    ui.label(RichText::new("Lo que has corregido").font(media(13.5)));
                    for c in &r.correcciones {
                        ui.add(egui::Label::new(c).wrap());
                    }
                }
                if !r.limitaciones.is_empty() {
                    ui.add_space(6.0);
                    ui.label(RichText::new("Por qué no alcanza un nivel mayor").font(media(13.5)));
                    for l in &r.limitaciones {
                        ui.add(egui::Label::new(l).wrap());
                    }
                }
            });
        });
    }

    /// Lo que se concluye del módulo abierto y de la función elegida, con su certeza y en qué se apoya.
    fn conclusiones(&mut self, ui: &mut Ui) {
        let q = tema::p(ui);
        let v = &self.vistas[self.doc];
        let (Some(p), Some(k)) = (v.proyecto(), self.archivo) else { return vacio(ui, "Elige un archivo.") };
        let programas = match &v.doc.contenido { Contenido::Proyecto { programas, .. } => &programas[..], _ => &[] };
        let m = v.modulo(k);
        let f = self.linea.and_then(|l| v.funcion_en(k, l));
        let (mut dir, mut abrir) = (None, None);
        ScrollArea::vertical().id_salt("conclusiones").auto_shrink(false).show(ui, |ui| {
            Frame::NONE.inner_margin(10).show(ui, |ui| {
                ui.set_width(ui.available_width());
                let mut grupo = |ui: &mut Ui, titulo: &str, es: &dyn Fn(&Sujeto) -> bool| {
                    ui.label(RichText::new(titulo).font(media(14.0)));
                    let mut hay = false;
                    for c in p.conclusiones.iter().filter(|c| es(&c.sujeto)).take(200) {
                        hay = true;
                        let color = match c.certeza { Certeza::Hecho => q.n2, Certeza::Deducido => q.acento, Certeza::Propuesto => q.n1 };
                        ui.horizontal_wrapped(|ui| {
                            ui.label(RichText::new(c.certeza.texto()).color(color)).on_hover_text(match c.certeza {
                                Certeza::Hecho => "Está escrito en el archivo",
                                Certeza::Deducido => "Se sigue de hechos",
                                Certeza::Propuesto => "Indicio razonable: puede ser falso",
                            });
                            ui.label(&c.texto);
                        });
                        for e in c.evidencia.iter().take(8) {
                            ui.horizontal_wrapped(|ui| {
                                ui.add_space(16.0);
                                ui.label(RichText::new(&e.que).color(q.tenue));
                                if let Some(d) = e.donde.filter(|d| *d != 0) {
                                    if ui.link(RichText::new(clave(d)).font(mono())).on_hover_text("Ver en el programa").clicked() {
                                        dir = Some(d);
                                    }
                                }
                            });
                        }
                    }
                    if !hay {
                        ui.label(RichText::new("Sin conclusiones.").color(q.tenue));
                    }
                    ui.add_space(8.0);
                };
                if let Some(r) = f {
                    grupo(ui, &format!("Función en {}", clave(r.dir)), &|s| *s == Sujeto::Funcion(r));
                }
                match m {
                    Some(i) => grupo(ui, &format!("Módulo {}", p.modulos[i].nombre), &|s| *s == Sujeto::Modulo(i as u32)),
                    None => grupo(ui, "Todo el proyecto", &|_| true),
                }
                if let Some(x) = m.map(|i| &p.modulos[i]).filter(|x| !x.usa.is_empty()) {
                    ui.horizontal_wrapped(|ui| {
                        ui.label(RichText::new("Usa").color(q.tenue));
                        for u in x.usa.iter().filter_map(|u| p.modulos.get(*u as usize)) {
                            if ui.link(&u.nombre).clicked() {
                                abrir = u.archivos.iter().find(|a| !a.ends_with(".h")).or(u.archivos.first()).and_then(|a| p.archivos.iter().position(|x| x.ruta == *a));
                            }
                        }
                    });
                }
                if let Some(r) = f.and_then(|r| p.renombres.iter().find(|x| x.de == r)) {
                    ui.label(format!("Nombre {}: {} por {} ({})", if r.aplicado { "cambiado" } else { "propuesto" }, r.ahora, r.antes, r.certeza.texto()));
                }
                if m.is_none() {
                    let nombre = |u: u32| programas.get(u as usize).and_then(|d| self.vistas.iter().find(|v| v.doc.dir == *d)).map_or_else(|| format!("programa {}", u + 1), |v| v.doc.nombre.clone());
                    let pares: std::collections::BTreeSet<_> = p.relaciones.aristas.iter().filter(|a| a.clase == ClaseRelacion::Importa).map(|a| (a.de.unidad, a.a.unidad)).collect();
                    if !pares.is_empty() {
                        ui.label(RichText::new("Relaciones entre programas").font(media(14.0)));
                        for (a, b) in pares {
                            ui.label(format!("{} usa {}", nombre(a), nombre(b)));
                        }
                        ui.add_space(8.0);
                    }
                    for n in &p.notas {
                        ui.label(RichText::new(n).color(q.n1));
                    }
                }
            });
        });
        if let Some(k) = abrir {
            self.ir_a_archivo(k);
        }
        if let Some(d) = dir {
            if !self.ir_a_texto(&clave(d)) {
                self.error = Some(format!("{} no está dentro de ninguna función decompilada.", clave(d)));
            }
        }
    }

    fn panel_buscar(&mut self, ui: &mut Ui) {
        ui.add_space(6.0);
        ui.horizontal(|ui| {
            ui.add_space(8.0);
            let r = ui.add(TextEdit::singleline(&mut self.busqueda).id_salt("buscar").hint_text("Texto en el código decompilado").desired_width(320.0));
            if self.enfocar == Some("buscar") {
                r.request_focus();
                self.enfocar = None;
            }
            if ui.button("Buscar").clicked() || r.lost_focus() && ui.input(|i| i.key_pressed(Key::Enter)) {
                self.buscar();
            }
            if let Some(h) = &self.hallazgos {
                let n = match h.len() { 0 => "Sin resultados".into(), 1 => "1 resultado".into(), 1000 => "Primeros 1000 resultados".into(), n => format!("{n} resultados") };
                ui.label(RichText::new(n).color(tema::p(ui).tenue));
            }
        });
        ui.add_space(4.0);
        ui.spacing_mut().item_spacing.y = 0.0;
        let mut ir = None;
        if let Some(h) = self.hallazgos.as_ref().filter(|h| !h.is_empty()) {
            let v = &self.vistas[self.doc];
            lista(ui, "hallazgos", h.len(), None, None, |ui, n, r| {
                {
                    let (i, k, t) = &h[n];
                    let donde = match v.programa() {
                        Some(p) => v.nombre(&p.funciones[*i]),
                        None => v.archivos[*i].file_name().unwrap_or_default().to_string_lossy().into_owned(),
                    };
                    if fila(ui, r, false, None, t, &format!("{donde}:{}", k + 1)).clicked() {
                        ir = Some((*i, *k));
                    }
                }
            });
        }
        if let Some((i, k)) = ir {
            if self.vista().is_some_and(|v| v.programa().is_some()) {
                self.ir_a(self.doc, i);
            } else {
                self.ir_a_archivo(i);
            }
            self.marcar_linea(k);
            self.ir_linea = Some(k);
        }
    }

    pub(super) fn dialogos(&mut self, ctx: &egui::Context) {
        let Some(mut d) = self.dialogo.take() else { return };
        let mut seguir = true;
        let m = egui::Modal::new(egui::Id::unique("dialogo")).frame(Frame::popup(&ctx.global_style()).inner_margin(16)).show(ctx, |ui| {
            // Un prototipo es largo: que se vea entero casi siempre.
            ui.set_width(match d { Dialogo::Atajos => 860.0, Dialogo::Ia { .. } | Dialogo::Firma { .. } | Dialogo::Estructura { .. } => 640.0, _ => 400.0 });
            let titulo = |ui: &mut Ui, t: &str| {
                ui.label(RichText::new(t).font(media(16.0)));
                ui.add_space(4.0);
            };
            // Devuelve si se aceptó el texto.
            let mut enfocar = self.enfocar.take() == Some("campo");
            let mut campo = |ui: &mut Ui, t: &mut String, ayuda: &str, accion: &str, error: Option<&str>| -> (bool, bool) {
                let r = ui.add(TextEdit::singleline(t).id_salt("campo").font(mono()).hint_text(ayuda).desired_width(f32::INFINITY));
                let intro = r.lost_focus() && ui.input(|i| i.key_pressed(Key::Enter));
                if std::mem::take(&mut enfocar) {
                    r.request_focus();
                    // Texto elegido entero: escribir lo sustituye.
                    let mut e = TextEdit::load_state(ui.ctx(), r.id).unwrap_or_default();
                    let fin = egui::text::CCursor::new(t.chars().count());
                    e.cursor.set_char_range(Some(egui::text::CCursorRange::two(egui::text::CCursor::new(0), fin)));
                    e.store(ui.ctx(), r.id);
                }
                if let Some(e) = error {
                    ui.add(egui::Label::new(RichText::new(e).color(tema::p(ui).mal)).wrap());
                }
                ui.add_space(8.0);
                let mut s = (intro, false);
                ui.horizontal(|ui| {
                    s.0 |= ui.button(accion).clicked();
                    s.1 = ui.button("Cancelar").clicked();
                });
                s
            };
            match &mut d {
                Dialogo::IrA(t) => {
                    titulo(ui, "Ir a");
                    let (ok, no) = campo(ui, t, if self.vista().is_some_and(|v| v.programa().is_some()) { "Dirección (0x401000) o nombre" } else { "Nombre de una clase, una función o un campo" }, "Ir", None);
                    if ok {
                        let t = t.trim().to_string();
                        self.error = None;
                        if !self.ir_a_texto(&t) && let Err(e) = self.ir_a_nombre(&t) { self.error = Some(e) }
                    }
                    seguir = !(ok || no);
                }
                Dialogo::Renombrar { objetivo, texto, error } => {
                    titulo(ui, "Renombrar");
                    if let super::datos::Objetivo::Gestionado { que, .. } = &*objetivo {
                        ui.add(egui::Label::new(RichText::new(que).color(tema::p(ui).tenue)).truncate());
                        ui.add_space(4.0);
                    }
                    let (ok, no) = campo(ui, texto, "Vacío para restaurar el original", "Renombrar", error.as_deref());
                    if ok {
                        match self.renombrar(objetivo, texto, ctx) {
                            // Lo que se ve sigue siendo el código de antes hasta que esté el nuevo.
                            Ok(()) if matches!(objetivo, super::datos::Objetivo::Gestionado { .. }) => seguir = false,
                            Ok(()) => {
                                self.palabra = (!texto.is_empty()).then(|| texto.trim().to_string());
                                self.refrescar();
                                seguir = false;
                            }
                            Err(e) => *error = Some(e),
                        }
                    }
                    seguir &= !no;
                }
                Dialogo::Firma { dir, texto, error } => {
                    titulo(ui, &format!("Firma de la función en 0x{dir:x}"));
                    let (ok, no) = campo(ui, texto, "Vacío para volver a la deducida", "Cambiar firma", error.as_deref());
                    if ok {
                        match self.firmar(*dir, texto, ctx) {
                            Ok(()) => seguir = false,
                            Err(e) => *error = Some(e),
                        }
                    }
                    seguir &= !no;
                }
                Dialogo::Comentar { dir, texto, error } => {
                    titulo(ui, &format!("Comentario en 0x{dir:x}"));
                    let (ok, no) = campo(ui, texto, "Vacío para borrarlo", "Guardar", error.as_deref());
                    if ok {
                        match self.vistas[self.doc].comentar(*dir, texto) {
                            Ok(()) => {
                                self.refrescar();
                                seguir = false;
                            }
                            Err(e) => *error = Some(e),
                        }
                    }
                    seguir &= !no;
                }
                Dialogo::Dato { dir, texto, error } => {
                    titulo(ui, &format!("Tipo del dato en 0x{dir:x}"));
                    let (ok, no) = campo(ui, texto, "struct cuenta *; vacío, lo que se deduzca", "Cambiar tipo", error.as_deref());
                    if ok {
                        match self.tipar(*dir, texto, ctx) {
                            Ok(()) => seguir = false,
                            Err(e) => *error = Some(e),
                        }
                    }
                    seguir &= !no;
                }
                Dialogo::Estructura { antes, texto, error } => {
                    let q = tema::p(ui);
                    titulo(ui, &antes.as_ref().map_or("Estructura nueva".into(), |n| format!("Cambiar struct {n}")));
                    ui.add(egui::Label::new(RichText::new("Para usarla, ponla en la firma de una función o en el tipo de un dato: «struct cuenta *c» (Y).").color(q.tenue)).wrap());
                    ui.add_space(8.0);
                    let filas = texto.lines().count().clamp(8, 18);
                    let r = ui.add(TextEdit::multiline(texto).id_salt("estructura").code_editor().font(mono()).desired_rows(filas).desired_width(f32::INFINITY));
                    if self.enfocar.take() == Some("campo") || std::mem::take(&mut enfocar) { r.request_focus() }
                    if let Some(e) = error {
                        ui.add(egui::Label::new(RichText::new(&*e).color(q.mal)).wrap());
                    }
                    ui.add_space(8.0);
                    ui.horizontal(|ui| {
                        let listo = ui.input_mut(|i| i.consume_key(egui::Modifiers::COMMAND, Key::Enter));
                        if ui.button(if antes.is_some() { "Cambiar estructura" } else { "Definir estructura" }).on_hover_text("Ctrl+Intro").clicked() || listo {
                            match self.definir(texto, ctx) {
                                Ok(()) => seguir = false,
                                // Se sigue escribiendo donde se estaba.
                                Err(e) => (*error, self.enfocar) = (Some(e), Some("campo")),
                            }
                        }
                        if let Some(n) = antes.as_ref().filter(|n| self.es_propia(n)) && ui.button("Quitar estructura").on_hover_text("Vuelve lo que se había deducido").clicked() {
                            match self.quitar(n, ctx) { Ok(()) => seguir = false, Err(e) => *error = Some(e) }
                        }
                        if ui.button("Cancelar").clicked() { seguir = false }
                    });
                }
                Dialogo::Clave(p) => {
                    titulo(ui, "Archivo cifrado");
                    seguir = self.dialogo_clave(ui, p, std::mem::take(&mut enfocar), ctx);
                }
                Dialogo::Bruto { ruta, maquina, base, error } => {
                    titulo(ui, "Código sin formato");
                    ui.add(egui::Label::new(ruta.file_name().unwrap_or_default().to_string_lossy()).truncate());
                    ui.add_space(8.0);
                    ui.horizontal(|ui| {
                        let t = ui.label("Procesador").id;
                        // Todas a la vista: caben sin desplazar la lista.
                        egui::ComboBox::from_id_salt("procesador").selected_text(maquina.nombre()).width(ui.available_width()).height(420.0).show_ui(ui, |ui| {
                            for m in Maquina::TODAS {
                                ui.selectable_value(maquina, m, m.nombre());
                            }
                        }).response.labelled_by(t);
                    });
                    ui.add_space(8.0);
                    ui.label("Dirección del primer byte");
                    let (ok, no) = campo(ui, base, "0x8000", "Analizar", error.as_deref());
                    if ok {
                        match crate::bruto::direccion(base) {
                            Ok(d) => {
                                self.analizar_como(ruta.clone(), Some(Bruto { maquina: *maquina, base: d, entrada: d }), ctx);
                                seguir = false;
                            }
                            Err(e) => *error = Some(e),
                        }
                    }
                    seguir &= !no;
                }
                Dialogo::Ia { con, error } => {
                    let q = tema::p(ui);
                    titulo(ui, "Quién lleva el modelo de la IA");
                    ui.add(egui::Label::new(RichText::new("Hace falta llama-server, de llama.cpp, y un modelo que admita. Todo se queda en este equipo.").color(q.tenue)).wrap());
                    ui.add_space(10.0);
                    let fila = |ui: &mut Ui, t: &str, f: &mut dyn FnMut(&mut Ui)| {
                        ui.horizontal(|ui| {
                            ui.add_space(24.0);
                            ui.allocate_ui_with_layout(egui::vec2(72.0, 22.0), egui::Layout::left_to_right(egui::Align::Center), |ui| { ui.set_min_width(72.0); ui.label(t) });
                            f(ui);
                        });
                    };
                    ui.radio_value(&mut con.abierto, false, "Arrancar uno para esto y cerrarlo al acabar");
                    for (t, p, pedido, aviso) in [("Programa", &con.servidor, super::Pedido::Servidor, super::Aviso::Servidor as fn(std::path::PathBuf) -> super::Aviso), ("Modelo", &con.modelo, super::Pedido::Modelo, super::Aviso::Modelo)] {
                        let mut pedido = Some(pedido);
                        fila(ui, t, &mut |ui| {
                            let b = ui.button("Elegir…");
                            b.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, format!("Elegir {}", t.to_lowercase())));
                            if b.clicked() && let Some(x) = pedido.take() { self.pedir_ruta(ctx, x, aviso) }
                            let r = p.as_ref().map_or("Sin elegir".into(), |p| p.display().to_string());
                            ui.add(egui::Label::new(RichText::new(&r).color(q.tenue)).truncate()).on_hover_text(&r);
                        });
                    }
                    ui.add_space(8.0);
                    ui.radio_value(&mut con.abierto, true, "Usar uno que ya está abierto");
                    for (t, x, ayuda) in [("Dirección", &mut con.direccion, "http://127.0.0.1:8080"), ("Modelo", &mut con.nombre, "Si tiene varios, el nombre del que está cargado")] {
                        fila(ui, t, &mut |ui| {
                            let r = ui.add(TextEdit::singleline(x).font(mono()).hint_text(ayuda).desired_width(f32::INFINITY));
                            r.widget_info(|| egui::WidgetInfo::labeled(egui::Role::TextInput, true, format!("{t} del que está abierto")));
                            if r.changed() { con.abierto = true }
                        });
                    }
                    ui.add_space(8.0);
                    ui.add(egui::Label::new(RichText::new(if con.abierto { "No se le hace cargar ningún modelo: podría descargar el que use otro programa." } else { "Deja memoria libre en la tarjeta para lo demás. Si el modelo no cabe, parte va al procesador, más lento." }).color(q.tenue)).wrap());
                    if let Some(e) = error { ui.add(egui::Label::new(RichText::new(&*e).color(q.mal)).wrap()); }
                    ui.add_space(12.0);
                    ui.horizontal(|ui| {
                        if ui.button("Guardar").clicked() {
                            match con.comprobar() {
                                Ok(()) => { (self.pref.ia, self.error) = (con.clone(), None); self.guardar_pref(); seguir = false }
                                Err(e) => { let mut l = e.chars(); *error = l.next().map(|c| c.to_uppercase().chain(l).chain(['.']).collect()) }
                            }
                        }
                        if ui.button("Cancelar").clicked() { seguir = false }
                    });
                }
                Dialogo::Atajos => {
                    titulo(ui, "Atajos de teclado");
                    // En dos columnas caben en la ventana más pequeña.
                    let todos = [
                            ("Ctrl+O", "Abrir programa"), ("Ctrl+W", "Cerrar programa"), ("Ctrl+E", "Exportar"), ("Esc", "Cancelar el análisis"), ("G", "Ir a una dirección o símbolo"),
                            ("L", "Renombrar lo seleccionado"), ("Y", "Cambiar la firma de la función o el tipo del dato"), ("T", "Definir o cambiar una estructura"), ("X", "Ver referencias"), ("Espacio", "Ver el grafo o el desensamblado"), (";", "Comentar"), ("Doble clic o Intro", "Ir a donde se define lo elegido"),
                            ("Alt+Izquierda / Derecha", "Atrás y adelante"), ("Ctrl+Arriba / Abajo", "Función o archivo anterior o siguiente"), ("Ctrl+Re Pág / Av Pág", "Programa anterior o siguiente"),
                            ("Arriba / Abajo", "Línea anterior o siguiente"), ("Izquierda / Derecha", "Nombre anterior o siguiente de la línea"), ("Tabulador", "Pasar a los paneles; Esc vuelve al código"), ("Ctrl+1 a 5", "Evidencia, referencias, buscar, consola y propuestas"), ("P", "Pedir propuestas a la IA para la función"), ("A / Supr", "En una propuesta, aceptarla o rechazarla"), ("Ctrl+F", "Filtrar la lista"), ("Ctrl+Mayús+F", "Buscar en el código"),
                    ];
                    ui.columns(2, |c| {
                        for (n, (ui, v)) in c.iter_mut().zip(todos.chunks(todos.len().div_ceil(2))).enumerate() {
                            egui::Grid::new(("atajos", n)).num_columns(2).spacing([16.0, 5.0]).show(ui, |ui| {
                                for (k, t) in v {
                                    ui.label(RichText::new(*k).font(mono()));
                                    ui.add(egui::Label::new(*t).wrap());
                                    ui.end_row();
                                }
                            });
                        }
                    });
                    ui.add_space(8.0);
                    seguir = !ui.button("Cerrar").clicked();
                }
            }
        });
        if seguir && !m.should_close() {
            self.dialogo = Some(d);
        } else if let Dialogo::Clave(super::clave::Pedida { correccion: Some(_), .. }) = d {
            self.quitar_puestos();
        }
    }
}

/// Fondo tras cada aparición del identificador seleccionado.
fn resaltar(j: &mut LayoutJob, w: &str, fondo: egui::Color32, raya: egui::Color32) {
    for s in &mut j.sections {
        if &j.text[s.byte_range.start.0..s.byte_range.end.0] == w {
            s.format.background = fondo;
            s.format.underline = Stroke::new(1.5, raya);
        }
    }
}


/// Con límites: la imagen viene de un archivo ajeno y podría declarar dimensiones absurdas.
fn leer_imagen(p: &std::path::Path) -> Option<egui::ColorImage> {
    let mut l = image::ImageReader::open(p).ok()?.with_guessed_format().ok()?;
    let mut lim = image::Limits::default();
    (lim.max_image_width, lim.max_image_height, lim.max_alloc) = (Some(8192), Some(8192), Some(512 << 20));
    l.limits(lim);
    let i = l.decode().ok()?.into_rgba8();
    Some(egui::ColorImage::from_rgba_unmultiplied([i.width() as usize, i.height() as usize], &i))
}
