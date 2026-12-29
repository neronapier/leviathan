//! Lo que se sabe del programa, para recorrerlo: referencias cruzadas del objeto elegido y dibujo de lo que lo rodea.
use super::datos::{clave, Vista};
use super::tema::{self, media, mono, Paleta};
use super::{App, Detalle, Donde, Lista, Lugar};
use crate::analisis::Contenido;
use eframe::egui::{self, text::LayoutJob, Align, Color32, FontId, Layout, Pos2, Rect, RichText, Sense, Shape, Stroke, Ui, Vec2};
use egui_phosphor::regular as ic;
use lev_comun::grafo::{exportar, Arista, Certeza, Clase, Formato, Grafo, Relacion, Uso, Vecindad, NADA};
use rustc_hash::FxHashMap;

/// El objeto del que se muestran las referencias. El id sigue valiendo si el análisis se repite; el número, no.
#[derive(Clone, PartialEq, Debug)]
pub struct Foco {
    /// Vista del proyecto que tiene el grafo.
    pub proyecto: usize,
    pub nodo: u32,
    pub id: String,
}
/// Lo que se ve del grafo, y lo que se ha calculado para no repetirlo en cada fotograma.
pub struct Mapa {
    pub foco: Option<Foco>,
    pub seguras: bool,
    pub llamadas: bool,
    pub saltos: u32,
    /// Nodos por columna; crece al pedir más.
    lado: usize,
    usos: Option<(Foco, bool, [Vec<Uso>; 2])>,
    dibujo: Option<((Foco, bool, bool, u32, usize, u32), Dibujo)>,
    escena: Rect,
    /// Tamaño del panel con que se calculó `escena`.
    hueco: Vec2,
    pub escala: egui::emath::TSTransform,
}
impl Default for Mapa {
    fn default() -> Self {
        Mapa { foco: None, seguras: false, llamadas: false, saltos: 1, lado: LADO, usos: None, dibujo: None, escena: Rect::ZERO, hueco: Vec2::ZERO, escala: Default::default() }
    }
}
impl Mapa {
    /// Nodos y líneas que hay dibujados.
    #[cfg(test)]
    pub fn visibles(&self) -> (usize, usize) {
        self.dibujo.as_ref().map_or((0, 0), |(_, d)| (d.sitios.len(), d.lineas.len()))
    }
    /// El grafo ha cambiado: lo calculado ya no vale.
    pub fn olvidar(&mut self) {
        (self.usos, self.dibujo) = (None, None);
    }
}

/// Lo que cabe en una columna sin tener que alejarse.
const LADO: usize = 14;
const SIN_GRAFO: &str = "No hay relaciones guardadas de este programa. Vuelve a abrirlo para reunirlas.";
/// Alto de un nodo, y lo que hay de uno a otro.
const ALTO: f32 = 26.0;
const PASO: f32 = 34.0;
/// Entre columnas: sitio para la curva y lo que dice. Con muchas columnas se estrecha hasta el mínimo.
const HUECO: (f32, f32) = (34.0, 56.0);
/// Con menos ancho, de un nombre corriente no queda bastante para reconocerlo.
const ANCHO: (f32, f32) = (108.0, 196.0);
/// Ancho de los nodos y del hueco entre ellos con que caben esas columnas. La letra no se reduce: a menos de su tamaño pierde los
/// guiones bajos. Si ni así caben, quedan legibles y los bordes dicen cuántos hay más allá.
fn medidas(panel: f32, columnas: usize) -> (f32, f32) {
    let n = columnas.max(3) as f32;
    let ancho = |hueco: f32| ((panel - 20.0 - (n - 1.0) * hueco) / n).floor();
    // Se estrecha primero lo que menos dice.
    let hueco = (panel * 0.28 / (n - 1.0)).floor().clamp(HUECO.0, HUECO.1);
    let hueco = if ancho(hueco) < ANCHO.0 { HUECO.0 } else { hueco };
    let ancho = ancho(hueco);
    // Lo que ya no cabe entero no gana nada con ser minúsculo.
    (if ancho < ANCHO.0 { 148.0 } else { ancho.min(ANCHO.1) }, hueco)
}
struct Dibujo {
    v: Vecindad,
    /// Un sitio por nodo de `v`.
    sitios: Vec<Rect>,
    /// Relaciones entre los mismos dos nodos, juntas: origen, destino, qué dicen, si alguna es segura.
    lineas: Vec<(usize, usize, String, bool)>,
}

pub fn icono(c: Clase) -> &'static str {
    match c {
        Clase::Funcion => ic::FUNCTION,
        Clase::Clase | Clase::Tipo => ic::CUBE,
        Clase::Campo => ic::TAG,
        Clase::Dato => ic::DATABASE,
        Clase::Cadena => ic::QUOTES,
        Clase::Importacion => ic::ARROW_SQUARE_OUT,
        Clase::Modulo => ic::PACKAGE,
        Clase::Archivo => ic::FILE_CODE,
        Clase::Recurso => ic::IMAGE,
        Clase::Programa => ic::APP_WINDOW,
    }
}
/// Los mismos colores con que se lee el código.
fn color(c: Clase, q: &Paleta) -> Color32 {
    match c {
        Clase::Funcion => q.funcion,
        Clase::Clase | Clase::Tipo => q.tipo,
        Clase::Dato => q.numero,
        Clase::Cadena => q.cadena,
        Clase::Importacion => q.tenue,
        _ => q.texto,
    }
}
fn corto(t: &str) -> String {
    let mut r: String = t.chars().take(200).map(|c| if c == '\n' { '↵' } else if c.is_control() { ' ' } else { c }).collect();
    if t.chars().nth(200).is_some() { r.push('…') }
    r
}
fn recortado(ui: &Ui, t: String, f: FontId, c: Color32, ancho: f32) -> std::sync::Arc<egui::Galley> {
    let mut j = LayoutJob::simple_singleline(t, f, c);
    j.wrap = egui::text::TextWrapping::truncate_at_width(ancho.max(20.0));
    ui.painter().layout_job(j)
}

/// Un nombre que no cabe entero pierde primero el espacio de nombres y la clase: lo que lo distingue va al final.
fn sin_principio(ui: &Ui, t: &str, c: Color32, ancho: f32) -> std::sync::Arc<egui::Galley> {
    let mut r = t;
    // `Clase..ctor`: el punto de `.ctor` es suyo.
    while ui.painter().layout_no_wrap(r.into(), mono(), c).size().x > ancho && let Some((_, x)) = r.split_once('.').filter(|x| !x.0.is_empty() && !x.1.is_empty()) { r = x }
    recortado(ui, r.into(), mono(), c, ancho)
}

/// La vista del proyecto que recoge un documento, su grafo y el nodo del programa.
fn grafo_de(vistas: &[Vista], doc: usize) -> Option<(usize, &Grafo, Option<u32>)> {
    let d = &vistas.get(doc)?.doc.dir;
    vistas.iter().enumerate().find_map(|(j, v)| {
        let Contenido::Proyecto { programas, grafo, .. } = &v.doc.contenido else { return None };
        if j == doc { return Some((j, &**grafo, None)) }
        let k = programas.iter().position(|p| p == d)?;
        Some((j, &**grafo, v.programas.get(k).copied()))
    })
}

impl App {
    pub(super) fn grafo(&self) -> Option<(usize, &Grafo, Option<u32>)> {
        grafo_de(&self.vistas, self.doc)
    }
    pub(super) fn hay_grafo(&self) -> bool {
        self.grafo().is_some()
    }
    pub(super) fn nodo(&self, id: impl FnOnce(&Grafo) -> Option<u32>) -> Option<Foco> {
        let (proyecto, g, _) = self.grafo()?;
        let nodo = id(g)?;
        Some(Foco { proyecto, nodo, id: g.id(nodo) })
    }
    /// Lo que contiene el sitio en que se está: la función abierta, o la que hay en la línea elegida de un archivo.
    fn nodo_del_sitio(&self) -> Option<Foco> {
        let v = self.vista()?;
        let (_, _, programa) = self.grafo()?;
        if let (Some(p), Some(f)) = (v.programa(), self.funcion) {
            let id = format!("f@{:x}", p.funciones.get(f)?.dir);
            return self.nodo(|g| g.en(programa?, &id));
        }
        let k = self.archivo?;
        if v.proyecto().is_some() {
            let r = self.linea.and_then(|l| v.funcion_en(k, l))?;
            let u = *v.programas.get(r.unidad as usize)?;
            return self.nodo(|g| g.en(u, &format!("f@{:x}", r.dir)));
        }
        let ruta = v.archivos.get(k)?.strip_prefix(v.doc.dir.join("fuentes")).ok()?.to_string_lossy().replace('\\', "/");
        self.nodo(|g| {
            let a = g.en(programa?, &format!("a@{ruta}"))?;
            let suyos = g.nodos.iter().enumerate().skip(programa? as usize).take_while(|x| Some(x.1.programa) == programa)
                .filter(|(_, n)| n.archivo == a && n.linea > 0 && matches!(n.clase, Clase::Funcion | Clase::Clase | Clase::Tipo));
            // Lo último que se declara antes de esa línea; sin línea, lo primero del archivo.
            let k = match self.linea {
                Some(l) => suyos.filter(|x| x.1.linea as usize <= l + 1).max_by_key(|x| (x.1.linea, x.0)),
                None => suyos.min_by_key(|x| (x.1.linea, x.0)),
            };
            Some(k.map_or(a, |x| x.0 as u32))
        })
    }
    /// El objeto que se llama así donde se está: antes lo que usa la función abierta que otro con su nombre.
    pub(super) fn nodo_de_palabra(&self, w: &str) -> Option<Foco> {
        let (_, _, programa) = self.grafo()?;
        let es = |g: &Grafo, n: u32| { let x = &g.nodos[n as usize].nombre; x == w || x.strip_suffix(w).is_some_and(|r| r.ends_with(['.', ':', ' '])) };
        let aqui = self.nodo_del_sitio();
        if let Some(f) = aqui.as_ref() {
            let r = self.nodo(|g| {
                let es = |g: &Grafo, n: u32| es(g, n) || self.nombre_de(f.proyecto, g, n) == w;
                if es(g, f.nodo) { return Some(f.nodo) }
                let mut v: Vec<u32> = g.salen(f.nodo).iter().map(|a| a.a).filter(|n| es(g, *n)).collect();
                v.dedup();
                // Con el mismo nombre a la vista, el que más se parece: `total` antes que `Cuenta.total`.
                v.iter().copied().find(|n| g.nodos[*n as usize].nombre == w).or_else(|| v.first().copied().filter(|x| v.iter().all(|y| y == x)))
            });
            if r.is_some() { return r }
        }
        // Un campo o un archivo que se llame igual que una variable no es esa variable.
        let puede = |c: Clase| matches!(c, Clase::Funcion | Clase::Clase | Clase::Tipo | Clase::Dato | Clase::Importacion);
        self.nodo(|g| match g.buscar(w).into_iter().filter(|n| es(g, *n) && puede(g.nodos[*n as usize].clase) && programa.is_none_or(|p| g.nodos[*n as usize].programa == p)).collect::<Vec<_>>()[..] { [n] => Some(n), _ => None })
    }
    /// Las referencias siguen a lo que se elige: la palabra pulsada, si es algo del programa, o la función en que está.
    pub(super) fn seguir(&mut self) {
        let f = self.palabra.as_deref().and_then(|w| self.nodo_de_palabra(w)).or_else(|| self.nodo_del_sitio());
        self.enfocar_nodo(f);
    }
    pub(super) fn enfocar_nodo(&mut self, f: Option<Foco>) {
        if f != self.mapa.foco { self.mapa.lado = LADO }
        self.mapa.foco = f;
    }
    /// Tras repetir el análisis, el mismo objeto en el grafo nuevo.
    pub(super) fn recuperar_foco(&mut self, id: &str) {
        match self.nodo(|g| g.por_id(id)) { Some(f) => self.enfocar_nodo(Some(f)), None => self.seguir() }
    }

    /// Abre el sitio de un nodo si lo tiene, y en todo caso muestra sus referencias.
    pub(super) fn ir_a_nodo(&mut self, n: u32) {
        let Some((proyecto, g, _)) = self.grafo() else { return };
        let Some(x) = g.nodos.get(n as usize).cloned() else { return };
        let foco = Foco { proyecto, nodo: n, id: g.id(n) };
        let archivo = g.nodos.get(x.archivo as usize).map(|a| a.nombre.clone()).or_else(|| (x.clase == Clase::Archivo).then(|| x.nombre.clone()));
        let v = &self.vistas[proyecto];
        let Contenido::Proyecto { programas, .. } = &v.doc.contenido else { return };
        let doc = v.programas.iter().position(|p| *p == x.programa).and_then(|k| programas.get(k)).and_then(|d| self.vistas.iter().position(|v| v.doc.dir == *d));
        let donde = doc.and_then(|j| {
            let v = &self.vistas[j];
            if x.clase == Clase::Funcion && let Some(f) = x.dir().and_then(|d| v.por_dir.get(&d)) { return Some((j, Donde::Funcion(*f))) }
            let a = v.doc.dir.join("fuentes").join(archivo?);
            v.archivos.iter().position(|p| *p == a).map(|k| (j, Donde::Archivo(k, x.linea.checked_sub(1).map(|l| l as usize))))
        });
        // De donde se sale también se puede volver.
        if let Some(l) = self.lugar() { self.apuntar(l) }
        let l = match donde {
            Some((doc, donde)) => Lugar { doc, donde, foco: Some(foco.id) },
            None => { let Some(l) = self.lugar() else { return self.enfocar_nodo(Some(foco)) }; Lugar { foco: Some(foco.id), ..l } }
        };
        self.apuntar(l.clone());
        self.llegar(l);
        // Queda elegido: así lo siguiente (renombrarlo, ver quién lo usa) se hace sin volver a buscarlo en la línea.
        let suyo = x.nombre.rsplit(|c: char| !super::codigo::es_ident(c)).next().unwrap_or_default();
        let esta = |l: &String| l.split(|c: char| !super::codigo::es_ident(c)).any(|w| w == suyo);
        if self.archivo.is_some() && !suyo.is_empty() && self.linea.and_then(|i| self.abierta.as_ref()?.lineas.get(i)).is_some_and(esta) {
            self.palabra = Some(suyo.into());
        }
    }

    /// El documento abierto de un programa del grafo.
    fn vista_de(&self, proyecto: usize, programa: u32) -> Option<&Vista> {
        let v = self.vistas.get(proyecto)?;
        let Contenido::Proyecto { programas, .. } = &v.doc.contenido else { return None };
        let d = programas.get(v.programas.iter().position(|p| *p == programa)?)?;
        self.vistas.iter().find(|v| v.doc.dir == *d)
    }
    fn nombre_de(&self, proyecto: usize, g: &Grafo, n: u32) -> String {
        let x = &g.nodos[n as usize];
        // Un nombre recién puesto por el usuario se ve ya, aunque el análisis se esté repitiendo.
        let puesto = || self.vista_de(proyecto, x.programa)?.puesto(x.dir()?).cloned();
        corto(&(matches!(x.clase, Clase::Funcion | Clase::Dato)).then(puesto).flatten().unwrap_or_else(|| x.nombre.clone()))
    }

    /// Qué es el objeto elegido y cómo se mira. Devuelve si hay algo que mostrar.
    fn titulo_foco(&mut self, ui: &mut Ui, dibujo: bool) -> bool {
        let q = tema::p(ui);
        let Some(f) = self.mapa.foco.clone() else { return false };
        let Some(Contenido::Proyecto { grafo: g, .. }) = self.vistas.get(f.proyecto).map(|v| &v.doc.contenido) else { return false };
        let Some(x) = g.nodos.get(f.nodo as usize) else { return false };
        let (nombre, clase) = (self.nombre_de(f.proyecto, g, f.nodo), x.clase);
        let dentro = g.dentro_de(f.nodo).filter(|n| g.nodos[*n as usize].clase != Clase::Programa).map(|n| (n, self.nombre_de(f.proyecto, g, n)));
        let mut ir = None;
        ui.horizontal(|ui| {
            ui.set_height(28.0);
            ui.add_space(10.0);
            ui.label(RichText::new(icono(clase)).size(15.0).color(color(clase, q)));
            ui.with_layout(Layout::right_to_left(Align::Center), |ui| {
                ui.add_space(6.0);
                if dibujo {
                    ui.spacing_mut().item_spacing.x = 2.0;
                    for n in (1..=3).rev() {
                        let t = format!("Hasta {n} {} de distancia", if n == 1 { "relación" } else { "relaciones" });
                        if ui.selectable_label(self.mapa.saltos == n, n.to_string()).on_hover_text(t).clicked() { self.mapa.saltos = n }
                    }
                    ui.label(RichText::new("Distancia").color(q.tenue));
                    ui.add_space(8.0);
                    ui.toggle_value(&mut self.mapa.llamadas, "Solo llamadas");
                    ui.add_space(4.0);
                } else if !self.en_grafo && ui.button("Ver grafo").on_hover_text("Dibuja lo que lo rodea (Espacio)").clicked() {
                    self.en_grafo = true;
                }
                ui.toggle_value(&mut self.mapa.seguras, "Solo seguras").on_hover_text("Oculta lo deducido: lo que se sigue de lo escrito pero podría no ser así al ejecutarse");
                ui.with_layout(Layout::left_to_right(Align::Center), |ui| {
                    // El sitio que lo contiene cede antes que el nombre.
                    let ancho = ui.available_width();
                    ui.spacing_mut().item_spacing.x = 8.0;
                    ui.scope(|ui| {
                        ui.set_max_width(ancho * 0.65);
                        ui.add(egui::Label::new(RichText::new(&nombre).font(mono()).color(color(clase, q))).truncate()).on_hover_text(&nombre);
                    });
                    if let Some((n, t)) = &dentro {
                        ui.label(RichText::new("en").color(q.tenue));
                        let l = egui::Label::new(RichText::new(t).font(mono()).color(q.acento)).truncate().sense(Sense::click());
                        if ui.add(l).on_hover_text(t).on_hover_cursor(egui::CursorIcon::PointingHand).clicked() { ir = Some(*n) }
                    }
                });
            });
        });
        if let Some(n) = ir { self.ir_a_nodo(n) }
        true
    }

    /// Quién usa el objeto elegido y qué usa él. Pulsar una fila lleva a ella.
    pub(super) fn cruces(&mut self, ui: &mut Ui) {
        if !self.titulo_foco(ui, false) {
            return super::paneles::vacio(ui, if self.hay_grafo() { "Elige una función, o pulsa un nombre en el código, para ver quién lo usa." } else { SIN_GRAFO });
        }
        let q = tema::p(ui);
        let Some(f) = self.mapa.foco.clone() else { return };
        let Contenido::Proyecto { grafo: g, .. } = &self.vistas[f.proyecto].doc.contenido else { return };
        let clave_usos = (&f, self.mapa.seguras);
        if self.mapa.usos.as_ref().is_none_or(|u| (&u.0, u.1) != clave_usos) {
            let vale = |v: Vec<Uso>| v.into_iter().filter(|u| !self.mapa.seguras || u.certeza == Certeza::Segura).collect::<Vec<_>>();
            let mut hacia = g.a_quien_llama(f.nodo);
            hacia.extend(g.que_usa(f.nodo));
            hacia.extend(g.salen(f.nodo).iter().filter(|a| a.que == Relacion::Contiene).map(|a| Uso { quien: a.a, que: a.que, certeza: a.certeza, fuente: a.fuente, veces: a.veces, por: None }));
            self.mapa.usos = Some((f.clone(), self.mapa.seguras, [vale(g.quien_usa(f.nodo)), vale(hacia)]));
        }
        let Some((_, _, [desde, hacia])) = &self.mapa.usos else { return };
        let mut ir = None;
        ui.columns(2, |c| {
            for (ui, titulo, nada, l) in [(0, "Lo usan", "Nada conocido lo usa.", desde), (1, "Usa", "No usa nada conocido.", hacia)] {
                let ui = &mut c[ui];
                ui.horizontal(|ui| {
                    ui.add_space(10.0);
                    ui.label(RichText::new(titulo).font(media(13.5)));
                    ui.label(RichText::new(l.len().to_string()).color(q.tenue));
                });
                if l.is_empty() {
                    super::paneles::vacio(ui, nada);
                    continue;
                }
                super::paneles::lista(ui, titulo, l.len(), None, None, |ui, k, r| {
                    if self.fila_uso(ui, r, f.proyecto, g, &l[k], titulo == "Lo usan").clicked() { ir = Some(l[k].quien) }
                });
            }
        });
        if let Some(n) = ir { self.ir_a_nodo(n) }
    }
    fn fila_uso(&self, ui: &mut Ui, resp: egui::Response, proyecto: usize, g: &Grafo, u: &Uso, llega: bool) -> egui::Response {
        let q = tema::p(ui);
        let x = &g.nodos[u.quien as usize];
        let nombre = self.nombre_de(proyecto, g, u.quien);
        let mut dato = if llega { if u.que == Relacion::Usa { u.que.texto() } else { u.que.clave() }.to_string() } else { u.que.texto().to_string() };
        if let Some(p) = u.por { dato += &format!(" {}", corto(&g.nodos[p as usize].nombre).rsplit('.').next().unwrap_or_default()) }
        if u.veces > 1 { dato += &format!(" ×{}", u.veces) }
        let dudosa = u.certeza == Certeza::Deducida;
        let r = resp.rect;
        resp.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, format!("{nombre}, {dato}{}", if dudosa { ", deducida" } else { "" })));
        if resp.hovered() { ui.painter().rect_filled(r, 0.0, q.sobre); }
        let en = |x: f32, g: &std::sync::Arc<egui::Galley>| Pos2::new(x, r.center().y - g.size().y / 2.0);
        // De una función decompilada, cuánto se puede confiar en ella, como en la lista.
        let nivel = (x.clase == Clase::Funcion).then(|| { let v = self.vista_de(proyecto, x.programa)?; Some(v.cat(*v.por_dir.get(&x.dir()?)?)) }).flatten();
        if let Some(c) = nivel {
            tema::marca(ui.painter(), Pos2::new(r.left() + 17.0, r.center().y), c, q);
        } else {
            let i = ui.painter().layout_no_wrap(icono(x.clase).into(), FontId::proportional(14.0), color(x.clase, q));
            ui.painter().galley(en(r.left() + 10.0, &i), i, q.texto);
        }
        // La certeza se escribe: no basta con un color.
        let mut j = LayoutJob::default();
        let f = |c| egui::TextFormat::simple(FontId::proportional(12.5), c);
        j.append(&dato, 0.0, f(q.tenue));
        if dudosa { j.append("deducida", 8.0, f(q.n1)) }
        j.wrap = egui::text::TextWrapping::truncate_at_width(r.width() * 0.5);
        let d = ui.painter().layout_job(j);
        let fin = r.right() - 10.0 - d.size().x;
        ui.painter().galley(en(fin, &d), d, q.tenue);
        // «com.empresa.cosa.Clase.metodo»: lo que distingue a uno de otro va al final.
        let hueco = fin - r.left() - 42.0;
        let nombre = super::paneles::el_final(ui, &nombre, hueco).unwrap_or(nombre);
        let n = recortado(ui, nombre, mono(), q.texto, hueco);
        ui.painter().galley(en(r.left() + 32.0, &n), n, q.texto);
        resp.on_hover_ui(|ui| { ui.label(sitio(g, u.quien)); ui.label(RichText::new(format!("Relación {}: sale de {}", u.certeza.texto(), u.fuente.texto())).color(q.tenue)); })
    }

    /// Dibujo de lo que rodea al objeto elegido: a la izquierda quien lo usa y a la derecha lo que usa.
    pub(super) fn dibujo(&mut self, ui: &mut Ui) {
        let q = tema::p(ui);
        if !self.titulo_foco(ui, true) {
            return super::paneles::vacio(ui, if self.hay_grafo() { "Elige una función, o pulsa un nombre en el código, para ver lo que lo rodea." } else { SIN_GRAFO });
        }
        ui.painter().hline(ui.max_rect().x_range(), ui.cursor().top(), Stroke::new(1.0, q.borde));
        let Some(f) = self.mapa.foco.clone() else { return };
        let Contenido::Proyecto { grafo: g, .. } = &self.vistas[f.proyecto].doc.contenido else { return };
        let hueco = ui.available_size_before_wrap().max(Vec2::splat(50.0));
        if self.mapa.hueco != hueco {
            // Con otro tamaño se ve más o menos trozo, no más grande o más pequeño.
            if self.mapa.hueco.x > 0.0 { self.mapa.escena = Rect::from_center_size(self.mapa.escena.center(), self.mapa.escena.size() * (hueco / self.mapa.hueco)) }
            self.mapa.hueco = hueco;
        }
        let k = (f.clone(), self.mapa.seguras, self.mapa.llamadas, self.mapa.saltos, self.mapa.lado, hueco.x as u32);
        if self.mapa.dibujo.as_ref().is_none_or(|d| d.0 != k) {
            let mismo = self.mapa.dibujo.as_ref().is_some_and(|d| d.0.0 == f);
            let d = colocar(g, f.nodo, &self.mapa, hueco.x);
            // A su tamaño, centrado en lo que cabe; hacia lo que no, llevan los botones de los bordes.
            let todo = d.sitios.iter().fold(Rect::NOTHING, |a, b| a.union(*b)).expand(10.0);
            let centro = Vec2::new(if todo.width() <= hueco.x { todo.center().x } else { 0.0 }, if todo.height() <= hueco.y { todo.center().y } else { 0.0 });
            if !mismo || self.mapa.escena == Rect::ZERO || self.mapa.lado == LADO { self.mapa.escena = Rect::from_center_size(centro.to_pos2(), hueco) }
            self.mapa.dibujo = Some((k, d));
        }
        let Some((_, d)) = &self.mapa.dibujo else { return };
        let mut escena = self.mapa.escena;
        let (mut ir, mut mas, mut escala, mut lleva) = (None, false, None, None);
        let panel = Rect::from_min_size(ui.cursor().min, hueco);
        egui::Scene::new().zoom_range(0.3..=1.5).show(ui, &mut escena, |ui| {
            escala = ui.ctx().layer_transform_to_global(ui.layer_id());
            // Primero se pregunta por el puntero: las líneas del nodo que se mira van destacadas.
            let rs: Vec<egui::Response> = d.sitios.iter().zip(&d.v.nodos).map(|(r, n)| ui.interact(*r, ui.scope_id().with(n.0), Sense::click())).collect();
            // Lo que se alcanza con el tabulador se trae a la vista.
            if let Some(r) = rs.iter().position(|r| r.gained_focus()).map(|k| d.sitios[k]).filter(|r| !ui.clip_rect().contains_rect(*r)) { lleva = Some(r) }
            let mira = rs.iter().position(|r| r.hovered() || r.has_focus());
            let ve = ui.clip_rect();
            for destacadas in [false, true] {
                for (a, b, que, segura) in d.lineas.iter().filter(|l| (mira == Some(l.0) || mira == Some(l.1)) == destacadas) {
                    // Las de una misma columna estorban a las demás: solo se ven al mirar uno de sus extremos.
                    if !destacadas && a != b && d.v.nodos[*a].1 == d.v.nodos[*b].1 { continue }
                    linea(ui, d.sitios[*a], d.sitios[*b], *segura, if destacadas { Stroke::new(1.8, q.acento) } else { Stroke::new(1.2, q.borde.lerp_to_gamma(q.tenue, 0.35)) }, ve);
                    if destacadas {
                        let (o, e) = (d.sitios[*a].center(), d.sitios[*b].center());
                        let t = ui.painter().layout_no_wrap(que.clone(), FontId::proportional(12.0), q.texto);
                        let c = if a == b { o - Vec2::new(0.0, 24.0) } else { otro_lado(d.sitios[*a], d.sitios[*b], o, e) };
                        let r = Rect::from_center_size(c, t.size() + Vec2::new(8.0, 2.0));
                        ui.painter().rect_filled(r, 3.0, q.hoja);
                        ui.painter().galley(r.min + Vec2::new(4.0, 1.0), t, q.texto);
                    }
                }
            }
            for (k, ((r, n), resp)) in d.sitios.iter().zip(&d.v.nodos).zip(rs).enumerate() {
                if !ve.intersects(*r) { continue }
                let x = &g.nodos[n.0 as usize];
                let nombre = self.nombre_de(f.proyecto, g, n.0);
                resp.widget_info(|| egui::WidgetInfo::selected(egui::Role::Button, true, k == 0, format!("{}: {nombre}", x.clase.texto())));
                let pt = ui.painter();
                let (fondo, borde) = if k == 0 { (q.seleccion, q.acento) } else if resp.hovered() || resp.has_focus() { (q.sobre, q.acento) } else { (q.panel, q.borde) };
                pt.rect(*r, 3.0, fondo, Stroke::new(1.0, borde), egui::StrokeKind::Inside);
                let i = pt.layout_no_wrap(icono(x.clase).into(), FontId::proportional(14.0), color(x.clase, q));
                pt.galley(Pos2::new(r.left() + 7.0, r.center().y - i.size().y / 2.0), i, q.texto);
                // Cuántos vecinos suyos no están dibujados: por ahí se puede seguir.
                let fuera = d.v.ocultos.get(k).copied().filter(|o| *o > 0 && k > 0).map_or(String::new(), |o| format!("+{o}"));
                let o = pt.layout_no_wrap(fuera, FontId::proportional(11.5), q.tenue);
                let fin = r.right() - 7.0 - o.size().x;
                pt.galley(Pos2::new(fin, r.center().y - o.size().y / 2.0), o, q.tenue);
                let hueco = fin - r.left() - 32.0;
                let t = if matches!(x.clase, Clase::Cadena | Clase::Archivo | Clase::Recurso) { recortado(ui, nombre.clone(), mono(), q.texto, hueco) } else { sin_principio(ui, &nombre, q.texto, hueco) };
                ui.painter().galley(Pos2::new(r.left() + 27.0, r.center().y - t.size().y / 2.0), t, q.texto);
                if resp.clicked() { ir = Some(n.0) }
                resp.on_hover_ui(|ui| { ui.label(RichText::new(nombre).font(mono())); ui.label(RichText::new(sitio(g, n.0)).color(q.tenue)); });
            }
            let faltan = d.v.ocultos.first().copied().unwrap_or(0);
            if faltan > 0 {
                let bajo = d.sitios.iter().map(|r| r.bottom()).fold(0.0, f32::max);
                let r = Rect::from_center_size(Pos2::new(0.0, bajo + 30.0), Vec2::new(196.0, ALTO));
                mas = ui.put(r, egui::Button::new(format!("Mostrar más: faltan {faltan}"))).clicked();
            }
        });
        if let Some(r) = lleva {
            let r = r.expand(12.0);
            let falta = |a: f32, b: f32, x: f32, y: f32| if a < x { a - x } else if b > y { b - y } else { 0.0 };
            escena = escena.translate(Vec2::new(falta(r.left(), r.right(), escena.left(), escena.right()), falta(r.top(), r.bottom(), escena.top(), escena.bottom())));
        } else if let Some(v) = bordes(ui, panel, &d.sitios, escena) {
            escena = escena.translate(v);
        }
        (self.mapa.escena, self.mapa.escala) = (escena, escala.unwrap_or_default());
        if mas { self.mapa.lado *= 3 }
        if let Some(n) = ir { self.ir_a_nodo(n) }
    }

    pub(super) fn ver_referencias(&mut self) {
        self.detalle = Detalle::Referencias;
    }
    /// Un elemento de las listas de la izquierda, por la dirección que muestran.
    pub(super) fn enfocar_simbolo(&mut self, lista: Lista, nombre: &str, dir: &str) {
        let Some((_, _, Some(p))) = self.grafo() else { return };
        let f = self.nodo(|g| match lista {
            Lista::Cadenas => g.en(p, &format!("s@{dir}")),
            _ => g.buscar(nombre).into_iter().find(|n| { let x = &g.nodos[*n as usize]; x.programa == p && x.clase == Clase::Importacion && x.nombre == nombre }),
        });
        if f.is_some() {
            self.enfocar_nodo(f);
            self.ver_referencias();
        }
    }
    pub(super) fn exportar_grafo(&self, a: &std::path::Path) -> Result<(), String> {
        let (_, g, _) = self.grafo().ok_or(SIN_GRAFO)?;
        let e = a.extension().and_then(|e| e.to_str()).unwrap_or_default().to_ascii_lowercase();
        let f = Formato::de_extension(&e).ok_or("Escribe un nombre acabado en .json, .dot o .graphml.")?;
        std::fs::write(a, exportar(g, f)).map_err(|e| e.to_string())
    }
}

/// En cada borde, cuántos nodos quedan más allá. Devuelve cuánto hay que mover la vista si se pide ir.
fn bordes(ui: &mut Ui, panel: Rect, sitios: &[Rect], ve: Rect) -> Option<Vec2> {
    let q = tema::p(ui);
    let mut mueve = None;
    // Por encima del dibujo, que tiene su propia capa. Los de los lados van abajo: la fila del medio es la del centro.
    let capa = egui::LayerId::new(ui.layer_id().order, ui.scope_id().with("bordes"));
    ui.ctx().set_sublayer(ui.layer_id(), capa);
    let ui = &mut ui.new_child(egui::UiBuilder::new().layer_id(capa).max_rect(panel));
    for (d, icono, a, hacia) in [
        (-Vec2::X, ic::CARET_LEFT, egui::Align2::LEFT_BOTTOM, "a la izquierda"),
        (Vec2::X, ic::CARET_RIGHT, egui::Align2::RIGHT_BOTTOM, "a la derecha"),
        (-Vec2::Y, ic::CARET_UP, egui::Align2::CENTER_TOP, "arriba"),
        (Vec2::Y, ic::CARET_DOWN, egui::Align2::CENTER_BOTTOM, "abajo"),
    ] {
        // Fuera por ese lado: no se ve ni la mitad.
        let lejos = |r: &Rect| if d.x != 0.0 { (r.center().x - ve.center().x) * d.x - ve.width() / 2.0 } else { (r.center().y - ve.center().y) * d.y - ve.height() / 2.0 };
        let fuera: Vec<&Rect> = sitios.iter().filter(|r| lejos(r) > 0.0).collect();
        if fuera.is_empty() { continue }
        // Hasta el último si cabe en un paso; si no, casi una vista entera, para no perder de dónde se viene.
        let fin = fuera.iter().map(|r| lejos(r) + if d.x != 0.0 { r.width() / 2.0 } else { r.height() / 2.0 } + 12.0).fold(0.0, f32::max);
        let paso = fin.min(if d.x != 0.0 { ve.width() } else { ve.height() } * 0.8);
        let t = if d == Vec2::X { format!("{} más {icono}", fuera.len()) } else { format!("{icono} {} más", fuera.len()) };
        let r = a.align_size_within_rect(Vec2::new(84.0, 28.0), panel.shrink(8.0));
        let b = ui.put(r, egui::Button::new(RichText::new(t).color(q.texto)).fill(q.panel).stroke(Stroke::new(1.0, q.borde)));
        let dice = format!("Ver {} más {hacia}", fuera.len());
        b.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, &dice));
        if b.on_hover_text(&dice).clicked() { mueve = Some(d * paso) }
    }
    mueve
}

/// `Función · f@401000 · en src/a.js, línea 12`.
fn sitio(g: &Grafo, n: u32) -> String {
    let x = &g.nodos[n as usize];
    let mut t = x.clase.texto().to_string();
    if let Some(d) = x.dir() { t += &format!(" en {}", clave(d)) }
    if x.archivo != NADA {
        t += &format!(" en {}", g.nodos[x.archivo as usize].nombre);
        if x.linea > 0 { t += &format!(", línea {}", x.linea) }
    }
    if g.varios() { t += &format!(" ({})", g.nodos[x.programa as usize].nombre) }
    t
}

/// Una columna por distancia. En cada una, los nodos en el orden de aquellos con los que se relacionan: así las líneas se
/// cruzan poco.
fn colocar(g: &Grafo, centro: u32, m: &Mapa, panel: f32) -> Dibujo {
    let interesa = matches!(g.nodos.get(centro as usize), Some(x) if matches!(x.clase, Clase::Modulo | Clase::Archivo | Clase::Programa | Clase::Clase | Clase::Tipo));
    let v = g.vecindad_por_lados(centro, m.saltos, 1 + 6 * m.lado, m.lado, |a: &Arista| {
        (!m.seguras || a.certeza == Certeza::Segura)
            // Quién contiene a quién solo se dibuja alrededor de lo que contiene cosas.
            && if m.llamadas { matches!(a.que, Relacion::Llama | Relacion::Enlaza) } else { a.que != Relacion::Contiene || interesa && a.de == centro }
    });
    let pos: FxHashMap<u32, usize> = v.nodos.iter().enumerate().map(|(k, n)| (n.0, k)).collect();
    let mut lineas: Vec<(usize, usize, String, bool)> = vec![];
    for a in &v.aristas {
        let (de, hasta) = (pos[&a.de], pos[&a.a]);
        let segura = a.certeza == Certeza::Segura;
        match lineas.iter_mut().rev().take_while(|l| l.0 == de).find(|l| l.1 == hasta) {
            Some(l) => { l.2 += &format!(", {}", a.que.texto()); l.3 |= segura }
            None => lineas.push((de, hasta, a.que.texto().into(), segura)),
        }
    }
    let mut y = vec![0.0f32; v.nodos.len()];
    let mut vecinos: Vec<Vec<usize>> = vec![vec![]; v.nodos.len()];
    for (a, b, ..) in &lineas { vecinos[*a].push(*b); vecinos[*b].push(*a) }
    let fin = v.nodos.iter().map(|n| n.1.abs()).max().unwrap_or(0);
    for d in 1..=fin {
        for s in [-d, d] {
            let mut c: Vec<(f32, usize)> = (0..v.nodos.len()).filter(|k| v.nodos[*k].1 == s).map(|k| {
                let x: Vec<f32> = vecinos[k].iter().filter(|o| v.nodos[**o].1 == s - s.signum()).map(|o| y[*o]).collect();
                (x.iter().sum::<f32>() / x.len().max(1) as f32, k)
            }).collect();
            c.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1)));
            let alto = (c.len() as f32 - 1.0) * PASO;
            for (i, (_, k)) in c.iter().enumerate() { y[*k] = i as f32 * PASO - alto / 2.0 }
        }
    }
    let lados = v.nodos.iter().fold((0, 0), |(a, b), n| (n.1.min(a), n.1.max(b)));
    let (ancho, entre) = medidas(panel, (lados.1 - lados.0) as usize + 1);
    let sitios = v.nodos.iter().zip(&y).map(|(n, y)| Rect::from_center_size(Pos2::new(n.1 as f32 * (ancho + entre), *y), Vec2::new(ancho, ALTO))).collect();
    Dibujo { v, sitios, lineas }
}

/// Donde se escribe lo que dice una línea: junto al extremo que no es el centro, que es donde no se amontonan.
fn otro_lado(a: Rect, b: Rect, o: Pos2, e: Pos2) -> Pos2 {
    let (x0, x1) = if e.x > o.x { (a.right(), b.left()) } else if e.x < o.x { (a.left(), b.right()) } else { (a.right() + 60.0, a.right() + 60.0) };
    let cerca = if o.x == 0.0 { 0.62 } else if e.x == 0.0 { 0.38 } else { 0.5 };
    let s = cerca * cerca * (3.0 - 2.0 * cerca);
    Pos2::new(x0 + (x1 - x0) * cerca, o.y + (e.y - o.y) * s)
}
/// Curva de un nodo a otro, con punta. A trazos si la relación es deducida.
fn linea(ui: &Ui, a: Rect, b: Rect, segura: bool, s: Stroke, ve: Rect) {
    let pts: Vec<Pos2>;
    let punta: Vec2;
    if a == b {
        // Se llama a sí misma: un lazo por fuera.
        let h = if a.center().x < 0.0 { -Vec2::X } else { Vec2::X };
        let c = if h.x < 0.0 { a.left_center() } else { a.right_center() };
        let (i, d) = (c - Vec2::new(0.0, 8.0), c + Vec2::new(0.0, 8.0));
        pts = bezier(i, i + h * 26.0, d + h * 26.0, d);
        punta = -h;
    } else {
        let (o, e, h) = if b.center().x > a.center().x + 1.0 { (a.right_center(), b.left_center(), Vec2::X) }
            else if b.center().x < a.center().x - 1.0 { (a.left_center(), b.right_center(), -Vec2::X) }
            else { (a.right_center(), b.right_center(), Vec2::X) };
        let columna = o.x == e.x;
        let t = if columna { 46.0 } else { (e.x - o.x).abs() * 0.5 };
        pts = bezier(o, o + h * t, if columna { e + h * t } else { e - h * t }, e);
        punta = if columna { -h } else { h };
    }
    if !Rect::from_points(&pts).expand(4.0).intersects(ve) { return }
    let fin = pts[pts.len() - 1];
    if segura { ui.painter().add(Shape::line(pts, s)); } else { ui.painter().extend(Shape::dashed_line(&pts, s, 5.0, 4.0)); }
    let n = punta.rot90();
    ui.painter().add(Shape::convex_polygon(vec![fin, fin - punta * 7.0 + n * 3.5, fin - punta * 7.0 - n * 3.5], s.color, Stroke::NONE));
}
fn bezier(a: Pos2, b: Pos2, c: Pos2, d: Pos2) -> Vec<Pos2> {
    (0..=20).map(|k| {
        let t = k as f32 / 20.0;
        let u = 1.0 - t;
        (a.to_vec2() * (u * u * u) + b.to_vec2() * (3.0 * u * u * t) + c.to_vec2() * (3.0 * u * t * t) + d.to_vec2() * (t * t * t)).to_pos2()
    }).collect()
}
