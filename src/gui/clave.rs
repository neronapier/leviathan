//! La clave de un archivo cifrado: el campo donde se escribe y el diálogo que la pide.
use super::tema::mono;
use super::{App, tema};
use crate::analisis::Cerrado;
use crate::bruto::Bruto;
use eframe::egui::{self, Key, RichText, TextBuffer, TextEdit, Ui, text::CharIndex};
use lev_paquetes::{Clave, Pega, clave::OpenSsl};
use std::ops::Range;
use std::path::PathBuf;
use zeroize::{Zeroize, Zeroizing};

const TOPE: usize = 1024;

/// Lo escrito en un campo que no se ve. La ventana guarda copias de lo que muestra, para deshacer: solo le llegan los puntos.
pub(super) struct Oculto { clave: Zeroizing<String>, puntos: String }
impl Default for Oculto {
    // Con sitio para todo, para que al crecer no deje copias.
    fn default() -> Self { Self { clave: Zeroizing::new(String::with_capacity(TOPE * 4)), puntos: String::new() } }
}
impl Oculto {
    fn sitio(&self, i: CharIndex) -> usize { self.clave.char_indices().nth(i.0).map_or(self.clave.len(), |x| x.0) }
    pub(super) fn vacio(&self) -> bool { self.clave.is_empty() }
    fn soltar(&mut self) -> String {
        self.puntos.clear();
        std::mem::replace(&mut *self.clave, String::with_capacity(TOPE * 4))
    }
}
impl TextBuffer for Oculto {
    fn is_mutable(&self) -> bool { true }
    fn as_str(&self) -> &str { &self.puntos }
    fn insert_text(&mut self, t: &str, i: CharIndex) -> usize {
        let libres = TOPE.saturating_sub(self.clave.chars().count());
        let t = &t[..t.char_indices().nth(libres).map_or(t.len(), |x| x.0)];
        let (n, s) = (t.chars().count(), self.sitio(i));
        self.clave.insert_str(s, t);
        self.puntos.extend(std::iter::repeat_n('•', n));
        n
    }
    fn delete_char_range(&mut self, r: Range<CharIndex>) {
        let (a, b) = (self.sitio(r.start), self.sitio(r.end));
        self.clave.replace_range(a..b, "");
        self.puntos = "•".repeat(self.clave.chars().count());
    }
    /// Deshacer solo trae puntos: no hay nada que recuperar.
    fn replace_with(&mut self, _: &str) {}
    fn type_id(&self) -> std::any::TypeId { std::any::TypeId::of::<Self>() }
}

/// Un archivo que espera su clave.
pub(super) struct Pedida {
    ruta: PathBuf,
    bruto: Option<Bruto>,
    /// Se estaba repitiendo por una corrección: hay que deshacer lo que quede a medias si no se da.
    pub(super) correccion: Option<u64>,
    texto: Oculto,
    /// Con qué se cifró, si es de «openssl enc».
    openssl: Option<String>,
    error: Option<String>,
    /// Lo que no va cifrado ya se ha abierto.
    pub(super) a_medias: bool,
}
impl Pedida {
    pub(super) fn nueva(ruta: PathBuf, bruto: Option<Bruto>, correccion: Option<u64>) -> Self {
        let mut b = vec![];
        let _ = std::fs::File::open(&ruta).and_then(|f| std::io::Read::read_to_end(&mut std::io::Read::take(f, 64), &mut b));
        Self { ruta, bruto, correccion, texto: Oculto::default(), openssl: lev_paquetes::clave::es_openssl(&b).then(String::new), error: None, a_medias: false }
    }
    /// `dada`: ya se había escrito una.
    pub(super) fn tras(mut self, c: &Cerrado, dada: bool) -> Self {
        self.error = match c.pega {
            Pega::Falta if !dada => None,
            Pega::Falta | Pega::NoEs => Some("La clave no es esa.".into()),
            Pega::NoSeSabe => Some("No se pudo descifrar: la clave no es esa o el archivo está dañado. Este formato no permite distinguirlo.".into()),
        };
        self
    }
}

impl App {
    /// Pide la clave de un archivo y lo analiza con ella.
    pub fn preguntar_clave(&mut self, ruta: PathBuf) {
        self.preguntar(super::Dialogo::Clave(Pedida::nueva(ruta, None, None)));
    }
    /// Devuelve si el diálogo sigue abierto.
    pub(super) fn dialogo_clave(&mut self, ui: &mut Ui, p: &mut Pedida, enfocar: bool, ctx: &egui::Context) -> bool {
        let q = tema::p(ui);
        let nombre = p.ruta.file_name().unwrap_or_default().to_string_lossy().into_owned();
        ui.add(egui::Label::new(RichText::new(&nombre).color(q.tenue)).truncate()).on_hover_text(p.ruta.display().to_string());
        if p.a_medias { ui.add(egui::Label::new("Tiene partes cifradas. Lo demás ya está abierto.").wrap()); }
        ui.add_space(10.0);
        let t = ui.label("Clave o contraseña");
        let r = ui.add(TextEdit::singleline(&mut p.texto).id_salt("clave").password(true).font(mono()).desired_width(f32::INFINITY)).labelled_by(t.id);
        if enfocar { r.request_focus() }
        let mut ok = r.lost_focus() && ui.input(|i| i.key_pressed(Key::Enter));
        if r.changed() { p.error = None }
        if let Some(o) = &mut p.openssl {
            ui.add_space(8.0);
            let t = ui.label("Opciones con las que se cifró, si las sabes");
            let r = ui.add(TextEdit::singleline(o).id_salt("openssl").font(mono()).hint_text("aes-256-cbc -pbkdf2 -iter 10000 -md sha256").desired_width(f32::INFINITY)).labelled_by(t.id);
            ok |= r.lost_focus() && ui.input(|i| i.key_pressed(Key::Enter));
            if r.changed() { p.error = None }
        }
        if let Some(e) = &p.error { ui.add(egui::Label::new(RichText::new(e).color(q.mal)).wrap()); }
        ui.add_space(8.0);
        ui.add(egui::Label::new(RichText::new("La clave no se guarda. Lo descifrado sí queda, sin cifrar, en la carpeta de resultados.").color(q.tenue)).wrap());
        ui.add_space(12.0);
        let mut seguir = true;
        ui.horizontal(|ui| {
            ok |= ui.add_enabled(!p.texto.vacio(), egui::Button::new("Abrir")).clicked();
            seguir = !ui.button("Cancelar").clicked();
        });
        if !ok || p.texto.vacio() { return seguir }
        let openssl = match p.openssl.as_deref().map(str::trim).filter(|x| !x.is_empty()).map(str::parse::<OpenSsl>).transpose() {
            Ok(o) => o,
            Err(e) => { let mut l = e.chars(); p.error = l.next().map(|c| c.to_uppercase().chain(l).chain(['.']).collect()); return seguir }
        };
        let Some(c) = Clave::nueva(p.texto.soltar()) else { return seguir };
        self.repetir(p.ruta.clone(), p.bruto, p.correccion.take(), Some(c.con_openssl(openssl)), ctx);
        false
    }
}
impl Drop for Oculto {
    fn drop(&mut self) { self.clave.zeroize() }
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn lo_escrito_no_llega_a_la_ventana() {
        let mut o = Oculto::default();
        assert_eq!(o.insert_text("añil", CharIndex(0)), 4);
        o.insert_text("ñ€", CharIndex(2));
        assert_eq!((&**o.clave, o.as_str()), ("aññ€il", "••••••"));
        o.delete_char_range(CharIndex(1)..CharIndex(3));
        assert_eq!((&**o.clave, o.as_str()), ("a€il", "••••"));
        o.replace_with("••");
        assert_eq!(&**o.clave, "a€il");
        assert_eq!(o.insert_text(&"x".repeat(5000), CharIndex(4)), TOPE - 4);
        assert_eq!(o.clave.capacity(), TOPE * 4);
        assert!(o.soltar().starts_with("a€ilx") && o.vacio() && o.as_str().is_empty());
    }
}
