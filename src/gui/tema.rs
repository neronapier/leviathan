//! Colores, tipografías y símbolos propios de Leviathan.
use eframe::egui::{self, epaint::CornerRadius, Color32, FontData, FontDefinitions, FontFamily, FontId, Painter, Pos2, Shape, Stroke, TextStyle, Theme, Vec2};
use std::sync::Arc;

pub struct Paleta {
    /// Barras y paneles.
    pub panel: Color32,
    /// Superficie donde se lee código.
    pub hoja: Color32,
    pub campo: Color32,
    pub borde: Color32,
    pub sobre: Color32,
    pub texto: Color32,
    pub tenue: Color32,
    pub acento: Color32,
    pub sobre_acento: Color32,
    pub seleccion: Color32,
    /// Líneas relacionadas con la selección en el otro panel.
    pub enlace: Color32,
    pub n2: Color32,
    pub n1: Color32,
    pub n0: Color32,
    pub mal: Color32,
    pub clave: Color32,
    pub tipo: Color32,
    pub numero: Color32,
    pub cadena: Color32,
    pub comentario: Color32,
    pub funcion: Color32,
}
const fn c(x: u32) -> Color32 {
    Color32::from_rgb((x >> 16) as u8, (x >> 8) as u8, x as u8)
}

// Azul petróleo: descansa la vista en sesiones largas y deja libres verde, ocre y coral
// para lo único que debe destacar, el nivel de evidencia.
pub static OSCURO: Paleta = Paleta {
    panel: c(0x1b2a2e), hoja: c(0x142024), campo: c(0x101a1d), borde: c(0x2f4348), sobre: c(0x26393e),
    texto: c(0xdbe5e4), tenue: c(0xa0b3b4), acento: c(0x5fc3cf), sobre_acento: c(0x0c1a1d),
    seleccion: c(0x224850), enlace: c(0x1f383d),
    n2: c(0x85cc92), n1: c(0xe2b65c), n0: c(0xa0b3b4), mal: c(0xf69684),
    clave: c(0x86b9ea), tipo: c(0x74cdbb), numero: c(0xe6b98c), cadena: c(0xbfd18a), comentario: c(0xa2b3b4), funcion: c(0xeadba6),
};
pub static CLARO: Paleta = Paleta {
    panel: c(0xe6eded), hoja: c(0xfbfdfd), campo: c(0xffffff), borde: c(0xc0cdce), sobre: c(0xd6e1e2),
    texto: c(0x172a2e), tenue: c(0x4c6265), acento: c(0x0b6a78), sobre_acento: c(0xffffff),
    seleccion: c(0xc3e3e8), enlace: c(0xe0f0f2),
    n2: c(0x1f6f34), n1: c(0x865500), n0: c(0x4c6265), mal: c(0xb3321c),
    clave: c(0x1c56a0), tipo: c(0x0a6c5c), numero: c(0x90500f), cadena: c(0x4f6a08), comentario: c(0x516567), funcion: c(0x6b5200),
};

pub fn p(ui: &egui::Ui) -> &'static Paleta {
    if ui.visuals().dark_mode { &OSCURO } else { &CLARO }
}

pub const MONO: f32 = 13.0;
pub fn mono() -> FontId {
    FontId::new(MONO, FontFamily::Monospace)
}
pub fn media(t: f32) -> FontId {
    FontId::new(t, FontFamily::Name("media".into()))
}

pub fn instalar(ctx: &egui::Context) {
    let mut f = FontDefinitions::default();
    for (n, b) in [
        ("texto", &include_bytes!("../../assets/RedHatText-Regular.otf")[..]),
        ("media", &include_bytes!("../../assets/RedHatText-Medium.otf")[..]),
        ("mono", &include_bytes!("../../assets/AdwaitaMono-Regular.ttf")[..]),
    ] {
        f.font_data.insert(n.into(), Arc::new(FontData::from_static(b)));
    }
    egui_phosphor::add_to_fonts(&mut f, egui_phosphor::Variant::Regular);
    f.families.entry(FontFamily::Proportional).or_default().insert(0, "texto".into());
    f.families.entry(FontFamily::Monospace).or_default().insert(0, "mono".into());
    let mut m = f.families[&FontFamily::Proportional].clone();
    m.insert(0, "media".into());
    f.families.insert(FontFamily::Name("media".into()), m);
    ctx.set_fonts(f);
    for (t, q) in [(Theme::Dark, &OSCURO), (Theme::Light, &CLARO)] {
        ctx.style_mut_of(t, |s| estilo(s, q));
    }
}

fn estilo(s: &mut egui::Style, q: &Paleta) {
    let fp = |t| FontId::new(t, FontFamily::Proportional);
    s.text_styles = [
        (TextStyle::Small, fp(12.0)),
        (TextStyle::Body, fp(13.5)),
        (TextStyle::Button, fp(13.5)),
        (TextStyle::Heading, media(16.0)),
        (TextStyle::Monospace, mono()),
    ]
    .into();
    s.spacing.item_spacing = Vec2::new(8.0, 4.0);
    s.spacing.button_padding = Vec2::new(8.0, 3.0);
    s.spacing.interact_size.y = 24.0;
    s.animation_time = 0.1;
    s.interaction.selectable_labels = true;
    let v = &mut s.visuals;
    v.panel_fill = q.panel;
    v.window_fill = q.panel;
    v.window_stroke = Stroke::new(1.0, q.borde);
    v.extreme_bg_color = q.campo;
    v.faint_bg_color = q.sobre;
    v.hyperlink_color = q.acento;
    v.warn_fg_color = q.n1;
    v.error_fg_color = q.mal;
    v.weak_text_color = Some(q.tenue);
    v.selection.bg_fill = q.seleccion;
    v.selection.stroke = Stroke::new(1.0, q.texto);
    v.window_corner_radius = CornerRadius::same(6);
    v.menu_corner_radius = CornerRadius::same(4);
    let w = &mut v.widgets;
    for (e, fondo, borde) in [
        (&mut w.noninteractive, q.panel, q.borde),
        (&mut w.inactive, q.sobre, q.borde),
        (&mut w.hovered, q.seleccion, q.acento),
        (&mut w.active, q.seleccion, q.acento),
        (&mut w.open, q.sobre, q.borde),
    ] {
        e.bg_fill = fondo;
        e.weak_bg_fill = fondo;
        e.bg_stroke = Stroke::new(1.0, borde);
        e.fg_stroke = Stroke::new(1.0, q.texto);
        e.corner_radius = CornerRadius::same(3);
        e.expansion = 0.0;
    }
}

/// Categoría de evidencia de una función.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cat {
    N3,
    N2,
    N1,
    N0,
    Incorrecta,
    SinVerificar,
}
impl Cat {
    pub const TODAS: [Cat; 6] = [Cat::N3, Cat::N2, Cat::N1, Cat::N0, Cat::Incorrecta, Cat::SinVerificar];
    pub fn nombre(self) -> &'static str {
        match self {
            Cat::N3 => "N3",
            Cat::N2 => "N2",
            Cat::N1 => "N1",
            Cat::N0 => "N0",
            Cat::Incorrecta => "Incorrecta",
            Cat::SinVerificar => "Sin verificar",
        }
    }
    pub fn significado(self) -> &'static str {
        match self {
            Cat::N3 => "Equivalencia con el original demostrada, bajo supuestos declarados",
            Cat::N2 => "Sin diferencias con el original, con todas las instrucciones ejecutadas",
            Cat::N1 => "Sin diferencias observadas, pero falta evidencia de que equivalga al original",
            Cat::N0 => "No se pudo obtener código C de esta función",
            Cat::Incorrecta => "Hay una entrada con la que no se comporta como el original",
            Cat::SinVerificar => "Esta arquitectura o formato no se verifica",
        }
    }
    pub fn color(self, q: &Paleta) -> Color32 {
        match self {
            Cat::N3 | Cat::N2 => q.n2,
            Cat::N1 => q.n1,
            Cat::N0 | Cat::SinVerificar => q.n0,
            Cat::Incorrecta => q.mal,
        }
    }
}

/// Símbolo del nivel. La forma cambia además del color, para no depender de distinguir colores.
pub fn marca(pt: &Painter, o: Pos2, cat: Cat, q: &Paleta) {
    let (r, col) = (4.5, cat.color(q));
    let l = Stroke::new(1.5, col);
    match cat {
        // Rombo: se distingue del círculo de N2 sin depender del color.
        Cat::N3 => {
            let d = r + 1.5;
            pt.add(Shape::convex_polygon(vec![o + Vec2::new(0.0, -d), o + Vec2::new(d, 0.0), o + Vec2::new(0.0, d), o + Vec2::new(-d, 0.0)], col, Stroke::NONE));
        }
        Cat::N2 => {
            pt.circle_filled(o, r + 0.5, col);
        }
        Cat::N1 => {
            pt.circle_stroke(o, r, l);
            let arco = (0..=16).map(|i| {
                let a = std::f32::consts::PI * i as f32 / 16.0;
                o + Vec2::new(a.cos(), a.sin()) * r
            });
            pt.add(Shape::convex_polygon(arco.collect(), col, Stroke::NONE));
        }
        Cat::N0 => {
            pt.circle_stroke(o, r, l);
        }
        Cat::Incorrecta => {
            for s in [1.0, -1.0] {
                pt.line_segment([o + Vec2::new(-r, -r * s), o + Vec2::new(r, r * s)], Stroke::new(2.0, col));
            }
        }
        Cat::SinVerificar => {
            pt.line_segment([o - Vec2::new(r, 0.0), o + Vec2::new(r, 0.0)], l);
        }
    }
}

/// Emblema: el lomo del Leviatán asomando sobre la línea del agua.
pub fn emblema(pt: &Painter, centro: Pos2, ancho: f32, q: &Paleta) {
    let u = ancho / 100.0;
    let base = centro.y + 16.0 * u;
    let g = Stroke::new(6.0 * u, q.acento);
    for (x, r) in [(-24.0, 20.0), (12.0, 13.0), (36.0, 8.0)] {
        let o = Pos2::new(centro.x + x * u, base);
        let pts = (0..=28)
            .map(|i| {
                let a = std::f32::consts::PI * (1.0 + i as f32 / 28.0);
                o + Vec2::new(a.cos() * r * u, a.sin() * r * 1.35 * u)
            })
            .collect();
        pt.add(Shape::line(pts, g));
    }
    pt.line_segment([Pos2::new(centro.x - 50.0 * u, base + 5.0 * u), Pos2::new(centro.x + 50.0 * u, base + 5.0 * u)], Stroke::new(2.0 * u, q.tenue));
}

/// Icono de la ventana: el emblema sobre fondo oscuro.
pub fn icono() -> egui::IconData {
    const N: i32 = 128;
    let mut rgba = Vec::with_capacity((N * N * 4) as usize);
    let (q, base) = (&OSCURO, 84.0f32);
    for y in 0..N {
        for x in 0..N {
            let (px, py) = (x as f32 + 0.5, y as f32 + 0.5);
            // Cobertura de cada trazo según la distancia a su centro.
            let lomo = [(34.0, 24.0), (75.0, 15.0), (102.0, 9.0)].iter().map(|&(cx, r): &(f32, f32)| if py > base { 9.0 } else { ((px - cx).hypot((py - base) / 1.35) - r).abs() });
            let lomo = (4.5 - lomo.fold(9.0, f32::min)).clamp(0.0, 1.0);
            let agua = if (10.0..118.0).contains(&px) { (2.0 - (py - base - 6.0).abs()).clamp(0.0, 1.0) } else { 0.0 };
            let (dx, dy) = ((px - 64.0).abs() - 42.0, (py - 64.0).abs() - 42.0);
            let borde = (22.5 - dx.max(0.0).hypot(dy.max(0.0))).clamp(0.0, 1.0);
            let c = q.hoja.lerp_to_gamma(q.tenue, agua).lerp_to_gamma(q.acento, lomo);
            rgba.extend([c.r(), c.g(), c.b(), (borde * 255.0) as u8]);
        }
    }
    egui::IconData { rgba, width: N as u32, height: N as u32 }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn luz(c: Color32) -> f32 {
        let f = |x: u8| { let x = x as f32 / 255.0; if x <= 0.04045 { x / 12.92 } else { ((x + 0.055) / 1.055).powf(2.4) } };
        0.2126 * f(c.r()) + 0.7152 * f(c.g()) + 0.0722 * f(c.b())
    }
    fn contraste(a: Color32, b: Color32) -> f32 {
        let (a, b) = (luz(a), luz(b));
        (a.max(b) + 0.05) / (a.min(b) + 0.05)
    }
    /// WCAG AA: 4,5 en el texto y 3 en lo que delimita un control o el foco.
    #[test]
    fn todo_se_lee() {
        let mut mal = vec![];
        for (n, q) in [("oscuro", &OSCURO), ("claro", &CLARO)] {
            let textos = [("texto", q.texto), ("tenue", q.tenue), ("acento", q.acento), ("n2", q.n2), ("n1", q.n1), ("n0", q.n0), ("mal", q.mal), ("clave", q.clave), ("tipo", q.tipo), ("numero", q.numero), ("cadena", q.cadena), ("comentario", q.comentario), ("funcion", q.funcion)];
            for (f, fondo) in [("panel", q.panel), ("hoja", q.hoja), ("campo", q.campo), ("sobre", q.sobre), ("seleccion", q.seleccion), ("enlace", q.enlace)] {
                for (t, c) in textos {
                    // Los niveles y el acento no se escriben sobre lo elegido.
                    let r = contraste(c, fondo);
                    if r < 4.5 { mal.push(format!("{n}: {t} sobre {f} {r:.2}")) }
                }
                let r = contraste(q.acento, fondo);
                if r < 3.0 { mal.push(format!("{n}: foco sobre {f} {r:.2}")) }
            }
            if contraste(q.sobre_acento, q.acento) < 4.5 { mal.push(format!("{n}: botón principal")) }
        }
        assert!(mal.is_empty(), "{mal:#?}");
    }
}
