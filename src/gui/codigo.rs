//! Coloreado de código y lista de líneas virtualizada (solo se dibuja lo visible).
use super::tema::{self, Paleta};
use eframe::egui::{self, text::LayoutJob, Color32, Rect, ScrollArea, Sense, Stroke, TextFormat, Vec2};

#[derive(Clone, Copy, PartialEq)]
pub enum Lengua {
    C,
    Java,
    CSharp,
    Python,
    JavaScript,
    GDScript,
    Lua,
    Texto,
}

const CLAVES_C: &[&str] = &["if", "else", "while", "for", "do", "return", "break", "continue", "goto", "switch", "case", "default", "sizeof", "struct", "union", "enum", "typedef", "extern", "static", "const", "true", "false", "NULL"];
const CLAVES_OO: &[&str] = &[
    "if", "else", "while", "for", "do", "return", "break", "continue", "switch", "case", "default", "class", "interface", "enum", "extends", "implements",
    "public", "private", "protected", "static", "final", "abstract", "new", "this", "super", "base", "try", "catch", "finally", "throw", "throws", "import",
    "package", "using", "namespace", "internal", "sealed", "override", "virtual", "get", "set", "foreach", "in", "is", "as", "ref", "out", "var", "null",
    "true", "false", "instanceof", "synchronized", "async", "await", "readonly", "record", "struct",
];
const CLAVES_JS: &[&str] = &[
    "if", "else", "while", "for", "do", "return", "break", "continue", "switch", "case", "default", "class", "extends", "new", "this", "super", "try", "catch", "finally",
    "throw", "import", "export", "from", "function", "var", "let", "const", "null", "undefined", "true", "false", "typeof", "instanceof", "in", "of", "async", "await", "yield",
    "delete", "void", "static", "get", "set", "interface", "type", "enum", "as",
];
const CLAVES_GD: &[&str] = &[
    "if", "elif", "else", "while", "for", "in", "return", "break", "continue", "match", "when", "pass", "func", "class", "class_name", "extends", "var", "const", "static", "signal",
    "enum", "onready", "export", "tool", "setget", "yield", "await", "self", "super", "null", "true", "false", "and", "or", "not", "is", "as", "preload", "void",
];
const CLAVES_PY: &[&str] = &[
    "def", "class", "if", "elif", "else", "while", "for", "in", "return", "import", "from", "as", "try", "except", "finally", "raise", "with", "pass",
    "break", "continue", "lambda", "yield", "not", "and", "or", "is", "None", "True", "False", "self", "global", "async", "await", "del",
];
const CLAVES_LUA: &[&str] = &["and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in", "local", "nil", "not", "or", "repeat", "return", "self", "then", "true", "until", "while"];
fn claves(leng: Lengua) -> &'static [&'static str] {
    match leng {
        Lengua::C => CLAVES_C,
        Lengua::Python => CLAVES_PY,
        Lengua::JavaScript => CLAVES_JS,
        Lengua::GDScript => CLAVES_GD,
        Lengua::Lua => CLAVES_LUA,
        _ => CLAVES_OO,
    }
}
/// Palabra del lenguaje o tipo básico: no es nombre de nada del programa.
pub fn del_lenguaje(leng: Lengua, p: &str) -> bool {
    claves(leng).contains(&p) || leng != Lengua::Lua && TIPOS.contains(&p)
}
const TIPOS: &[&str] = &[
    "void", "int", "char", "short", "long", "float", "double", "bool", "boolean", "byte", "uint", "ulong", "ushort", "uchar", "longlong", "ulonglong",
    "unsigned", "signed", "size_t", "code", "word", "dword", "qword", "string", "String", "object", "decimal", "sbyte", "wchar_t",
];

pub fn es_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

pub fn reservada(p: &str) -> bool {
    CLAVES_C.contains(&p) || TIPOS.contains(&p)
}
/// Longitud de la cadena o carácter con que empieza `r`, comillas incluidas.
pub fn fin_literal(r: &str) -> usize {
    let c = r.chars().next();
    let mut escape = false;
    let fin = r.char_indices().skip(1).find(|&(_, x)| {
        let f = Some(x) == c && !escape;
        escape = x == '\\' && !escape;
        f
    });
    fin.map_or(r.len(), |(i, x)| i + x.len_utf8())
}

pub fn formato(color: Color32) -> TextFormat {
    TextFormat { font_id: tema::mono(), color, ..Default::default() }
}

/// `en_comentario`: la línea empieza dentro de un comentario de bloque.
pub fn colorear(l: &str, leng: Lengua, en_comentario: bool, q: &Paleta) -> LayoutJob {
    let mut job = LayoutJob::default();
    job.wrap.max_width = f32::INFINITY;
    let mut pon = |t: &str, c: Color32| job.append(t, 0.0, formato(c));
    let almohadilla = matches!(leng, Lengua::Python | Lengua::GDScript);
    if leng == Lengua::Texto {
        pon(l, q.texto);
        return job;
    }
    let mut r = l;
    // Solo estas lenguas tienen comentarios de bloque como los de C.
    let bloque = !almohadilla && leng != Lengua::Lua;
    if en_comentario && bloque {
        let fin = l.find("*/").map_or(l.len(), |i| i + 2);
        pon(&l[..fin], q.comentario);
        r = &l[fin..];
    }
    let claves = claves(leng);
    while let Some(c) = r.chars().next() {
        let hasta = |f: &dyn Fn(char) -> bool| r.find(|c| !f(c)).unwrap_or(r.len());
        let linea = if almohadilla { "#" } else if leng == Lengua::Lua { "--" } else { "//" };
        let (n, color) = if r.starts_with(linea) {
            (r.len(), q.comentario)
        } else if bloque && r.starts_with("/*") {
            (r.find("*/").map_or(r.len(), |i| i + 2), q.comentario)
        } else if c == '"' || c == '\'' {
            (fin_literal(r), q.cadena)
        } else if c.is_ascii_digit() {
            (hasta(&|x| es_ident(x) || x == '.'), q.numero)
        } else if es_ident(c) {
            let n = hasta(&es_ident);
            let w = &r[..n];
            let color = if claves.contains(&w) {
                q.clave
            } else if TIPOS.contains(&w) || w.starts_with("undefined") {
                q.tipo
            } else if r[n..].starts_with('(') {
                q.funcion
            } else {
                q.texto
            };
            (n, color)
        } else {
            (hasta(&|x| !es_ident(x) && x != '"' && x != '\'' && x != '/' && x != '#' && x != '-').max(c.len_utf8()), q.tenue)
        };
        pon(&r[..n], color);
        r = &r[n..];
    }
    job
}

/// Líneas que empiezan dentro de un comentario de bloque.
pub fn comentarios(ls: &[String]) -> Vec<bool> {
    let mut dentro = false;
    ls.iter()
        .map(|l| {
            let antes = dentro;
            let abre = l.rfind("/*");
            let cierra = l.rfind("*/");
            dentro = match (abre, cierra) {
                (Some(a), Some(c)) => a > c,
                (Some(_), None) => true,
                (None, Some(_)) => false,
                _ => dentro,
            };
            antes
        })
        .collect()
}

#[derive(Default)]
pub struct Evento {
    pub clic: Option<usize>,
    pub doble: bool,
    pub palabra: Option<String>,
    pub accion: Option<Accion>,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Accion {
    Ir,
    Renombrar,
    Firma,
    Comentar,
}

#[derive(Default, Clone, Copy)]
pub struct Aspecto {
    pub fondo: Option<Color32>,
    /// Línea de separación sobre la fila (inicio de bloque básico).
    pub corte: bool,
}

/// Lista de filas de código. `ir` centra una fila concreta.
pub fn filas(
    ui: &mut egui::Ui, id: &str, n: usize, menu: &[(Accion, &str, &str)], ir: Option<usize>, ancho: f32, aspecto: impl Fn(usize) -> Aspecto, fila: impl Fn(usize) -> LayoutJob,
) -> Evento {
    let q = tema::p(ui);
    let alto = 19.0;
    ui.spacing_mut().item_spacing.y = 0.0;
    let mut area = ScrollArea::both().id_salt(id).auto_shrink(false);
    if let Some(i) = ir {
        area = area.vertical_scroll_offset((i as f32 * alto - ui.available_height() / 2.0).max(0.0));
    }
    let mut ev = Evento::default();
    area.show_rows(ui, alto, n, |ui, rango| {
        let w = ancho.max(ui.available_width());
        for i in rango {
            let (r, resp) = ui.allocate_exact_size(Vec2::new(w, alto), Sense::CLICK);
            // Al código se llega con las flechas: cada línea no es una parada del tabulador.
            let a = aspecto(i);
            if let Some(f) = a.fondo {
                ui.painter().rect_filled(r, 0.0, f);
            } else if resp.hovered() {
                ui.painter().rect_filled(r, 0.0, q.sobre.gamma_multiply(0.5));
            }
            if a.corte {
                ui.painter().hline(r.x_range(), r.top(), Stroke::new(1.0, q.borde));
            }
            let g = ui.painter().layout_job(fila(i));
            resp.widget_info(|| egui::WidgetInfo::selected(egui::Role::Label, true, a.fondo.is_some(), g.text()));
            let o = egui::pos2(r.left() + 10.0, r.center().y - g.size().y / 2.0);
            if resp.clicked() || resp.double_clicked() || resp.secondary_clicked() {
                ev.clic = Some(i);
                ev.doble = resp.double_clicked();
                if let Some(pos) = resp.interact_pointer_pos() {
                    ev.palabra = palabra_en(g.text(), usize::from(g.cursor_from_pos(pos - o).index));
                }
            }
            ui.painter().galley(o, g, q.texto);
            if !menu.is_empty() {
                resp.context_menu(|ui| {
                    for (a, t, k) in menu {
                        if ui.add(egui::Button::new(*t).shortcut_text(*k)).clicked() {
                            ev.accion = Some(*a);
                        }
                    }
                });
            }
        }
    });
    ev
}

/// Identificador que contiene (o termina en) el carácter `i`.
fn palabra_en(t: &str, i: usize) -> Option<String> {
    let v: Vec<char> = t.chars().collect();
    let i = if i < v.len() && es_ident(v[i]) { i } else { i.checked_sub(1)? };
    if !v.get(i).is_some_and(|c| es_ident(*c)) {
        return None;
    }
    let a = (0..=i).rev().take_while(|&k| es_ident(v[k])).last()?;
    let b = (i..v.len()).take_while(|&k| es_ident(v[k])).last()?;
    Some(v[a..=b].iter().collect())
}

/// Cabecera de panel, con su título y sus acciones.
pub fn cabecera(ui: &mut egui::Ui, titulo: &str, resto: impl FnOnce(&mut egui::Ui)) {
    let q = tema::p(ui);
    let (r, _) = ui.allocate_exact_size(Vec2::new(ui.available_width(), 28.0), Sense::hover());
    ui.painter().rect_filled(r, 0.0, q.panel);
    ui.painter().hline(r.x_range(), r.bottom(), Stroke::new(1.0, q.borde));
    let mut u = ui.new_child(egui::UiBuilder::new().max_rect(Rect::from_min_max(r.min + Vec2::new(10.0, 0.0), r.max - Vec2::new(6.0, 0.0))).layout(egui::Layout::left_to_right(egui::Align::Center)));
    u.label(egui::RichText::new(titulo).font(tema::media(13.0)));
    resto(&mut u);
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn palabra_bajo_el_cursor() {
        assert_eq!(palabra_en("x = suma(a, b);", 5).as_deref(), Some("suma"));
        assert_eq!(palabra_en("x = suma(a, b);", 8).as_deref(), Some("suma"));
        assert_eq!(palabra_en("x = suma(a, b);", 3), None);
        assert_eq!(palabra_en("", 0), None);
    }
    #[test]
    fn el_coloreado_conserva_el_texto() {
        for l in ["  return \"a\\\"b\" + 'c'; // fin", "/* x */ int ñ = 0x1f;", "'", "\"sin cerrar", "a/b", "# x"] {
            for g in [Lengua::C, Lengua::Lua, Lengua::Java, Lengua::Python, Lengua::JavaScript, Lengua::GDScript, Lengua::Texto] {
                assert_eq!(colorear(l, g, false, &tema::OSCURO).text, l);
            }
        }
    }
}
