//! El grafo en formatos de otras herramientas.
use crate::*;
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Formato {
    Json,
    Dot,
    GraphMl,
}
impl Formato {
    pub const TODOS: [Formato; 3] = [Formato::Json, Formato::Dot, Formato::GraphMl];
    pub fn extension(self) -> &'static str {
        match self { Formato::Json => "json", Formato::Dot => "dot", Formato::GraphMl => "graphml" }
    }
    pub fn descripcion(self) -> &'static str {
        match self { Formato::Json => "JSON", Formato::Dot => "DOT (Graphviz)", Formato::GraphMl => "GraphML (Gephi, yEd)" }
    }
    pub fn de_extension(e: &str) -> Option<Self> {
        Self::TODOS.into_iter().find(|f| f.extension() == e)
    }
}

/// Cadena de JSON. Los separadores de línea de Unicode también se escapan: así vale dentro de un guion.
fn json(o: &mut String, t: &str) {
    o.push('"');
    for c in t.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if (c as u32) < 0x20 || matches!(c, '\u{7f}' | '\u{2028}' | '\u{2029}') => { let _ = write!(o, "\\u{:04x}", c as u32); }
            c => o.push(c),
        }
    }
    o.push('"');
}
fn dot(o: &mut String, t: &str) {
    o.push('"');
    for c in t.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if c.is_control() => o.push('\u{fffd}'),
            c => o.push(c),
        }
    }
    o.push('"');
}
/// XML 1.0 no admite los caracteres de control ni como entidad.
fn xml(o: &mut String, t: &str) {
    for c in t.chars() {
        match c {
            '&' => o.push_str("&amp;"),
            '<' => o.push_str("&lt;"),
            '>' => o.push_str("&gt;"),
            '"' => o.push_str("&quot;"),
            '\n' => o.push_str("&#10;"),
            '\t' => o.push_str("&#9;"),
            '\r' => o.push_str("&#13;"),
            c if (c as u32) < 0x20 || matches!(c, '\u{fffe}' | '\u{ffff}') => o.push('\u{fffd}'),
            c => o.push(c),
        }
    }
}

/// El grafo entero, con el mismo contenido en los tres formatos. Los nodos se citan por su id.
pub fn exportar(g: &Grafo, f: Formato) -> String {
    let ids: Vec<String> = (0..g.nodos.len() as u32).map(|n| g.id(n)).collect();
    let mut o = String::with_capacity(g.nodos.len() * 120 + g.aristas.len() * 100);
    let lugar = |n: &Nodo| (n.archivo != NADA).then(|| g.nodos[n.archivo as usize].nombre.as_str());
    match f {
        Formato::Json => {
            o.push_str("{\n\"nodos\": [");
            for (k, (n, id)) in g.nodos.iter().zip(&ids).enumerate() {
                o.push_str(if k > 0 { ",\n{\"id\": " } else { "\n{\"id\": " });
                json(&mut o, id);
                let _ = write!(o, ", \"clase\": \"{}\", \"nombre\": ", n.clase.clave());
                json(&mut o, &n.nombre);
                o.push_str(", \"programa\": ");
                json(&mut o, &g.nodos[n.programa as usize].nombre);
                if let Some(a) = lugar(n) {
                    o.push_str(", \"archivo\": ");
                    json(&mut o, a);
                    if n.linea > 0 { let _ = write!(o, ", \"linea\": {}", n.linea); }
                }
                o.push('}');
            }
            o.push_str("\n],\n\"relaciones\": [");
            for (k, a) in g.aristas.iter().enumerate() {
                o.push_str(if k > 0 { ",\n{\"de\": " } else { "\n{\"de\": " });
                json(&mut o, &ids[a.de as usize]);
                let _ = write!(o, ", \"relacion\": \"{}\", \"a\": ", a.que.clave());
                json(&mut o, &ids[a.a as usize]);
                let _ = write!(o, ", \"certeza\": \"{}\", \"fuente\": \"{}\", \"veces\": {}}}", a.certeza.clave(), a.fuente.clave(), a.veces);
            }
            o.push_str("\n],\n\"notas\": [");
            for (k, n) in g.notas.iter().enumerate() {
                o.push_str(if k > 0 { ",\n" } else { "\n" });
                json(&mut o, n);
            }
            o.push_str("\n]\n}\n");
        }
        Formato::Dot => {
            o.push_str("digraph programa {\n  rankdir=LR;\n  node [shape=box];\n");
            for (n, id) in g.nodos.iter().zip(&ids) {
                o.push_str("  ");
                dot(&mut o, id);
                o.push_str(" [label=");
                dot(&mut o, &n.nombre);
                let _ = write!(o, ", class={}{}];", n.clase.clave(), match n.clase {
                    Clase::Importacion => ", style=dashed",
                    Clase::Clase | Clase::Tipo => ", shape=component",
                    Clase::Dato | Clase::Campo => ", shape=ellipse",
                    Clase::Cadena => ", shape=plaintext",
                    Clase::Programa | Clase::Modulo | Clase::Archivo => ", shape=folder",
                    _ => "",
                });
                o.push('\n');
            }
            for a in &g.aristas {
                o.push_str("  ");
                dot(&mut o, &ids[a.de as usize]);
                o.push_str(" -> ");
                dot(&mut o, &ids[a.a as usize]);
                // Lo que no es seguro se dibuja a trazos.
                let _ = writeln!(o, " [label=\"{}\"{}];", a.que.texto(), if a.certeza == Certeza::Segura { "" } else { ", style=dashed" });
            }
            o.push_str("}\n");
        }
        Formato::GraphMl => {
            o.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<graphml xmlns=\"http://graphml.graphdrawing.org/xmlns\">\n");
            for (k, de) in [("clase", "node"), ("nombre", "node"), ("programa", "node"), ("archivo", "node"), ("linea", "node"), ("relacion", "edge"), ("certeza", "edge"), ("fuente", "edge"), ("veces", "edge")] {
                let _ = writeln!(o, "  <key id=\"{k}\" for=\"{de}\" attr.name=\"{k}\" attr.type=\"{}\"/>", if matches!(k, "linea" | "veces") { "int" } else { "string" });
            }
            o.push_str("  <graph id=\"programa\" edgedefault=\"directed\">\n");
            for (n, id) in g.nodos.iter().zip(&ids) {
                o.push_str("    <node id=\"");
                xml(&mut o, id);
                let _ = write!(o, "\"><data key=\"clase\">{}</data><data key=\"nombre\">", n.clase.clave());
                xml(&mut o, &n.nombre);
                o.push_str("</data><data key=\"programa\">");
                xml(&mut o, &g.nodos[n.programa as usize].nombre);
                o.push_str("</data>");
                if let Some(a) = lugar(n) {
                    o.push_str("<data key=\"archivo\">");
                    xml(&mut o, a);
                    o.push_str("</data>");
                    if n.linea > 0 { let _ = write!(o, "<data key=\"linea\">{}</data>", n.linea); }
                }
                o.push_str("</node>\n");
            }
            for a in &g.aristas {
                o.push_str("    <edge source=\"");
                xml(&mut o, &ids[a.de as usize]);
                o.push_str("\" target=\"");
                xml(&mut o, &ids[a.a as usize]);
                let _ = writeln!(o, "\"><data key=\"relacion\">{}</data><data key=\"certeza\">{}</data><data key=\"fuente\">{}</data><data key=\"veces\">{}</data></edge>", a.que.clave(), a.certeza.clave(), a.fuente.clave(), a.veces);
            }
            o.push_str("  </graph>\n</graphml>\n");
        }
    }
    o
}
