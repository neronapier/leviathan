//! Lo recuperado de un programa nativo, en formatos para otras herramientas.
use crate::modelo::{Funcion, Programa};
use crate::verificar::Informe;
use serde_json::json;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

/// Extensión y descripción de cada formato.
pub const FORMATOS: [(&str, &str); 3] = [("json", "Funciones, ensamblador y referencias"), ("csv", "Evidencia por función"), ("dot", "Grafo de llamadas (Graphviz)")];

/// Celda de CSV. Un nombre que empiece como una fórmula no debe ejecutarse al abrirlo en una hoja de cálculo.
fn celda(t: &str) -> String {
    let guarda = if t.starts_with(['=', '+', '-', '@', '\t', '\r']) { "'" } else { "" };
    format!("\"{guarda}{}\"", t.replace('"', "\"\""))
}
fn cita(t: &str) -> String {
    format!("\"{}\"", t.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n"))
}

/// `nombre` da el nombre vigente de una función, que el analista puede haber cambiado. `None` si no existe el formato.
pub fn generar(formato: &str, programa: &str, p: &Programa, informes: &[Informe], nombre: &dyn Fn(&Funcion) -> String) -> Option<String> {
    let de: HashMap<&str, &Informe> = informes.iter().map(|i| (&i.direccion[..], i)).collect();
    let dir = |d: u64| format!("0x{d:x}");
    Some(match formato {
        "json" => {
            let fs: Vec<_> = p.funciones.iter().map(|f| json!({
                "nombre": nombre(f), "nombre_original": f.nombre, "direccion": dir(f.dir), "tamano": f.tam,
                "evidencia": de.get(&dir(f.dir)[..]), "error": f.error, "c": f.c,
                "referencias": f.refs.iter().map(|r| json!({ "clase": r.clase, "nombre": r.nombre, "direccion": dir(r.dir), "externa": r.externa })).collect::<Vec<_>>(),
                "bloques": f.bloques_basicos,
                "instrucciones": f.instrucciones.iter().map(|i| json!([dir(i.dir), i.bytes, i.nem, i.ops])).collect::<Vec<_>>(),
            })).collect();
            serde_json::to_string_pretty(&json!({
                "programa": programa, "formato": p.formato, "procesador": p.lenguaje,
                "secciones": p.bloques.iter().map(|b| json!({ "nombre": b.nombre, "direccion": dir(b.inicio), "tamano": b.tam, "ejecutable": b.x, "escribible": b.w })).collect::<Vec<_>>(),
                "importadas": p.externas.iter().map(|s| json!({ "nombre": s.nombre, "direccion": dir(s.dir) })).collect::<Vec<_>>(),
                "cadenas": p.cadenas.iter().map(|c| json!({ "direccion": dir(c.dir), "texto": c.texto, "usos": c.usos })).collect::<Vec<_>>(),
                "funciones": fs,
            })).ok()?
        }
        "csv" => {
            let mut s = "direccion,funcion,nivel,incorrecta,entradas_validas,cobertura,instrucciones,motivos\n".to_string();
            for f in &p.funciones {
                let i = de.get(&dir(f.dir)[..]);
                let motivos = i.map_or(String::new(), |i| i.contraejemplo.iter().chain(&i.limitaciones).cloned().collect::<Vec<_>>().join("; "));
                let (nivel, mal, n, c) = i.map_or((String::new(), false, 0, 0.0), |i| (format!("{:?}", i.nivel), i.diverge, i.entradas_validas, i.cobertura));
                writeln!(s, "{},{},{nivel},{},{n},{c:.4},{},{}", dir(f.dir), celda(&nombre(f)), if mal { "sí" } else { "no" }, f.instrucciones.len(), celda(&motivos)).ok()?;
            }
            s
        }
        "dot" => {
            let mut s = format!("digraph {} {{\n  rankdir=LR;\n  node [shape=box];\n", cita(programa));
            let (mut fuera, mut aristas) = (BTreeSet::new(), BTreeSet::new());
            let propias: HashMap<u64, &Funcion> = p.funciones.iter().map(|f| (f.dir, f)).collect();
            for f in &p.funciones {
                writeln!(s, "  \"{}\" [label={}];", dir(f.dir), cita(&nombre(f))).ok()?;
                for r in &f.refs {
                    if r.externa {
                        fuera.insert(&r.nombre);
                        aristas.insert((dir(f.dir), format!("ext:{}", r.nombre)));
                    } else if r.clase == "funcion" && propias.contains_key(&r.dir) {
                        aristas.insert((dir(f.dir), dir(r.dir)));
                    }
                }
            }
            for n in fuera {
                writeln!(s, "  {} [label={}, style=dashed];", cita(&format!("ext:{n}")), cita(n)).ok()?;
            }
            for (a, b) in aristas {
                writeln!(s, "  {} -> {};", cita(&a), cita(&b)).ok()?;
            }
            s + "}\n"
        }
        _ => return None,
    })
}

#[cfg(test)]
mod pruebas {
    use super::*;

    #[test]
    fn nombres_hostiles() {
        assert_eq!(celda("=1+1"), "\"'=1+1\"");
        assert_eq!(celda("a\"b,c"), "\"a\"\"b,c\"");
        assert_eq!(cita("a\"b\\\n"), "\"a\\\"b\\\\\\n\"");
    }
}
