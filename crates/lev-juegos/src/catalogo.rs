//! Lista de los recursos sueltos de un juego y conversión de los que no están en un formato corriente.
use crate::util::*;
use crate::{Arbol, Extraido, Informe};
use rayon::prelude::*;

/// Un recurso mayor que esto se cataloga, pero no se convierte.
const MAYOR: u64 = 256 << 20;

/// Versiones en formato abierto de un recurso. Vacío si ya lo es o no se reconoce.
pub fn abiertos(ruta: &str, b: &[u8], inf: &mut Informe) -> Vec<Extraido> {
    if lev_recursos::reconocer(b).is_none() {
        return vec![];
    }
    match protegido(|| lev_recursos::interpretar(b)) {
        Ok(r) => {
            r.notas.iter().take(3).for_each(|n| inf.nota(format!("{ruta}: {n}")));
            r.abiertos.into_iter().map(|d| Extraido { ruta: format!("{ruta}.abierto/{}", ruta_segura(&d.ruta)), datos: d.datos }).collect()
        }
        Err(e) => {
            inf.nota(format!("{ruta}: {e}"));
            vec![]
        }
    }
}
/// Escribe `<base>recursos.csv` con los archivos elegidos. `propio` da el nombre de los formatos del motor.
pub fn catalogar(a: &dyn Arbol, base: &str, rutas: &[&String], propio: &(dyn Fn(&str, &[u8]) -> Option<String> + Sync), inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    if rutas.is_empty() {
        return;
    }
    let mut t = String::from("ruta,formato,bytes\n");
    for g in rutas.chunks(64) {
        let h: Vec<_> = g.par_iter().map(|r| {
            let mut i = Informe::default();
            let n = a.largo(r);
            if let Some(f) = propio(r, &a.trozo(r, 0, 4096)) {
                return (f, n, vec![], i);
            }
            let Some(b) = (n <= MAYOR).then(|| a.leer(r)).flatten() else { return ("sin leer: demasiado grande".into(), n, vec![], i) };
            let f = lev_recursos::reconocer(&b).unwrap_or(if std::str::from_utf8(&b).is_ok() { "Texto" } else { "desconocido" });
            (f.to_string(), n, abiertos(&ruta_segura(r), &b, &mut i), i)
        }).collect();
        for (r, (f, n, v, i)) in g.iter().zip(h) {
            t += &format!("{},{},{n}\n", csv(r), csv(&f));
            i.notas.into_iter().for_each(|x| inf.nota(x));
            v.into_iter().for_each(&mut *salida);
        }
    }
    salida(Extraido { ruta: format!("{base}recursos.csv"), datos: t.into_bytes() });
}
/// JSON con sangría en el que las listas de valores sueltos ocupan una sola línea.
pub fn json(v: &serde_json::Value) -> String {
    use serde_json::Value::{Array, Object};
    fn uno(v: &serde_json::Value, h: usize, o: &mut String) {
        let simple = |x: &serde_json::Value| !matches!(x, Array(_) | Object(_));
        let sangra = |o: &mut String, h: usize| {
            o.push('\n');
            (0..h).for_each(|_| o.push_str("  "));
        };
        match v {
            Array(l) if !l.iter().all(simple) => {
                o.push('[');
                for (k, x) in l.iter().enumerate() {
                    if k > 0 { o.push(',') }
                    sangra(o, h + 1);
                    uno(x, h + 1, o);
                }
                sangra(o, h);
                o.push(']');
            }
            Object(m) if !m.is_empty() => {
                o.push('{');
                for (k, (n, x)) in m.iter().enumerate() {
                    if k > 0 { o.push(',') }
                    sangra(o, h + 1);
                    o.push_str(&serde_json::Value::from(&**n).to_string());
                    o.push_str(": ");
                    uno(x, h + 1, o);
                }
                sangra(o, h);
                o.push('}');
            }
            v => o.push_str(&v.to_string()),
        }
    }
    let mut o = String::new();
    uno(v, 0, &mut o);
    o.push('\n');
    o
}
