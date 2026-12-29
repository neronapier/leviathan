//! Código en lenguajes que ya tienen su propio motor: JavaScript y Lua.
use crate::util::ruta_segura;
use crate::{Extraido, Informe};

fn varios(r: &str, s: lev_comun::Salida, ext: &str, inf: &mut Informe) -> Vec<Extraido> {
    let base = ruta_segura(r);
    let solo = s.archivos.len() == 1;
    s.notas.into_iter().take(20).for_each(|n| inf.nota(format!("{r}: {n}")));
    let tronco = base.rsplit_once('.').map_or(&*base, |x| x.0).to_string();
    s.archivos.into_iter().map(|a| Extraido { ruta: if solo { format!("{tronco}.{ext}") } else { format!("{base}/{}", ruta_segura(&a.ruta)) }, datos: a.texto.into_bytes() }).collect()
}
/// Un guion legible se entrega intacto; uno minificado o empaquetado, recuperado.
pub fn javascript(r: &str, b: &[u8], inf: &mut Informe) -> Vec<Extraido> {
    match lev_js::decompilar(b) {
        Ok(s) if !s.archivos.is_empty() => varios(r, s, "js", inf),
        x => {
            let e = x.err().unwrap_or_else(|| "sin contenido".into());
            if std::str::from_utf8(b).is_err() {
                inf.nota(format!("{r}: no es texto de JavaScript: {e}"));
                return vec![];
            }
            inf.nota(format!("{r}: se entrega sin cambios, porque no se pudo analizar: {e}"));
            vec![Extraido { ruta: ruta_segura(r), datos: b.to_vec() }]
        }
    }
}
pub fn es_lua(b: &[u8]) -> bool {
    b.starts_with(b"\x1bLua") || b.starts_with(b"\x1bLJ")
}
/// Lua compilado, decompilado; en texto, intacto.
pub fn lua(r: &str, b: &[u8], inf: &mut Informe) -> Vec<Extraido> {
    if es_lua(b) {
        match lev_lua::decompilar(b) {
            Ok(s) => return varios(r, s, "lua", inf),
            Err(e) => inf.nota(format!("{r}: Lua compilado que no se pudo decompilar: {e}")),
        }
    }
    vec![Extraido { ruta: ruta_segura(r), datos: b.to_vec() }]
}
