//! Preguntas al grafo del programa desde la consola, y lo que se exporta de él.
use lev_comun::grafo::{exportar, Arista, Certeza, Clase, Formato, Grafo, Relacion, Uso, NADA};
use std::fmt::Write;
use std::path::PathBuf;

/// Una pregunta. Los objetos se dicen por su nombre, su dirección (`0x401000`) o su identidad (`f@401000`).
#[derive(Clone, Debug, Default, clap::Args)]
pub struct Pregunta {
    /// Lo que se llama así, o lo contiene en su nombre.
    #[arg(long, value_name = "TEXTO", group = "pregunta")]
    pub buscar: Option<String>,
    /// Quién llama a esta función, también desde otro programa o a través de un método al que redefine.
    #[arg(long, value_name = "FUNCION", group = "pregunta")]
    pub quien_llama: Option<String>,
    /// A quién llama esta función.
    #[arg(long, value_name = "FUNCION", group = "pregunta")]
    pub llama: Option<String>,
    /// Quién usa este tipo, campo, dato, cadena, recurso o función.
    #[arg(long, value_name = "OBJETO", group = "pregunta")]
    pub quien_usa: Option<String>,
    /// Qué usa: datos, tipos, cadenas, lo que hereda e importa.
    #[arg(long, value_name = "OBJETO", group = "pregunta")]
    pub usa: Option<String>,
    /// El camino de llamadas más corto entre dos funciones; si hay uno seguro de principio a fin, ese.
    #[arg(long, num_args = 2, value_names = ["DESDE", "HASTA"], group = "pregunta")]
    pub camino: Option<Vec<String>>,
    /// Lo que rodea a algo.
    #[arg(long, value_name = "OBJETO", group = "pregunta")]
    pub vecinos: Option<String>,
    /// Relaciones de distancia que se siguen con «--vecinos».
    #[arg(long, default_value_t = 1, value_name = "N")]
    pub saltos: u32,
    /// Sin las relaciones deducidas.
    #[arg(long)]
    pub solo_seguras: bool,
    /// Resultados que se muestran como mucho.
    #[arg(long, default_value_t = 200, value_name = "N")]
    pub tope: usize,
    /// Guarda la respuesta, o el grafo entero si no se pregunta nada, según la extensión: .json, .dot o .graphml.
    #[arg(long, value_name = "ARCHIVO")]
    pub exportar: Option<PathBuf>,
}

/// La respuesta para leer, y los nodos que intervienen.
pub struct Respuesta {
    pub texto: String,
    pub nodos: Vec<u32>,
}

/// Una sola línea y sin órdenes para el terminal: los nombres vienen del programa que se analiza.
fn limpio(t: &str) -> String {
    let mut r: String = t.chars().take(160).map(|c| if c.is_control() { ' ' } else { c }).collect();
    if t.chars().nth(160).is_some() { r.push('…') }
    r
}
/// `suma · función · f@401000 · en src/a.js:12`.
pub fn describir(g: &Grafo, n: u32) -> String {
    let x = &g.nodos[n as usize];
    let mut r = format!("{} · {} · {}", limpio(&x.nombre), x.clase.texto().to_lowercase(), limpio(&g.id(n)));
    if x.archivo != NADA {
        let _ = write!(r, " · en {}", limpio(&g.nodos[x.archivo as usize].nombre));
        if x.linea > 0 { let _ = write!(r, ":{}", x.linea); }
    }
    r
}
fn uno(g: &Grafo, t: &str) -> Result<u32, String> {
    elegir(g, t, |_| false)
}
/// Quien llama o es llamado: una cadena que diga lo mismo no estorba.
pub fn funcion(g: &Grafo, t: &str) -> Result<u32, String> {
    elegir(g, t, |c| matches!(c, Clase::Funcion | Clase::Importacion))
}
/// Lo que puede cambiar de nombre: una cadena o una importación que se llame igual no estorba.
pub fn nombrable(g: &Grafo, t: &str) -> Result<u32, String> {
    let r = elegir(g, t, |c| matches!(c, Clase::Clase | Clase::Tipo | Clase::Funcion | Clase::Campo | Clase::Dato));
    // Una propiedad de C# son sus accesores.
    if g.buscar(t).is_empty() { let (a, b) = t.rsplit_once('.').map_or((String::new(), t), |(a, b)| (format!("{a}."), b)); for p in ["get_", "set_"] { if let Ok(n) = elegir(g, &format!("{a}{p}{b}"), |_| false) { return Ok(n) } } }
    r
}
fn elegir(g: &Grafo, t: &str, mejor: impl Fn(Clase) -> bool) -> Result<u32, String> {
    let mut v = g.buscar(t);
    // `main.main` se escribe `main_main` en el C.
    if v.is_empty() { v = g.buscar(&crate::modelo::sanear(t)) }
    if v.len() > 1 && let [n] = v.iter().copied().filter(|n| mejor(g.nodos[*n as usize].clase)).collect::<Vec<_>>()[..] { return Ok(n) }
    match v[..] {
        [] => Err(format!("No hay nada que se llame {t}.")),
        [n] => Ok(n),
        ref v => {
            let mut e = format!("{t} puede ser {} cosas; di cuál por su identidad:", v.len());
            for n in v.iter().take(20) { let _ = write!(e, "\n  {}", describir(g, *n)); }
            if v.len() > 20 { let _ = write!(e, "\n  … y {} más", v.len() - 20); }
            Err(e)
        }
    }
}
fn razon(certeza: Certeza, fuente: &str) -> String {
    format!("{} por {fuente}", certeza.texto())
}

pub fn responder(g: &Grafo, p: &Pregunta) -> Result<Respuesta, String> {
    let vale = |c: Certeza| !p.solo_seguras || c == Certeza::Segura;
    let usos = |titulo: &str, n: u32, mut v: Vec<Uso>| {
        v.retain(|u| vale(u.certeza));
        let mut t = format!("{titulo} {}\n", describir(g, n));
        for u in v.iter().take(p.tope) {
            let veces = if u.veces > 1 { format!(" ×{}", u.veces) } else { String::new() };
            let por = u.por.map_or(String::new(), |x| format!(", a través de {}", limpio(&g.nodos[x as usize].nombre)));
            let _ = writeln!(t, "  {}\n      {}{veces}{por} · {}", describir(g, u.quien), u.que.texto(), razon(u.certeza, u.fuente.texto()));
        }
        if v.is_empty() { t.push_str("  nada\n") }
        if v.len() > p.tope { let _ = writeln!(t, "  … y {} más", v.len() - p.tope); }
        Respuesta { texto: t, nodos: std::iter::once(n).chain(v.iter().flat_map(|u| [Some(u.quien), u.por]).flatten()).collect() }
    };
    if let Some(t) = &p.buscar {
        let v = g.buscar(t);
        let mut r = format!("{} resultados\n", v.len());
        for n in v.iter().take(p.tope) { let _ = writeln!(r, "  {}", describir(g, *n)); }
        if v.len() > p.tope { let _ = writeln!(r, "  … y {} más", v.len() - p.tope); }
        return Ok(Respuesta { texto: r, nodos: v });
    }
    if let Some(t) = &p.quien_llama { let n = funcion(g, t)?; return Ok(usos("Llaman a", n, g.quien_llama(n))) }
    if let Some(t) = &p.llama { let n = funcion(g, t)?; return Ok(usos("Llamadas de", n, g.a_quien_llama(n))) }
    if let Some(t) = &p.quien_usa { let n = uno(g, t)?; return Ok(usos("Usan", n, g.quien_usa(n))) }
    if let Some(t) = &p.usa { let n = uno(g, t)?; return Ok(usos("Lo que usa", n, g.que_usa(n))) }
    if let Some([de, a]) = p.camino.as_deref() {
        let (de, a) = (funcion(g, de)?, funcion(g, a)?);
        let c = if p.solo_seguras { g.camino_seguro(de, a) } else { g.camino(de, a) };
        let Some(c) = c else { return Ok(Respuesta { texto: format!("No se conoce ningún camino de llamadas de {} a {}.\n", describir(g, de), describir(g, a)), nodos: vec![de, a] }) };
        let mut t = format!("{}\n", describir(g, de));
        for x in &c { let _ = writeln!(t, "  {} ({}) {}", if x.que == Relacion::Hereda { "que puede ser" } else { x.que.texto() }, x.certeza.texto(), describir(g, x.a)); }
        return Ok(Respuesta { texto: t, nodos: std::iter::once(de).chain(c.iter().map(|x| x.a)).collect() });
    }
    if let Some(t) = &p.vecinos {
        let n = uno(g, t)?;
        let v = g.vecindad(n, p.saltos, p.tope.max(1), |a: &Arista| vale(a.certeza));
        let mut t = format!("Alrededor de {}\n", describir(g, n));
        for a in v.aristas.iter() {
            let nombre = |n: u32| limpio(&g.nodos[n as usize].nombre);
            let _ = writeln!(t, "  {} {} {} · {}", nombre(a.de), a.que.texto(), nombre(a.a), razon(a.certeza, a.fuente.texto()));
        }
        let fuera: u32 = v.ocultos.iter().sum();
        if fuera > 0 { let _ = writeln!(t, "  … y {fuera} relaciones con otros que quedan fuera"); }
        return Ok(Respuesta { texto: t, nodos: v.nodos.iter().map(|x| x.0).collect() });
    }
    // Sin pregunta, el resumen.
    let mut t = String::from("Se conoce:\n");
    for c in Clase::TODAS {
        let n = g.nodos.iter().filter(|x| x.clase == *c).count();
        if n > 0 { let _ = writeln!(t, "  {n:>8} {}", c.clave()); }
    }
    t.push_str("Relaciones (seguras + deducidas):\n");
    for r in Relacion::TODAS {
        let n = |c| g.aristas.iter().filter(|a| a.que == *r && a.certeza == c).count();
        let (s, d) = (n(Certeza::Segura), n(Certeza::Deducida));
        if s + d > 0 { let _ = writeln!(t, "  {s:>8} + {d:<8} {}", r.clave()); }
    }
    for n in g.notas.iter().take(12) { let _ = writeln!(t, "  nota: {}", limpio(n)); }
    if g.notas.len() > 12 { let _ = writeln!(t, "  … y {} notas más", g.notas.len() - 12); }
    Ok(Respuesta { texto: t, nodos: (0..g.nodos.len() as u32).collect() })
}

/// Responde y, si se pide, guarda la parte del grafo que interviene.
pub fn consultar(g: &Grafo, p: &Pregunta) -> Result<Respuesta, String> {
    let formato = p.exportar.as_ref().map(|a| {
        let e = a.extension().unwrap_or_default().to_string_lossy().to_lowercase();
        Formato::de_extension(&e).ok_or_else(|| "La extensión del archivo dice el formato: .json, .dot o .graphml.".to_string())
    }).transpose()?;
    let mut r = responder(g, p)?;
    if let (Some(f), Some(a)) = (formato, &p.exportar) {
        let entero = r.nodos.len() == g.nodos.len();
        let (parte, sin);
        let mut g = if entero { g } else { parte = g.parte(r.nodos.clone()); &parte };
        if p.solo_seguras { sin = g.seguras(); g = &sin }
        std::fs::write(a, exportar(g, f)).map_err(|e| format!("No se pudo escribir {}: {e}", a.display()))?;
        let _ = writeln!(r.texto, "Guardado en {}: {} nodos y {} relaciones", a.display(), g.nodos.len(), g.aristas.len());
    }
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lev_comun::grafo::{Fuente, Obra};
    #[test]
    fn una_cadena_no_estorba_a_la_funcion() {
        let mut o = Obra::default();
        let (a, b) = (o.nodo(Clase::Funcion, "f@10", "main_main"), o.nodo(Clase::Funcion, "f@20", "abrir"));
        o.nodo(Clase::Cadena, "s@30", "abrir");
        o.une(a, Relacion::Llama, b, Certeza::Segura, Fuente::Codigo);
        let g = o.acabar();
        let r = consultar(&g, &Pregunta { camino: Some(vec!["main.main".into(), "abrir".into()]), ..Default::default() }).unwrap().texto;
        assert!(r.contains("f@20"), "{r}");
        // Quién usa «abrir» sí puede ser una u otra.
        assert!(consultar(&g, &Pregunta { quien_usa: Some("abrir".into()), ..Default::default() }).is_err());
    }
}
