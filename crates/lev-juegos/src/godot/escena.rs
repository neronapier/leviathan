//! Recursos y escenas binarias (.res, .scn) al formato de texto de Godot (.tres, .tscn).
use super::variante::{Recurso, Var, comillas};
use crate::util::*;
use std::fmt::Write;

/// Mismo alfabeto de 34 signos que usa Godot.
fn uid(mut n: u64) -> String {
    let mut v = vec![];
    while n > 0 {
        let c = (n % 34) as u8;
        v.push(if c < 25 { b'a' + c } else { b'0' + c - 25 });
        n /= 34;
    }
    v.reverse();
    format!("uid://{}", String::from_utf8_lossy(&v))
}
pub fn es(b: &[u8]) -> bool {
    b.starts_with(b"RSRC") || b.starts_with(b"RSCC")
}
/// RSCC: el mismo archivo en bloques comprimidos.
fn descomprimir(b: &[u8]) -> Res<Vec<u8>> {
    let mut l = Lector::nuevo(b, false);
    l.i = 4;
    let (modo, bloque, total) = (l.u32()?, l.u32()? as usize, l.u32()? as usize);
    if bloque == 0 || total > TOPE {
        return Err("tamaños imposibles".into());
    }
    let n = total / bloque + 1;
    if n > l.queda() / 4 {
        return Err("cuenta imposible".into());
    }
    let largos = (0..n).map(|_| l.u32()).collect::<Res<Vec<_>>>()?;
    let mut v = Vec::new();
    for (k, c) in largos.iter().enumerate() {
        let d = l.bytes(*c as usize)?;
        let tope = if k + 1 == n { total % bloque } else { bloque };
        if tope == 0 {
            break;
        }
        v.extend(match modo {
            1 => zlib(d, tope)?,
            2 => zstd(d, tope)?,
            3 => leer_max(flate2::read::GzDecoder::new(d), tope)?,
            0 => return Err("compresión FastLZ sin soporte".into()),
            n => return Err(format!("compresión {n} desconocida")),
        });
    }
    Ok(v)
}
pub struct Texto {
    /// Es una escena (.tscn) y no otro recurso (.tres).
    pub escena: bool,
    pub clase: String,
    pub texto: String,
}
struct Interno {
    id: String,
    clase: String,
    campos: Vec<(String, Var)>,
}
/// Lee el recurso entero: el principal es el último de la lista.
fn leer(b: &[u8]) -> Res<(bool, String, u64, Vec<(String, String, u64)>, Vec<Interno>)> {
    let abierto;
    // En la forma comprimida las posiciones no cuentan la marca del principio.
    let resta = if b.starts_with(b"RSCC") { 4 } else { 0 };
    let b = if resta > 0 {
        abierto = [b"RSRC", &descomprimir(b)?[..]].concat();
        &abierto[..]
    } else {
        b
    };
    let mut l = Lector::nuevo(b, false);
    l.i = 4;
    l.grande = l.u32()? != 0;
    l.u32()?;
    let mayor = l.u32()?;
    l.u32()?;
    l.u32()?;
    if !matches!(mayor, 3 | 4) {
        return Err(format!("recurso de Godot {mayor}: sin soporte (sí 3 y 4)"));
    }
    let cuatro = mayor == 4;
    let clase = Recurso::cadena(&mut l)?;
    l.u64()?;
    let (marcas, id) = (l.u32()?, l.u64()?);
    let marcas = if cuatro { marcas } else { 0 };
    let mut guion = String::new();
    if marcas & 8 != 0 {
        guion = Recurso::cadena(&mut l)?;
    }
    l.bytes(44)?;
    let textos = (0..l.cuenta(4)?).map(|_| Recurso::cadena(&mut l)).collect::<Res<Vec<_>>>()?;
    let externos = (0..l.cuenta(8)?).map(|_| {
        let (t, p) = (Recurso::cadena(&mut l)?, Recurso::cadena(&mut l)?);
        Ok((t, p, if marcas & 2 != 0 { l.u64()? } else { u64::MAX }))
    }).collect::<Res<Vec<_>>>()?;
    let internos = (0..l.cuenta(12)?).map(|_| Ok((Recurso::cadena(&mut l)?, us(l.u64()?)?))).collect::<Res<Vec<_>>>()?;
    let id_de = |p: &str| p.strip_prefix("local://").unwrap_or(p).to_string();
    // Con identificadores con nombre se citan por posición; sin ellos, por su número.
    let citas: Vec<String> = if marcas & 1 != 0 || cuatro && internos.iter().any(|x| id_de(&x.0).parse::<u32>().is_err() && x.0.starts_with("local://")) {
        internos.iter().map(|x| comillas(&id_de(&x.0))).collect()
    } else {
        (1..internos.len().max(1)).map(|k| if cuatro { comillas(&k.to_string()) } else { k.to_string() }).collect()
    };
    let ext: Vec<String> = (1..=externos.len()).map(|k| if cuatro { comillas(&k.to_string()) } else { k.to_string() }).collect();
    let r = Recurso { textos: &textos, cuatro, doble: marcas & 4 != 0, externos: &ext, internos: &citas };
    let uno = |(k, (p, i)): (usize, &(String, usize))| -> Res<Interno> {
        let mut x = l.clone();
        x.i = i.checked_add(resta).ok_or("posición imposible")?;
        let clase = Recurso::cadena(&mut x)?;
        let n = x.cuenta(8)?;
        let campos = (0..n).map(|_| Ok((r.nombre(&mut x)?, r.valor(&mut x, 0)?))).collect::<Res<Vec<_>>>().map_err(|e| format!("{clase} {}: {e}", k + 1))?;
        Ok(Interno { id: id_de(p), clase, campos })
    };
    let v = internos.iter().enumerate().map(uno).collect::<Res<Vec<_>>>()?;
    let clase = if guion.is_empty() { clase } else { format!("{clase}\" script_class=\"{guion}") };
    Ok((cuatro, clase, if marcas & 2 != 0 { id } else { u64::MAX }, externos, v))
}
pub fn texto(b: &[u8]) -> Res<Texto> {
    let (cuatro, clase, id, externos, mut internos) = leer(b)?;
    let principal = internos.pop().ok_or("recurso vacío")?;
    let escena = principal.clase == "PackedScene";
    let mut s = if escena { "[gd_scene".to_string() } else { format!("[gd_resource type=\"{clase}\"") };
    // En Godot 4 la cuenta es optativa y las versiones recientes ya no la escriben.
    if !cuatro && externos.len() + internos.len() > 0 {
        _ = write!(s, " load_steps={}", externos.len() + internos.len() + 1);
    }
    _ = write!(s, " format={}", if cuatro { 3 } else { 2 });
    if id != u64::MAX {
        _ = write!(s, " uid=\"{}\"", uid(id));
    }
    s.push_str("]\n\n");
    for (k, (t, p, u)) in externos.iter().enumerate() {
        let u = if *u == u64::MAX { String::new() } else { format!(" uid=\"{}\"", uid(*u)) };
        if cuatro {
            _ = writeln!(s, "[ext_resource type={}{u} path={} id=\"{}\"]", comillas(t), comillas(p), k + 1);
        } else {
            _ = writeln!(s, "[ext_resource path={} type={} id={}]", comillas(p), comillas(t), k + 1);
        }
    }
    for i in &internos {
        _ = writeln!(s, "\n[sub_resource type={} id={}]", comillas(&i.clase), if cuatro { comillas(&i.id) } else { i.id.clone() });
        campos(&mut s, &sin_guion(i.campos.clone()));
    }
    if escena {
        nodos(&principal.campos, &mut s)?;
        let extra: Vec<_> = principal.campos.into_iter().filter(|c| c.0 != "_bundled" && c.1 != Var::Nulo).collect();
        if !extra.is_empty() {
            s.push_str("\n; propiedades de la propia escena\n");
            campos(&mut s, &extra);
        }
    } else {
        s.push_str("\n[resource]\n");
        campos(&mut s, &sin_guion(principal.campos));
    }
    Ok(Texto { escena, clase: principal.clase, texto: s })
}
/// La forma binaria guarda `script = null` en todos los recursos; la de texto, solo si hay guion.
fn sin_guion(mut c: Vec<(String, Var)>) -> Vec<(String, Var)> {
    c.retain(|x| x.0 != "script" || x.1 != Var::Nulo);
    c
}
/// Los nombres con signos especiales van entre comillas.
fn clave(k: &str) -> String {
    if !k.is_empty() && k.chars().all(|c| c.is_alphanumeric() || "_/.:-".contains(c)) { k.into() } else { comillas(k) }
}
fn campos(s: &mut String, c: &[(String, Var)]) {
    for (k, v) in c {
        _ = writeln!(s, "{} = {}", clave(k), v.texto());
    }
}
struct Haz<'a>(&'a [(Var, Var)]);
impl<'a> Haz<'a> {
    fn get(&self, k: &str) -> Option<&'a Var> {
        self.0.iter().find(|x| matches!(&x.0, Var::Texto(t) | Var::Nombre(t) if t == k)).map(|x| &x.1)
    }
    fn enteros(&self, k: &str) -> &'a [i64] {
        match self.get(k) { Some(Var::Enteros(_, v)) => v, _ => &[] }
    }
    fn lista(&self, k: &str) -> &'a [Var] {
        match self.get(k) { Some(Var::Lista(v)) => v, _ => &[] }
    }
}
/// Desmonta el haz de una PackedScene: nodos, conexiones e instancias editables.
fn nodos(campos: &[(String, Var)], s: &mut String) -> Res<()> {
    let Some(Var::Mapa(m)) = campos.iter().find(|c| c.0 == "_bundled").map(|c| &c.1) else { return Err("escena sin datos".into()) };
    let h = Haz(m);
    let nombres = match h.get("names") { Some(Var::Textos(_, v)) => &v[..], _ => return Err("escena sin nombres".into()) };
    let nombre = |i: i64| usize::try_from(i).ok().and_then(|i| nombres.get(i)).ok_or("nombre fuera de la tabla");
    let valores = h.lista("variants");
    let valor = |i: i64| usize::try_from(i).ok().and_then(|i| valores.get(i)).ok_or("valor fuera de la tabla");
    let rutas = h.lista("node_paths");
    let ids = h.enteros("node_ids");
    let caminos_id = h.lista("id_paths");
    let version = match h.get("version") { Some(Var::Entero(n)) => *n, _ => 1 };
    let v = h.enteros("nodes");
    let mut i = 0;
    let mut toma = |v: &[i64]| -> Res<i64> {
        i += 1;
        v.get(i - 1).copied().ok_or("escena truncada".into())
    };
    const POR_RUTA: i64 = 1 << 30;
    let mut caminos: Vec<String> = vec![];
    // Nodo por posición o, si está dentro de una escena instanciada, por ruta.
    let camino = |k: i64, caminos: &[String]| -> Res<String> {
        if k & POR_RUTA != 0 && k >= 0 {
            return match rutas.get((k & 0xff_ffff) as usize) { Some(Var::Ruta(r)) => Ok(r.clone()), _ => Err("ruta de nodo inexistente".into()) };
        }
        usize::try_from(k).ok().and_then(|k| caminos.get(k)).cloned().ok_or("nodo inexistente".into())
    };
    let cuenta = match h.get("node_count") { Some(Var::Entero(n)) => *n as usize, _ => 0 };
    if cuenta > v.len() {
        return Err("escena con más nodos que datos".into());
    }
    // En una escena heredada, la raíz es una instancia de la original.
    let heredada = match h.get("base_scene") { Some(Var::Entero(b)) => Some(valor(*b)?.texto()), _ => None };
    for k in 0..cuenta {
        let (padre, _dueno, tipo, n, inst) = (toma(v)?, toma(v)?, toma(v)?, toma(v)?, toma(v)?);
        // El índice entre hermanos va en los bits altos, con uno sumado.
        let (n, indice) = (n & 0x3_ffff, (n >> 18) - 1);
        let nom = nombre(n)?;
        _ = write!(s, "\n[node name={}", comillas(nom));
        if tipo != 0x7fff_ffff {
            _ = write!(s, " type={}", comillas(nombre(tipo)?));
        }
        let mut yo = ".".to_string();
        if padre >= 0 && padre != 0x7fff_ffff && (k > 0 || padre & POR_RUTA != 0) {
            let p = camino(padre, &caminos)?;
            yo = if p == "." { nom.clone() } else { format!("{p}/{nom}") };
            _ = write!(s, " parent={}", comillas(&p));
        }
        caminos.push(yo);
        let np = usize::try_from(toma(v)?).map_err(|_| "cuenta imposible")?;
        let mut props = vec![];
        let mut diferidas = vec![];
        for _ in 0..np {
            let (a, b) = (toma(v)?, toma(v)?);
            let c = nombre(a & (POR_RUTA - 1))?;
            if a & POR_RUTA != 0 {
                diferidas.push(comillas(c));
            }
            props.push((c.clone(), valor(b)?.clone()));
        }
        let ng = usize::try_from(toma(v)?).map_err(|_| "cuenta imposible")?;
        let mut grupos = vec![];
        for _ in 0..ng {
            grupos.push(comillas(nombre(toma(v)?)?));
        }
        if let Some(Var::Enteros(c, x)) = usize::try_from(padre & 0xff_ffff).ok().filter(|_| padre >= 0 && padre & POR_RUTA != 0).and_then(|q| caminos_id.get(q)) && !x.is_empty() {
            _ = write!(s, " parent_id_path={}", Var::Enteros(c, x.clone()).texto());
        }
        if indice >= 0 {
            _ = write!(s, " index=\"{indice}\"");
        }
        if !diferidas.is_empty() {
            _ = write!(s, " node_paths=PackedStringArray({})", diferidas.join(", "));
        }
        if !grupos.is_empty() {
            _ = write!(s, " groups=[{}]", grupos.join(", "));
        }
        if let Some(u) = ids.get(k).filter(|u| **u != 0) {
            _ = write!(s, " unique_id={u}");
        }
        if let Some(b) = heredada.as_ref().filter(|_| k == 0) {
            _ = write!(s, " instance={b}");
        } else if inst >= 0 {
            let x = valor(inst & (POR_RUTA - 1))?.texto();
            _ = write!(s, " {}={x}", if inst & POR_RUTA != 0 { "instance_placeholder" } else { "instance" });
        }
        s.push_str("]\n");
        self::campos(s, &props);
    }
    let v = h.enteros("conns");
    let mut i = 0;
    let mut toma = |v: &[i64]| -> Res<i64> {
        i += 1;
        v.get(i - 1).copied().ok_or("conexiones truncadas".into())
    };
    let cuenta = match h.get("conn_count") { Some(Var::Entero(n)) => *n as usize, _ => 0 };
    for k in 0..cuenta.min(v.len()) {
        if k == 0 {
            s.push('\n');
        }
        let (de, a, senal, met, marcas) = (toma(v)?, toma(v)?, toma(v)?, toma(v)?, toma(v)?);
        _ = write!(s, "[connection signal={} from={} to={} method={}", comillas(nombre(senal)?), comillas(&camino(de, &caminos)?), comillas(&camino(a, &caminos)?), comillas(nombre(met)?));
        if marcas != 2 {
            _ = write!(s, " flags={marcas}");
        }
        let nb = usize::try_from(toma(v)?).map_err(|_| "cuenta imposible")?;
        let mut datos = vec![];
        for _ in 0..nb {
            datos.push(valor(toma(v)?)?.texto());
        }
        if version >= 3 {
            let u = toma(v)?;
            if u > 0 {
                _ = write!(s, " unbinds={u}");
            }
        }
        if !datos.is_empty() {
            _ = write!(s, " binds={}[{}]", if version >= 3 { " " } else { "" }, datos.join(", "));
        }
        s.push_str("]\n");
    }
    for e in h.lista("editable_instances") {
        if let Var::Ruta(r) = e {
            _ = writeln!(s, "\n[editable path={}]", comillas(r));
        }
    }
    Ok(())
}

/// `project.binary` a `project.godot`.
pub fn proyecto(b: &[u8], cuatro: bool) -> Res<String> {
    let mut l = Lector::nuevo(b, false);
    if l.bytes(4)? != b"ECFG" {
        return Err("no es un proyecto binario".into());
    }
    let mut v = vec![];
    for _ in 0..l.cuenta(8)? {
        let k = l.texto()?;
        let mut x = Lector::nuevo(l.bloque()?, false);
        let d = super::variante::leer(&mut x, cuatro, 0).map(|v| v.texto()).unwrap_or_else(|e| format!("null ; {e}"));
        let (a, b) = k.split_once('/').map_or((String::new(), k.clone()), |(a, b)| (a.into(), b.into()));
        v.push((a, b, d));
    }
    let mut s = format!("config_version={}\n", if cuatro { 5 } else { 4 });
    let mut secciones: Vec<&String> = v.iter().map(|x| &x.0).collect();
    secciones.sort();
    secciones.dedup();
    for a in secciones {
        if !a.is_empty() {
            _ = writeln!(s, "\n[{a}]\n");
        }
        for (_, k, d) in v.iter().filter(|x| x.0 == *a) {
            _ = writeln!(s, "{}={d}", clave(k));
        }
    }
    Ok(s)
}
/// Clase y campos del recurso principal.
pub fn principal(b: &[u8]) -> Res<(String, Vec<(String, Var)>)> {
    let mut v = leer(b)?.4;
    v.pop().map(|p| (p.clase, p.campos)).ok_or("recurso vacío".into())
}
