//! Juegos hechos con Godot 3 y 4.
pub mod escena;
pub mod guion;
mod variante;

use crate::util::*;
use lev_paquetes::clave::{Aes, FALTA, MAL_ESCRITA, NO_SE_SABE, aes_cfb, aes_ecb};
use crate::{Arbol, Extraido, Informe};
use lev_recursos::textura::{Canal, Pixel, RGB565, RGBA8, decodificar};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashSet};

pub struct Entrada {
    pub ruta: String,
    pub pos: u64,
    pub largo: u64,
    pub md5: [u8; 16],
    pub cifrada: bool,
}
pub struct Paquete {
    pub formato: u32,
    pub version: (u32, u32, u32),
    pub entradas: Vec<Entrada>,
    /// El índice está cifrado: no hay entradas.
    pub cifrado: bool,
}
const MARCA: &[u8] = b"GDPC";

fn le64(b: &[u8], i: usize) -> Res<u64> {
    Lector::nuevo(tramo(b, i, 8)?, false).u64()
}
type Leer<'a> = &'a dyn Fn(u64, usize) -> Vec<u8>;
/// Un tramo cifrado por Godot 4 (`FileAccessEncrypted`): MD5 de lo original, largo, vector de inicio y datos en CFB.
fn cuatro(leer: Leer, pos: u64, total: u64, k: &Aes) -> Res<Vec<u8>> {
    let c = leer(pos, 40);
    let largo = le64(&c, 16)?;
    let n = largo.checked_next_multiple_of(16).filter(|n| pos.checked_add(40).and_then(|p| p.checked_add(*n)).is_some_and(|f| f <= total) && *n <= TOPE as u64).ok_or("un archivo cifrado se sale del paquete")?;
    let mut d = leer(pos + 40, n as usize);
    if d.len() as u64 != n { return Err("un archivo cifrado está cortado".into()) }
    aes_cfb(k, c[24..].first_chunk().ok_or("cabecera cortada")?, &mut d);
    entero(d, largo, &c[..16])
}
/// Un guion cifrado por Godot 3 (`.gde`): marca, modo, MD5, largo y datos en ECB.
fn tres(b: &[u8], k: &Aes) -> Res<Vec<u8>> {
    let largo = le64(b, 24)?;
    let n = largo.checked_next_multiple_of(16).and_then(|n| usize::try_from(n).ok()).ok_or("largo imposible")?;
    let mut d: Vec<u8> = b.get(32..).and_then(|b| b.get(..n)).ok_or("un guion cifrado está cortado")?.to_vec();
    aes_ecb(k, &mut d);
    entero(d, largo, &b[8..24])
}
fn entero(mut d: Vec<u8>, largo: u64, suma: &[u8]) -> Res<Vec<u8>> {
    d.truncate(largo as usize);
    if <md5::Md5 as md5::Digest>::digest(&d)[..] == *suma { Ok(d) } else { Err(NO_SE_SABE.into()) }
}
const GDE: &[u8] = b"GDEC";

/// Lee el índice; si va cifrado, con `clave`. `leer` da `n` bytes desde una posición; `inicio` es dónde empieza el paquete.
pub fn indice(leer: Leer, inicio: u64, total: u64, clave: Option<&Aes>) -> Res<Paquete> {
    let c = leer(inicio, 112);
    let mut l = Lector::nuevo(&c, false);
    if l.bytes(4)? != MARCA {
        return Err("no es un paquete de Godot".into());
    }
    let formato = l.u32()?;
    let version = (l.u32()?, l.u32()?, l.u32()?);
    if !(1..=4).contains(&formato) {
        return Err(format!("paquete de Godot de formato {formato}: sin soporte (sí del 1 al 4)"));
    }
    let (mut marcas, mut base, mut dir) = (0, 0, inicio + 84);
    if formato >= 2 {
        marcas = l.u32()?;
        base = l.u64()?;
        dir = inicio + 96;
        if formato >= 3 {
            dir = inicio.checked_add(l.u64()?).ok_or("índice fuera del archivo")?;
        }
        if marcas & 2 != 0 || formato >= 3 {
            base = base.checked_add(inicio).ok_or("base imposible")?;
        }
    }
    let mut p = Paquete { formato, version, entradas: vec![], cifrado: marcas & 1 != 0 };
    if p.cifrado && clave.is_none() {
        return Ok(p);
    }
    let resto = total.checked_sub(dir).ok_or("índice fuera del archivo")?;
    // El índice de un juego grande ocupa unos pocos MiB.
    let d = match clave.filter(|_| p.cifrado) {
        // Solo la cuenta va sin cifrar.
        Some(k) => [leer(dir, 4), cuatro(leer, dir + 4, total, k)?].concat(),
        None => leer(dir, resto.min(256 << 20) as usize),
    };
    let mut l = Lector::nuevo(&d, false);
    for _ in 0..l.cuenta(36)? {
        let ruta = l.texto()?.trim_end_matches('\0').to_string();
        let (pos, largo) = (l.u64()?, l.u64()?);
        let mut md5 = [0; 16];
        md5.copy_from_slice(l.bytes(16)?);
        let m = if formato >= 2 { l.u32()? } else { 0 };
        // Una entrada borrada por un parche no tiene contenido.
        if m & 2 != 0 {
            continue;
        }
        let pos = pos.checked_add(base).ok_or("posición imposible")?;
        if pos.checked_add(largo).is_none_or(|f| f > total) {
            return Err(format!("{ruta} se sale del paquete"));
        }
        p.entradas.push(Entrada { ruta, pos, largo, md5, cifrada: m & 1 != 0 });
    }
    Ok(p)
}
/// Busca el paquete dentro del archivo: al principio, o al final si va pegado al ejecutable.
pub fn localizar(a: &dyn Arbol, r: &str) -> Option<u64> {
    let n = a.largo(r);
    if a.trozo(r, 0, 4) == MARCA {
        return Some(0);
    }
    let c = a.trozo(r, n.checked_sub(12)?, 12);
    if c.get(8..) == Some(MARCA) {
        let k = u64::from_le_bytes(c[..8].try_into().ok()?);
        let i = n.checked_sub(12)?.checked_sub(k)?;
        return (a.trozo(r, i, 4) == MARCA).then_some(i);
    }
    None
}
fn limpia(r: &str) -> String {
    ruta_segura(r.strip_prefix("res://").unwrap_or(r))
}

pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    for r in a.rutas() {
        if let Some(i) = localizar(a, r) && let Err(e) = paquete(a, r, i, inf, salida) {
            inf.falla(r, &e);
        }
    }
    // Sin empaquetar, como en los APK: la carpeta del proyecto es la que tiene `project.binary`.
    for r in a.rutas() {
        let Some(d) = r.strip_suffix("project.binary").filter(|d| (d.is_empty() || d.ends_with('/')) && a.trozo(r, 0, 4) == b"ECFG") else { continue };
        let v: Vec<Archivo> = a.rutas().iter().filter_map(|x| Some(Archivo { ruta: ruta_segura(x.strip_prefix(d)?), largo: a.largo(x), cifrado: false, leer: Box::new(move || a.leer(x).map(|v| v.to_vec())) })).collect();
        let cuatro = v.iter().any(|x| x.ruta.starts_with(".godot/")) || !v.iter().any(|x| x.ruta.starts_with(".import/"));
        let base = if d.is_empty() { String::new() } else { format!("{}/", ruta_segura(d)) };
        proyecto(&v, &base, cuatro, false, inf, salida);
    }
}
struct Archivo<'a> {
    ruta: String,
    largo: u64,
    cifrado: bool,
    leer: Box<dyn Fn() -> Option<Vec<u8>> + Sync + Send + 'a>,
}
fn paquete(a: &dyn Arbol, r: &str, inicio: u64, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) -> Res<()> {
    let total = a.largo(r);
    let leer = |i, n| a.trozo(r, i, n);
    let clave = a.clave().map(|c| c.aes256().ok_or(MAL_ESCRITA.to_string()));
    let mal = || match &clave { None => Some(FALTA.to_string()), Some(Err(e)) => Some(e.clone()), Some(Ok(_)) => None };
    let k = clave.as_ref().and_then(|c| c.as_ref().ok());
    let p = indice(&leer, inicio, total, k)?;
    if p.cifrado && let Some(e) = mal() { return Err(e) }
    // Los guiones de Godot 3 se cifran por su cuenta, sin que lo diga el índice.
    let gde = |e: &Entrada| p.formato == 1 && e.ruta.ends_with(".gde") && a.trozo(r, e.pos, 4) == GDE;
    let abre = |e: &Entrada, k: &Aes| if e.cifrada { cuatro(&leer, e.pos, total, k) } else { tres(&leer(e.pos, usize::try_from(e.largo).map_err(|_| "demasiado grande")?.min(TOPE)), k) };
    let mut cifradas: Vec<&Entrada> = p.entradas.iter().filter(|e| e.cifrada || gde(e)).collect();
    let mut cerrados = HashSet::new();
    if !cifradas.is_empty() {
        cifradas.sort_by_key(|e| e.largo);
        // Cada archivo lleva su suma: basta que uno cuadre para saber que la clave es esa.
        let buena = k.is_some_and(|k| p.cifrado || cifradas.iter().take(8).any(|e| abre(e, k).is_ok()));
        if buena {
            let k = k.ok_or(FALTA)?;
            let danados: Vec<&&Entrada> = cifradas.par_iter().filter(|e| abre(e, k).is_err()).collect();
            danados.iter().take(20).for_each(|e| inf.nota(format!("{r}: {}: está dañado: la clave sí abre lo demás", e.ruta)));
            cerrados.extend(danados.iter().map(|e| e.pos));
        } else {
            let e = mal().unwrap_or(NO_SE_SABE.into());
            inf.cifrados(r, cifradas.len(), &e);
            cerrados.extend(cifradas.iter().map(|e| e.pos));
        }
    }
    let (abre, gde, cerrados) = (&abre, &gde, &cerrados);
    let v: Vec<Archivo> = p.entradas.iter().map(|e| Archivo {
        ruta: if gde(e) && !cerrados.contains(&e.pos) { limpia(e.ruta.trim_end_matches(".gde")) + ".gdc" } else { limpia(&e.ruta) },
        largo: e.largo,
        cifrado: cerrados.contains(&e.pos),
        leer: Box::new(move || if e.cifrada || gde(e) { abre(e, k?).ok() } else { Some(a.trozo(r, e.pos, usize::try_from(e.largo).ok().filter(|n| *n <= TOPE)?)).filter(|v| v.len() as u64 == e.largo) }),
    }).collect();
    proyecto(&v, &format!("{}/", ruta_segura(r)), p.version.0 >= 4, true, inf, salida);
    Ok(())
}
/// Entrega los archivos de un proyecto exportado y, con su nombre original, los que se convierten.
fn proyecto(v: &[Archivo], base: &str, cuatro: bool, tambien_crudos: bool, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    // Los .remap y .import dicen qué archivo exportado corresponde a cada original.
    let mut origen: BTreeMap<String, String> = BTreeMap::new();
    for e in v.iter().filter(|e| !e.cifrado && e.largo < 1 << 20) {
        let Some(o) = e.ruta.strip_suffix(".remap").or(e.ruta.strip_suffix(".import")) else { continue };
        let t = String::from_utf8_lossy(&(e.leer)().unwrap_or_default()).into_owned();
        for l in t.lines() {
            // path="…" y sus variantes por formato (path.s3tc="…").
            if let Some((k, v)) = l.split_once('=') && (k == "path" || k.starts_with("path.")) {
                origen.insert(limpia(v.trim_matches('"')), limpia(o));
            }
        }
    }
    let mut usados = HashSet::new();
    for tanda in v.chunks(128) {
        let v: Vec<_> = tanda.par_iter().map(|e| {
            if e.cifrado {
                return (vec![], None);
            }
            let ruta = e.ruta.clone();
            let Some(d) = (e.leer)() else { return (vec![], Some(format!("{ruta}: no se pudo leer"))) };
            let o = origen.get(&ruta).cloned();
            let r = protegido(|| convertir(&ruta, o.as_deref(), &d, cuatro));
            let mut v = if tambien_crudos { vec![(ruta.clone(), d)] } else { vec![] };
            match r {
                Ok(c) => {
                    v.splice(0..0, c);
                    (v, None)
                }
                Err(x) => (v, Some(format!("{}: {x}", o.unwrap_or(ruta)))),
            }
        }).collect();
        for (archivos, nota) in v {
            for (n, d) in archivos {
                if usados.insert(n.to_lowercase()) {
                    salida(Extraido { ruta: format!("{base}{n}"), datos: d });
                }
            }
            if let Some(n) = nota {
                inf.nota(format!("{base}{n}"));
            }
        }
    }
}
/// Versión en formato abierto, si la hay, con el nombre que tenía en el proyecto.
fn convertir(ruta: &str, origen: Option<&str>, d: &[u8], cuatro: bool) -> Res<Option<(String, Vec<u8>)>> {
    // Sin original conocido se cambia la extensión del exportado.
    let con = |ext: &str| match origen {
        Some(o) if o.ends_with(ext) => o.to_string(),
        Some(o) => format!("{o}{ext}"),
        None => format!("{}{ext}", ruta.rsplit_once('.').map_or(ruta, |x| x.0)),
    };
    if guion::es(d) {
        return guion::fuente(d).map(|t| Some((con(".gd"), t.into_bytes())));
    }
    if ruta == "project.binary" {
        return escena::proyecto(d, cuatro).map(|t| Some(("project.godot".into(), t.into_bytes())));
    }
    if d.starts_with(b"GDST") || d.starts_with(b"GST2") {
        return textura(d).map(|(e, v)| Some((con(e), v)));
    }
    if escena::es(d) {
        if let Some((e, v)) = musica(d) {
            return Ok(Some((con(e), v)));
        }
        let t = escena::texto(d)?;
        return Ok(Some((con(if t.escena { ".tscn" } else { ".tres" }), t.texto.into_bytes())));
    }
    Ok(None)
}
/// AudioStreamMP3 guarda el archivo original entero en su campo `data`.
fn musica(d: &[u8]) -> Option<(&'static str, Vec<u8>)> {
    let (clase, mut campos) = escena::principal(d).ok()?;
    let k = campos.iter().position(|c| c.0 == "data")?;
    let variante::Var::Enteros(_, v) = campos.swap_remove(k).1 else { return None };
    let v: Vec<u8> = v.into_iter().map(|x| x as u8).collect();
    let num = |n: &str| campos.iter().find(|c| c.0 == n).and_then(|c| match c.1 { variante::Var::Entero(x) => Some(x), _ => None });
    match clase.as_str() {
        "AudioStreamMP3" => Some((".mp3", v)),
        "AudioStreamSample" | "AudioStreamWAV" => {
            let (f, hz) = (num("format").unwrap_or(0), num("mix_rate").unwrap_or(44100) as u32);
            let ch = if campos.iter().any(|c| c.0 == "stereo" && c.1 == variante::Var::Logico(true)) { 2u16 } else { 1 };
            // El formato 2 es IMA ADPCM y el 3 QOA: se dejan como están.
            let bits = match f { 0 => 8u16, 1 => 16, _ => return None };
            // Godot guarda los 8 bits con signo; WAV, sin él.
            let v: Vec<u8> = if bits == 8 { v.iter().map(|x| x ^ 0x80).collect() } else { v };
            let marco = ch * bits / 8;
            let mut w = b"RIFF".to_vec();
            w.extend((36 + v.len() as u32).to_le_bytes());
            w.extend(b"WAVEfmt \x10\0\0\0\x01\0");
            w.extend(ch.to_le_bytes());
            w.extend(hz.to_le_bytes());
            w.extend(hz.saturating_mul(marco as u32).to_le_bytes());
            w.extend(marco.to_le_bytes());
            w.extend(bits.to_le_bytes());
            w.extend(b"data");
            w.extend((v.len() as u32).to_le_bytes());
            w.extend(v);
            Some((".wav", w))
        }
        _ => None,
    }
}
fn incrustada(d: &[u8]) -> Option<&'static str> {
    if d.starts_with(b"\x89PNG") { Some(".png") } else if d.starts_with(b"RIFF") { Some(".webp") } else { None }
}
/// Textura importada: lleva dentro un PNG o WebP, o los píxeles en el formato de la tarjeta.
fn textura(d: &[u8]) -> Res<(&'static str, Vec<u8>)> {
    let mut l = Lector::nuevo(d, false);
    let nueva = l.bytes(4)? == b"GST2";
    let (ancho, alto, formato, datos);
    if nueva {
        l.bytes(32)?;
        let modo = l.u32()?;
        (ancho, alto) = (l.u16()? as usize, l.u16()? as usize);
        l.u32()?;
        formato = l.u32()?;
        match modo {
            0 => datos = d.get(l.i..).unwrap_or_default(),
            1 | 2 => {
                let x = l.bloque()?;
                return Ok((incrustada(x).ok_or("imagen incrustada desconocida")?, x.to_vec()));
            }
            3 => return Err("textura Basis Universal: sin conversión".into()),
            _ => return Err("textura de un tipo desconocido".into()),
        }
    } else {
        let a = l.u16()? as usize;
        l.u16()?;
        let h = l.u16()? as usize;
        l.u16()?;
        l.u32()?;
        let f = l.u32()?;
        // Bits 20 y 21: imagen incrustada con y sin pérdida; van precedidas del número de niveles y del largo.
        if f & (3 << 20) != 0 {
            l.u32()?;
            let x = l.bloque()?;
            // Delante de la imagen hay una marca de cuatro letras.
            let x = x.get(4..).ok_or("imagen incrustada truncada")?;
            return Ok((incrustada(x).ok_or("imagen incrustada desconocida")?, x.to_vec()));
        }
        // El primer tamaño es el de los datos; el segundo, si no es cero, el que se muestra.
        (ancho, alto) = (a, h);
        formato = f & 0xf_ffff;
        datos = d.get(l.i..).unwrap_or_default();
    }
    use Pixel::*;
    let f = match (formato, nueva) {
        (0 | 2, _) => Plano(Canal::U8, &[0]),
        (1, _) => Plano(Canal::U8, &[4, 3]),
        (3, _) => Plano(Canal::U8, &[0, 1]),
        (4, _) => Plano(Canal::U8, &[0, 1, 2]),
        (5, _) => RGBA8,
        (7, true) => RGB565,
        (8, _) => Plano(Canal::F32, &[0]),
        (9, _) => Plano(Canal::F32, &[0, 1]),
        (10, _) => Plano(Canal::F32, &[0, 1, 2]),
        (11, _) => Plano(Canal::F32, &[0, 1, 2, 3]),
        (12, _) => Plano(Canal::F16, &[0]),
        (13, _) => Plano(Canal::F16, &[0, 1]),
        (14, _) => Plano(Canal::F16, &[0, 1, 2]),
        (15, _) => Plano(Canal::F16, &[0, 1, 2, 3]),
        (17, _) => Bc1,
        (18, _) => Bc2,
        (19, _) => Bc3,
        (20, _) => Bc4,
        (21, _) => Bc5,
        (22, _) => Bc7,
        (23, _) => Bc6h { signo: true },
        (24, _) => Bc6h { signo: false },
        (25, true) | (29, false) => Etc1,
        (30, true) | (34, false) => Etc2,
        (31, true) | (35, false) => Etc2A8,
        (32, true) | (36, false) => Etc2A1,
        (n, _) => return Err(format!("formato de imagen {n} sin conversión")),
    };
    Ok((".png", png(ancho, alto, &decodificar(f, ancho, alto, datos)?)?))
}
