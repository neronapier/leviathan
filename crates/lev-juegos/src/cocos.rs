//! Cocos2d-x, Cocos2d-js y Cocos Creator: guiones de Lua y JavaScript, texturas y hojas de sprites.
use lev_paquetes::clave::{FALTA, NO_SE_SABE, Pega, xxtea};
use std::sync::atomic::{AtomicUsize, Ordering};
use crate::util::*;
use crate::{Arbol, Extraido, Informe, catalogo, guiones};
use lev_recursos::textura::{BGRA8, Canal, Pixel, RGB565, RGBA8, decodificar};
use rayon::prelude::*;
use serde_json::{Map, Value};
use std::collections::BTreeMap;

fn ext(r: &str) -> String {
    r.rsplit('/').next().unwrap_or(r).rsplit_once('.').map_or(String::new(), |x| x.1.to_lowercase())
}
/// Versión que el motor lleva escrita en su biblioteca. `None` si no es suya.
pub fn biblioteca(b: &[u8]) -> Option<String> {
    let mut mia = memchr::memmem::find(b, b"cocos2d").is_some() && memchr::memmem::find(b, b"cocos/").or(memchr::memmem::find(b, b"cocos2d-x")).is_some();
    let mut v = String::new();
    for i in memchr::memmem::find_iter(b, b"ocos2d-x").take(200) {
        let r = &b[i + 8..(i + 40).min(b.len())];
        let r = r.strip_prefix(b"-").or(r.strip_prefix(b" ")).unwrap_or(r);
        let t: String = r.iter().take_while(|c| c.is_ascii_digit() || **c == b'.').map(|c| *c as char).collect();
        if t.contains('.') && t.starts_with(|c: char| c.is_ascii_digit()) {
            v = t.trim_end_matches('.').into();
            mia = true;
            break;
        }
    }
    mia.then_some(v)
}
/// Configuración que identifica un juego en JavaScript: variante y versión.
pub fn configuracion(h: &str, b: &[u8]) -> Option<(&'static str, String)> {
    let t = std::str::from_utf8(&b[..b.len().min(4 << 20)]).unwrap_or_default();
    if h.starts_with("settings") && h.ends_with(".js") && t.contains("_CCSettings") {
        return Some(("Cocos Creator", "2".into()));
    }
    if h.starts_with("settings") && h.ends_with(".json") && t.contains("\"CocosEngine\"") {
        let v: Value = serde_json::from_str(t).ok()?;
        return Some(("Cocos Creator", v["CocosEngine"].as_str()?.chars().take(20).collect()));
    }
    if h == "project.json" && t.contains("\"jsList\"") {
        return Some(("Cocos2d-js", String::new()));
    }
    None
}
pub fn ccz(b: &[u8]) -> bool {
    b.starts_with(b"CCZ!") || b.starts_with(b"CCZp")
}
fn abre_ccz(b: &[u8]) -> Res<Vec<u8>> {
    if b.starts_with(b"CCZp") {
        return Err("textura cifrada con la clave del juego: no se abre".into());
    }
    let metodo = u16::from_be_bytes([*b.get(4).ok_or("truncado")?, *b.get(5).ok_or("truncado")?]);
    let largo = u32::from_be_bytes(tramo(b, 12, 4)?.try_into().map_err(|_| "truncado")?) as usize;
    if metodo != 0 || largo > 512 << 20 {
        return Err(format!("compresión {metodo} sin soporte"));
    }
    zlib(&b[16..], largo)
}
/// PVR de la versión 2, que aún usan muchos juegos.
fn pvr2(b: &[u8]) -> Res<(usize, usize, Vec<u8>)> {
    let n = |i: usize| le32(b, i).map(|x| x as usize);
    let (cab, alto, ancho, tipo) = (n(0)?, n(4)?, n(8)?, n(16)? & 0xff);
    let f = match tipo {
        0x10 => Pixel::P16([(12, 4), (8, 4), (4, 4), (0, 4)]),
        0x11 => Pixel::P16([(11, 5), (6, 5), (1, 5), (0, 1)]),
        0x12 => RGBA8,
        0x13 => RGB565,
        0x14 => Pixel::P16([(10, 5), (5, 5), (0, 5), (0, 0)]),
        0x15 => Pixel::Plano(Canal::U8, &[0, 1, 2]),
        0x16 => Pixel::Plano(Canal::U8, &[4]),
        0x17 => Pixel::Plano(Canal::U8, &[4, 3]),
        0x18 | 0x0c => Pixel::Pvrtc2,
        0x19 | 0x0d => Pixel::Pvrtc4,
        0x1a => BGRA8,
        0x1b => Pixel::Plano(Canal::U8, &[3]),
        t => return Err(format!("PVR de tipo {t:#x} sin soporte")),
    };
    if !(1..=16384).contains(&ancho) || !(1..=16384).contains(&alto) {
        return Err("PVR de tamaño imposible".into());
    }
    let d = tramo(b, cab, f.tamano(ancho, alto)?)?;
    Ok((ancho, alto, decodificar(f, ancho, alto, d)?))
}
type Imagen = (usize, usize, Vec<u8>);
fn imagen(b: &[u8]) -> Res<Imagen> {
    let dentro;
    let mut b = b;
    if ccz(b) {
        dentro = abre_ccz(b)?;
        b = &dentro;
    } else if b.starts_with(&[0x1f, 0x8b]) {
        dentro = leer_max(flate2::read::GzDecoder::new(b), 512 << 20)?;
        b = &dentro;
    }
    if b.get(44..48) == Some(b"PVR!") {
        return pvr2(b);
    }
    let propia;
    if !b.starts_with(b"\x89PNG") {
        let r = lev_recursos::interpretar(b)?;
        propia = r.abiertos.into_iter().find(|d| d.datos.starts_with(b"\x89PNG")).ok_or("imagen sin conversión")?.datos;
        b = &propia;
    }
    let mut l = image::ImageReader::with_format(std::io::Cursor::new(b), image::ImageFormat::Png);
    let mut max = image::Limits::default();
    (max.max_image_width, max.max_image_height) = (Some(16384), Some(16384));
    l.limits(max);
    let i = l.decode().map_err(|e| e.to_string())?.into_rgba8();
    Ok((i.width() as usize, i.height() as usize, i.into_raw()))
}

/// Lista de propiedades en XML, con lo que usan las hojas de sprites.
fn plist(t: &str) -> Res<Value> {
    let mut pila: Vec<(Value, Option<String>)> = vec![];
    let mut r = &t[t.find("<plist").ok_or("no es una lista de propiedades")?..];
    let limpia = |s: &str| s.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", "\"").replace("&apos;", "'").replace("&amp;", "&");
    while let Some(i) = r.find('<') {
        let f = i + r[i..].find('>').ok_or("etiqueta sin cerrar")?;
        let e = r[i + 1..f].trim();
        r = &r[f + 1..];
        let mut hasta = || -> String { let n = r.find('<').unwrap_or(r.len()); let s = limpia(&r[..n]); r = &r[n..]; s };
        let v = match e {
            "dict" => { pila.push((Value::Object(Map::new()), None)); None }
            "array" => { pila.push((Value::Array(vec![]), None)); None }
            "/dict" | "/array" => Some(pila.pop().ok_or("etiquetas mal cerradas")?.0),
            "dict/" => Some(Value::Object(Map::new())),
            "array/" => Some(Value::Array(vec![])),
            "true/" | "false/" => Some(Value::Bool(e == "true/")),
            "string/" => Some("".into()),
            "string" => Some(hasta().into()),
            "integer" | "real" => Some(hasta().trim().parse::<f64>().map_or(Value::Null, Value::from)),
            "key" => { let k = hasta(); pila.last_mut().ok_or("clave suelta")?.1 = Some(k); None }
            _ => None,
        };
        if pila.len() > 64 {
            return Err("demasiado anidada".into());
        }
        let Some(v) = v else { continue };
        match pila.last_mut() {
            None => return Ok(v),
            Some((Value::Object(m), k)) => { m.insert(k.take().ok_or("valor sin clave")?, v); }
            Some((Value::Array(l), _)) => l.push(v),
            _ => {}
        }
    }
    Err("lista de propiedades truncada".into())
}
/// Los números de textos como `{{2,3},{40,50}}`.
fn numeros(v: &Value) -> Vec<f64> {
    v.as_str().unwrap_or("").split(|c: char| !(c.is_ascii_digit() || ".-+e".contains(c))).filter_map(|x| x.parse().ok()).collect()
}
struct Cuadro {
    nombre: String,
    x: usize,
    y: usize,
    ancho: usize,
    alto: usize,
    girado: bool,
    /// Dibujo original antes de quitarle los bordes vacíos.
    lienzo: (usize, usize),
    margen: (usize, usize),
}
fn cuadros(p: &Value) -> Vec<Cuadro> {
    let Some(m) = p["frames"].as_object() else { return vec![] };
    m.iter().filter_map(|(k, f)| {
        let real = |n: &str| f[n].as_f64();
        let (r, girado, despl, lienzo) = if let Some(x) = real("x") {
            (vec![x, real("y")?, real("width")?, real("height")?], false, vec![real("offsetX").unwrap_or(0.0), real("offsetY").unwrap_or(0.0)], vec![real("originalWidth")?.abs(), real("originalHeight")?.abs()])
        } else {
            let de = |a: &str, b: &str| if f[a].is_string() { numeros(&f[a]) } else { numeros(&f[b]) };
            (de("frame", "textureRect"), f["rotated"].as_bool().or(f["textureRotated"].as_bool()).unwrap_or(false), de("offset", "spriteOffset"), de("sourceSize", "spriteSourceSize"))
        };
        let [x, y, w, h] = r[..] else { return None };
        let u = |n: f64| (0.0..=16384.0).contains(&n).then_some(n as usize);
        let (x, y, ancho, alto) = (u(x)?, u(y)?, u(w)?, u(h)?);
        let mut c = Cuadro { nombre: k.clone(), x, y, ancho, alto, girado, lienzo: (ancho, alto), margen: (0, 0) };
        if let ([dx, dy], [w0, h0]) = (&despl[..], &lienzo[..]) && let (Some(w0), Some(h0)) = (u(*w0), u(*h0)) {
            let (a, b) = ((w0 as f64 - w) / 2.0 + dx, (h0 as f64 - h) / 2.0 - dy);
            if a >= 0.0 && b >= 0.0 && a as usize + ancho <= w0 && b as usize + alto <= h0 {
                (c.lienzo, c.margen) = ((w0, h0), (a as usize, b as usize));
            }
        }
        (ancho > 0 && alto > 0).then_some(c)
    }).collect()
}
fn recorta((ancho, alto, d): &Imagen, c: &Cuadro) -> Res<Vec<u8>> {
    let (w, h) = if c.girado { (c.alto, c.ancho) } else { (c.ancho, c.alto) };
    if c.x + w > *ancho || c.y + h > *alto {
        return Err(format!("{}: fuera de la hoja", c.nombre));
    }
    let mut o = vec![0; c.lienzo.0 * c.lienzo.1 * 4];
    for y in 0..c.alto {
        for x in 0..c.ancho {
            // Girado un cuarto de vuelta a la derecha.
            let (i, j) = if c.girado { (c.x + c.alto - 1 - y, c.y + x) } else { (c.x + x, c.y + y) };
            let (a, b) = ((j * ancho + i) * 4, ((c.margen.1 + y) * c.lienzo.0 + c.margen.0 + x) * 4);
            o[b..b + 4].copy_from_slice(&d[a..a + 4]);
        }
    }
    png(c.lienzo.0, c.lienzo.1, &o)
}
/// Sprites de una hoja descrita por un `.plist`.
fn hoja(a: &dyn Arbol, r: &str, inf: &mut Informe) -> Vec<Extraido> {
    let Some(b) = a.leer(r).filter(|b| b.len() < 64 << 20 && memchr::memmem::find(b, b"<key>frames</key>").is_some()) else { return vec![] };
    let hecho = protegido(|| {
        let p = plist(&String::from_utf8_lossy(&b))?;
        let cs = cuadros(&p);
        if cs.is_empty() {
            return Ok((vec![], vec![]));
        }
        let (madre, base) = r.rsplit_once('/').map_or(("", r), |x| (x.0, x.1));
        let tronco = base.rsplit_once('.').map_or(base, |x| x.0);
        let m = &p["metadata"];
        let mut nombres: Vec<String> = [&m["realTextureFileName"], &m["textureFileName"], &m["target"]["name"]].iter().filter_map(|x| x.as_str()).map(|x| x.rsplit(['/', '\\']).next().unwrap_or(x).to_string()).collect();
        nombres.extend(["png", "pvr.ccz", "pvr.gz", "pvr", "webp", "jpg", "pkm"].map(|e| format!("{tronco}.{e}")));
        let img = nombres.iter().find_map(|n| a.leer(&if madre.is_empty() { n.clone() } else { format!("{madre}/{n}") })).ok_or("no está la imagen de la hoja")?;
        let img = imagen(&img)?;
        // El tamaño original de cada sprite lo declara el archivo: la suma tiene que ser creíble.
        let suma: usize = cs.iter().map(|c| c.lienzo.0 * c.lienzo.1).sum();
        if cs.len() > 20_000 || suma > 1 << 28 {
            return Err("la hoja declara demasiados sprites o demasiado grandes".into());
        }
        let dir = ruta_segura(r);
        let dir = dir.strip_suffix(".plist").unwrap_or(&dir);
        let mut fallos = vec![];
        let v = cs.iter().filter_map(|c| match recorta(&img, c) {
            Ok(datos) => {
                let n = ruta_segura(&c.nombre);
                Some(Extraido { ruta: format!("{dir}.sprites/{}{}", n, if n.ends_with(".png") { "" } else { ".png" }), datos })
            }
            Err(e) => { fallos.push(e); None }
        }).collect();
        Ok((v, fallos))
    });
    match hecho {
        Ok((v, f)) => {
            f.into_iter().take(5).for_each(|e| inf.nota(format!("{r}: {e}")));
            v
        }
        Err(e) => {
            inf.nota(format!("{r}: {e}"));
            vec![]
        }
    }
}

/// Nombres de los recursos de Cocos Creator: su índice los relaciona con los archivos.
fn indice_creator(r: &str, b: &[u8]) -> Option<Vec<Extraido>> {
    let v: Value = serde_json::from_slice(b).ok()?;
    let (u, p) = (v["uuids"].as_array()?, v["paths"].as_object()?);
    let tipos = v["types"].as_array();
    let mut t = String::from("identificador,ruta,tipo\n");
    for (i, x) in p {
        let id = u.get(i.parse::<usize>().ok()?)?.as_str()?;
        let tipo = match &x[1] { Value::Number(n) => tipos.and_then(|t| t.get(n.as_u64()? as usize)).and_then(|t| t.as_str()).unwrap_or(""), Value::String(s) => s, _ => "" };
        t += &format!("{},{},{}\n", csv(&largo(id)), csv(x[0].as_str()?), csv(tipo));
    }
    Some(vec![Extraido { ruta: format!("{}.recursos.csv", ruta_segura(r)), datos: t.into_bytes() }])
}
/// Identificador completo desde su forma abreviada en base 64.
fn largo(c: &str) -> String {
    const B: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let (c, cola) = c.split_once('@').map_or((c, String::new()), |x| (x.0, format!("@{}", x.1)));
    if c.len() != 22 || !c.is_ascii() {
        return format!("{c}{cola}");
    }
    let mut h = c[..2].to_string();
    let v: Option<Vec<usize>> = c[2..].bytes().map(|x| B.iter().position(|y| *y == x)).collect();
    let Some(v) = v else { return format!("{c}{cola}") };
    v.chunks(2).for_each(|p| h += &format!("{:03x}", p[0] << 6 | p[1]));
    format!("{}-{}-{}-{}-{}{cola}", &h[..8], &h[8..12], &h[12..16], &h[16..20], &h[20..])
}
fn cifrado(b: &[u8]) -> bool {
    let b = &b[..b.len().min(1 << 16)];
    let mut n = [0usize; 256];
    b.iter().for_each(|x| n[*x as usize] += 1);
    let e: f64 = n.iter().filter(|x| **x > 0).map(|x| { let p = *x as f64 / b.len() as f64; -p * p.log2() }).sum();
    b.len() >= 64 && e > (b.len() as f64).log2().min(8.0) * 0.93
}
/// Letras con las que el juego marca sus archivos cifrados.
fn firma(b: &[u8]) -> String {
    let t: String = b.iter().take(32).take_while(|c| c.is_ascii_graphic()).map(|c| *c as char).collect();
    if t.len() >= 4 { t } else { String::new() }
}

/// Un guion cifrado con XXTEA, con la clave del usuario. Delante lleva la marca del juego, que no se sabe dónde acaba: el
/// largo que va dentro dice si se ha acertado.
fn descifra(clave: &[u8], b: &[u8]) -> Option<Vec<u8>> {
    let d = std::iter::once(firma(b).len()).chain(0..=32).filter_map(|i| b.get(i..)).find_map(|b| xxtea(clave, b))?;
    // Cocos Creator los comprime antes.
    if d.starts_with(&[0x1f, 0x8b]) { leer_max(flate2::read::GzDecoder::new(&d[..]), TOPE).ok() } else { Some(d) }
}
/// Los módulos de un paquete de Cocos Creator, ya con sangría: cada uno es `nombre: [function(…) { … }, {…}]`.
fn separa(t: &str) -> Vec<(String, String)> {
    if !t.starts_with("window.__require = function") {
        return vec![];
    }
    let mut v: Vec<(String, String)> = vec![];
    let mut dentro = false;
    for l in t.lines() {
        if let Some((n, r)) = l.strip_prefix("  ").filter(|l| !l.starts_with(' ')).and_then(|l| l.split_once(": [function(")) && let Some(a) = r.strip_suffix(") {") {
            let a: Vec<&str> = a.split(", ").collect();
            let papeles: Vec<String> = a.iter().zip(["require", "module", "exports"]).map(|(a, b)| format!("{a} = {b}")).collect();
            v.push((n.trim_matches('"').into(), format!("// {}\n", papeles.join(", "))));
            dentro = true;
        } else if dentro && l.starts_with("  }") {
            dentro = false;
        } else if dentro && let Some(x) = v.last_mut() {
            x.1 += l.strip_prefix("    ").unwrap_or(l);
            x.1.push('\n');
        }
    }
    v
}

enum Guion {
    Hecho(Vec<Extraido>),
    Cifrado(String),
    Maquina,
    Nada,
}
fn guion(r: &str, b: &[u8], inf: &mut Informe) -> Guion {
    let e = ext(r);
    if guiones::es_lua(b) {
        return Guion::Hecho(guiones::lua(r, b, inf));
    }
    let lua = matches!(&*e, "lua" | "luac" | "lua64" | "luac64");
    let texto = std::str::from_utf8(b).is_ok_and(|t| !t.contains('\0'));
    match &*e {
        _ if lua && texto => Guion::Hecho(guiones::lua(r, b, inf)),
        "js" if texto => {
            let mut v = guiones::javascript(r, b, inf);
            if let [x] = &v[..] {
                let base = x.ruta.strip_suffix(".js").unwrap_or(&x.ruta).to_string();
                let m = separa(&String::from_utf8_lossy(&x.datos));
                v.extend(m.into_iter().map(|(n, t)| Extraido { ruta: format!("{base}.modulos/{}.js", ruta_segura(&n)), datos: t.into_bytes() }));
            }
            Guion::Hecho(v)
        }
        "js" | "jsc" | "lua" | "luac" | "lua64" | "luac64" if cifrado(b) => Guion::Cifrado(firma(b)),
        "jsc" => Guion::Maquina,
        _ if lua && !b.is_empty() => Guion::Cifrado(firma(b)),
        _ => Guion::Nada,
    }
}
/// El propio motor en JavaScript es público y no se repite.
fn del_motor(r: &str) -> bool {
    let h = r.rsplit('/').next().unwrap_or(r);
    r.contains("jsb-adapter/") || r.contains("cocos-js/") || h.starts_with("cocos2d-js") || h.starts_with("cocos2d-jsb") || r.contains("frameworks/cocos2d-html5/") || r.contains("script/debugger/") || (r.contains("script/") && h.starts_with("jsb_")) || h.starts_with("physics") && h.ends_with(".js") && r.contains("src/")
}

pub fn extraer(a: &dyn Arbol, inf: &mut Informe, salida: &mut dyn FnMut(Extraido)) {
    if !crate::detectar(a).iter().any(|d| d.motor == crate::Motor::Cocos) {
        return;
    }
    // En un APK, el resto son archivos de Android.
    let mios: Vec<&String> = a.rutas().iter().filter(|r| !r.starts_with("META-INF/") && !r.starts_with("res/") && !r.starts_with("lib/") && !matches!(&*ext(r), "dex" | "so" | "arsc" | "dll" | "exe") && *r != "AndroidManifest.xml").collect();
    let (mut cifrados, mut maquina, mut motor) = (BTreeMap::<String, Vec<String>>::new(), vec![], 0);
    let mut resto = vec![];
    let abiertos = AtomicUsize::new(0);
    for g in mios.chunks(64) {
        let h: Vec<_> = g.par_iter().map(|r| {
            let mut i = Informe::default();
            let e = ext(r);
            if e == "js" && del_motor(r) {
                return (Err(true), i);
            }
            let codigo = matches!(&*e, "js" | "jsc" | "lua" | "luac" | "lua64" | "luac64") || guiones::es_lua(&a.trozo(r, 0, 4));
            if !codigo {
                return (Err(false), i);
            }
            let mut x = a.leer(r).map_or(Guion::Nada, |b| protegido(|| Ok(guion(r, &b, &mut i))).unwrap_or(Guion::Nada));
            if let (Guion::Cifrado(_), Some(k)) = (&x, a.clave()) && let Some(d) = a.leer(r).and_then(|b| descifra(k.bytes(), &b)) {
                // Lo que Creator guarda como .jsc cifrado es JavaScript.
                let r = match r.strip_suffix(".jsc") { Some(t) if std::str::from_utf8(&d).is_ok() => format!("{t}.js"), _ => r.to_string() };
                x = match protegido(|| Ok(guion(&r, &d, &mut i))).unwrap_or(Guion::Nada) {
                    Guion::Nada | Guion::Cifrado(_) => Guion::Hecho(vec![Extraido { ruta: ruta_segura(&r), datos: d }]),
                    x => x,
                };
                abiertos.fetch_add(1, Ordering::Relaxed);
            }
            (Ok(x), i)
        }).collect();
        for (r, (x, i)) in g.iter().zip(h) {
            i.notas.into_iter().for_each(|n| inf.nota(n));
            match x {
                Ok(Guion::Hecho(v)) => v.into_iter().for_each(&mut *salida),
                Ok(Guion::Cifrado(f)) => cifrados.entry(f).or_default().push(r.to_string()),
                Ok(Guion::Maquina) => maquina.push(r.to_string()),
                Ok(Guion::Nada) => inf.nota(format!("{r}: no se reconoce como guion")),
                Err(true) => motor += 1,
                Err(false) => resto.push(*r),
            }
        }
    }
    for (f, v) in &cifrados {
        let marca = if f.is_empty() { String::new() } else { format!(", con la firma «{f}»") };
        let e = match (a.clave(), abiertos.load(Ordering::Relaxed)) {
            (None, _) => FALTA,
            (_, 0) => NO_SE_SABE,
            _ => "no se abren con la clave que sí abre los demás: están dañados o llevan otra",
        };
        inf.pega(Pega::de(e));
        inf.nota(format!("{} guiones cifrados con la clave del juego (normalmente XXTEA){marca}: {e}; por ejemplo, {}", v.len(), v[0]));
    }
    if let Some(r) = maquina.first() {
        inf.nota(format!("{} guiones .jsc compilados para el motor de JavaScript del juego, sin decompilador: por ejemplo, {r}", maquina.len()));
    }
    if motor > 0 {
        inf.nota(format!("{motor} archivos de JavaScript son del propio motor, que es público, y no se repiten"));
    }
    // Paquetes de módulos de Quick-Cocos2d-x, índices de Creator, hojas y texturas.
    let mut raras: BTreeMap<String, Vec<&String>> = BTreeMap::new();
    for g in resto.chunks(32) {
        let h: Vec<_> = g.par_iter().map(|r| {
            let mut i = Informe::default();
            let c = a.trozo(r, 0, 64);
            let e = ext(r);
            let mut v = vec![];
            let mut rara = false;
            if c.starts_with(b"PK\x03\x04") {
                v = modulos(a, r, &mut i);
            } else if e == "plist" {
                v = hoja(a, r, &mut i);
            } else if e == "json" && r.rsplit('/').next().is_some_and(|h| h.starts_with("config")) {
                v = a.leer(r).and_then(|b| indice_creator(r, &b)).unwrap_or_default();
            } else if ccz(&c) || c.get(44..48) == Some(b"PVR!") || c.starts_with(&[0x1f, 0x8b]) && r.contains(".pvr") {
                match a.leer(r).ok_or_else(|| "no se pudo leer".to_string()).and_then(|b| protegido(|| { let (w, h, d) = imagen(&b)?; png(w, h, &d) })) {
                    Ok(datos) => v.push(Extraido { ruta: format!("{}.png", ruta_segura(r)), datos }),
                    Err(x) => i.nota(format!("{r}: {x}")),
                }
            } else if matches!(&*e, "png" | "jpg" | "jpeg") && lev_recursos::reconocer(&a.trozo(r, 0, 4096)).is_none() {
                rara = cifrado(&a.trozo(r, 0, 1 << 16));
            }
            (v, i, rara.then(|| firma(&c)))
        }).collect();
        for (r, (v, i, f)) in g.iter().zip(h) {
            v.into_iter().for_each(&mut *salida);
            i.notas.into_iter().for_each(|n| inf.nota(n));
            if let Some(f) = f {
                raras.entry(f).or_default().push(r);
            }
        }
    }
    for (f, v) in raras {
        inf.nota(format!("{} imágenes cifradas{}: no se abren; por ejemplo, {}", v.len(), if f.is_empty() { String::new() } else { format!(", con la firma «{f}»") }, v[0]));
    }
    catalogo::catalogar(a, "", &resto, &|r, c| {
        Some(match c {
            _ if c.starts_with(b"CCZp") => "Textura CCZ cifrada".into(),
            _ if ccz(c) => "Textura CCZ".into(),
            _ if c.get(44..48) == Some(b"PVR!") => "PVR 2".into(),
            _ if ext(r) == "csb" => "Escena de Cocos Studio (sin conversión)".into(),
            _ if ext(r) == "ccbi" => "Escena de CocosBuilder (sin conversión)".into(),
            _ if ext(r) == "plist" => "Lista de propiedades".into(),
            _ => return None,
        })
    }, inf, salida);
}
/// ZIP con guiones: cada entrada es un módulo de Lua, con su nombre separado por puntos.
fn modulos(a: &dyn Arbol, r: &str, inf: &mut Informe) -> Vec<Extraido> {
    let Some(b) = a.leer(r) else { return vec![] };
    let x = match protegido(|| lev_paquetes::abrir(&b)) {
        Ok(x) => x,
        Err(e) => {
            inf.nota(format!("{r}: {e}"));
            return vec![];
        }
    };
    let base = r.strip_suffix(".zip").unwrap_or(r);
    x.into_iter().flat_map(|e| {
        let ruta = format!("{base}/{}", e.ruta);
        if guiones::es_lua(&e.datos) {
            return guiones::lua(&if ext(&ruta).starts_with("lua") { ruta } else { format!("{base}/{}.lua", e.ruta.replace('.', "/")) }, &e.datos, inf);
        }
        match guion(&ruta, &e.datos, inf) {
            Guion::Hecho(v) => v,
            _ => vec![Extraido { ruta: ruta_segura(&ruta), datos: e.datos }],
        }
    }).collect()
}
