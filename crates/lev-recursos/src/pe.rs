//! Recursos de un PE: iconos, cursores, mapas de bits, menús, diálogos, cadenas, aceleradores,
//! versión, manifiesto y mensajes. Se escribe un guion `.rc` que cualquier compilador de
//! recursos acepta, con los binarios en archivos aparte.
use crate::util::*;
use crate::{Clase, Formato, Recurso};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;

pub fn formato(b: &[u8]) -> Option<Formato> {
    (b.starts_with(b"MZ") && directorio(b).is_ok_and(|d| d.is_some())).then_some(("Recursos de PE", Clase::RecursosPe, abrir))
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Id {
    Nombre(String),
    Num(u32),
}
impl Id {
    /// Como se escribe en un `.rc`.
    fn rc(&self) -> String {
        match self {
            Id::Num(n) => n.to_string(),
            // Sin comillas, el compilador lo toma por un nombre; con espacios haría falta entrecomillarlo.
            Id::Nombre(t) if t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') => t.clone(),
            Id::Nombre(t) => texto(t),
        }
    }
    fn ruta(&self) -> String {
        match self {
            Id::Num(n) => n.to_string(),
            Id::Nombre(t) => nombre_seguro(t),
        }
    }
}

/// Secciones: (dirección virtual, tamaño, posición en el archivo).
type Mapa = Vec<(usize, usize, usize)>;
fn a_archivo(m: &Mapa, rva: usize) -> Res<usize> {
    m.iter().find(|s| rva >= s.0 && rva - s.0 < s.1).map(|s| rva - s.0 + s.2).ok_or_else(|| "dirección fuera de las secciones".into())
}
/// Posición de la tabla de recursos, si el PE la tiene.
fn directorio(b: &[u8]) -> Res<Option<(usize, Mapa)>> {
    let pe = lu(b, 60)?;
    if tramo(b, pe, 4)? != b"PE\0\0" {
        return Err("no es un PE".into());
    }
    let dd = pe + 24 + if le16(b, pe + 24)? == 0x20b { 112 } else { 96 };
    let (rva, largo) = (lu(b, dd + 16)?, lu(b, dd + 20)?);
    if rva == 0 || largo == 0 || lu(b, dd - 4)? < 3 {
        return Ok(None);
    }
    let sec = pe + 24 + le16(b, pe + 20)? as usize;
    let m: Mapa = (0..le16(b, pe + 6)? as usize)
        .map(|k| Ok((lu(b, sec + k * 40 + 12)?, lu(b, sec + k * 40 + 16)?, lu(b, sec + k * 40 + 20)?)))
        .collect::<Res<_>>()?;
    Ok(Some((a_archivo(&m, rva)?, m)))
}

type Hojas<'a> = BTreeMap<(Id, Id, u32), &'a [u8]>;

fn hojas<'a>(b: &'a [u8], r: &mut Recurso) -> Res<Hojas<'a>> {
    let (base, mapa) = directorio(b)?.ok_or("no tiene recursos")?;
    let mut v = Hojas::new();
    let mut vistos = HashSet::new();
    let mut pila = vec![(0usize, vec![])];
    while let Some((p, camino)) = pila.pop() {
        if !vistos.insert(p) || vistos.len() > 100_000 {
            r.nota("índice de recursos con ciclos o demasiado grande");
            continue;
        }
        let h = base + p;
        let n = le16(b, h + 12)? as usize + le16(b, h + 14)? as usize;
        for k in 0..n {
            let (id, x) = (lu(b, h + 16 + k * 8)?, lu(b, h + 20 + k * 8)?);
            let id = if id >> 31 == 1 {
                let q = base + (id & 0x7fff_ffff);
                Id::Nombre(utf16le(tramo(b, q + 2, le16(b, q)? as usize * 2)?))
            } else {
                Id::Num(id as u32)
            };
            let mut c: Vec<Id> = camino.clone();
            c.push(id);
            match (x >> 31, c.len()) {
                (1, 1 | 2) => pila.push((x & 0x7fff_ffff, c)),
                (0, 3) => {
                    let e = base + x;
                    let d = a_archivo(&mapa, lu(b, e)?).and_then(|i| tramo(b, i, lu(b, e + 4)?));
                    let idioma = if let Id::Num(n) = c[2] { n } else { 0 };
                    match d {
                        Ok(d) => {
                            v.insert((c[0].clone(), c[1].clone(), idioma), d);
                        }
                        Err(e) => r.nota(format!("recurso {} {}: {e}", c[0].rc(), c[1].rc())),
                    }
                }
                _ => r.nota("índice de recursos con una forma no admitida"),
            }
        }
    }
    Ok(v)
}

/// Literal de cadena de `.rc` en UTF-8 (`#pragma code_page(65001)`).
fn texto(t: &str) -> String {
    let mut s = String::from("\"");
    for c in t.chars() {
        match c {
            '"' => s.push_str("\"\""),
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\r' => s.push_str("\\r"),
            '\t' => s.push_str("\\t"),
            c if c.is_control() && (c as u32) < 256 => _ = write!(s, "\\{:03o}", c as u32),
            c => s.push(c),
        }
    }
    s.push('"');
    s
}

/// Lector secuencial de plantillas, con los campos alineados desde el principio.
struct L<'a> {
    b: &'a [u8],
    i: usize,
}
impl L<'_> {
    fn w(&mut self) -> Res<u16> {
        self.i += 2;
        le16(self.b, self.i - 2)
    }
    fn d(&mut self) -> Res<u32> {
        self.i += 4;
        le32(self.b, self.i - 4)
    }
    fn s(&mut self) -> Res<i16> {
        self.w().map(|x| x as i16)
    }
    /// Texto acabado en cero.
    fn t(&mut self) -> Res<String> {
        let ini = self.i;
        while self.w()? != 0 {}
        Ok(utf16le(&self.b[ini..self.i - 2]))
    }
    /// Texto o, tras 0xffff, un número.
    fn id(&mut self) -> Res<Id> {
        if le16(self.b, self.i)? == 0xffff {
            self.i += 2;
            return self.w().map(|x| Id::Num(x as u32));
        }
        self.t().map(Id::Nombre)
    }
    fn al4(&mut self) {
        self.i = self.i.next_multiple_of(4);
    }
}

const TIPOS: &[(u32, &str)] = &[
    (1, "CURSOR"), (2, "BITMAP"), (3, "ICON"), (4, "MENU"), (5, "DIALOG"), (6, "STRINGTABLE"), (7, "FONTDIR"), (8, "FONT"), (9, "ACCELERATORS"),
    (10, "RCDATA"), (11, "MESSAGETABLE"), (12, "GROUP_CURSOR"), (14, "GROUP_ICON"), (16, "VERSIONINFO"), (17, "DLGINCLUDE"), (19, "PLUGPLAY"),
    (20, "VXD"), (21, "ANICURSOR"), (22, "ANIICON"), (23, "HTML"), (24, "MANIFEST"), (241, "TOOLBAR"),
];

fn abrir(b: &[u8], r: &mut Recurso) -> Res<()> {
    let v = hojas(b, r)?;
    let mut cuenta: BTreeMap<&Id, usize> = BTreeMap::new();
    v.keys().for_each(|k| *cuenta.entry(&k.0).or_default() += 1);
    for (t, n) in cuenta {
        let nombre = match t {
            Id::Num(x) => TIPOS.iter().find(|y| y.0 == *x).map_or(format!("tipo {x}"), |y| y.1.into()),
            Id::Nombre(x) => x.clone(),
        };
        r.meta(nombre, n);
    }
    let mut rc = String::from("#pragma code_page(65001)\n");
    let mut idioma = None;
    let mut usados = HashSet::new();
    for ((tipo, nombre, lengua), d) in &v {
        // Las imágenes sueltas salen dentro de su grupo.
        let es_parte = matches!(tipo, Id::Num(1 | 3));
        let grupo = |r: &Recurso| r.abiertos.len();
        let antes = grupo(r);
        if es_parte {
            continue;
        }
        let t = match tipo {
            Id::Num(2) => mapa_de_bits(d).map(|x| archivo(r, &mut usados, "BITMAP", nombre, *lengua, "bmp", x)),
            Id::Num(4) => menu(d).map(|x| format!("{} {x}", nombre.rc())),
            Id::Num(5) => dialogo(d).map(|x| format!("{} {x}", nombre.rc())),
            Id::Num(6) => cadenas(d, nombre),
            Id::Num(9) => aceleradores(d).map(|x| format!("{} {x}", nombre.rc())),
            Id::Num(n @ (12 | 14)) => icono(&v, d, *n, *lengua).map(|x| {
                let (t, e) = if *n == 14 { ("ICON", "ico") } else { ("CURSOR", "cur") };
                archivo(r, &mut usados, t, nombre, *lengua, e, x)
            }),
            Id::Num(16) => version(d).map(|(x, datos)| {
                datos.into_iter().for_each(|(k, v)| r.meta(k, v));
                format!("{} {x}", nombre.rc())
            }),
            Id::Num(24) => {
                let t = String::from_utf8_lossy(d);
                {
                    let (k, a) = ("nivel de ejecución", "requestedExecutionLevel");
                    if let Some(x) = t.split_once(a).and_then(|x| x.1.split_once("level")).and_then(|x| x.1.split(['"', '\'']).nth(1)) {
                        r.meta(k, x);
                    }
                }
                Ok(archivo(r, &mut usados, "24", nombre, *lengua, "manifest", d.to_vec()))
            }
            _ => {
                if *tipo == Id::Num(11) {
                    match mensajes(d) {
                        Ok(t) => r.abierto(format!("mensajes_{}_{lengua}.txt", nombre.ruta()), t),
                        Err(e) => r.nota(format!("tabla de mensajes {}: {e}", nombre.rc())),
                    }
                }
                Ok(archivo(r, &mut usados, &tipo.rc(), nombre, *lengua, extension(d), d.to_vec()))
            }
        };
        let t = t.unwrap_or_else(|e| {
            // Lo que no se entiende se conserva tal cual, con su tipo numérico.
            r.abiertos.truncate(antes);
            r.nota(format!("recurso {} {}: {e}; se guarda sin interpretar", tipo.rc(), nombre.rc()));
            archivo(r, &mut usados, &tipo.rc(), nombre, *lengua, "bin", d.to_vec())
        });
        if idioma != Some(*lengua) {
            _ = write!(rc, "\nLANGUAGE {}, {}\n", lengua & 0x3ff, lengua >> 10);
            idioma = Some(*lengua);
        }
        rc.push_str(&t);
        rc.push('\n');
    }
    r.abiertos.insert(0, crate::Derivado { ruta: "recursos.rc".into(), datos: rc.into_bytes() });
    Ok(())
}

fn archivo(r: &mut Recurso, usados: &mut HashSet<String>, tipo: &str, nombre: &Id, lengua: u32, ext: &str, d: Vec<u8>) -> String {
    let carpeta = nombre_seguro(tipo.trim_matches('"')).to_lowercase();
    let base = format!("{carpeta}/{}_{lengua}", nombre.ruta());
    let mut ruta = format!("{base}.{ext}");
    let mut k = 1;
    while !usados.insert(ruta.to_lowercase()) {
        k += 1;
        ruta = format!("{base}~{k}.{ext}");
    }
    let linea = format!("{} {tipo} {}", nombre.rc(), texto(&ruta));
    r.abierto(ruta, d);
    linea
}
fn extension(d: &[u8]) -> &'static str {
    let t = d.get(..256.min(d.len())).unwrap_or_default();
    match crate::reconocer(d) {
        Some("PNG") => "png",
        Some("JPEG") => "jpg",
        Some("GIF") => "gif",
        Some("WAV") => "wav",
        Some("AVI") => "avi",
        Some("ICO") => "ico",
        Some("BMP") => "bmp",
        _ if d.starts_with(b"MZ") => "exe",
        _ if d.starts_with(b"PK\x03\x04") => "zip",
        _ if t.starts_with(b"<?xml") || t.starts_with(b"\xef\xbb\xbf<?xml") => "xml",
        _ => "bin",
    }
}

/// Añade la cabecera de archivo que el recurso no lleva.
fn mapa_de_bits(d: &[u8]) -> Res<Vec<u8>> {
    let cab = lu(d, 0)?;
    let (bits, comp, usados) = if cab == 12 { (le16(d, 10)?, 0, 0) } else { (le16(d, 14)?, le32(d, 16)?, lu(d, 32)?) };
    let colores = if usados > 0 { usados } else if bits <= 8 { 1 << bits } else { 0 };
    let mascaras = if cab == 40 && comp == 3 { 12 } else { 0 };
    let ini = 14usize.saturating_add(cab).saturating_add(mascaras).saturating_add(colores.saturating_mul(if cab == 12 { 3 } else { 4 }));
    if ini > d.len() + 14 {
        return Err("mapa de bits dañado".into());
    }
    let mut v = b"BM".to_vec();
    v.extend(((d.len() + 14) as u32).to_le_bytes());
    v.extend([0; 4]);
    v.extend((ini as u32).to_le_bytes());
    v.extend(d);
    Ok(v)
}

/// Reúne un grupo y sus imágenes en un `.ico` o un `.cur`.
fn icono(v: &Hojas, g: &[u8], tipo: u32, lengua: u32) -> Res<Vec<u8>> {
    let n = le16(g, 4)? as usize;
    let parte = Id::Num(tipo - 11);
    let (mut cab, mut datos): (_, Vec<u8>) = (tramo(g, 0, 6)?.to_vec(), vec![]);
    for k in 0..n {
        let e = tramo(g, 6 + k * 14, 14)?;
        let id = Id::Num(le16(e, 12)? as u32);
        // La imagen puede estar en otro idioma que el grupo.
        let d = v
            .get(&(parte.clone(), id.clone(), lengua))
            .or_else(|| v.range((parte.clone(), id.clone(), 0)..=(parte.clone(), id.clone(), u32::MAX)).next().map(|x| x.1))
            .ok_or("falta una de sus imágenes")?;
        let mut x = e[..8].to_vec();
        let d = if tipo == 12 {
            // En los cursores, el tamaño va en 16 bits y el punto activo precede a los datos.
            let (a, h) = (le16(e, 0)?, le16(e, 2)? / 2);
            x = vec![a as u8, h as u8, 0, 0];
            x.extend(tramo(d, 0, 4)?);
            &d[4..]
        } else {
            d
        };
        x.extend((d.len() as u32).to_le_bytes());
        x.extend(((6 + n * 16 + datos.len()) as u32).to_le_bytes());
        cab.extend(x);
        datos.extend(d);
        if datos.len() > 1 << 28 {
            return Err("demasiado grande".into());
        }
    }
    cab.extend(datos);
    Ok(cab)
}

fn cadenas(d: &[u8], bloque: &Id) -> Res<String> {
    let Id::Num(n) = bloque else { return Err("bloque de cadenas con nombre".into()) };
    let base = n.checked_sub(1).ok_or("bloque de cadenas 0")? * 16;
    let mut s = String::from("STRINGTABLE\n{\n");
    let mut i = 0;
    for k in 0..16 {
        let l = le16(d, i)? as usize;
        if l > 0 {
            _ = writeln!(s, "    {}, {}", base + k, texto(&utf16le(tramo(d, i + 2, l * 2)?)));
        }
        i += 2 + l * 2;
    }
    s.push_str("}\n");
    Ok(s)
}

fn aceleradores(d: &[u8]) -> Res<String> {
    let mut s = String::from("ACCELERATORS\n{\n");
    for e in d.as_chunks::<8>().0 {
        let (m, t, id) = (le16(e, 0)?, le16(e, 2)?, le16(e, 4)?);
        _ = write!(s, "    {t}, {id}, {}", if m & 1 != 0 { "VIRTKEY" } else { "ASCII" });
        for (bit, n) in [(2, "NOINVERT"), (4, "SHIFT"), (8, "CONTROL"), (16, "ALT")] {
            if m & bit != 0 {
                _ = write!(s, ", {n}");
            }
        }
        s.push('\n');
        if m & 0x80 != 0 {
            break;
        }
    }
    s.push_str("}\n");
    Ok(s)
}

fn menu(d: &[u8]) -> Res<String> {
    let ex = match le16(d, 0)? {
        0 => false,
        1 => true,
        v => return Err(format!("versión de menú {v}")),
    };
    let mut l = L { b: d, i: 4 + le16(d, 2)? as usize };
    let mut s = String::from(if ex { "MENUEX\n{\n" } else { "MENU\n{\n" });
    // Por cada submenú abierto, si es el último de su nivel.
    let mut abiertos: Vec<bool> = vec![];
    loop {
        let m = "    ".repeat(abiertos.len() + 1);
        let (sub, ultimo);
        if ex {
            let (tipo, estado, id) = (l.d()?, l.d()?, l.d()?);
            let f = l.w()?;
            let t = l.t()?;
            l.al4();
            (sub, ultimo) = (f & 1 != 0, f & 0x80 != 0);
            if sub {
                _ = writeln!(s, "{m}POPUP {}, {id}, 0x{tipo:x}, 0x{estado:x}, {}\n{m}{{", texto(&t), l.d()?);
            } else {
                _ = writeln!(s, "{m}MENUITEM {}, {id}, 0x{tipo:x}, 0x{estado:x}", texto(&t));
            }
        } else {
            let f = l.w()?;
            (sub, ultimo) = (f & 0x10 != 0, f & 0x80 != 0);
            let id = if sub { 0 } else { l.w()? };
            let t = l.t()?;
            let mut op = String::new();
            for (bit, n) in [(1, "GRAYED"), (2, "INACTIVE"), (8, "CHECKED"), (0x20, "MENUBARBREAK"), (0x40, "MENUBREAK"), (0x4000, "HELP")] {
                if f & bit != 0 {
                    _ = write!(op, ", {n}");
                }
            }
            if sub {
                _ = writeln!(s, "{m}POPUP {}{op}\n{m}{{", texto(&t));
            } else if t.is_empty() && id == 0 && f & !0x80 & !0x800 == 0 {
                _ = writeln!(s, "{m}MENUITEM SEPARATOR");
            } else {
                _ = writeln!(s, "{m}MENUITEM {}, {id}{op}", texto(&t));
            }
        }
        if sub {
            if abiertos.len() > 60 {
                return Err("submenús demasiado anidados".into());
            }
            abiertos.push(ultimo);
            continue;
        }
        let mut fin = ultimo;
        while fin {
            let Some(u) = abiertos.pop() else {
                s.push_str("}\n");
                return Ok(s);
            };
            _ = writeln!(s, "{}}}", "    ".repeat(abiertos.len() + 1));
            fin = u;
        }
    }
}

const CONTROLES: [&str; 6] = ["Button", "Edit", "Static", "ListBox", "ScrollBar", "ComboBox"];
const VISIBLE: u32 = 0x1000_0000;
const HIJO: u32 = 0x4000_0000;

fn dialogo(d: &[u8]) -> Res<String> {
    let mut l = L { b: d, i: 0 };
    let ex = le16(d, 0)? == 1 && le16(d, 2)? == 0xffff;
    let mut s = String::new();
    let (ayuda, exs, st);
    if ex {
        l.i = 4;
        (ayuda, exs, st) = (l.d()?, l.d()?, l.d()?);
    } else {
        (st, exs, ayuda) = (l.d()?, l.d()?, 0);
    }
    let n = l.w()?;
    let (x, y, a, h) = (l.s()?, l.s()?, l.s()?, l.s()?);
    _ = write!(s, "{} {x}, {y}, {a}, {h}", if ex { "DIALOGEX" } else { "DIALOG" });
    if ayuda != 0 {
        _ = write!(s, ", {ayuda}");
    }
    s.push('\n');
    let vacio = Id::Nombre(String::new());
    let (menu, clase, titulo) = (l.id()?, l.id()?, l.t()?);
    // CAPTION añadiría WS_CAPTION por su cuenta: STYLE va después y manda.
    if !titulo.is_empty() {
        _ = writeln!(s, "CAPTION {}", texto(&titulo));
    }
    _ = writeln!(s, "STYLE 0x{st:x}\nEXSTYLE 0x{exs:x}");
    if menu != vacio {
        _ = writeln!(s, "MENU {}", menu.rc());
    }
    if clase != vacio {
        _ = writeln!(s, "CLASS {}", if let Id::Nombre(t) = &clase { texto(t) } else { clase.rc() });
    }
    if st & 0x40 != 0 {
        let pt = l.w()?;
        if ex {
            let (peso, x) = (l.w()?, l.w()?);
            _ = writeln!(s, "FONT {pt}, {}, {peso}, {}, {}", texto(&l.t()?), x & 0xff, x >> 8);
        } else {
            _ = writeln!(s, "FONT {pt}, {}", texto(&l.t()?));
        }
    }
    s.push_str("{\n");
    for _ in 0..n {
        l.al4();
        let (ayuda, exs, st);
        if ex {
            (ayuda, exs, st) = (l.d()?, l.d()?, l.d()?);
        } else {
            (st, exs, ayuda) = (l.d()?, l.d()?, 0);
        }
        let (x, y, a, h) = (l.s()?, l.s()?, l.s()?, l.s()?);
        let id = if ex { l.d()? } else { l.w()? as u32 };
        let (clase, titulo) = (l.id()?, l.id()?);
        let extra = l.w()? as usize;
        let datos = tramo(d, l.i, extra)?;
        l.i += extra;
        let clase = match &clase {
            Id::Num(k @ 0x80..=0x85) => texto(CONTROLES[*k as usize - 0x80]),
            Id::Num(k) => k.to_string(),
            Id::Nombre(t) => texto(t),
        };
        let titulo = if let Id::Nombre(t) = &titulo { texto(t) } else { titulo.rc() };
        // CONTROL añade WS_CHILD y WS_VISIBLE si no se niegan. En número: con el nombre haría falta windows.h.
        let mut estilo = format!("0x{st:x}");
        for (bit, n) in [(VISIBLE, "NOT 0x10000000"), (HIJO, "NOT 0x40000000")] {
            if st & bit == 0 {
                _ = write!(estilo, " | {n}");
            }
        }
        _ = write!(s, "    CONTROL {titulo}, {}, {clase}, {estilo}, {x}, {y}, {a}, {h}, 0x{exs:x}", id as i32);
        if ayuda != 0 {
            _ = write!(s, ", {ayuda}");
        }
        if extra > 0 {
            let v: Vec<String> = datos.chunks(2).map(|c| format!("0x{:x}", c.iter().rev().fold(0u32, |a, x| a << 8 | *x as u32))).collect();
            _ = write!(s, "\n    {{ {} }}", v.join(", "));
        }
        s.push('\n');
    }
    s.push_str("}\n");
    Ok(s)
}

/// Nodo de VS_VERSIONINFO: (clave, tipo, valor, posición de los hijos, fin).
fn nodo(d: &[u8], i: usize) -> Res<(String, u16, &[u8], usize, usize)> {
    let (largo, n, tipo) = (le16(d, i)? as usize, le16(d, i + 2)? as usize, le16(d, i + 4)?);
    let mut l = L { b: d, i: i + 6 };
    let k = l.t()?;
    l.al4();
    let fin = i + largo.max(6);
    if fin > d.len() {
        return Err("información de versión truncada".into());
    }
    // En los textos, el largo del valor va en caracteres; algún compilador lo pone en bytes.
    let n = (if tipo == 1 { n * 2 } else { n }).min(fin.saturating_sub(l.i));
    let v = tramo(d, l.i, n)?;
    Ok((k, tipo, v, (l.i + n).next_multiple_of(4), fin))
}
fn hijos(d: &[u8], mut i: usize, fin: usize) -> Vec<(String, u16, &[u8], usize, usize)> {
    let mut v = vec![];
    while i + 6 <= fin {
        let Ok(x) = nodo(d, i) else { break };
        i = x.4.next_multiple_of(4);
        v.push(x);
    }
    v
}
fn version(d: &[u8]) -> Res<(String, Vec<(String, String)>)> {
    let (k, _, v, i, fin) = nodo(d, 0)?;
    if k != "VS_VERSION_INFO" || le32(v, 0)? != 0xfeef_04bd {
        return Err("información de versión dañada".into());
    }
    let mut datos = vec![];
    let cuatro = |i: usize, s: &str| -> Res<String> {
        let (a, b) = (le32(v, i)?, le32(v, i + 4)?);
        Ok(format!("{}{s}{}{s}{}{s}{}", a >> 16, a & 0xffff, b >> 16, b & 0xffff))
    };
    datos.push(("versión del archivo".into(), cuatro(8, ".")?));
    datos.push(("versión del producto".into(), cuatro(16, ".")?));
    let mut s = format!("VERSIONINFO\nFILEVERSION {}\nPRODUCTVERSION {}\n", cuatro(8, ",")?, cuatro(16, ",")?);
    for (n, p) in [("FILEFLAGSMASK", 24), ("FILEFLAGS", 28), ("FILEOS", 32), ("FILETYPE", 36), ("FILESUBTYPE", 40)] {
        _ = writeln!(s, "{n} 0x{:x}", le32(v, p)?);
    }
    s.push_str("{\n");
    for (k, _, _, i, fin) in hijos(d, i, fin) {
        _ = writeln!(s, "    BLOCK {}\n    {{", texto(&k));
        for (k2, _, v2, i, fin) in hijos(d, i, fin) {
            if k == "VarFileInfo" {
                let n: Vec<String> = v2.as_chunks::<2>().0.iter().map(|c| format!("0x{:x}", u16::from_le_bytes([c[0], c[1]]))).collect();
                _ = writeln!(s, "        VALUE {}, {}", texto(&k2), n.join(", "));
                continue;
            }
            _ = writeln!(s, "        BLOCK {}\n        {{", texto(&k2));
            for (k3, _, v3, _, _) in hijos(d, i, fin) {
                let t = utf16le(v3);
                let t = t.trim_end_matches('\0');
                _ = writeln!(s, "            VALUE {}, {}", texto(&k3), texto(t));
                datos.push((k3, t.to_string()));
            }
            s.push_str("        }\n");
        }
        s.push_str("    }\n");
    }
    s.push_str("}\n");
    Ok((s, datos))
}

fn mensajes(d: &[u8]) -> Res<String> {
    let mut s = String::new();
    for k in 0..lu(d, 0)? {
        let (a, z, mut p) = (le32(d, 4 + k * 12)?, le32(d, 8 + k * 12)?, lu(d, 12 + k * 12)?);
        for id in a..=z {
            let (n, uni) = (le16(d, p)? as usize, le16(d, p + 2)? & 1 != 0);
            let t = tramo(d, p + 4, n.checked_sub(4).ok_or("entrada vacía")?)?;
            let t = if uni { utf16le(t) } else { String::from_utf8_lossy(t).into_owned() };
            _ = writeln!(s, "0x{id:08x}: {}", t.trim_end_matches(['\0', '\r', '\n']));
            p += n;
        }
    }
    Ok(s)
}
