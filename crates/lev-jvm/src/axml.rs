//! XML binario de Android (AXML) a texto.

use std::collections::HashMap;

const MAX_SALIDA: usize = 64 << 20;
const MAX_NIVEL: usize = 64;

struct Lee<'a>(&'a [u8]);

impl<'a> Lee<'a> {
    fn u8(&self, p: usize) -> Result<u8, String> {
        self.0.get(p).copied().ok_or_else(|| "XML binario truncado".into())
    }
    fn u16(&self, p: usize) -> Result<u16, String> {
        Ok(u16::from_le_bytes([self.u8(p)?, self.u8(p.saturating_add(1))?]))
    }
    fn u32(&self, p: usize) -> Result<u32, String> {
        Ok(self.u16(p)? as u32 | (self.u16(p.saturating_add(2))? as u32) << 16)
    }
    fn tramo(&self, p: usize, n: usize) -> Result<&'a [u8], String> {
        p.checked_add(n).and_then(|f| self.0.get(p..f)).ok_or_else(|| "XML binario truncado".into())
    }
}

/// Tabla de cadenas; cada una se lee al pedirla.
#[derive(Default)]
struct Cadenas<'a> {
    b: &'a [u8],
    n: usize,
    utf8: bool,
    indice: usize,
    datos: usize,
}

impl<'a> Cadenas<'a> {
    fn leer(b: &'a [u8], cab: usize) -> Result<Self, String> {
        let l = Lee(b);
        Ok(Cadenas { b, n: l.u32(8)? as usize, utf8: l.u32(16)? & 0x100 != 0, indice: cab, datos: l.u32(20)? as usize })
    }

    fn dame(&self, i: u32) -> Result<String, String> {
        let l = Lee(self.b);
        if i as usize >= self.n {
            return Err(format!("cadena {i} inexistente"));
        }
        let mut p = self.datos.saturating_add(l.u32(self.indice.saturating_add(i as usize * 4))? as usize);
        if self.utf8 {
            // Longitud en UTF-16 y luego en bytes.
            let mut n = 0;
            for _ in 0..2 {
                n = l.u8(p)? as usize;
                p += 1;
                if n & 0x80 != 0 {
                    n = (n & 0x7f) << 8 | l.u8(p)? as usize;
                    p += 1;
                }
            }
            return Ok(String::from_utf8_lossy(l.tramo(p, n)?).into_owned());
        }
        let mut n = l.u16(p)? as usize;
        p += 2;
        if n & 0x8000 != 0 {
            n = (n & 0x7fff) << 16 | l.u16(p)? as usize;
            p += 2;
        }
        let v: Vec<u16> = l.tramo(p, n * 2)?.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect();
        Ok(String::from_utf16_lossy(&v))
    }

    fn opcional(&self, i: u32) -> Result<Option<String>, String> {
        if i == u32::MAX { Ok(None) } else { self.dame(i).map(Some) }
    }
}

fn escapar(s: &str, o: &mut String) {
    for c in s.chars() {
        match c {
            '&' => o.push_str("&amp;"),
            '<' => o.push_str("&lt;"),
            '>' => o.push_str("&gt;"),
            '"' => o.push_str("&quot;"),
            '\n' => o.push_str("&#10;"),
            '\t' => o.push_str("&#9;"),
            '\r' => o.push_str("&#13;"),
            // XML 1.0 no admite estos caracteres ni escapados.
            c if c < ' ' || matches!(c, '\u{fffe}' | '\u{ffff}') => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
}

/// Nombre XML válido; lo que no lo es se escribe con su código.
fn nombre(s: &str) -> String {
    let mut o = String::new();
    for (i, c) in s.chars().enumerate() {
        if c.is_alphabetic() || c == '_' || i > 0 && (c.is_ascii_digit() || matches!(c, '-' | '.')) {
            o.push(c);
        } else {
            o.push_str(&format!("_x{:x}_", c as u32));
        }
    }
    if o.is_empty() { "_".into() } else { o }
}

fn decimal(f: f64) -> String {
    let s = format!("{f:.6}");
    let s = s.trim_end_matches('0');
    if s.ends_with('.') { format!("{s}0") } else { s.into() }
}

fn valor(tipo: u8, d: u32, cad: &Cadenas) -> Result<String, String> {
    // Mantisa de 24 bits con signo y cuatro escalas.
    let complejo = || (d & 0xffff_ff00) as i32 as f64 / [256.0, 32768.0, 8388608.0, 2147483648.0][(d >> 4 & 3) as usize];
    let unidad = |u: &[&str]| u.get((d & 15) as usize).map(|s| s.to_string()).unwrap_or_else(|| format!("(unidad {})", d & 15));
    Ok(match tipo {
        0 => if d == 1 { "@empty" } else { "@null" }.into(),
        1 | 7 => if d == 0 { "@null".into() } else { format!("@0x{d:08x}") },
        2 | 8 => format!("?0x{d:08x}"),
        3 => cad.dame(d)?,
        4 => format!("{:?}", f32::from_bits(d)),
        5 => decimal(complejo()) + &unidad(&["px", "dp", "sp", "pt", "in", "mm"]),
        6 => decimal(complejo() * 100.0) + &unidad(&["%", "%p"]),
        0x10 => (d as i32).to_string(),
        0x11 => format!("0x{d:x}"),
        0x12 => (d != 0).to_string(),
        0x1c..=0x1f => format!("#{d:08x}"),
        _ => format!("(tipo 0x{tipo:02x}) 0x{d:08x}"),
    })
}

/// Atributos del marco cuyo nombre borran algunos ofuscadores y solo queda su identificador.
fn conocido(id: u32) -> Option<&'static str> {
    Some(match id {
        0x01010000 => "theme",
        0x01010001 => "label",
        0x01010002 => "icon",
        0x01010003 => "name",
        0x01010006 => "permission",
        0x01010007 => "readPermission",
        0x01010008 => "writePermission",
        0x01010009 => "protectionLevel",
        0x0101000b => "sharedUserId",
        0x0101000e => "enabled",
        0x0101000f => "debuggable",
        0x01010010 => "exported",
        0x01010011 => "process",
        0x01010012 => "taskAffinity",
        0x01010018 => "authorities",
        0x0101001b => "grantUriPermissions",
        0x0101001d => "launchMode",
        0x0101001e => "screenOrientation",
        0x0101001f => "configChanges",
        0x01010024 => "value",
        0x01010025 => "resource",
        0x01010026 => "mimeType",
        0x01010027 => "scheme",
        0x01010028 => "host",
        0x01010029 => "port",
        0x0101002a => "path",
        0x0101002b => "pathPrefix",
        0x0101002c => "pathPattern",
        0x0101020c => "minSdkVersion",
        0x0101021b => "versionCode",
        0x0101021c => "versionName",
        0x01010270 => "targetSdkVersion",
        0x01010271 => "maxSdkVersion",
        0x01010280 => "allowBackup",
        0x0101028e => "required",
        0x010104ea => "extractNativeLibs",
        0x010104ec => "usesCleartextTraffic",
        0x01010527 => "networkSecurityConfig",
        _ => return None,
    })
}

const ANDROID: &str = "http://schemas.android.com/apk/res/android";

/// Devuelve el texto y los avisos de lo que no se pudo leer.
pub fn decodificar(b: &[u8]) -> Result<(String, Vec<String>), String> {
    // Un manifiesto ya en texto se deja como está.
    if b.iter().find(|c| !c.is_ascii_whitespace() && !matches!(c, 0xef | 0xbb | 0xbf)) == Some(&b'<') {
        return Ok((String::from_utf8_lossy(b).into_owned(), vec![]));
    }
    let l = Lee(b);
    // Android no mira el tipo del primer bloque; hay APK que lo alteran.
    let fin = (l.u32(4)? as usize).min(b.len());
    let mut p = (l.u16(2)? as usize).max(8);
    let mut cad = Cadenas::default();
    let mut ids: Vec<u32> = vec![];
    let mut o = String::from("<?xml version=\"1.0\" encoding=\"utf-8\"?>\n");
    let mut espacios: Vec<(String, String)> = vec![];
    let mut nuevos: Vec<(String, String)> = vec![];
    let mut abiertos: Vec<String> = vec![];
    // La última etiqueta sigue sin cerrar, por si no tiene contenido.
    let mut a_medias = false;
    let mut avisos: Vec<String> = vec![];
    let sangria = |n: usize| "    ".repeat(n.min(MAX_NIVEL));
    while p + 8 <= fin {
        let (tipo, cab, tam) = (l.u16(p)?, l.u16(p + 2)? as usize, l.u32(p + 4)? as usize);
        if tam < 8 || cab < 8 || cab > tam {
            avisos.push(format!("bloque dañado en 0x{p:x}: lo que sigue no se muestra"));
            break;
        }
        let bl = &b[p..p.saturating_add(tam).min(b.len())];
        let t = Lee(bl);
        let mut paso = || -> Result<(), String> {
            match tipo {
                1 if cad.b.is_empty() => cad = Cadenas::leer(bl, cab)?,
                0x180 => ids = bl.get(cab..).unwrap_or(&[]).chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect(),
                0x100 => {
                    let (pre, uri) = (cad.opcional(t.u32(cab)?)?.unwrap_or_default(), cad.dame(t.u32(cab + 4)?)?);
                    let pre = nombre(&pre);
                    espacios.push((uri.clone(), pre.clone()));
                    nuevos.push((uri, pre));
                }
                0x101 => {
                    espacios.pop();
                }
                0x102 => {
                    let n = nombre(&cad.dame(t.u32(cab + 4)?)?);
                    let (ini, paso, cuantos) = (t.u16(cab + 8)? as usize, t.u16(cab + 10)? as usize, t.u16(cab + 12)? as usize);
                    if a_medias {
                        o.push_str(">\n");
                    }
                    let sg = sangria(abiertos.len());
                    o.push_str(&sg);
                    o.push('<');
                    o.push_str(&n);
                    // Desde aquí la etiqueta existe aunque un atributo esté dañado.
                    a_medias = true;
                    abiertos.push(n);
                    let mut attrs: Vec<(String, String)> = std::mem::take(&mut nuevos).into_iter().map(|(u, p)| (format!("xmlns:{p}"), u)).collect();
                    let mut mal = None;
                    for k in 0..cuantos {
                        let q = cab + ini + k * paso.max(20);
                        let mut uno = || -> Result<(String, String), String> {
                            let (uri, nom, crudo) = (cad.opcional(t.u32(q)?)?, t.u32(q + 4)?, t.u32(q + 8)?);
                            let (tv, d) = (t.u8(q + 15)?, t.u32(q + 16)?);
                            let id = ids.get(nom as usize).copied().unwrap_or(0);
                            let texto = cad.opcional(nom)?.unwrap_or_default();
                            let mut loc = match (texto.is_empty(), id) {
                                (false, _) => nombre(&texto),
                                (true, 0) => "_".into(),
                                (true, id) => conocido(id).map(|s| s.into()).unwrap_or_else(|| format!("attr_0x{id:08x}")),
                            };
                            let uri = uri.filter(|u| !u.is_empty()).or_else(|| (id >> 16 == 0x101).then(|| ANDROID.into()));
                            if let Some(u) = uri {
                                let pre = match espacios.iter().rev().find(|e| e.0 == u) {
                                    Some(e) => e.1.clone(),
                                    None => {
                                        let pre = if u == ANDROID { "android".to_string() } else { format!("ns{}", espacios.len()) };
                                        // Vale solo para esta etiqueta: se vuelve a declarar en la siguiente.
                                        let decl = (format!("xmlns:{pre}"), u);
                                        if !attrs.contains(&decl) {
                                            attrs.push(decl);
                                        }
                                        pre
                                    }
                                };
                                loc = format!("{pre}:{loc}");
                            }
                            let v = match (tv, cad.opcional(crudo)) {
                                (3, _) => valor(3, d, &cad)?,
                                (0, Ok(Some(s))) => s,
                                _ => valor(tv, d, &cad)?,
                            };
                            Ok((loc, v))
                        };
                        match uno() {
                            Ok(a) => attrs.push(a),
                            Err(x) => {
                                mal = Some(format!("<{}>: atributo {k} ilegible ({x})", abiertos.last().map(|s| s.as_str()).unwrap_or("")));
                                break;
                            }
                        }
                    }
                    let mut vistos: HashMap<String, usize> = HashMap::new();
                    let varios = attrs.len() > 1;
                    for (k, v) in attrs {
                        // XML no admite repetir un atributo: el repetido se numera.
                        let n = vistos.entry(k.clone()).and_modify(|n| *n += 1).or_insert(1);
                        o.push_str(&if varios { format!("\n{sg}    ") } else { " ".into() });
                        o.push_str(&k);
                        if *n > 1 {
                            o.push_str(&format!(".repetido{n}"));
                        }
                        o.push_str("=\"");
                        escapar(&v, &mut o);
                        o.push('"');
                        if o.len() > MAX_SALIDA {
                            return Err("salida demasiado grande".into());
                        }
                    }
                    if let Some(m) = mal {
                        return Err(m);
                    }
                }
                0x103 => {
                    if let Some(n) = abiertos.pop() {
                        if a_medias {
                            o.push_str(" />\n");
                        } else {
                            o.push_str(&format!("{}</{n}>\n", sangria(abiertos.len())));
                        }
                        a_medias = false;
                    }
                }
                0x104 => {
                    let s = cad.dame(t.u32(cab)?)?;
                    if a_medias {
                        o.push_str(">\n");
                        a_medias = false;
                    }
                    o.push_str(&sangria(abiertos.len()));
                    escapar(&s, &mut o);
                    o.push('\n');
                }
                _ => {}
            }
            Ok(())
        };
        if let Err(x) = paso() {
            avisos.push(x);
        }
        if o.len() > MAX_SALIDA {
            avisos.push("salida demasiado grande: se corta aquí".into());
            break;
        }
        p = p.saturating_add(tam);
    }
    if a_medias {
        o.push_str(">\n");
    }
    if !abiertos.is_empty() {
        avisos.push(format!("{} etiquetas sin cierre en el original", abiertos.len()));
    }
    while let Some(n) = abiertos.pop() {
        o.push_str(&format!("{}</{n}>\n", sangria(abiertos.len())));
    }
    if cad.b.is_empty() {
        return Err("no es un XML binario de Android".into());
    }
    if avisos.len() > 50 {
        let n = avisos.len() - 50;
        avisos.truncate(50);
        avisos.push(format!("y {n} avisos más"));
    }
    for a in &avisos {
        o.push_str(&format!("<!-- {} -->\n", a.replace("--", "- -")));
    }
    Ok((o, avisos))
}
