//! GDScript compilado (.gdc) a fuente. El archivo guarda las palabras del programa, no sus comentarios:
//! se recuperan todas, con sus líneas y su sangría.
use super::variante::{Var, comillas, doble, leer, simple};
use crate::util::*;

/// Palabras de Godot 3 (versión 13). `!` marca las que llevan nombre propio en la tabla correspondiente.
const TRES: &str = "! !id !const self !tipo !func in == != < <= > >= and or not + - * / % << >> = += -= *= /= %= <<= >>= &= |= ^= & | ^ ~ if elif else for while break continue pass return match func class class_name extends is onready tool static export setget const var as void enum preload assert yield signal breakpoint remote sync master slave puppet remotesync mastersync puppetsync [ ] { } ( ) , ; . ? : $ -> !nl PI TAU _ INF NAN !error !fin !cursor";
/// Palabras de Godot 4: versiones 100 (4.3 y 4.4) y 101 (desde 4.5, que añade `...`).
const CUATRO: &str = "! !an !id !const < <= > >= == != and or not && || ! & | ~ ^ << >> + - * ** / % = += -= *= **= /= %= <<= >>= &= |= ^= if elif else for while break continue pass return match when as assert await breakpoint class class_name const enum extends func in is namespace preload self signal static super trait var void yield [ ] { } ( ) , ; . .. ... : $ -> _ !nl !indent !dedent PI TAU INF NAN !conflicto ` ? !error !fin";
const FUNCIONES: &str = "sin cos tan sinh cosh tanh asin acos atan atan2 sqrt fmod fposmod posmod floor ceil round abs sign pow log exp is_nan is_inf is_equal_approx is_zero_approx ease decimals step_decimals stepify lerp lerp_angle inverse_lerp range_lerp smoothstep move_toward dectime randomize randi randf rand_range seed rand_seed deg2rad rad2deg linear2db db2linear polar2cartesian cartesian2polar wrapi wrapf max min clamp nearest_po2 weakref funcref convert typeof type_exists char ord str print printt prints printerr printraw print_debug push_error push_warning var2str str2var var2bytes bytes2var range load inst2dict dict2inst validate_json parse_json to_json hash Color8 ColorN print_stack get_stack instance_from_id len is_instance_valid deep_equal";
const TIPOS: &str = "null bool int float String Vector2 Rect2 Vector3 Transform2D Plane Quat AABB Basis Transform Color NodePath RID Object Dictionary Array PoolByteArray PoolIntArray PoolRealArray PoolStringArray PoolVector2Array PoolVector3Array PoolColorArray";

pub fn es(b: &[u8]) -> bool {
    b.starts_with(b"GDSC")
}
#[derive(Default)]
struct Palabra {
    texto: String,
    /// Es un identificador, número, texto o palabra reservada (y no un signo).
    letra: bool,
}
pub fn fuente(b: &[u8]) -> Res<String> {
    match le32(b, 4)? {
        13 => tres(b),
        v @ (100 | 101) => cuatro(b, v),
        v => Err(format!("versión {v} de GDScript compilado sin soporte (sí 13, 100 y 101)")),
    }
}
fn literal(v: &Var) -> Res<String> {
    Ok(match v {
        Var::Nulo => "null".into(),
        Var::Logico(x) => x.to_string(),
        Var::Entero(x) => x.to_string(),
        Var::Simple(x) => real(simple(*x)),
        Var::Doble(x) => real(doble(*x)),
        Var::Texto(t) => texto(t),
        Var::Nombre(t) => format!("&{}", texto(t)),
        Var::Ruta(t) => format!("^{}", texto(t)),
        _ => return Err("constante de un tipo inesperado".into()),
    })
}
fn real(t: String) -> String {
    match t.as_str() {
        "inf" => "INF".into(),
        "nan" => "NAN".into(),
        _ if t.contains(['.', 'e']) => t,
        _ => t + ".0",
    }
}
fn texto(t: &str) -> String {
    comillas(t).replace('\n', "\\n").replace('\t', "\\t").replace('\r', "\\r")
}
fn reservada(t: &str) -> bool {
    t.starts_with(|c: char| c.is_alphanumeric() || c == '_')
}

/// Escribe una línea con la separación habitual entre palabras.
#[derive(Default)]
struct Linea {
    s: String,
    previa: String,
    previa_letra: bool,
    /// Si la palabra anterior es un signo unario o algo que se pega a lo que sigue.
    pegada: bool,
    /// Dentro de una ruta de nodo (`$A/B`).
    ruta: bool,
    llaves: Vec<bool>,
}
impl Linea {
    fn mete(&mut self, p: &Palabra) {
        let t = p.texto.as_str();
        // Tras un valor, los signos son binarios; tras otro signo o una palabra reservada, unarios.
        let valor = self.previa_letra && !es_mando(&self.previa) || matches!(self.previa.as_str(), ")" | "]" | "}");
        let unario = matches!(t, "-" | "+" | "~" | "!" | "$" | "@" | "%" | "&" | "^") && !valor;
        let pega_izquierda = match t {
            "," | ";" | ")" | "]" | "." | "`" | ":" => true,
            // Declaración con tipo deducido: `:=`.
            "=" if self.previa == ":" => true,
            "(" | "[" => valor || matches!(self.previa.as_str(), "func" | "assert" | "preload" | "yield" | "export" | "super"),
            _ => false,
        };
        self.ruta = t == "$" || self.ruta && (t == "/" || matches!(self.previa.as_str(), "/" | "$" | "%"));
        let pega_izquierda = pega_izquierda || self.ruta && t == "/";
        if !(self.s.is_empty() || self.pegada || pega_izquierda || self.previa == "{" && t == "}") {
            self.s.push(' ');
        }
        if t == "=" && self.previa == ":" {
            self.s.pop();
            self.s.push_str(" :");
        }
        self.s.push_str(t);
        self.pegada = self.ruta && t == "/" || matches!(t, "(" | "[" | "." | "$" | "@" | "`") || unario && matches!(t, "-" | "+" | "~" | "!" | "%" | "&" | "^");
        match t {
            "{" => self.llaves.push(true),
            "[" | "(" => self.llaves.push(false),
            "}" | "]" | ")" => _ = self.llaves.pop(),
            _ => {}
        }
        self.previa = t.into();
        self.previa_letra = p.letra;
    }
}
/// Palabras tras las que empieza una expresión.
fn es_mando(t: &str) -> bool {
    matches!(t, "in" | "and" | "or" | "not" | "if" | "elif" | "else" | "for" | "while" | "return" | "match" | "when" | "as" | "is" | "await" | "assert" | "extends" | "var" | "const" | "enum" | "signal" | "pass" | "class" | "class_name")
}

fn tres(b: &[u8]) -> Res<String> {
    let mut l = Lector::nuevo(b, false);
    l.i = 8;
    let (ni, nc, nl, nt) = (l.cuenta(4)?, l.cuenta(4)?, l.cuenta(8)?, l.cuenta(1)?);
    let ids = (0..ni).map(|_| {
        let d: Vec<u8> = l.bloque()?.iter().map(|x| x ^ 0xb6).collect();
        Ok(String::from_utf8_lossy(&d).trim_end_matches('\0').to_string())
    }).collect::<Res<Vec<_>>>()?;
    let consts = (0..nc).map(|_| leer(&mut l, false, 0)).collect::<Res<Vec<_>>>()?;
    // Cada entrada: primera palabra de una línea y su número (los 24 bits bajos).
    let lineas = (0..nl).map(|_| Ok((l.u32()?, l.u32()? & 0xff_ffff))).collect::<Res<Vec<_>>>()?;
    let palabras: Vec<&str> = TRES.split(' ').collect();
    let funciones: Vec<&str> = FUNCIONES.split(' ').collect();
    let tipos: Vec<&str> = TIPOS.split(' ').collect();
    let mut s = Salida::default();
    let mut sangria = 0u32;
    let mut h = 0;
    for k in 0..nt {
        let c = l.u8()?;
        let v = if c & 0x80 != 0 {
            l.i -= 1;
            l.u32()? & !0x80
        } else {
            c as u32
        };
        let (t, x) = (v & 0x7f, (v >> 8) as usize);
        while h < lineas.len() && lineas[h].0 as usize <= k {
            s.linea_de(lineas[h].1 as usize);
            h += 1;
        }
        let p = match *palabras.get(t as usize).ok_or("palabra desconocida")? {
            "!id" => Palabra { texto: ids.get(x).ok_or("identificador inexistente")?.clone(), letra: true },
            "!const" => Palabra { texto: literal(consts.get(x).ok_or("constante inexistente")?)?, letra: true },
            "!tipo" => Palabra { texto: tipos.get(x).ok_or("tipo desconocido")?.to_string(), letra: true },
            "!func" => Palabra { texto: funciones.get(x).ok_or("función desconocida")?.to_string(), letra: true },
            "!nl" => {
                sangria = x as u32;
                s.fin_de_linea();
                continue;
            }
            "!fin" => break,
            t if t.starts_with('!') && t.len() > 2 || t == "!" => return Err("el guion guarda una palabra de error".into()),
            t => Palabra { texto: t.into(), letra: reservada(t) },
        };
        s.mete(&p, sangria);
    }
    Ok(s.termina())
}
fn cuatro(b: &[u8], version: u32) -> Res<String> {
    let largo = le32(b, 8)? as usize;
    let abierto;
    let d = match largo {
        0 => tramo(b, 12, b.len().saturating_sub(12))?,
        n if n > 256 << 20 => return Err("tamaño declarado imposible".into()),
        n => {
            abierto = zstd(&b[12..], n)?;
            &abierto[..]
        }
    };
    let mut l = Lector::nuevo(d, false);
    let (ni, nc, nl) = (l.cuenta(4)?, l.cuenta(4)?, l.cuenta(16)?);
    // La versión 100 deja un hueco antes del número de palabras.
    if version == 100 {
        l.u32()?;
    }
    let nt = l.cuenta(5)?;
    let ids = (0..ni).map(|_| {
        let n = l.cuenta(4)?;
        (0..n).map(|_| Ok(char::from_u32(l.u32()? ^ 0xb6b6_b6b6).unwrap_or('\u{fffd}'))).collect::<Res<String>>()
    }).collect::<Res<Vec<_>>>()?;
    let consts = (0..nc).map(|_| leer(&mut l, true, 0)).collect::<Res<Vec<_>>>()?;
    let lineas = (0..nl).map(|_| Ok((l.u32()? as usize, l.u32()? as usize))).collect::<Res<Vec<_>>>()?;
    let columnas = (0..nl).map(|_| Ok((l.u32()? as usize, l.u32()? as usize))).collect::<Res<std::collections::HashMap<_, _>>>()?;
    let mut palabras: Vec<&str> = CUATRO.split(' ').collect();
    if version == 100 {
        palabras.retain(|p| *p != "...");
    }
    // Cada tabulador cuenta como una columna: si la menor sangría es mayor que uno, el original usaba espacios.
    let mut s = Salida { espacios: columnas.values().filter(|c| **c > 1).min().is_some_and(|c| *c != 2), ..Default::default() };
    let mut h = 0;
    let mut sangria = 0u32;
    for k in 0..nt {
        let c = l.u8()?;
        let v = if c & 0x80 != 0 {
            l.i -= 1;
            l.u32()? & !0x80
        } else {
            c as u32
        };
        l.u32()?;
        let (t, x) = (v & 0x7f, (v >> 8) as usize);
        let p = match *palabras.get(t as usize).ok_or("palabra desconocida")? {
            // El nombre de la anotación ya incluye la arroba.
            "!an" => Palabra { texto: ids.get(x).ok_or("identificador inexistente")?.clone(), letra: true },
            "!id" => Palabra { texto: ids.get(x).ok_or("identificador inexistente")?.clone(), letra: true },
            "!const" => Palabra { texto: literal(consts.get(x).ok_or("constante inexistente")?)?, letra: true },
            "!nl" => {
                s.fin_de_linea();
                continue;
            }
            "!indent" => {
                sangria += 1;
                continue;
            }
            "!dedent" => {
                sangria = sangria.saturating_sub(1);
                continue;
            }
            "!fin" => break,
            "!" if t == 0 => continue,
            t if t.starts_with('!') && t.len() > 2 => return Err("el guion guarda una palabra de error".into()),
            t => Palabra { texto: t.into(), letra: reservada(t) },
        };
        while h < lineas.len() && lineas[h].0 <= k {
            // No se guardan los fines de línea: toda línea nueva fuera de paréntesis empieza sentencia
            // (las partidas con barra no figuran en la tabla y salen unidas).
            if s.l.llaves.is_empty() {
                s.fin_de_linea();
            }
            s.columna = Some(columnas.get(&lineas[h].0).copied().unwrap_or(1).saturating_sub(1));
            s.linea_de(lineas[h].1);
            h += 1;
        }
        s.mete(&p, sangria);
    }
    Ok(s.termina())
}

#[derive(Default)]
struct Salida {
    s: String,
    l: Linea,
    /// Línea en la que se está escribiendo (desde 1) y la que pide el archivo.
    escrita: usize,
    pedida: usize,
    /// Sangría original de la línea pedida, si se conoce.
    columna: Option<usize>,
    espacios: bool,
    /// Hay una sentencia a medias.
    abierta: bool,
}
impl Salida {
    fn linea_de(&mut self, n: usize) {
        self.pedida = n;
    }
    fn margen(&self, t: usize) -> String {
        match self.columna {
            Some(c) if self.espacios => " ".repeat(c.min(800)),
            Some(c) => "\t".repeat(c.min(200)),
            None => "\t".repeat(t.min(200)),
        }
    }
    fn vacia(&mut self) {
        if !self.l.s.is_empty() {
            self.s.push_str(&std::mem::take(&mut self.l.s));
        }
    }
    fn fin_de_linea(&mut self) {
        self.vacia();
        self.l = Linea::default();
        self.abierta = false;
    }
    fn mete(&mut self, p: &Palabra, sangria: u32) {
        self.escrita = self.escrita.max(1);
        let nueva = !self.abierta;
        if self.pedida > self.escrita || nueva && self.s.lines().next_back().is_some_and(|_| !self.s.ends_with('\n')) {
            self.vacia();
            // Fuera de paréntesis, partir una sentencia exige la barra.
            if !nueva && self.l.llaves.is_empty() {
                self.s.push_str(" \\");
            }
            // Un archivo dañado podría pedir miles de millones de líneas.
            let salto = self.pedida.saturating_sub(self.escrita).clamp(1, 10_000);
            self.s.extend(std::iter::repeat_n('\n', salto));
            self.escrita = self.pedida.max(self.escrita + 1);
            let t = if nueva { sangria as usize } else { sangria as usize + 1 + self.l.llaves.len().saturating_sub(1) };
            self.l.s = self.margen(t);
            self.l.pegada = true;
            if nueva {
                self.l.previa.clear();
                self.l.previa_letra = false;
            }
        } else if nueva && self.l.s.is_empty() {
            self.l.s = self.margen(sangria as usize);
            self.l.pegada = true;
        }
        self.abierta = true;
        self.l.mete(p);
    }
    fn termina(mut self) -> String {
        self.fin_de_linea();
        if !self.s.ends_with('\n') {
            self.s.push('\n');
        }
        self.s
    }
}
